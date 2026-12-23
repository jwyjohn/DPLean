import DPLean.Allocation.NegDep
import DPLean.Allocation.RenyiTwoSided

/-!
# Negatively associated samplers, for real Rényi orders `α ≥ 2`

A sampler is negatively associated if monotone functions of disjoint parts of the coordinates have a covariance that is at most zero (Joag-Dev and
Proschan). Such a sampler is at most the independent sampler with the same probabilities in the supermodular order
(`NegAssoc.le_poisson`). This is known in probability theory (Christofides and Vaggelatou, 2004).

Che and Xu (arXiv 2609.01944, Theorem 3.2) prove the Rényi comparison with Poisson sampling for negatively associated samplers and integer
orders `α ≥ 2` in the remove direction. They ask for real orders and for the add direction (problem O5). `negAssoc_renyi_two_sided` gives both
for each real order `α ≥ 2` and for Gaussian noise with a nonnegative Gram matrix.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace

namespace DPLean

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Monotone functions of disjoint parts have a covariance that is at most zero. The total mass `1` is a separate hypothesis (`IsSampler`). -/
def NegAssoc (π : Finset ι → ℝ) : Prop :=
  ∀ J K : Finset ι, Disjoint J K → ∀ f g : Finset ι → ℝ, Monotone f → Monotone g →
    ∑ S, π S * (f (S ∩ J) * g (S ∩ K)) ≤ (∑ S, π S * f (S ∩ J)) * ∑ S, π S * g (S ∩ K)

/-- A negatively associated sampler: an independent draw of the coordinate `i` with the same probability does not make the mean of a
supermodular function smaller. -/
private lemma NegAssoc.sum_le_resample {π : Finset ι → ℝ} (h : NegAssoc π) {G : Finset ι → ℝ} (hG : Supermodular G) (i : ι) :
    ∑ S, π S * G S ≤ ∑ S, π S * (incl π i * G (insert i S) + (1 - incl π i) * G (S.erase i)) := by
  -- the increment of the coordinate `i` grows with the other coordinates
  have hf : Monotone fun S : Finset ι => if i ∈ S then (1 : ℝ) else 0 := by
    intro S T hST
    by_cases hS : i ∈ S
    · simp [hS, hST hS]
    · simp only [hS, ite_false]
      split_ifs <;> norm_num
  have hg : Monotone fun S : Finset ι => G (insert i S) - G (S.erase i) := by
    intro S T hST
    have h1 := hG (insert i S) (T.erase i)
    have e1 : insert i S ∪ T.erase i = insert i T := by
      ext x
      have := @hST x
      by_cases hx : x = i <;> simp [hx]
      tauto
    have e2 : insert i S ∩ T.erase i = S.erase i := by
      ext x
      have := @hST x
      by_cases hx : x = i <;> simp [hx]
      tauto
    rw [e1, e2] at h1
    show G (insert i S) - G (S.erase i) ≤ G (insert i T) - G (T.erase i)
    linarith
  have h1 := h {i} {i}ᶜ disjoint_compl_right _ _ hf hg
  have e1 : ∀ S : Finset ι, insert i (S ∩ {i}ᶜ) = insert i S := fun S => by
    ext x; by_cases hx : x = i <;> simp [hx]
  have e2 : ∀ S : Finset ι, (S ∩ {i}ᶜ).erase i = S.erase i := fun S => by
    ext x; by_cases hx : x = i <;> simp [hx]
  simp only [e1, e2, mem_inter, mem_singleton, and_true] at h1
  have hq : ∑ S, π S * (if i ∈ S then (1 : ℝ) else 0) = incl π i := by simp [incl]
  rw [hq, Finset.mul_sum] at h1
  calc ∑ S, π S * G S
      = ∑ S, π S * G (S.erase i)
        + ∑ S, π S * ((if i ∈ S then 1 else 0) * (G (insert i S) - G (S.erase i))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hS : i ∈ S
        · simp only [hS, ite_true, insert_eq_of_mem]; ring
        · simp [hS]
    _ ≤ ∑ S, π S * G (S.erase i) + ∑ S, incl π i * (π S * (G (insert i S) - G (S.erase i))) := by
        linarith
    _ = _ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun S _ => by ring

/-- Independent sampling does not change if the coordinate `i` is drawn again. -/
private lemma sum_poissonSampler_resample (q : ι → ℝ) (i : ι) (H : Finset ι → ℝ) :
    ∑ R, poissonSampler q R * (q i * H (insert i R) + (1 - q i) * H (R.erase i)) = ∑ R, poissonSampler q R * H R := by
  have hi : i ∉ (univ : Finset ι).erase i := notMem_erase i univ
  have hsplit : ∀ f : Finset ι → ℝ, ∑ R, f R = ∑ R ∈ (univ.erase i).powerset, (f R + f (insert i R)) := fun f => by
    rw [Finset.sum_add_distrib, ← Finset.sum_powerset_insert hi, insert_erase (mem_univ i), powerset_univ]
  rw [hsplit, hsplit]
  refine Finset.sum_congr rfl fun R hR => ?_
  have hiR : i ∉ R := fun hh => hi (mem_powerset.1 hR hh)
  -- the weights of `R` and `insert i R` have the same factors for the other coordinates
  have h0 : poissonSampler q R = (1 - q i) * ∏ j ∈ univ.erase i, if j ∈ R then q j else 1 - q j := by
    rw [poissonSampler_eq_prod, ← Finset.mul_prod_erase univ _ (mem_univ i)]
    simp [hiR]
  have h1 : poissonSampler q (insert i R) = q i * ∏ j ∈ univ.erase i, if j ∈ R then q j else 1 - q j := by
    rw [poissonSampler_eq_prod, ← Finset.mul_prod_erase univ _ (mem_univ i)]
    congr 1
    · simp
    · exact Finset.prod_congr rfl fun j hj => by simp [ne_of_mem_erase hj]
  rw [h0, h1, insert_idem, erase_insert hiR, erase_eq_of_notMem hiR]
  ring

/-- **The supermodular order.** -/
theorem NegAssoc.le_poisson {π : Finset ι → ℝ} (h : NegAssoc π) (hs : IsSampler π) :
    SupermodularLE π (poissonSampler (incl π)) := by
  intro F hF
  -- replace the coordinates in `A` by an independent draw `R`
  have key : ∀ A : Finset ι, ∑ S, π S * F S
      ≤ ∑ S, π S * ∑ R, poissonSampler (incl π) R * F (S \ A ∪ R ∩ A) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp [← Finset.sum_mul, sum_poissonSampler]
    | insert i A hi ih =>
      refine ih.trans ?_
      have hP := poissonSampler_nonneg (fun j => (incl_mem_Icc hs j).1) fun j => (incl_mem_Icc hs j).2
      -- for a fixed draw `R` the function of `S` is supermodular
      have hG : ∀ R, Supermodular fun S => F (S \ A ∪ R ∩ A) := by
        intro R S T
        have h1 := hF (S \ A ∪ R ∩ A) (T \ A ∪ R ∩ A)
        have e1 : S \ A ∪ R ∩ A ∪ (T \ A ∪ R ∩ A) = (S ∪ T) \ A ∪ R ∩ A := by ext x; simp; tauto
        have e2 : (S \ A ∪ R ∩ A) ∩ (T \ A ∪ R ∩ A) = (S ∩ T) \ A ∪ R ∩ A := by ext x; simp; tauto
        rwa [e1, e2] at h1
      calc ∑ S, π S * ∑ R, poissonSampler (incl π) R * F (S \ A ∪ R ∩ A)
          = ∑ R, poissonSampler (incl π) R * ∑ S, π S * F (S \ A ∪ R ∩ A) := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun S _ => by ring
        _ ≤ ∑ R, poissonSampler (incl π) R * ∑ S, π S * (incl π i * F (insert i S \ A ∪ R ∩ A)
              + (1 - incl π i) * F (S.erase i \ A ∪ R ∩ A)) :=
            Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (h.sum_le_resample (hG R) i) (hP R)
        _ = ∑ S, π S * ∑ R, poissonSampler (incl π) R * (incl π i * F (insert i S \ A ∪ R ∩ A)
              + (1 - incl π i) * F (S.erase i \ A ∪ R ∩ A)) := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun S _ => by ring
        _ = ∑ S, π S * ∑ R, poissonSampler (incl π) R * F (S \ insert i A ∪ R ∩ insert i A) := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [← sum_poissonSampler_resample (incl π) i fun R => F (S \ insert i A ∪ R ∩ insert i A)]
            have e1 : ∀ R, S \ insert i A ∪ insert i R ∩ insert i A = insert i S \ A ∪ R ∩ A := fun R => by
              ext x; by_cases hx : x = i <;> simp [hx, hi]
            have e2 : ∀ R, S \ insert i A ∪ R.erase i ∩ insert i A = S.erase i \ A ∪ R ∩ A := fun R => by
              ext x; by_cases hx : x = i <;> simp [hx, hi]
            simp only [e1, e2]
  refine (key univ).trans (le_of_eq ?_)
  -- after all coordinates the function of `S` is constant
  have e : ∀ S R : Finset ι, S \ univ ∪ R ∩ univ = R := fun S R => by ext x; simp
  simp only [e]
  rw [← Finset.sum_mul, hs.2, one_mul]

/-- **Both directions** for negatively associated samplers in independent epochs, for each real order `α ≥ 2`. The samplers of the epochs can
be different. All inner products of the vectors `a` must be at least zero, also between two epochs. The vector `a (e, i)` is the mean of the output for a participation in the step `i` of the epoch `e`, in units of the noise. -/
theorem negAssoc_renyi_two_sided {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {a : κ × ι → E} (ha : ∀ i j, 0 ≤ ⟪a i, a j⟫) {π : κ → Finset ι → ℝ} (h : ∀ e, NegAssoc (π e))
    (hs : ∀ e, IsSampler (π e)) {α : ℝ} (hα : 2 ≤ α) :
    max (∫ x, mixLR (blockSampler π) (fun S => ∑ i ∈ S, a i) x ^ α ∂(stdGaussian E))
        (∫ x, mixLR (blockSampler π) (fun S => ∑ i ∈ S, a i) x ^ (1 - α) ∂(stdGaussian E))
      ≤ ∫ x, mixLR (poissonSampler fun y : κ × ι => incl (π y.1) y.2) (fun S => ∑ i ∈ S, a i) x ^ α ∂(stdGaussian E) := by
  have hq : ∀ e, IsSampler (poissonSampler (incl (π e))) := fun e =>
    isSampler_poisson (fun i => (incl_mem_Icc (hs e) i).1) fun i => (incl_mem_Icc (hs e) i).2
  have hU : IsSampler (blockSampler π) := isSampler_block hs
  have hP : IsSampler (poissonSampler fun y : κ × ι => incl (π y.1) y.2) :=
    isSampler_poisson (fun y => (incl_mem_Icc (hs y.1) y.2).1) fun y => (incl_mem_Icc (hs y.1) y.2).2
  have hle := SupermodularLE.block hs hq fun e => (h e).le_poisson (hs e)
  rw [blockSampler_poisson fun e => incl (π e)] at hle
  have h1 := mixLR_rpow_le ha hU.1 hP.1 hle hα
  exact max_le h1 ((mixLR_neg_rpow_le hU.1 hU.2 _ (by linarith)).trans h1)

end DPLean
