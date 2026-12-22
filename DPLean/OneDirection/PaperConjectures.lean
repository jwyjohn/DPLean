import DPLean.OneDirection.Mixtures
import DPLean.OneDirection.SampledStep
import DPLean.OneDirection.SubstitutionRefute

/-!
# The two conjectures of Lebeda, Regehr, Kamath and Steinke, with the definitions of the paper

Source: *Avoiding Pitfalls for Privacy Accounting of Subsampled Mechanisms under Composition*,
IEEE SaTML 2025, arXiv 2405.20769.

The definitions follow Section 2 of the paper. A data set with `m` records is an element of
`[-1, 1]^{m × k}`: record `i` has one value for each of the `k` queries. The mechanism answers the
query `t` with the sum of the sampled values plus `N(0, σ²)`; the samples and the noise of the
queries are independent. A privacy curve is the supremum of the hockey-stick divergence over all
pairs of neighbouring data sets.

* `conjecture_twelve_paper`: Conjecture 12 is true.
* `substitution_conjecture_refuted`: the conjecture in the last paragraph of Section 8 is false.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

/-- A data set in the domain `[-1, 1]^{m × k}`. -/
abbrev PaperData (m k : ℕ) := Fin m → Fin k → Set.Icc (-1 : ℝ) 1

/-- Remove the record `i`. -/
def dropRecord {m k : ℕ} (x : PaperData (m + 1) k) (i : Fin (m + 1)) : PaperData m k :=
  fun j => x (i.succAbove j)

/-- `k` queries of the Gaussian sum mechanism with Poisson sampling at rate `γ`. -/
noncomputable def poissonRun {m k : ℕ} (γ : ℝ≥0∞) (σ : ℝ≥0) (x : PaperData m k) :
    Measure (Fin k → ℝ) :=
  Measure.pi fun t => patientStep γ (fun i => (x i t : ℝ)) σ

/-- `k` queries of the Gaussian sum mechanism with sampling of `b` records without replacement. -/
noncomputable def worRun {n k : ℕ} (b : ℕ) (σ : ℝ≥0) (x : PaperData n k) : Measure (Fin k → ℝ) :=
  Measure.pi fun t => worStep b σ fun i => (x i t : ℝ)

/-! ### Helpers: products and finite averages of dominated pairs -/

/-- Domination is stable under products of two pairs. -/
private lemma Dominates.prod' {Ω₁ Ω₂ X Y : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace X] [MeasurableSpace Y] {P₁ Q₁ : Measure Ω₁} {P₂ Q₂ : Measure Ω₂}
    {A B : Measure X} {A' B' : Measure Y} [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q₂] [IsProbabilityMeasure A]
    [IsProbabilityMeasure B] [IsProbabilityMeasure A'] [IsProbabilityMeasure B']
    (h₁ : Dominates P₁ Q₁ A B) (h₂ : Dominates P₂ Q₂ A' B') :
    Dominates (P₁.prod P₂) (Q₁.prod Q₂) (A.prod A') (B.prod B') := by
  have h := h₁.compProd (K := Kernel.const X A') (L := Kernel.const X B') (P₂ := P₂) (Q₂ := Q₂)
    fun _ => by simpa using h₂
  rwa [Measure.compProd_const, Measure.compProd_const] at h

/-- Split off the first coordinate of a product measure. -/
private lemma pi_map_succ {Z : Type*} [MeasurableSpace Z] {k : ℕ} (M : Fin (k + 1) → Measure Z)
    [∀ t, IsProbabilityMeasure (M t)] :
    (Measure.pi M).map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Z) 0)
      = (M 0).prod (Measure.pi fun t : Fin k => M t.succ) := by
  simpa using (measurePreserving_piFinSuccAbove M 0).map_eq

/-- Domination of each coordinate gives domination of the `k`-fold products. -/
private lemma Dominates.pi_const {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ∀ {k : ℕ} {A B : Fin k → Measure X} [∀ t, IsProbabilityMeasure (A t)]
      [∀ t, IsProbabilityMeasure (B t)], (∀ t, Dominates P Q (A t) (B t)) →
      Dominates (Measure.pi fun _ : Fin k => P) (Measure.pi fun _ : Fin k => Q)
        (Measure.pi A) (Measure.pi B)
  | 0, A, B, _, _, _ => fun ε => by
    -- both sides compare a point mass with itself
    have h0 : ∀ R : Measure Ω, (Measure.pi fun _ : Fin 0 => R).map
        (fun _ => (Fin.elim0 : Fin 0 → X)) = Measure.dirac Fin.elim0 := fun R => by
      rw [Measure.pi_of_empty _ Fin.elim0, Measure.map_const, measure_univ, one_smul]
    rw [Measure.pi_of_empty A Fin.elim0, Measure.pi_of_empty B Fin.elim0]
    nth_rw 1 [← h0 P]
    rw [← h0 Q]
    exact hockeyStick_map_le ε _ _ measurable_const
  | k + 1, A, B, _, _, h => fun ε => by
    have ih := Dominates.pi_const (k := k) (A := fun t => A t.succ) (B := fun t => B t.succ)
      fun t => h t.succ
    rw [← hockeyStick_map_equiv ε (Measure.pi A) _ (MeasurableEquiv.piFinSuccAbove _ 0),
      ← hockeyStick_map_equiv ε (Measure.pi fun _ => P) _ (MeasurableEquiv.piFinSuccAbove _ 0),
      pi_map_succ A, pi_map_succ B, pi_map_succ fun _ => P, pi_map_succ fun _ => Q]
    exact ((h 0).prod' ih) ε

/-- Domination is stable under finite averages with common weights. -/
private lemma Dominates.sum_smul {Ω X ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P Q : Measure Ω} (s : Finset ι) {w : ι → ℝ≥0∞} (hw : ∑ a ∈ s, w a = 1)
    {K L : ι → Measure X} (h : ∀ a ∈ s, Dominates P Q (K a) (L a)) :
    Dominates P Q (∑ a ∈ s, w a • K a) (∑ a ∈ s, w a • L a) := by
  intro ε
  refine hockeyStick_le_iff.2 (indist_approx_iff.2 fun S hS => ?_)
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  calc ∑ a ∈ s, w a * K a S
      ≤ ∑ a ∈ s, w a * (ENNReal.ofReal (Real.exp ε) * L a S + hockeyStick ε P Q) := by
        refine Finset.sum_le_sum fun a ha => ?_
        gcongr
        exact (apply_le_hockeyStick ε _ (L a) hS).trans (by gcongr; exact h a ha ε)
    _ = _ := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun a _ => by ring

/-! ### One step with Poisson sampling -/

/-- On the line, isotropic noise is scalar noise. -/
private lemma isoGaussian_real (σ : ℝ≥0) : isoGaussian ℝ σ = gaussianReal 0 (σ ^ 2) := by
  have h := isoGaussian_map_inner (E := ℝ) σ (e := 1) (by simp)
  simpa using h

/-- Scalar noise with a translation. -/
private lemma isoGaussian_real_map (σ : ℝ≥0) (c : ℝ) :
    (isoGaussian ℝ σ).map (fun x => c + x) = gaussianReal c (σ ^ 2) := by
  rw [isoGaussian_real, gaussianReal_map_const_add, zero_add]

/-- The query on all records is the sampled step on all units. -/
private lemma sampledStep_univ {n : ℕ} (γ : ℝ≥0∞) (σ : ℝ≥0) (a : Fin n → ℝ) :
    sampledStep γ σ Finset.univ a = patientStep γ a σ := by
  simp only [sampledStep, patientStep, isoGaussian_real_map, Finset.sum_filter]

/-- The query without the record `i` is the sampled step on the other units. -/
private lemma sampledStep_erase {m : ℕ} {γ : ℝ≥0∞} (hγ : γ ≤ 1) (σ : ℝ≥0) (a : Fin (m + 1) → ℝ)
    (i : Fin (m + 1)) :
    sampledStep γ σ (Finset.univ.erase i) a = patientStep γ (fun j => a (i.succAbove j)) σ := by
  have : IsProbabilityMeasure (mix γ (Measure.dirac false) (Measure.dirac true)) :=
    mix_isProbabilityMeasure γ hγ _ _
  -- the bits of the other records are independent bits with the same rate
  have hmask : (bernoulliMask (Fin (m + 1)) γ).map (fun b j => b (i.succAbove j))
      = bernoulliMask (Fin m) γ := by
    have h1 := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) => mix γ (Measure.dirac false) (Measure.dirac true)) i)
    exact (measurePreserving_snd.comp h1).map_eq
  have hsum : ∀ b : Fin (m + 1) → Bool, ∑ u ∈ Finset.univ.erase i with b u = true, a u
      = ∑ j, if b (i.succAbove j) then a (i.succAbove j) else 0 := by
    intro b
    rw [Finset.sum_filter, ← add_right_inj (if b i = true then a i else 0),
      Finset.add_sum_erase _ (fun u => if b u = true then a u else 0) (Finset.mem_univ i),
      Fin.sum_univ_succAbove _ i]
  simp only [sampledStep, patientStep, isoGaussian_real_map, hsum]
  rw [← hmask]
  ext S hS
  rw [Measure.bind_apply hS Measurable.of_discrete.aemeasurable,
    Measure.bind_apply hS Measurable.of_discrete.aemeasurable,
    lintegral_map .of_discrete .of_discrete]

private lemma patientStep_isProbabilityMeasure {J : Type*} [Fintype J] {γ : ℝ≥0∞} (hγ : γ ≤ 1)
    (a : J → ℝ) (σ : ℝ≥0) : IsProbabilityMeasure (patientStep γ a σ) := by
  have : Fact (γ ≤ 1) := ⟨hγ⟩
  constructor
  rw [patientStep, Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
  simp

/-! ### One step without replacement -/

/-- Translation of both measures of the pair gives domination in both directions. -/
private lemma dominates_translate {P Q : Measure ℝ} (a : ℝ) :
    Dominates (P.map fun x => a + x) (Q.map fun x => a + x) P Q ∧
      Dominates P Q (P.map fun x => a + x) (Q.map fun x => a + x) :=
  ⟨fun ε => (hockeyStick_map_const_add ε P Q a).ge,
    fun ε => (hockeyStick_map_const_add ε P Q a).le⟩

/-- A translation of a mixture of two Gaussians. -/
private lemma mix_gaussian_map (γ : ℝ≥0∞) (u v a : ℝ) (s : ℝ≥0) :
    (mix γ (gaussianReal u s) (gaussianReal v s)).map (fun x => a + x)
      = mix γ (gaussianReal (u + a) s) (gaussianReal (v + a) s) := by
  rw [mix_map _ _ _ (measurable_const_add a), gaussianReal_map_const_add,
    gaussianReal_map_const_add]

/-- One sampled substitution with centres at distance at most `2` is dominated by the remove
pair. -/
private lemma dominates_mix_two (γ : ℝ≥0∞) {σ : ℝ≥0} (hσ : σ ≠ 0) {u v : ℝ} (h : |v - u| ≤ 2) :
    Dominates (worRemoveP γ σ) (gaussianReal (-1) (σ ^ 2))
      (mix γ (gaussianReal u (σ ^ 2)) (gaussianReal v (σ ^ 2))) (gaussianReal u (σ ^ 2)) := by
  intro ε
  have h1 := dominates_mix_shift_remove (E := ℝ) γ hσ (C := 2) (v := v - u)
    (by rwa [Real.norm_eq_abs]) ε
  rw [isoGaussian_real, gaussianReal_map_const_add, zero_add] at h1
  -- translate the left side by `u` and the right side by `-1`
  rw [← hockeyStick_map_const_add ε _ _ u, mix_gaussian_map, gaussianReal_map_const_add,
    ← hockeyStick_map_const_add ε (pairP γ 2 σ) _ (-1), pairP, mix_gaussian_map,
    gaussianReal_map_const_add] at h1
  norm_num at h1
  exact h1

/-- Split the batches of `m + 1` records: the batches without the record `i`, and the batches
with the record `i`. -/
private lemma sum_powersetCard_succAbove {M : Type*} [AddCommMonoid M] {m : ℕ} (c : ℕ)
    (i : Fin (m + 1)) (f : Finset (Fin (m + 1)) → M) :
    ∑ B ∈ (Finset.univ : Finset (Fin (m + 1))).powersetCard (c + 1), f B
      = ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard (c + 1), f (B.map i.succAboveEmb)
        + ∑ C ∈ (Finset.univ : Finset (Fin m)).powersetCard c,
            f (insert i (C.map i.succAboveEmb)) := by
  have hi : i ∉ (Finset.univ : Finset (Fin m)).map i.succAboveEmb := by simp
  have hi' : ∀ C : Finset (Fin m), i ∉ C.map i.succAboveEmb := by simp
  rw [Fin.univ_succAbove m i, Finset.cons_eq_insert, Finset.powersetCard_succ_insert hi,
    Finset.sum_union, Finset.sum_image, Finset.powersetCard_map, Finset.powersetCard_map,
    Finset.sum_map, Finset.sum_map]
  · rfl
  · intro C hC C' hC' h
    have hn : ∀ {C}, C ∈ (Finset.univ.map i.succAboveEmb).powersetCard c → i ∉ C :=
      fun hC h => hi ((Finset.mem_powersetCard.1 hC).1 h)
    rw [← Finset.erase_insert (hn hC), ← Finset.erase_insert (hn hC')]
    exact congrArg (fun D => Finset.erase D i) h
  · rw [Finset.disjoint_left]
    intro B hB hB'
    obtain ⟨C, _, rfl⟩ := Finset.mem_image.1 hB'
    exact hi ((Finset.mem_powersetCard.1 hB).1 (Finset.mem_insert_self i C))

/-- Double count of the pairs (batch, element of the batch): each `c`-subset is the batch
without the element in `m - c` ways. -/
private lemma sum_sum_erase {m : ℕ} (c : ℕ) (g : Finset (Fin m) → ℝ≥0∞) :
    ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard (c + 1), ∑ j ∈ B, g (B.erase j)
      = ((m - c : ℕ) : ℝ≥0∞) * ∑ C ∈ (Finset.univ : Finset (Fin m)).powersetCard c, g C := by
  have h : ∀ C ∈ (Finset.univ : Finset (Fin m)).powersetCard c,
      ((m - c : ℕ) : ℝ≥0∞) * g C = ∑ _j ∈ Cᶜ, g C := by
    intro C hC
    rw [Finset.sum_const, Finset.card_compl, (Finset.mem_powersetCard.1 hC).2, Fintype.card_fin,
      nsmul_eq_mul]
  rw [Finset.mul_sum, Finset.sum_congr rfl h, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p => ⟨p.1.erase p.2, p.2⟩) (fun p => ⟨insert p.2 p.1, p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨B, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_compl] at h ⊢
    exact ⟨by rw [Finset.card_erase_of_mem h.2, h.1]; rfl, Finset.notMem_erase j B⟩
  · rintro ⟨C, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_compl] at h ⊢
    exact ⟨by rw [Finset.card_insert_of_notMem h.2, h.1], Finset.mem_insert_self j C⟩
  · rintro ⟨B, j⟩ h
    simp only [Finset.mem_sigma] at h
    simp [Finset.insert_erase h.2]
  · rintro ⟨C, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_compl] at h
    simp [Finset.erase_insert h.2]
  · rintro ⟨B, j⟩ _
    rfl

/-- The step on the small data set as an average over the pairs (batch, element of the batch). -/
private lemma worStep_eq_avg {m : ℕ} (c : ℕ) (σ : ℝ≥0) (z : Fin m → ℝ) :
    worStep (c + 1) σ z = ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard (c + 1),
      (m.choose (c + 1) : ℝ≥0∞)⁻¹ • ∑ _j ∈ B, ((c + 1 : ℕ) : ℝ≥0∞)⁻¹ •
        gaussianReal (∑ l ∈ B, z l) (σ ^ 2) := by
  rw [worStep, Finset.smul_sum]
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [Finset.sum_const, (Finset.mem_powersetCard.1 hB).2, ← Nat.cast_smul_eq_nsmul ℝ≥0∞]
  congr 1
  rw [smul_smul, ENNReal.mul_inv_cancel (by simp) (by simp), one_smul]

/-- The two weights of the average on the large data set. -/
private lemma wor_weights {m c : ℕ} (hc : c + 1 ≤ m) :
    ((m + 1).choose (c + 1) : ℝ≥0∞)⁻¹
        = (m.choose (c + 1) : ℝ≥0∞)⁻¹ * (1 - ((c + 1 : ℕ) : ℝ≥0∞) / (m + 1)) ∧
      ((m + 1).choose (c + 1) : ℝ≥0∞)⁻¹
        = (m.choose (c + 1) : ℝ≥0∞)⁻¹ * (((c + 1 : ℕ) : ℝ≥0∞)⁻¹ *
          (((c + 1 : ℕ) : ℝ≥0∞) / (m + 1) * ((m - c : ℕ) : ℝ≥0∞))) := by
  have h0 : ((m : ℝ≥0∞) + 1) ≠ 0 := by simp
  have ht : ((m : ℝ≥0∞) + 1) ≠ ⊤ := by finiteness
  have hN0 : (m.choose (c + 1) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hc).ne'
  have hNt : (m.choose (c + 1) : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hd0 : ((m - c : ℕ) : ℝ≥0∞) ≠ 0 := by
    have : m - c ≠ 0 := by omega
    exact_mod_cast this
  have hdt : ((m - c : ℕ) : ℝ≥0∞) ≠ ⊤ := by finiteness
  -- `1 - γ = (m - c) / (m + 1)`
  have hγ : 1 - ((c + 1 : ℕ) : ℝ≥0∞) / (m + 1) = ((m - c : ℕ) : ℝ≥0∞) / (m + 1) := by
    refine ENNReal.sub_eq_of_eq_add_rev (by finiteness) ?_
    rw [← ENNReal.add_div, ← Nat.cast_add, show c + 1 + (m - c) = m + 1 by omega, Nat.cast_add,
      Nat.cast_one, ENNReal.div_self h0 ht]
  have hch : (m.choose (c + 1) : ℝ≥0∞) * (m + 1)
      = (m + 1).choose (c + 1) * ((m - c : ℕ) : ℝ≥0∞) := by
    have h := Nat.choose_mul_succ_eq m (c + 1)
    rw [Nat.succ_sub_succ] at h
    exact_mod_cast h
  have h1 : ((m + 1).choose (c + 1) : ℝ≥0∞)⁻¹
      = (m.choose (c + 1) : ℝ≥0∞)⁻¹ * (((m - c : ℕ) : ℝ≥0∞) / (m + 1)) := by
    have e : ((m + 1).choose (c + 1) : ℝ≥0∞)
        = m.choose (c + 1) * (m + 1) / ((m - c : ℕ) : ℝ≥0∞) := by
      rw [hch, ENNReal.mul_div_cancel_right hd0 hdt]
    rw [e, ENNReal.inv_div (Or.inl hdt) (Or.inl hd0), div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl hN0) (Or.inl hNt), div_eq_mul_inv]
    ring
  refine ⟨by rw [hγ, h1], ?_⟩
  rw [h1, div_eq_mul_inv, div_eq_mul_inv]
  congr 1
  have hc0 : ((c + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  have hct : ((c + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := by finiteness
  rw [mul_assoc, ← mul_assoc _⁻¹, ENNReal.inv_mul_cancel hc0 hct, one_mul, mul_comm]

/-- The step on the large data set as an average over the pairs (batch `B` of the other records,
element `j` of `B`): with probability `γ` the record `i` replaces the record `j`. -/
private lemma worStep_succ_eq_avg {m c : ℕ} (hc : c + 1 ≤ m) (σ : ℝ≥0) (y : Fin (m + 1) → ℝ)
    (i : Fin (m + 1)) :
    worStep (c + 1) σ y = ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard (c + 1),
      (m.choose (c + 1) : ℝ≥0∞)⁻¹ • ∑ j ∈ B, ((c + 1 : ℕ) : ℝ≥0∞)⁻¹ •
        mix (((c + 1 : ℕ) : ℝ≥0∞) / (m + 1))
          (gaussianReal (∑ l ∈ B, y (i.succAbove l)) (σ ^ 2))
          (gaussianReal (y i + ∑ l ∈ B.erase j, y (i.succAbove l)) (σ ^ 2)) := by
  obtain ⟨hw1, hw2⟩ := wor_weights hc
  ext S hS
  set f : Finset (Fin m) → ℝ≥0∞ := fun B =>
    gaussianReal (∑ l ∈ B, y (i.succAbove l)) (σ ^ 2) S with hf
  set g : Finset (Fin m) → ℝ≥0∞ := fun C =>
    gaussianReal (y i + ∑ l ∈ C, y (i.succAbove l)) (σ ^ 2) S with hg
  have hL : worStep (c + 1) σ y S = ((m + 1).choose (c + 1) : ℝ≥0∞)⁻¹ *
      (∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard (c + 1), f B
        + ∑ C ∈ (Finset.univ : Finset (Fin m)).powersetCard c, g C) := by
    have hi' : ∀ C : Finset (Fin m), i ∉ C.map i.succAboveEmb := by simp
    rw [worStep, sum_powersetCard_succAbove c i]
    simp only [Finset.sum_insert (hi' _), Finset.sum_map, Fin.coe_succAboveEmb,
      Measure.smul_apply, Measure.add_apply, Measure.finsetSum_apply, smul_eq_mul, hf, hg]
  rw [hL]
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, mix_apply]
  set γ : ℝ≥0∞ := ((c + 1 : ℕ) : ℝ≥0∞) / (m + 1)
  set N : ℝ≥0∞ := (m.choose (c + 1) : ℝ≥0∞)⁻¹
  set β : ℝ≥0∞ := ((c + 1 : ℕ) : ℝ≥0∞)⁻¹ with hβ
  have hin : ∀ B ∈ (Finset.univ : Finset (Fin m)).powersetCard (c + 1),
      N * ∑ j ∈ B, β * ((1 - γ) * f B + γ * g (B.erase j))
        = N * (1 - γ) * f B + N * (β * γ) * ∑ j ∈ B, g (B.erase j) := by
    intro B hB
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, Finset.sum_const, (Finset.mem_powersetCard.1 hB).2, nsmul_eq_mul,
      ← mul_assoc ((c + 1 : ℕ) : ℝ≥0∞), hβ, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul,
      mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl hin, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_sum_erase, mul_add]
  congr 1
  · rw [hw1]
  · rw [hw2]; ring

/-- The empty batch: the step is centred noise. -/
private lemma worStep_zero {n : ℕ} (σ : ℝ≥0) (z : Fin n → ℝ) :
    worStep 0 σ z = gaussianReal 0 (σ ^ 2) := by
  simp [worStep]

/-- The weights of a uniform average over the batches add up to one. -/
private lemma sum_choose_inv {m b : ℕ} (hb : b ≤ m) :
    ∑ _B ∈ (Finset.univ : Finset (Fin m)).powersetCard b, (m.choose b : ℝ≥0∞)⁻¹ = 1 := by
  have h0 : (m.choose b : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.choose_pos hb).ne'
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ENNReal.mul_inv_cancel h0 (by finiteness)]

private lemma worStep_isProbabilityMeasure {n b : ℕ} (hb : b ≤ n) (σ : ℝ≥0) (z : Fin n → ℝ) :
    IsProbabilityMeasure (worStep b σ z) := by
  constructor
  have h := sum_choose_inv hb
  rw [worStep, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul, Finset.mul_sum]
  simpa using h

/-- With batch size `0`, the remove pair is the pair of two equal measures. -/
private lemma worRemoveP_zero (m : ℕ) (σ : ℝ≥0) :
    worRemoveP (((0 : ℕ) : ℝ≥0∞) / (m + 1)) σ = gaussianReal (-1) (σ ^ 2) := by
  simp [worRemoveP, mix]

/-- **One query without replacement.** The query on `m + 1` records against the query without
the record `i` is dominated by the remove pair. -/
private lemma dominates_worStep {m b : ℕ} (hb : b ≤ m) {σ : ℝ≥0} (hσ : σ ≠ 0)
    {y : Fin (m + 1) → ℝ} (hy : ∀ l, y l ∈ Set.Icc (-1 : ℝ) 1) (i : Fin (m + 1)) :
    Dominates (worRemoveP ((b : ℝ≥0∞) / (m + 1)) σ) (gaussianReal (-1) (σ ^ 2))
      (worStep b σ y) (worStep b σ fun j => y (i.succAbove j)) := by
  rcases b with _ | c
  · rw [worStep_zero, worStep_zero, worRemoveP_zero]
    have h := (dominates_translate (P := gaussianReal (-1) (σ ^ 2))
      (Q := gaussianReal (-1) (σ ^ 2)) 1).2
    rwa [gaussianReal_map_const_add, neg_add_cancel] at h
  · rw [worStep_succ_eq_avg hb σ y i, worStep_eq_avg]
    refine Dominates.sum_smul _ (sum_choose_inv hb) fun B hB => ?_
    refine Dominates.sum_smul _ ?_ fun j hj => dominates_mix_two _ hσ ?_
    · rw [Finset.sum_const, (Finset.mem_powersetCard.1 hB).2, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (by simp) (by simp)]
    · -- the record `i` replaces the record `j`: the centre moves by at most `2`
      rw [← Finset.add_sum_erase B _ hj, add_sub_add_right_eq_sub, abs_le]
      have h1 := hy i
      have h2 := hy (i.succAbove j)
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The worst-case data set: the value `1` at the record `0` and `-1` at each other record. -/
private def worstRecord (m : ℕ) (l : Fin (m + 1)) : Set.Icc (-1 : ℝ) 1 :=
  if l = 0 then ⟨1, by norm_num⟩ else ⟨-1, by norm_num⟩

/-- The remove pair is reached by the data sets `(1, -1, …, -1)` and `(-1, …, -1)`. -/
private lemma dominates_worstRecord {m b : ℕ} (hb : b ≤ m) (σ : ℝ≥0) :
    Dominates (worStep b σ fun l => (worstRecord m l : ℝ))
      (worStep b σ fun j => (worstRecord m ((0 : Fin (m + 1)).succAbove j) : ℝ))
      (worRemoveP ((b : ℝ≥0∞) / (m + 1)) σ) (gaussianReal (-1) (σ ^ 2)) := by
  have h0 : (worstRecord m 0 : ℝ) = 1 := by simp [worstRecord]
  have h1 : ∀ j, (worstRecord m ((0 : Fin (m + 1)).succAbove j) : ℝ) = -1 := by
    intro j; simp [worstRecord]
  rcases b with _ | c
  · rw [worStep_zero, worStep_zero, worRemoveP_zero]
    have h := (dominates_translate (P := gaussianReal (-1) (σ ^ 2))
      (Q := gaussianReal (-1) (σ ^ 2)) 1).1
    rwa [gaussianReal_map_const_add, neg_add_cancel] at h
  · -- both steps are translations of the pair by `-c`
    have hin : ∀ (M : Measure ℝ), ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard (c + 1),
        (m.choose (c + 1) : ℝ≥0∞)⁻¹ • ∑ _j ∈ B, ((c + 1 : ℕ) : ℝ≥0∞)⁻¹ • M = M := by
      intro M
      have h : ∀ B ∈ (Finset.univ : Finset (Fin m)).powersetCard (c + 1),
          ∑ _j ∈ B, ((c + 1 : ℕ) : ℝ≥0∞)⁻¹ • M = M := fun B hB => by
        rw [← Finset.sum_smul, Finset.sum_const, (Finset.mem_powersetCard.1 hB).2, nsmul_eq_mul,
          ENNReal.mul_inv_cancel (by simp) (by simp), one_smul]
      rw [Finset.sum_congr rfl fun B hB => congrArg _ (h B hB), ← Finset.sum_smul,
        sum_choose_inv hb, one_smul]
    have hs : ∀ B ∈ (Finset.univ : Finset (Fin m)).powersetCard (c + 1),
        ∑ l ∈ B, (worstRecord m ((0 : Fin (m + 1)).succAbove l) : ℝ) = -1 + -(c : ℝ) := by
      intro B hB
      simp only [h1, Finset.sum_const, (Finset.mem_powersetCard.1 hB).2]
      simp
    have hs' : ∀ B ∈ (Finset.univ : Finset (Fin m)).powersetCard (c + 1), ∀ j ∈ B,
        ∑ l ∈ B.erase j, (worstRecord m ((0 : Fin (m + 1)).succAbove l) : ℝ) = -(c : ℝ) := by
      intro B hB j hj
      simp only [h1, Finset.sum_const, Finset.card_erase_of_mem hj,
        (Finset.mem_powersetCard.1 hB).2]
      simp
    have e2 : worStep (c + 1) σ (fun j => (worstRecord m ((0 : Fin (m + 1)).succAbove j) : ℝ))
        = (gaussianReal (-1) (σ ^ 2)).map fun x => -(c : ℝ) + x := by
      rw [worStep_eq_avg, gaussianReal_map_const_add,
        ← hin (gaussianReal (-1 + -(c : ℝ)) (σ ^ 2))]
      refine Finset.sum_congr rfl fun B hB => ?_
      rw [hs B hB]
    have e1 : worStep (c + 1) σ (fun l => (worstRecord m l : ℝ))
        = (worRemoveP (((c + 1 : ℕ) : ℝ≥0∞) / (m + 1)) σ).map fun x => -(c : ℝ) + x := by
      rw [worStep_succ_eq_avg hb σ _ 0, worRemoveP, mix_gaussian_map,
        ← hin (mix _ (gaussianReal (-1 + -(c : ℝ)) (σ ^ 2)) _)]
      refine Finset.sum_congr rfl fun B hB => ?_
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hs B hB, hs' B hB j hj, h0]
    rw [e1, e2]
    exact (dominates_translate _).1


/-! ### Poisson sampling -/

/-- The privacy curve under the remove relation. -/
noncomputable def poissonCurveRemove (k : ℕ) (γ : ℝ≥0∞) (σ : ℝ≥0) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (x : PaperData (m + 1) k) (i : Fin (m + 1)),
    hockeyStick ε (poissonRun γ σ x) (poissonRun γ σ (dropRecord x i))

/-- The privacy curve under the add relation. -/
noncomputable def poissonCurveAdd (k : ℕ) (γ : ℝ≥0∞) (σ : ℝ≥0) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (x : PaperData (m + 1) k) (i : Fin (m + 1)),
    hockeyStick ε (poissonRun γ σ (dropRecord x i)) (poissonRun γ σ x)

/-- The privacy curve under the add/remove relation. -/
noncomputable def poissonCurveAddRemove (k : ℕ) (γ : ℝ≥0∞) (σ : ℝ≥0) (ε : ℝ) : ℝ≥0∞ :=
  max (poissonCurveAdd k γ σ ε) (poissonCurveRemove k γ σ ε)

/-- The data set with one record. The record has the value `1` in each query. -/
private def oneRecord (k : ℕ) : PaperData 1 k := fun _ _ => ⟨1, by norm_num⟩

/-- The output laws on the data set `(1)` and on the empty data set. -/
private lemma poissonRun_one (k : ℕ) {γ : ℝ≥0∞} (hγ : γ ≤ 1) (σ : ℝ≥0) :
    poissonRun γ σ (oneRecord k) = (Measure.pi fun _ : Fin k => pairP γ 1 σ) ∧
      poissonRun γ σ (dropRecord (oneRecord k) 0)
        = Measure.pi fun _ : Fin k => gaussianReal 0 (σ ^ 2) := by
  have : Fact (γ ≤ 1) := ⟨hγ⟩
  constructor
  · simp only [poissonRun, patientStep_of_unique hγ]
    rfl
  · simp [poissonRun, patientStep]

/-- The remove curve is the divergence of the product pair, for each real `ε`. -/
theorem poissonCurveRemove_eq (k : ℕ) {γ : ℝ≥0∞} (hγ : γ ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) (ε : ℝ) :
    poissonCurveRemove k γ σ ε =
      hockeyStick ε (Measure.pi fun _ : Fin k => pairP γ 1 σ)
        (Measure.pi fun _ : Fin k => gaussianReal 0 (σ ^ 2)) := by
  have hP : IsProbabilityMeasure (pairP γ 1 σ) := mix_isProbabilityMeasure γ hγ _ _
  have hstep := fun {n : ℕ} (a : Fin n → ℝ) => patientStep_isProbabilityMeasure hγ a σ
  refine le_antisymm (iSup_le fun m => iSup₂_le fun x i => ?_) ?_
  · refine Dominates.pi_const (fun t => ?_) ε
    have h := dominates_sampledStep_remove (C := 1) hγ hσ Finset.univ (fun l => (x l t : ℝ))
      (Finset.mem_univ i) (abs_le.2 (x i t).2)
    rwa [sampledStep_univ, sampledStep_erase hγ] at h
  · rw [← (poissonRun_one k hγ σ).1, ← (poissonRun_one k hγ σ).2]
    exact le_iSup_of_le 0 (le_iSup₂_of_le (oneRecord k) 0 le_rfl)

/-- The add curve is the divergence of the reversed product pair, for each real `ε`. -/
theorem poissonCurveAdd_eq (k : ℕ) {γ : ℝ≥0∞} (hγ : γ ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) (ε : ℝ) :
    poissonCurveAdd k γ σ ε =
      hockeyStick ε (Measure.pi fun _ : Fin k => gaussianReal 0 (σ ^ 2))
        (Measure.pi fun _ : Fin k => pairP γ 1 σ) := by
  have hP : IsProbabilityMeasure (pairP γ 1 σ) := mix_isProbabilityMeasure γ hγ _ _
  have hstep := fun {n : ℕ} (a : Fin n → ℝ) => patientStep_isProbabilityMeasure hγ a σ
  refine le_antisymm (iSup_le fun m => iSup₂_le fun x i => ?_) ?_
  · refine Dominates.pi_const (fun t => ?_) ε
    have h := dominates_sampledStep_add (C := 1) hγ hσ Finset.univ (fun l => (x l t : ℝ))
      (Finset.mem_univ i) (abs_le.2 (x i t).2)
    rwa [sampledStep_univ, sampledStep_erase hγ] at h
  · rw [← (poissonRun_one k hγ σ).1, ← (poissonRun_one k hγ σ).2]
    exact le_iSup_of_le 0 (le_iSup₂_of_le (oneRecord k) 0 le_rfl)

/-- One pair of data sets, `(1)` and the empty data set, gives the remove curve for all `ε` at the
same time (the worst-case data set pair of Definition 4). -/
theorem poissonCurveRemove_realized (k : ℕ) {γ : ℝ≥0∞} (hγ : γ ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    ∃ (x : PaperData 1 k), ∀ ε : ℝ,
      poissonCurveRemove k γ σ ε =
        hockeyStick ε (poissonRun γ σ x) (poissonRun γ σ (dropRecord x 0)) := by
  refine ⟨oneRecord k, fun ε => ?_⟩
  rw [poissonCurveRemove_eq k hγ hσ, (poissonRun_one k hγ σ).1, (poissonRun_one k hγ σ).2]

/-- **Conjecture 12 of Lebeda et al. is true**, for each `σ > 0`. -/
theorem conjecture_twelve_paper (k : ℕ) {γ : ℝ≥0∞} (hγ : γ ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) {ε : ℝ}
    (hε : 0 ≤ ε) :
    poissonCurveAddRemove k γ σ ε = poissonCurveRemove k γ σ ε ∧
      poissonCurveAdd k γ σ ε ≤ poissonCurveRemove k γ σ ε := by
  have h : poissonCurveAdd k γ σ ε ≤ poissonCurveRemove k γ σ ε := by
    rw [poissonCurveAdd_eq k hγ hσ, poissonCurveRemove_eq k hγ hσ]
    exact conjecture_twelve k hγ hσ hε
  exact ⟨max_eq_right h, h⟩

/-! ### Sampling without replacement -/

/-- The remove curve for data sets with `m + 1` and `m` records and batch size `b`. The sampling
rate of the paper is `γ = b / (m + 1)`. -/
noncomputable def worCurveRemove (m b k : ℕ) (σ : ℝ≥0) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (x : PaperData (m + 1) k) (i : Fin (m + 1)),
    hockeyStick ε (worRun b σ x) (worRun b σ (dropRecord x i))

/-- The substitution curve for data sets with `n` records and batch size `b`. -/
noncomputable def worCurveSubstitution (n b k : ℕ) (σ : ℝ≥0) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (x : PaperData n k) (x' : PaperData n k) (_ : ∃ i, ∀ j ≠ i, x j = x' j),
    hockeyStick ε (worRun b σ x) (worRun b σ x')

/-- The remove curve is the divergence of the product pair (Proposition 9, part 2). -/
theorem worCurveRemove_eq {m b : ℕ} (hb : b ≤ m) (k : ℕ) {σ : ℝ≥0} (hσ : σ ≠ 0) (ε : ℝ) :
    worCurveRemove m b k σ ε =
      hockeyStick ε (Measure.pi fun _ : Fin k => worRemoveP ((b : ℝ≥0∞) / (m + 1)) σ)
        (Measure.pi fun _ : Fin k => gaussianReal (-1) (σ ^ 2)) := by
  have hγ : (b : ℝ≥0∞) / (m + 1) ≤ 1 := by
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul]
    exact_mod_cast hb.trans (Nat.le_succ m)
  have hP : IsProbabilityMeasure (worRemoveP ((b : ℝ≥0∞) / (m + 1)) σ) :=
    mix_isProbabilityMeasure _ hγ _ _
  have hsmall := fun a : Fin m → ℝ => worStep_isProbabilityMeasure hb σ a
  have hlarge := fun a : Fin (m + 1) → ℝ =>
    worStep_isProbabilityMeasure (hb.trans (Nat.le_succ m)) σ a
  refine le_antisymm (iSup₂_le fun x i => ?_) ?_
  · exact Dominates.pi_const (fun t => dominates_worStep hb hσ (fun l => (x l t).2) i) ε
  · refine le_trans ?_ (le_iSup₂_of_le (fun l _ => worstRecord m l) 0 le_rfl)
    exact Dominates.pi_const (fun _ => dominates_worstRecord hb σ) ε

/-- **The substitution conjecture is false.** With two queries, for each `σ > 0`, for each large
`m`, and for the batch size `m` out of `m + 1` records, the substitution curve is larger than the
remove curve on an interval `[0, ε₀)`. -/
theorem substitution_conjecture_refuted {σ : ℝ≥0} (hσ : σ ≠ 0) :
    ∀ᶠ m : ℕ in atTop, ∃ ε₀ > 0, ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ →
      worCurveRemove m m 2 σ ε < worCurveSubstitution (m + 1) m 2 σ ε := by
  filter_upwards [substitution_conjecture_false hσ] with m hm
  obtain ⟨ε₀, hε₀, h⟩ := hm
  refine ⟨ε₀, hε₀, fun ε h0 h1 => ?_⟩
  rw [worCurveRemove_eq le_rfl 2 hσ]
  refine (h ε h0 h1).trans_le ?_
  -- the data sets `(0, …, 0, 1)` and `(0, …, 0, -1)`
  let D : Set.Icc (-1 : ℝ) 1 → PaperData (m + 1) 2 := fun v i _ =>
    if i = Fin.last m then v else ⟨0, by norm_num⟩
  have hD : ∀ v, worRun m σ (D v) = Measure.pi fun _ : Fin 2 => worStep m σ (lastRecord m v) := by
    intro v
    have e : ∀ (t : Fin 2) (i : Fin (m + 1)), (D v i t : ℝ) = lastRecord m v i := by
      intro t i
      simp only [D, lastRecord]
      split_ifs <;> rfl
    simp only [worRun, e]
  have hnb : ∃ i, ∀ j ≠ i, D ⟨1, by norm_num⟩ j = D ⟨-1, by norm_num⟩ j :=
    ⟨Fin.last m, fun j hj => by simp [D, hj]⟩
  refine le_trans (le_of_eq ?_) (le_iSup₂_of_le (D ⟨1, by norm_num⟩) (D ⟨-1, by norm_num⟩)
    (le_iSup_of_le hnb le_rfl))
  rw [hD, hD]

/-- The negation of the conjecture in one line. -/
theorem not_substitution_conjecture :
    ¬ ∀ (m b k : ℕ) (σ : ℝ≥0) (ε : ℝ), 1 ≤ b → b ≤ m → 1 ≤ k → σ ≠ 0 → 0 ≤ ε →
      worCurveSubstitution (m + 1) b k σ ε = worCurveRemove m b k σ ε := by
  intro h
  obtain ⟨m, ⟨ε₀, hε₀, hm⟩, h1⟩ := ((substitution_conjecture_refuted (σ := 1) one_ne_zero).and
    (eventually_ge_atTop 1)).exists
  exact (hm 0 le_rfl hε₀).ne' (h m m 2 1 0 h1 le_rfl (by norm_num) one_ne_zero le_rfl)

end DPLean
