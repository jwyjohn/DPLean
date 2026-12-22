import DPLean.OneDirection.Dominate
import DPLean.Shuffle.OneStep

/-!
# Shuffling: the protocol and the induction

`shuffleRun R x`: a uniform random permutation gives each user a position. Then position `t` runs
the local randomizer `R t` on the data of its user. The randomizer can depend on all earlier
outputs. This is the algorithm `A_s` of Feldman, McMillan and Talwar (arXiv 2208.04591).

Proof structure. `Shuffle.back Q Φ k W t h` is the sum of the means of a test `Φ` over all ordered
choices of `k` users in `W` for the next `k` steps. `Shuffle.diffBack` is the part of the choices
that contain the differing user. `Shuffle.score_le` is the induction on the number of remaining
steps; each step is `clone_one_step`. `Shuffle.sum_perm_run` gives the link to `shuffleRun`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Nat

namespace DPLean

namespace Shuffle

variable {ι Z : Type*} [MeasurableSpace Z]

/-! ### Backward integration -/

/-- A test functional: one measurable function with values in `[0, 1]` for each history length. -/
structure IsTest (Φ : ∀ t : ℕ, (Fin t → Z) → ℝ) : Prop where
  meas : ∀ t, Measurable (Φ t)
  nonneg : ∀ t h, 0 ≤ Φ t h
  le_one : ∀ t h, Φ t h ≤ 1

lemma IsTest.abs_le {Φ : ∀ t : ℕ, (Fin t → Z) → ℝ} (h : IsTest Φ) (t : ℕ) (w : Fin t → Z) :
    |Φ t w| ≤ 1 := by
  rw [abs_of_nonneg (h.nonneg t w)]; exact h.le_one t w

lemma measurable_snoc_right {t : ℕ} (h : Fin t → Z) :
    Measurable fun z => (Fin.snoc h z : Fin (t + 1) → Z) :=
  measurable_snoc.comp measurable_prodMk_left

/-- A bounded measurable function of the longer history is integrable in the last report. -/
lemma integrable_snoc {t : ℕ} {F : (Fin (t + 1) → Z) → ℝ} (hF : Measurable F) {K : ℝ}
    (hK : ∀ w, |F w| ≤ K) (μ : Measure Z) [IsProbabilityMeasure μ] (h : Fin t → Z) :
    Integrable (fun z => F (Fin.snoc h z)) μ :=
  Integrable.of_bound (hF.comp (measurable_snoc_right h)).aestronglyMeasurable K
    (ae_of_all _ fun _ => hK _)

lemma measurable_integral_snoc {t : ℕ} {F : (Fin (t + 1) → Z) → ℝ} (hF : Measurable F)
    (κ : Kernel (Fin t → Z) Z) [IsMarkovKernel κ] :
    Measurable fun h => ∫ z, F (Fin.snoc h z) ∂(κ h) :=
  (StronglyMeasurable.integral_kernel_prod_right' (κ := κ)
    (hF.comp measurable_snoc).stronglyMeasurable).measurable

lemma abs_integral_snoc_le {t : ℕ} {F : (Fin (t + 1) → Z) → ℝ} {K : ℝ}
    (hK : ∀ w, |F w| ≤ K) (μ : Measure Z) [IsProbabilityMeasure μ] (h : Fin t → Z) :
    |∫ z, F (Fin.snoc h z) ∂μ| ≤ K := by
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := fun z => F (Fin.snoc h z))
    (ae_of_all _ fun _ => hK _)

/-- The users `e 0, e 1, …` send the next `k` reports: the mean of the test `Φ`. -/
noncomputable def seqInt (Q : ∀ t : ℕ, ι → Kernel (Fin t → Z) Z)
    (Φ : ∀ t : ℕ, (Fin t → Z) → ℝ) : ∀ k : ℕ, (Fin k → ι) → ∀ t : ℕ, (Fin t → Z) → ℝ
  | 0, _, t, h => Φ t h
  | k + 1, e, t, h => ∫ z, seqInt Q Φ k (Fin.tail e) (t + 1) (Fin.snoc h z) ∂(Q t (e 0) h)

/-- The next `k` reports come from `k` different users of `W`: the sum of the means of the test
`Φ` over all ordered choices. -/
noncomputable def back [DecidableEq ι] (Q : ∀ t : ℕ, ι → Kernel (Fin t → Z) Z)
    (Φ : ∀ t : ℕ, (Fin t → Z) → ℝ) : ℕ → Finset ι → ∀ t : ℕ, (Fin t → Z) → ℝ
  | 0, _, t, h => Φ t h
  | k + 1, W, t, h =>
    ∑ u ∈ W, ∫ z, back Q Φ k (W.erase u) (t + 1) (Fin.snoc h z) ∂(Q t u h)

variable {Q Q' : ∀ t : ℕ, ι → Kernel (Fin t → Z) Z} {Φ : ∀ t : ℕ, (Fin t → Z) → ℝ}

lemma measurable_seqInt [∀ t u, IsMarkovKernel (Q t u)] (hΦ : IsTest Φ) (k : ℕ) :
    ∀ (e : Fin k → ι) (t : ℕ), Measurable (seqInt Q Φ k e t) := by
  induction k with
  | zero => intro e t; exact hΦ.meas t
  | succ k ih => intro e t; exact measurable_integral_snoc (ih (Fin.tail e) (t + 1)) (Q t (e 0))

lemma abs_seqInt_le [∀ t u, IsMarkovKernel (Q t u)] (hΦ : IsTest Φ) (k : ℕ) :
    ∀ (e : Fin k → ι) (t : ℕ) (h : Fin t → Z), |seqInt Q Φ k e t h| ≤ 1 := by
  induction k with
  | zero => intro e t h; exact hΦ.abs_le t h
  | succ k ih => intro e t h; exact abs_integral_snoc_le (ih (Fin.tail e) (t + 1)) (Q t (e 0) h) h

/-- Backward integration of a fixed order of the users gives the law of the transcript. -/
lemma integral_seqInt [∀ t u, IsMarkovKernel (Q t u)] (hΦ : IsTest Φ) (y : ℕ → ι) (T : ℕ)
    (k : ℕ) : ∀ (e : Fin k → ι) (t : ℕ), t + k = T → (∀ i : Fin k, y (t + i) = e i) →
      ∫ h, seqInt Q Φ k e t h ∂(adaptiveRun (fun t => Q t (y t)) t)
        = ∫ h, Φ T h ∂(adaptiveRun (fun t => Q t (y t)) T) := by
  induction k with
  | zero => rintro e t rfl -; rfl
  | succ k ih =>
    intro e t hT hy
    rw [← ih (Fin.tail e) (t + 1) (by omega) fun i => by
      rw [Fin.tail, ← hy]; congr 1; simp; omega]
    have hm := measurable_seqInt (Q := Q) hΦ k (Fin.tail e) (t + 1)
    rw [adaptiveRun, integral_map measurable_snoc.aemeasurable hm.aestronglyMeasurable,
      Measure.integral_compProd]
    · have h0 : e 0 = y t := by simpa using (hy 0).symm
      simp only [seqInt, h0]
    · exact Integrable.of_bound (hm.comp measurable_snoc).aestronglyMeasurable 1
        (ae_of_all _ fun _ => abs_seqInt_le hΦ k _ _ _)

variable [DecidableEq ι]

lemma measurable_back [∀ t u, IsMarkovKernel (Q t u)] (hΦ : IsTest Φ) (k : ℕ) :
    ∀ (W : Finset ι) (t : ℕ), Measurable (back Q Φ k W t) := by
  induction k with
  | zero => intro W t; exact hΦ.meas t
  | succ k ih =>
    intro W t
    exact Finset.measurable_fun_sum _ fun u _ =>
      measurable_integral_snoc (ih (W.erase u) (t + 1)) (Q t u)

lemma exists_abs_back_le [∀ t u, IsMarkovKernel (Q t u)] (hΦ : IsTest Φ) (k : ℕ) :
    ∀ W : Finset ι, ∃ K : ℝ, ∀ (t : ℕ) (h : Fin t → Z), |back Q Φ k W t h| ≤ K := by
  induction k with
  | zero => intro W; exact ⟨1, fun t h => hΦ.abs_le t h⟩
  | succ k ih =>
    intro W
    choose K hK using ih
    refine ⟨∑ u ∈ W, K (W.erase u), fun t h => ?_⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    exact abs_integral_snoc_le (hK (W.erase u) (t + 1)) (Q t u h) h

lemma integrable_back [∀ t u, IsMarkovKernel (Q t u)] (hΦ : IsTest Φ) (k : ℕ) (W : Finset ι)
    {t : ℕ} (h : Fin t → Z) (μ : Measure Z) [IsProbabilityMeasure μ] :
    Integrable (fun z => back Q Φ k W (t + 1) (Fin.snoc h z)) μ := by
  obtain ⟨K, hK⟩ := exists_abs_back_le (Q := Q) hΦ k W
  exact integrable_snoc (measurable_back hΦ k W _) (hK _) μ h

/-- With too few users there is no choice. -/
lemma back_eq_zero (k : ℕ) :
    ∀ (W : Finset ι) (t : ℕ) (h : Fin t → Z), W.card < k → back Q Φ k W t h = 0 := by
  induction k with
  | zero => intro W t h hW; omega
  | succ k ih =>
    intro W t h hW
    refine Finset.sum_eq_zero fun u hu => ?_
    have hc := Finset.card_erase_add_one hu
    simp only [ih (W.erase u) (t + 1) _ (by omega), integral_zero]

lemma back_congr (k : ℕ) : ∀ (W : Finset ι) (t : ℕ) (h : Fin t → Z),
    (∀ t, ∀ u ∈ W, Q t u = Q' t u) → back Q Φ k W t h = back Q' Φ k W t h := by
  induction k with
  | zero => intro W t h _; rfl
  | succ k ih =>
    intro W t h hW
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [hW t u hu]
    simp only [ih (W.erase u) (t + 1) _ fun t v hv => hW t v (Finset.mem_of_mem_erase hv)]

/-- Symmetrisation. An ordered choice of `k` users in `W` avoids `|W| - k` users. -/
lemma sum_back_erase [∀ t u, IsMarkovKernel (Q t u)] (hΦ : IsTest Φ) (k : ℕ) :
    ∀ (W : Finset ι) (t : ℕ) (h : Fin t → Z),
      ∑ w ∈ W, back Q Φ k (W.erase w) t h = ((W.card : ℝ) - k) * back Q Φ k W t h := by
  induction k with
  | zero => intro W t h; simp [back]
  | succ k ih =>
    intro W t h
    have hswap : ∑ w ∈ W, back Q Φ (k + 1) (W.erase w) t h
        = ∑ u ∈ W, ∑ w ∈ W.erase u,
          ∫ z, back Q Φ k ((W.erase u).erase w) (t + 1) (Fin.snoc h z) ∂(Q t u h) := by
      simp only [back]
      rw [Finset.sum_comm' (t' := W) (s' := fun u => W.erase u)]
      · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.erase_right_comm]
      · intro x y; simp only [Finset.mem_erase]; tauto
    rw [hswap, back, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← integral_finsetSum _ fun w _ => integrable_back hΦ k _ h _, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have hc : ((W.erase u).card : ℝ) + 1 = W.card := by exact_mod_cast Finset.card_erase_add_one hu
    simp only [ih]
    rw [← hc]; push_cast; ring

/-- The sum over all ordered choices is the functional `back`. -/
lemma sum_seqInt [Fintype ι] [∀ t u, IsMarkovKernel (Q t u)] (hΦ : IsTest Φ) (k : ℕ) :
    ∀ (W : Finset ι) (t : ℕ) (h : Fin t → Z),
      ∑ e : Fin k → ι with Function.Injective e ∧ ∀ i, e i ∈ W, seqInt Q Φ k e t h
        = back Q Φ k W t h := by
  induction k with
  | zero =>
    intro W t h
    rw [Finset.filter_true_of_mem fun e _ =>
      ⟨Function.injective_of_subsingleton e, fun i => i.elim0⟩]
    simp [seqInt, back]
  | succ k ih =>
    intro W t h
    have hR : back Q Φ (k + 1) W t h = ∑ u : ι, if u ∈ W then
        ∫ z, back Q Φ k (W.erase u) (t + 1) (Fin.snoc h z) ∂(Q t u h) else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, back]
    rw [Finset.sum_filter, ← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type, hR]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hiff : ∀ e : Fin k → ι,
        (Function.Injective (Fin.cons u e : Fin (k + 1) → ι) ∧
          ∀ i, (Fin.cons u e : Fin (k + 1) → ι) i ∈ W)
          ↔ u ∈ W ∧ Function.Injective e ∧ ∀ i, e i ∈ W.erase u := by
      intro e
      simp only [Fin.cons_injective_iff, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
        Finset.mem_erase, Set.mem_range, not_exists, forall_and]
      tauto
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, hiff, seqInt, Fin.cons_zero, Fin.tail_cons]
    split_ifs with hu
    · simp only [hu, true_and]
      rw [← Finset.sum_filter, ← integral_finsetSum _ fun e _ =>
        integrable_snoc (measurable_seqInt hΦ k e _) (abs_seqInt_le hΦ k e _) _ h]
      simp only [ih]
    · simp [hu]

/-- The sum over all permutations of the users. -/
lemma sum_perm_run {m : ℕ} {Q : ∀ t : ℕ, Fin (m + 1) → Kernel (Fin t → Z) Z}
    [∀ t u, IsMarkovKernel (Q t u)] (hΦ : IsTest Φ) :
    ∑ π : Equiv.Perm (Fin (m + 1)),
        ∫ h, Φ (m + 1) h ∂(adaptiveRun (fun t => Q t (π (Fin.ofNat (m + 1) t))) (m + 1))
      = back Q Φ (m + 1) Finset.univ 0 Fin.elim0 := by
  rw [← sum_seqInt hΦ]
  refine Finset.sum_bij (fun π _ => (π : Fin (m + 1) → Fin (m + 1))) (fun π _ => ?_)
    (fun π _ π' _ h => DFunLike.coe_injective h) (fun e he => ?_) (fun π _ => ?_)
  · simpa using π.injective
  · have hinj : Function.Injective e := by simpa using he
    exact ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.1 hinj), Finset.mem_univ _, rfl⟩
  · rw [← integral_seqInt (Q := Q) hΦ (fun t => π (Fin.ofNat (m + 1) t)) (m + 1) (m + 1) π 0
      (by omega) (fun i => by simp), adaptiveRun, integral_dirac]

/-! ### The part of the differing user -/

/-- The ordered choices of `k` users in `V ∪ {i₀}` that contain the user `i₀`. -/
noncomputable def diffBack (Q : ∀ t : ℕ, ι → Kernel (Fin t → Z) Z)
    (Φ : ∀ t : ℕ, (Fin t → Z) → ℝ) (i₀ : ι) (k : ℕ) (V : Finset ι) (t : ℕ) (h : Fin t → Z) : ℝ :=
  back Q Φ k (insert i₀ V) t h - back Q Φ k V t h

@[simp] lemma diffBack_zero (i₀ : ι) (V : Finset ι) (t : ℕ) (h : Fin t → Z) :
    diffBack Q Φ i₀ 0 V t h = 0 := by simp [diffBack, back]

lemma measurable_diffBack [∀ t u, IsMarkovKernel (Q t u)] (hΦ : IsTest Φ) (i₀ : ι) (k : ℕ)
    (V : Finset ι) (t : ℕ) : Measurable (diffBack Q Φ i₀ k V t) :=
  (measurable_back hΦ k _ t).sub (measurable_back hΦ k _ t)

lemma exists_abs_diffBack_le [∀ t u, IsMarkovKernel (Q t u)] (hΦ : IsTest Φ) (i₀ : ι) (k : ℕ)
    (V : Finset ι) : ∃ K : ℝ, ∀ (t : ℕ) (h : Fin t → Z), |diffBack Q Φ i₀ k V t h| ≤ K := by
  obtain ⟨K, hK⟩ := exists_abs_back_le (Q := Q) hΦ k (insert i₀ V)
  obtain ⟨K', hK'⟩ := exists_abs_back_le (Q := Q) hΦ k V
  exact ⟨K + K', fun t h => (abs_sub _ _).trans (add_le_add (hK t h) (hK' t h))⟩

/-- The differing user sends the next report, or another user `u` sends it. -/
lemma diffBack_succ [∀ t u, IsMarkovKernel (Q t u)] (hΦ : IsTest Φ) {i₀ : ι} (k : ℕ)
    {V : Finset ι} (hV : i₀ ∉ V) (t : ℕ) (h : Fin t → Z) :
    diffBack Q Φ i₀ (k + 1) V t h
      = ∫ z, back Q Φ k V (t + 1) (Fin.snoc h z) ∂(Q t i₀ h)
        + ∑ u ∈ V, ∫ z, diffBack Q Φ i₀ k (V.erase u) (t + 1) (Fin.snoc h z) ∂(Q t u h) := by
  simp only [diffBack, back]
  rw [Finset.sum_insert hV, Finset.erase_insert hV, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun u hu => ?_
  have hne : i₀ ≠ u := fun e => hV (e ▸ hu)
  rw [Finset.erase_insert_of_ne hne, integral_sub (integrable_back hΦ k _ h _)
    (integrable_back hΦ k _ h _)]

/-- Symmetrisation for the part of the differing user. -/
lemma sum_diffBack_erase [∀ t u, IsMarkovKernel (Q t u)] (hΦ : IsTest Φ) {i₀ : ι} (k : ℕ)
    {V : Finset ι} (hV : i₀ ∉ V) (t : ℕ) (h : Fin t → Z) :
    ∑ w ∈ V, diffBack Q Φ i₀ k (V.erase w) t h
      = ((V.card : ℝ) + 1 - k) * diffBack Q Φ i₀ k V t h := by
  have h1 := sum_back_erase (Q := Q) hΦ k (insert i₀ V) t h
  have h2 := sum_back_erase (Q := Q) hΦ k V t h
  rw [Finset.sum_insert hV, Finset.erase_insert hV, Finset.card_insert_of_notMem hV] at h1
  have h3 : ∑ w ∈ V, back Q Φ k ((insert i₀ V).erase w) t h
      = ∑ w ∈ V, back Q Φ k (insert i₀ (V.erase w)) t h := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have hne : i₀ ≠ u := fun e => hV (e ▸ hu)
    rw [Finset.erase_insert_of_ne hne]
  rw [h3] at h1
  simp only [diffBack, Finset.sum_sub_distrib]
  push_cast at h1
  linarith

/-! ### The claim -/

/-- The inverse of the number of ordered choices of `k` among `n` users (`0` if `n < k`). -/
noncomputable def invCount (n k : ℕ) : ℝ := (n.descFactorial k : ℝ)⁻¹

lemma invCount_succ_succ (n k : ℕ) :
    invCount (n + 1) (k + 1) = ((n : ℝ) + 1)⁻¹ * invCount n k := by
  rw [invCount, invCount, Nat.succ_descFactorial_succ]; push_cast; rw [mul_inv]

lemma invCount_succ_left {n k : ℕ} (h : k ≤ n) :
    invCount (n + 1) k = ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1 - k) * invCount n k) := by
  have h1 := Nat.succ_descFactorial n k
  have h2 : ((n : ℝ) + 1 - k) * (n + 1).descFactorial k = ((n : ℝ) + 1) * n.descFactorial k := by
    have := congrArg (Nat.cast (R := ℝ)) h1
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at this
    push_cast at this
    exact this
  have h3 : (n.descFactorial k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_eq_zero_iff_lt.not.2 (by omega))
  have h4 : ((n + 1).descFactorial k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_eq_zero_iff_lt.not.2 (by omega))
  have h5 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [invCount, invCount]
  field_simp
  linarith

/-- The normalised score: `c` times the mean of the test without the differing user, plus `k`
times the `γ`-weighted difference (first run minus `γ` times second run) of the means with the
differing user. -/
noncomputable def score (γ : ℝ) (Q Q' : ∀ t : ℕ, ι → Kernel (Fin t → Z) Z)
    (Φ : ∀ t : ℕ, (Fin t → Z) → ℝ) (i₀ : ι) (k : ℕ) (c : ℝ) (V : Finset ι) (t : ℕ)
    (h : Fin t → Z) : ℝ :=
  c * (invCount V.card k * back Q Φ k V t h)
    + invCount V.card (k - 1) * (diffBack Q Φ i₀ k V t h - γ * diffBack Q' Φ i₀ k V t h)

lemma measurable_score (γ : ℝ) [∀ t u, IsMarkovKernel (Q t u)] [∀ t u, IsMarkovKernel (Q' t u)]
    (hΦ : IsTest Φ) (i₀ : ι) (k : ℕ) (c : ℝ) (V : Finset ι) (t : ℕ) :
    Measurable (score γ Q Q' Φ i₀ k c V t) :=
  (((measurable_back hΦ k V t).const_mul _).const_mul c).add
    (((measurable_diffBack hΦ i₀ k V t).sub
      ((measurable_diffBack hΦ i₀ k V t).const_mul γ)).const_mul _)

lemma exists_abs_score_le (γ : ℝ) [∀ t u, IsMarkovKernel (Q t u)] [∀ t u, IsMarkovKernel (Q' t u)]
    (hΦ : IsTest Φ) (i₀ : ι) (k : ℕ) (c : ℝ) (V : Finset ι) :
    ∃ K : ℝ, ∀ (t : ℕ) (h : Fin t → Z), |score γ Q Q' Φ i₀ k c V t h| ≤ K := by
  obtain ⟨K₁, h₁⟩ := exists_abs_back_le (Q := Q) hΦ k V
  obtain ⟨K₂, h₂⟩ := exists_abs_diffBack_le (Q := Q) hΦ i₀ k V
  obtain ⟨K₃, h₃⟩ := exists_abs_diffBack_le (Q := Q') hΦ i₀ k V
  refine ⟨|c| * (|invCount V.card k| * K₁) + |invCount V.card (k - 1)| * (K₂ + |γ| * K₃),
    fun t h => ?_⟩
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul]
    gcongr
    exact h₁ t h
  · rw [abs_mul]
    gcongr
    refine (abs_sub _ _).trans (add_le_add (h₂ t h) ?_)
    rw [abs_mul]
    gcongr
    exact h₃ t h

/-- The score is the mean of the scores with one other user removed. -/
lemma score_eq_mean (γ : ℝ) [∀ t u, IsMarkovKernel (Q t u)] [∀ t u, IsMarkovKernel (Q' t u)]
    (hΦ : IsTest Φ) {i₀ : ι} {k n : ℕ} {c : ℝ} {V : Finset ι} (hV : i₀ ∉ V)
    (hn : V.card = n + 1) (hk : k ≤ n + 1) (hc : k = n + 1 → c = 0) (t : ℕ) (h : Fin t → Z) :
    score γ Q Q' Φ i₀ k c V t h
      = ((n : ℝ) + 1)⁻¹ * ∑ u ∈ V, score γ Q Q' Φ i₀ k c (V.erase u) t h := by
  have hsum : ∑ u ∈ V, score γ Q Q' Φ i₀ k c (V.erase u) t h
      = c * (invCount n k * ((V.card - k) * back Q Φ k V t h))
        + invCount n (k - 1) * ((V.card + 1 - k) * diffBack Q Φ i₀ k V t h
          - γ * ((V.card + 1 - k) * diffBack Q' Φ i₀ k V t h)) := by
    rw [← sum_back_erase hΦ, ← sum_diffBack_erase hΦ k hV, ← sum_diffBack_erase hΦ k hV]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hcard : (V.erase u).card = n := by rw [Finset.card_erase_of_mem hu, hn]; rfl
    rw [score, hcard]
  rw [hsum, score, hn]
  push_cast
  have h1 : c * invCount (n + 1) k
      = c * (((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1 - k) * invCount n k)) := by
    rcases hk.eq_or_lt with h | h
    · rw [hc h]; simp
    · rw [invCount_succ_left (by omega)]
  have h2 : k = 0 ∨ invCount (n + 1) (k - 1)
      = ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1 + 1 - k) * invCount n (k - 1)) := by
    rcases k with _ | j
    · exact Or.inl rfl
    · right
      rw [Nat.add_sub_cancel, invCount_succ_left (by omega)]
      push_cast; ring
  rw [← mul_assoc, h1]
  rcases h2 with rfl | h2
  · simp; ring
  · rw [h2]; ring

/-- One step of the protocol for the score. -/
lemma score_succ (γ : ℝ) [∀ t u, IsMarkovKernel (Q t u)] [∀ t u, IsMarkovKernel (Q' t u)]
    (hΦ : IsTest Φ) {i₀ : ι} (hQ : ∀ t u, u ≠ i₀ → Q t u = Q' t u) {k n : ℕ} (c : ℝ)
    {V : Finset ι} (hV : i₀ ∉ V) (hn : V.card = n + 1) (t : ℕ) (h : Fin t → Z) :
    score γ Q Q' Φ i₀ (k + 1) c V t h
      = ∫ z, invCount V.card k * back Q Φ k V (t + 1) (Fin.snoc h z) ∂(Q t i₀ h)
        - γ * ∫ z, invCount V.card k * back Q Φ k V (t + 1) (Fin.snoc h z) ∂(Q' t i₀ h)
        + ((n : ℝ) + 1)⁻¹ * ∑ u ∈ V,
          ∫ z, score γ Q Q' Φ i₀ k c (V.erase u) (t + 1) (Fin.snoc h z) ∂(Q t u h) := by
  have hne : ∀ u ∈ V, u ≠ i₀ := fun u hu e => hV (e ▸ hu)
  have hbb : ∀ t h, back Q' Φ k V t h = back Q Φ k V t h := fun t h =>
    back_congr k V t h fun t u hu => (hQ t u (hne u hu)).symm
  -- the integrals of the scores
  have hint : ∀ u ∈ V, ∫ z, score γ Q Q' Φ i₀ k c (V.erase u) (t + 1) (Fin.snoc h z) ∂(Q t u h)
      = c * (invCount n k * ∫ z, back Q Φ k (V.erase u) (t + 1) (Fin.snoc h z) ∂(Q t u h))
        + invCount n (k - 1)
          * (∫ z, diffBack Q Φ i₀ k (V.erase u) (t + 1) (Fin.snoc h z) ∂(Q t u h)
            - γ * ∫ z, diffBack Q' Φ i₀ k (V.erase u) (t + 1) (Fin.snoc h z) ∂(Q' t u h)) := by
    intro u hu
    have hcard : (V.erase u).card = n := by rw [Finset.card_erase_of_mem hu, hn]; rfl
    rw [← hQ t u (hne u hu)]
    have i1 := integrable_back (Q := Q) hΦ k (V.erase u) h (Q t u h)
    have i2 : Integrable (fun z => diffBack Q Φ i₀ k (V.erase u) (t + 1) (Fin.snoc h z))
        (Q t u h) := (integrable_back hΦ k _ h _).sub (integrable_back hΦ k _ h _)
    have i3 : Integrable (fun z => diffBack Q' Φ i₀ k (V.erase u) (t + 1) (Fin.snoc h z))
        (Q t u h) := (integrable_back hΦ k _ h _).sub (integrable_back hΦ k _ h _)
    have i4 : Integrable (fun z => diffBack Q Φ i₀ k (V.erase u) (t + 1) (Fin.snoc h z)
        - γ * diffBack Q' Φ i₀ k (V.erase u) (t + 1) (Fin.snoc h z)) (Q t u h) :=
      i2.sub (i3.const_mul γ)
    simp only [score, hcard]
    rw [integral_add ((i1.const_mul _).const_mul _) (i4.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_sub i2 (i3.const_mul γ), integral_const_mul]
  rw [Finset.sum_congr rfl hint, score, diffBack_succ hΦ k hV, diffBack_succ hΦ k hV,
    Nat.add_sub_cancel, back, hn, invCount_succ_succ, integral_const_mul, integral_const_mul]
  simp only [hbb, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rcases k with _ | j
  · simp; ring
  · rw [Nat.add_sub_cancel, invCount_succ_succ n j]
    ring

/-- **The claim.** The score with `k` remaining steps is at most the worst-case value. If the
differing user is needed to fill the `k` steps (`k = |V| + 1`), then the claim is for `c = 0`. -/
theorem score_le {p q β γ : ℝ} (hpar : CloneParams p q β) (hγ1 : 1 ≤ γ * p) (hγ2 : γ ≤ p)
    [∀ t u, IsMarkovKernel (Q t u)] [∀ t u, IsMarkovKernel (Q' t u)] (hΦ : IsTest Φ) {i₀ : ι}
    (hQ : ∀ t u, u ≠ i₀ → Q t u = Q' t u)
    (hR : ∀ t h, VariationRatio p q β (Q t i₀ h) (Q' t i₀ h)
      (fun u : {u // u ≠ i₀} => Q t u h)) (k : ℕ) :
    ∀ (V : Finset ι) (c : ℝ), i₀ ∉ V → k ≤ V.card + 1 → (k = V.card + 1 → c = 0) →
      ∀ (t : ℕ) (h : Fin t → Z), score γ Q Q' Φ i₀ k c V t h ≤ cloneValue p q β γ k c := by
  induction k with
  | zero =>
    intro V c _ _ _ t h
    have h0 := hΦ.nonneg t h
    have h1 := hΦ.le_one t h
    simp only [score, invCount, back, diffBack_zero, cloneValue, Nat.descFactorial_zero,
      Nat.cast_one, inv_one, one_mul, mul_zero, sub_zero, add_zero]
    rcases le_total 0 c with hc | hc
    · exact (mul_le_of_le_one_right hc h1).trans (le_max_left _ _)
    · exact (mul_nonpos_of_nonpos_of_nonneg hc h0).trans (le_max_right _ _)
  | succ k ih =>
    intro V c hV hk hc t h
    rcases V.eq_empty_or_nonempty with rfl | hne
    · -- one user only
      obtain rfl : k = 0 := by simpa using hk
      obtain rfl : c = 0 := hc (by simp)
      have := clone_one_step_last hpar hγ1 hγ2 (hR t h) (g := fun z => Φ (t + 1) (Fin.snoc h z))
        ((hΦ.meas _).comp (measurable_snoc_right h)) (fun z => hΦ.nonneg _ _)
        (fun z => hΦ.le_one _ _)
      simpa [score, invCount, diffBack_succ hΦ, back] using this
    · obtain ⟨n, hn⟩ : ∃ n, V.card = n + 1 := ⟨V.card - 1, by have := hne.card_pos; omega⟩
      have : Nonempty {u // u ∈ V} := hne.to_subtype
      have hne' : ∀ u ∈ V, u ≠ i₀ := fun u hu e => hV (e ▸ hu)
      have hcard : ((Fintype.card {u // u ∈ V} : ℕ) : ℝ) = (n : ℝ) + 1 := by
        rw [Fintype.card_coe, hn]; push_cast; rfl
      have hcard' : ∀ u ∈ V, (V.erase u).card = n := fun u hu => by
        rw [Finset.card_erase_of_mem hu, hn]; rfl
      -- a common bound
      obtain ⟨K₁, h₁⟩ := exists_abs_score_le (Q := Q) (Q' := Q') γ hΦ i₀ k c V
      obtain ⟨K₂, h₂⟩ := exists_abs_back_le (Q := Q) hΦ k V
      choose K₃ h₃ using fun u => exists_abs_score_le (Q := Q) (Q' := Q') γ hΦ i₀ k c (V.erase u)
      have hK₃ : ∀ u, 0 ≤ K₃ u := fun u => (abs_nonneg _).trans (h₃ u t h)
      set K := max K₁ (max (|invCount V.card k| * K₂) (∑ u ∈ V, K₃ u))
      have hms := measurable_snoc_right h
      have hR' : VariationRatio p q β (Q t i₀ h) (Q' t i₀ h)
          (fun u : {u // u ∈ V} => Q t u h) :=
        ⟨(hR t h).ab, (hR t h).ba, (hR t h).tv, fun u => (hR t h).qa ⟨u, hne' u u.2⟩,
          fun u => (hR t h).qb ⟨u, hne' u u.2⟩⟩
      have key := clone_one_step hpar hγ1 hγ2 hR' (convexOn_cloneValue (γ := γ) hpar k) c
        (f := fun z => score γ Q Q' Φ i₀ k c V (t + 1) (Fin.snoc h z))
        (g := fun z => invCount V.card k * back Q Φ k V (t + 1) (Fin.snoc h z))
        (F := fun u z => score γ Q Q' Φ i₀ k c (V.erase u) (t + 1) (Fin.snoc h z))
        ((measurable_score γ hΦ i₀ k c V _).comp hms)
        (((measurable_back hΦ k V _).comp hms).const_mul _)
        (fun u => (measurable_score γ hΦ i₀ k c _ _).comp hms) (K := K)
        (fun z => (h₁ _ _).trans (le_max_left _ _))
        (fun z => by
          rw [abs_mul]
          refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
          gcongr
          exact h₂ _ _)
        (fun u z => ((h₃ u _ _).trans (Finset.single_le_sum (fun v _ => hK₃ v) u.2)).trans
          ((le_max_right _ _).trans (le_max_right _ _)))
        (fun x z => by
          refine le_trans (le_of_eq ?_)
            (ih V (c + x) hV (by omega) (fun e => by omega) (t + 1) (Fin.snoc h z))
          simp only [score]; ring)
        (fun z => by
          rw [hcard, Finset.sum_coe_sort V
            (fun u => score γ Q Q' Φ i₀ k c (V.erase u) (t + 1) (Fin.snoc h z))]
          exact score_eq_mean γ hΦ hV hn (by omega) (fun e => hc (by omega)) _ _)
        (fun u z => ih (V.erase u) c (fun hu => hV (Finset.mem_of_mem_erase hu))
          (by rw [hcard' u u.2]; omega) (fun e => hc (by rw [hcard' u u.2] at e; omega)) _ _)
      rw [hcard, Finset.sum_coe_sort V (fun u =>
        ∫ z, score γ Q Q' Φ i₀ k c (V.erase u) (t + 1) (Fin.snoc h z) ∂(Q t u h)),
        ← score_succ γ hΦ hQ c hV hn] at key
      exact key

end Shuffle

variable {𝒳 Z : Type*} [MeasurableSpace Z]

/-- The indicator of the event `S` as a test functional. -/
private noncomputable def eventTest {n : ℕ} (S : Set (Fin n → Z)) (t : ℕ) (h : Fin t → Z) : ℝ :=
  open Classical in
  if ht : t = n then S.indicator 1 (fun i => h (Fin.cast ht.symm i)) else 0

omit [MeasurableSpace Z] in
private lemma eventTest_self {n : ℕ} (S : Set (Fin n → Z)) (h : Fin n → Z) :
    eventTest S n h = S.indicator 1 h := by simp [eventTest]

private lemma isTest_eventTest {n : ℕ} {S : Set (Fin n → Z)} (hS : MeasurableSet S) :
    Shuffle.IsTest (eventTest S) := by
  refine ⟨fun t => ?_, fun t h => ?_, fun t h => ?_⟩
  · by_cases ht : t = n
    · subst ht
      have : eventTest S t = S.indicator 1 := funext (eventTest_self S)
      rw [this]
      exact measurable_one.indicator hS
    · have : eventTest S t = fun _ => 0 := funext fun h => by simp [eventTest, ht]
      rw [this]
      exact measurable_const
  · unfold eventTest
    split_ifs
    · exact indicator_nonneg (fun _ _ => zero_le_one) _
    · exact le_rfl
  · unfold eventTest
    split_ifs
    · exact indicator_le_self' (fun _ _ => zero_le_one) _
    · exact zero_le_one

/-- The shuffled run with `m + 1` users. `x i` is the data of user `i`. The permutation `π` is uniform
and hidden. In step `t ≤ m` the user `π t` sends one report. `R t d` is the randomizer of step `t` on the data `d`; it is a kernel from
the earlier reports. -/
noncomputable def shuffleRun (R : ∀ t : ℕ, 𝒳 → Kernel (Fin t → Z) Z) {m : ℕ}
    (x : Fin (m + 1) → 𝒳) : Measure (Fin (m + 1) → Z) :=
  ((m + 1)! : ℝ≥0∞)⁻¹ • ∑ π : Equiv.Perm (Fin (m + 1)),
    adaptiveRun (fun t => R t (x (π (Fin.ofNat (m + 1) t)))) (m + 1)

instance shuffleRun_isProbabilityMeasure (R : ∀ t : ℕ, 𝒳 → Kernel (Fin t → Z) Z)
    [∀ t d, IsMarkovKernel (R t d)] {m : ℕ} (x : Fin (m + 1) → 𝒳) :
    IsProbabilityMeasure (shuffleRun R x) := by
  refine ⟨?_⟩
  have h0 : ((m + 1)! : ℝ≥0∞) ≠ 0 := by exact_mod_cast (m + 1).factorial_ne_zero
  simp [shuffleRun, Fintype.card_perm, ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top _)]

/-- The probability of an event is the normalised functional `Shuffle.back`. -/
private lemma shuffleRun_real_eq (R : ∀ t : ℕ, 𝒳 → Kernel (Fin t → Z) Z)
    [∀ t d, IsMarkovKernel (R t d)] {m : ℕ} (x : Fin (m + 1) → 𝒳)
    {S : Set (Fin (m + 1) → Z)} (hS : MeasurableSet S) :
    (shuffleRun R x).real S = ((m + 1)! : ℝ)⁻¹
      * Shuffle.back (fun t u => R t (x u)) (eventTest S) (m + 1) Finset.univ 0 Fin.elim0 := by
  rw [← Shuffle.sum_perm_run (isTest_eventTest hS), shuffleRun, measureReal_ennreal_smul_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, measureReal_def, Measure.finsetSum_apply,
    ENNReal.toReal_sum fun π _ => measure_ne_top _ _]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [eventTest_self]
  rw [integral_indicator_one hS, measureReal_def]

/-- **Upper bound by the worst-case value.** The data sets `x` and `y` differ in the user `i₀`
only. In each step and for each history, the randomizer satisfies the variation-ratio condition. -/
theorem shuffleRun_le_cloneValue {p q β γ : ℝ} (hpar : CloneParams p q β) (hγ1 : 1 ≤ γ * p)
    (hγ2 : γ ≤ p) (R : ∀ t : ℕ, 𝒳 → Kernel (Fin t → Z) Z) [∀ t d, IsMarkovKernel (R t d)]
    {m : ℕ} (x y : Fin (m + 1) → 𝒳) (i₀ : Fin (m + 1)) (hxy : ∀ i, i ≠ i₀ → x i = y i)
    (hR : ∀ t h, VariationRatio p q β (R t (x i₀) h) (R t (y i₀) h)
      (fun i : {i // i ≠ i₀} => R t (x i) h)) {S : Set (Fin (m + 1) → Z)} (hS : MeasurableSet S) :
    ((m : ℝ) + 1) * ((shuffleRun R x).real S - γ * (shuffleRun R y).real S)
      ≤ cloneValue p q β γ (m + 1) 0 := by
  have hcard : ((Finset.univ : Finset (Fin (m + 1))).erase i₀).card = m := by simp
  have h := Shuffle.score_le (Q := fun t u => R t (x u)) (Q' := fun t u => R t (y u)) hpar hγ1 hγ2
    (isTest_eventTest hS) (i₀ := i₀) (fun t u hu => by rw [hxy u hu]) hR (m + 1)
    (Finset.univ.erase i₀) 0 (Finset.notMem_erase _ _) (by omega) (fun _ => rfl) 0 Fin.elim0
  -- without the user `i₀` there are too few users
  simp only [Shuffle.score, Shuffle.diffBack, Finset.insert_erase (Finset.mem_univ i₀), hcard,
    Shuffle.back_eq_zero (m + 1) (Finset.univ.erase i₀) 0 Fin.elim0 (by omega), zero_mul, zero_add,
    sub_zero, Nat.add_sub_cancel, Shuffle.invCount, Nat.descFactorial_self] at h
  refine le_trans (le_of_eq ?_) h
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [shuffleRun_real_eq R x hS, shuffleRun_real_eq R y hS, Nat.factorial_succ]
  push_cast
  field_simp

end DPLean
