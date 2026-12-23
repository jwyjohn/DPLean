import DPLean.Core.NormalCDF

/-!
# Private voting with Gaussian noise: the exact price of one more vote

Teachers, reward models or in-context prompts vote for one of the classes `Fin K`. The mechanism adds independent Gaussian noise `N(0, σ²)` to each
count and releases only the winner. One person contributes at most one vote (add or remove). Put `μ = 1/σ`.

The usual analysis bounds this mechanism by the Gaussian mechanism with the parameter `μ`. But only the winner is released.

* `vote_divergence_le`: each `f`-divergence of the winner is at most the largest `f`-divergence of the pair of bits with the
  probabilities `Φ(t + μ)` and `Φ(t)`. The bound does not depend on the number of classes or on the counts.
* `vote_moment_le`: the same for the moments of the Rényi divergence.
* `adaptive_vote_moment_le`: the composition of `k` rounds. In each round the counts can depend on the winners before.

That a bound does not depend on the number of classes is known for this kind of mechanism (for example arXiv 2506.12553, Theorem 2). The pair of
bits is the pair of Jin and Dai (ICML 2025, Theorem 1) for sign compression.

Proof: fix the noisy counts of the other classes. Then the winner is one of two classes, and the law of the noisy counts of the
other classes is the same for the two data sets.

This is for one added or removed vote. If one person can change a vote from one class to another class, two counts change, and this theorem does
not apply. The factor `2/π` for the information of one bit (`sq_density_le`) is known: Barnes, Han and Özgür, Allerton 2018.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace DPLean

/-- `Φ (t)`, the normal distribution function, as a real number. -/
noncomputable def normCDF (t : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Iic t)

/-! ### The normal distribution function -/

private theorem normCDF_eq (t : ℝ) : normCDF t = (Curve.stdNormalCDF t).toReal := rfl

private theorem normCDF_pos (t : ℝ) : 0 < normCDF t :=
  ENNReal.toReal_pos (Curve.stdNormalCDF_pos t).ne' (measure_ne_top _ _)

private theorem normCDF_neg (t : ℝ) : normCDF (-t) = 1 - normCDF t := by
  rw [normCDF_eq, normCDF_eq, Curve.stdNormalCDF_neg,
    ENNReal.toReal_sub_of_le (Curve.stdNormalCDF_le_one t) ENNReal.one_ne_top, ENNReal.toReal_one]

private theorem normCDF_lt_one (t : ℝ) : normCDF t < 1 := by
  have := normCDF_pos (-t)
  rw [normCDF_neg] at this
  linarith

private theorem continuous_normCDF : Continuous normCDF :=
  ENNReal.continuousOn_toReal.comp_continuous Curve.continuous_stdNormalCDF
    fun _ => measure_ne_top _ _

private theorem normCDF_mono : Monotone normCDF := fun _ _ h =>
  measureReal_mono (Set.Iic_subset_Iic.2 h)

private theorem gauss_singleton (x : ℝ) : gaussianReal 0 1 {x} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  exact measure_singleton x

private theorem gauss_real_Iio (t : ℝ) : (gaussianReal 0 1).real (Set.Iio t) = normCDF t := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  exact measureReal_congr Iio_ae_eq_Iic

private theorem gauss_real_Ioi (t : ℝ) : (gaussianReal 0 1).real (Set.Ioi t) = 1 - normCDF t := by
  have h := probReal_compl_eq_one_sub (μ := gaussianReal 0 1) (measurableSet_Iic (a := t))
  rwa [Set.compl_Iic] at h

/-- The likelihood ratio of `N(-μ, 1)` and `N(0, 1)`. -/
private noncomputable def shiftLR (μ x : ℝ) : ℝ := Real.exp (-μ * x - μ ^ 2 / 2)

private theorem integrable_exp_lin (c d : ℝ) :
    Integrable (fun x => Real.exp (c * x + d)) (gaussianReal 0 1) := by
  simp_rw [Real.exp_add]
  exact (integrable_exp_mul_gaussianReal c).mul_const _

private theorem integral_exp_lin (c d : ℝ) :
    ∫ x, Real.exp (c * x + d) ∂(gaussianReal 0 1) = Real.exp (c ^ 2 / 2 + d) := by
  have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) c
  simp only [mgf] at h
  simp_rw [Real.exp_add, integral_mul_const, h]
  simp

private theorem integrable_shiftLR (μ : ℝ) : Integrable (shiftLR μ) (gaussianReal 0 1) :=
  (integrable_exp_lin (-μ) (-(μ ^ 2 / 2))).congr (ae_of_all _ fun x => by simp [shiftLR, sub_eq_add_neg])

private theorem gaussianReal_shift (μ : ℝ) :
    gaussianReal (-μ) 1 = (gaussianReal 0 1).withDensity fun x => ENNReal.ofReal (shiftLR μ x) := by
  have hm : Measurable fun x => ENNReal.ofReal (shiftLR μ x) := by unfold shiftLR; fun_prop
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) hm]
  congr 1
  ext x
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, shiftLR]
  rw [mul_assoc (_)⁻¹, ← Real.exp_add]
  congr 2
  push_cast
  ring

/-- The change of measure for a shifted normal law. -/
private theorem setIntegral_shiftLR (μ : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    ∫ x in A, shiftLR μ x ∂(gaussianReal 0 1) = (gaussianReal 0 1).real ((fun x => x - μ) ⁻¹' A) := by
  have h1 : (gaussianReal 0 1).real ((fun x => x - μ) ⁻¹' A) = (gaussianReal (-μ) 1).real A := by
    rw [← map_measureReal_apply (by fun_prop) hA, gaussianReal_map_sub_const, zero_sub]
  rw [h1, measureReal_def, gaussianReal_shift, withDensity_apply _ hA,
    integral_eq_lintegral_of_nonneg_ae (f := shiftLR μ) (ae_of_all _ fun x => (Real.exp_pos _).le)
      (integrable_shiftLR μ).aestronglyMeasurable.restrict]

private theorem setIntegral_shiftLR_Iic (μ t : ℝ) :
    ∫ x in Set.Iic t, shiftLR μ x ∂(gaussianReal 0 1) = normCDF (t + μ) := by
  rw [setIntegral_shiftLR μ measurableSet_Iic, normCDF]
  congr 1
  ext x
  simp

private theorem setIntegral_shiftLR_Ioi (μ t : ℝ) :
    ∫ x in Set.Ioi t, shiftLR μ x ∂(gaussianReal 0 1) = 1 - normCDF (t + μ) := by
  rw [setIntegral_shiftLR μ measurableSet_Ioi, ← gauss_real_Ioi]
  congr 1
  ext x
  simp

/-! ### Power means on a cell -/

/-- The tangent line of the power function, in the homogeneous form. -/
private theorem rpow_tangent {α P Q p q : ℝ} (hα : 1 ≤ α) (hP : 0 < P) (hQ : 0 < Q) (hp : 0 ≤ p) (hq : 0 < q) :
    (P / Q) ^ α * q + α * (P / Q) ^ (α - 1) * (p - P / Q * q) ≤ p ^ α * q ^ (1 - α) := by
  have hx : 0 < P / Q := div_pos hP hQ
  have h := one_add_mul_self_le_rpow_one_add (s := p / q / (P / Q) - 1)
    (by have : 0 ≤ p / q / (P / Q) := by positivity
        linarith) hα
  rw [add_sub_cancel, Real.div_rpow (by positivity) hx.le, Real.div_rpow hp hq.le,
    le_div_iff₀ (by positivity)] at h
  have h2 := mul_le_mul_of_nonneg_right h hq.le
  have e1 : p ^ α / q ^ α * q = p ^ α * q ^ (1 - α) := by
    rw [Real.rpow_sub hq, Real.rpow_one]; field_simp
  have e2 : (P / Q) ^ (α - 1) = (P / Q) ^ α / (P / Q) := by rw [Real.rpow_sub hx, Real.rpow_one]
  rw [e1] at h2
  refine le_trans (le_of_eq ?_) h2
  rw [e2]
  generalize P / Q = x at *
  field_simp

private theorem rpow_cell {α P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    (P / Q) ^ α * Q = P ^ α * Q ^ (1 - α) := by
  rw [Real.div_rpow hP.le hQ.le, Real.rpow_sub hQ, Real.rpow_one]; field_simp

/-- Data processing on one cell. -/
private theorem cell_le {α : ℝ} (hα : 1 ≤ α) (μ : ℝ) {A : Set ℝ}
    (hQ : 0 < (gaussianReal 0 1).real A) (hP : 0 < ∫ x in A, shiftLR μ x ∂(gaussianReal 0 1)) :
    (∫ x in A, shiftLR μ x ∂(gaussianReal 0 1)) ^ α * (gaussianReal 0 1).real A ^ (1 - α) ≤
      ∫ x in A, shiftLR μ x ^ α ∂(gaussianReal 0 1) := by
  set P := ∫ x in A, shiftLR μ x ∂(gaussianReal 0 1)
  set Q := (gaussianReal 0 1).real A
  have hint : Integrable (fun x => shiftLR μ x ^ α) (gaussianReal 0 1) :=
    (integrable_exp_lin (-μ * α) (-(μ ^ 2 / 2) * α)).congr (ae_of_all _ fun x => by
      simp only [shiftLR]; rw [← Real.exp_mul]; ring_nf)
  have hi1 : IntegrableOn (shiftLR μ) A (gaussianReal 0 1) := (integrable_shiftLR μ).integrableOn
  have hi2 : IntegrableOn (fun x => shiftLR μ x - P / Q) A (gaussianReal 0 1) :=
    hi1.sub (integrable_const _)
  have hi3 : IntegrableOn (fun x => α * (P / Q) ^ (α - 1) * (shiftLR μ x - P / Q)) A
    (gaussianReal 0 1) := hi2.const_mul _
  calc P ^ α * Q ^ (1 - α)
      = ∫ x in A, ((P / Q) ^ α + α * (P / Q) ^ (α - 1) * (shiftLR μ x - P / Q)) ∂(gaussianReal 0 1) := by
        rw [integral_add (integrable_const _) hi3,
          integral_const_mul, integral_sub hi1 (integrable_const _), setIntegral_const,
          setIntegral_const, smul_eq_mul, smul_eq_mul, ← rpow_cell hP hQ]
        change _ = Q * _ + α * (P / Q) ^ (α - 1) * (P - Q * (P / Q))
        rw [mul_div_cancel₀ _ hQ.ne']
        ring
    _ ≤ _ := by
        refine integral_mono ((integrable_const _).add hi3)
          hint.integrableOn fun x => ?_
        have h := rpow_tangent (p := shiftLR μ x) (q := 1) hα hP hQ (Real.exp_pos _).le one_pos
        simpa using h

/-- The probability that class `j` wins: its noisy count is larger than each other noisy count. Ties have the probability `0`. -/
noncomputable def winProb {K : ℕ} (σ : ℝ) (n : Fin K → ℝ) (j : Fin K) : ℝ :=
  (Measure.pi fun _ : Fin K => gaussianReal 0 1).real {z | ∀ i, i ≠ j → n i + σ * z i < n j + σ * z j}

/-! ### The event that one class wins -/

/-- The event that class `j` wins. -/
private def winSet {K : ℕ} (σ : ℝ) (n : Fin K → ℝ) (j : Fin K) : Set (Fin K → ℝ) :=
  {z | ∀ i, i ≠ j → n i + σ * z i < n j + σ * z j}

private theorem winProb_eq {K : ℕ} (σ : ℝ) (n : Fin K → ℝ) (j : Fin K) :
    winProb σ n j = (Measure.pi fun _ : Fin K => gaussianReal 0 1).real (winSet σ n j) := rfl

private theorem isOpen_winSet {K : ℕ} (σ : ℝ) (n : Fin K → ℝ) (j : Fin K) : IsOpen (winSet σ n j) := by
  have : winSet σ n j = ⋂ i, ⋂ _ : i ≠ j, {z | n i + σ * z i < n j + σ * z j} := by
    ext z; simp [winSet]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
    isOpen_lt (by fun_prop) (by fun_prop)

theorem winProb_pos {K : ℕ} {σ : ℝ} (hσ : 0 < σ) (n : Fin K → ℝ) (j : Fin K) : 0 < winProb σ n j := by
  have : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  refine ENNReal.toReal_pos ((isOpen_winSet σ n j).measure_pos _ ?_).ne' (measure_ne_top _ _)
  -- the noise that makes the count of class `j` equal to `1` and the other counts equal to `0`
  refine ⟨fun i => ((if i = j then 1 else 0) - n i) / σ, fun i hi => ?_⟩
  simp only [ite_eq_right hi, ite_true]
  rw [mul_div_cancel₀ _ hσ.ne', mul_div_cancel₀ _ hσ.ne']
  linarith

/-- The noise of class `a` and the noise of the other classes are independent. -/
private theorem pi_split {m : ℕ} (a : Fin (m + 1)) {S : Set (ℝ × (Fin m → ℝ))} (hS : MeasurableSet S) :
    (Measure.pi fun _ : Fin (m + 1) => gaussianReal 0 1) {z | (z a, fun i => z (a.succAbove i)) ∈ S} =
      ∫⁻ y, gaussianReal 0 1 {x | (x, y) ∈ S} ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussianReal 0 1) a).measure_preimage
    hS.nullMeasurableSet
  rw [Measure.prod_apply_symm hS] at h
  exact h

/-- A tie has the probability `0`. -/
private theorem tie_null {K : ℕ} {σ : ℝ} (hσ : 0 < σ) (n : Fin K → ℝ) {i j : Fin K} (hij : j ≠ i) :
    (Measure.pi fun _ : Fin K => gaussianReal 0 1) {z | n i + σ * z i = n j + σ * z j} = 0 := by
  obtain _ | m := K
  · exact i.elim0
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hij
  have hS : MeasurableSet {p : ℝ × (Fin m → ℝ) | n i + σ * p.1 = n (i.succAbove j) + σ * p.2 j} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  refine (pi_split i hS).trans ?_
  refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_right hS).aemeasurable).2 ?_
  refine ae_of_all _ fun y => ?_
  refine measure_mono_null (fun x hx => ?_)
    (gauss_singleton ((n (i.succAbove j) + σ * y j - n i) / σ))
  have hx' : n i + σ * x = n (i.succAbove j) + σ * y j := hx
  rw [Set.mem_singleton_iff, eq_div_iff hσ.ne']
  linarith

theorem sum_winProb {K : ℕ} (hK : 1 ≤ K) {σ : ℝ} (hσ : 0 < σ) (n : Fin K → ℝ) : ∑ j, winProb σ n j = 1 := by
  have hd : Pairwise (Function.onFun Disjoint (winSet σ n)) := by
    intro i j hij
    refine Set.disjoint_left.2 fun z hi hj => ?_
    exact lt_asymm (hi j hij.symm) (hj i hij)
  simp_rw [winProb_eq]
  rw [← measureReal_iUnion_fintype hd fun j => (isOpen_winSet σ n j).measurableSet]
  -- a noise vector without a winner has a tie
  have hne : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hsub : (⋃ j, winSet σ n j)ᶜ ⊆
      ⋃ i, ⋃ j, ⋃ _ : j ≠ i, {z : Fin K → ℝ | n i + σ * z i = n j + σ * z j} := by
    intro z hz
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => n i + σ * z i
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hz
    have h := hz i
    simp only [winSet, Set.mem_ofPred_eq, not_forall] at h
    obtain ⟨j, hj, h⟩ := h
    simp only [Set.mem_iUnion]
    exact ⟨i, j, hj, le_antisymm (not_lt.1 h) (hi j)⟩
  have h0 : (Measure.pi fun _ : Fin K => gaussianReal 0 1) (⋃ j, winSet σ n j)ᶜ = 0 :=
    measure_mono_null hsub <| measure_iUnion_null fun i => measure_iUnion_null fun j =>
      measure_iUnion_null fun hij => tie_null hσ n hij
  have h1 := (prob_compl_eq_zero_iff
    (MeasurableSet.iUnion fun j => (isOpen_winSet σ n j).measurableSet)).1 h0
  rw [measureReal_def, h1, ENNReal.toReal_one]

/-- The threshold for the noise of class `a` if class `j` is the largest other class. -/
private noncomputable def thr {m : ℕ} (σ : ℝ) (n : Fin (m + 1) → ℝ) (a : Fin (m + 1)) (j : Fin m)
    (y : Fin m → ℝ) : ℝ := (n a - (n (a.succAbove j) + σ * y j)) / σ

private theorem integrable_normCDF_thr {m : ℕ} (σ : ℝ) (n : Fin (m + 1) → ℝ) (a : Fin (m + 1)) (j : Fin m)
    (d : ℝ) (A : Set (Fin m → ℝ)) :
    IntegrableOn (fun y => normCDF (thr σ n a j y + d)) A (Measure.pi fun _ : Fin m => gaussianReal 0 1) := by
  refine Integrable.integrableOn (Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun y => ?_))
  · refine (continuous_normCDF.comp ?_).aestronglyMeasurable
    unfold thr; fun_prop
  · rw [Real.norm_eq_abs, abs_of_pos (normCDF_pos _)]
    exact (normCDF_lt_one _).le

/-- The probability of a class `≠ a`: it is the largest of the other classes and it is above class `a`. -/
private theorem winProb_other {m : ℕ} {σ : ℝ} (hσ : 0 < σ) (n : Fin (m + 1) → ℝ) (a : Fin (m + 1)) (j : Fin m) :
    winProb σ n (a.succAbove j) = ∫ y in winSet σ (fun i => n (a.succAbove i)) j, (1 - normCDF (thr σ n a j y))
      ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) := by
  set W := winSet σ (fun i => n (a.succAbove i)) j
  have hW : MeasurableSet W := (isOpen_winSet _ _ _).measurableSet
  have hS : MeasurableSet {p : ℝ × (Fin m → ℝ) | p.2 ∈ W ∧ n a + σ * p.1 < n (a.succAbove j) + σ * p.2 j} :=
    (measurable_snd hW).inter (measurableSet_lt (f := fun p : ℝ × (Fin m → ℝ) => n a + σ * p.1)
      (g := fun p => n (a.succAbove j) + σ * p.2 j) (by fun_prop) (by fun_prop))
  have hset : winSet σ n (a.succAbove j) = {z | (z a, fun i => z (a.succAbove i)) ∈
      {p : ℝ × (Fin m → ℝ) | p.2 ∈ W ∧ n a + σ * p.1 < n (a.succAbove j) + σ * p.2 j}} := by
    ext z
    simp only [winSet, Set.mem_ofPred_eq, W]
    constructor
    · intro h
      exact ⟨fun i hi => h _ fun h' => hi (Fin.succAbove_right_injective h'), h a (Fin.succAbove_ne a j).symm⟩
    · rintro ⟨h1, h2⟩ i hi
      rcases eq_or_ne i a with rfl | hia
      · exact h2
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hia
        exact h1 i fun h => hi (by rw [h])
  have hmeas : Measurable fun y => gaussianReal 0 1 {x | (x, y) ∈
      {p : ℝ × (Fin m → ℝ) | p.2 ∈ W ∧ n a + σ * p.1 < n (a.succAbove j) + σ * p.2 j}} :=
    measurable_measure_prodMk_right hS
  rw [winProb_eq, hset, measureReal_def, pi_split a hS, ← integral_indicator hW,
    ← integral_toReal hmeas.aemeasurable
      (ae_of_all _ fun y => measure_lt_top _ _)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change (gaussianReal 0 1 {x | y ∈ W ∧ n a + σ * x < n (a.succAbove j) + σ * y j}).toReal = _
  by_cases hy : y ∈ W
  · rw [Set.indicator_of_mem hy, ← normCDF_neg, ← gauss_real_Iio, measureReal_def]
    congr 2
    ext x
    simp only [hy, true_and, Set.mem_ofPred_eq, Set.mem_Iio, thr]
    rw [← neg_div, lt_div_iff₀ hσ]
    constructor <;> intro h <;> linarith
  · simp [hy]

/-- The probability of the class `a`. -/
private theorem winProb_self {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ) (n : Fin (m + 1) → ℝ) (a : Fin (m + 1)) :
    winProb σ n a = ∑ j, ∫ y in winSet σ (fun i => n (a.succAbove i)) j, normCDF (thr σ n a j y)
      ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) := by
  have h1 := sum_winProb (Nat.le_add_left 1 m) hσ n
  rw [Fin.sum_univ_succAbove _ a] at h1
  have h2 := sum_winProb hm hσ fun i => n (a.succAbove i)
  have h3 : ∀ j, winProb σ n (a.succAbove j) = winProb σ (fun i => n (a.succAbove i)) j -
      ∫ y in winSet σ (fun i => n (a.succAbove i)) j, normCDF (thr σ n a j y)
        ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) := by
    intro j
    have hi := integrable_normCDF_thr σ n a j 0 (winSet σ (fun i => n (a.succAbove i)) j)
    simp only [add_zero] at hi
    rw [winProb_other hσ, integral_sub (integrable_const _) hi, setIntegral_const, smul_eq_mul, mul_one,
      winProb_eq]
  simp_rw [h3] at h1
  rw [sum_sub_distrib, h2] at h1
  linarith

/-- The `f`-divergence of two laws on a finite set. -/
noncomputable def finDiv {Y : Type*} [Fintype Y] (f : ℝ → ℝ) (p q : Y → ℝ) : ℝ := ∑ y, q y * f (p y / q y)

/-- The `f`-divergence of two bits with the probabilities `p` and `q`. -/
noncomputable def bitDiv (f : ℝ → ℝ) (p q : ℝ) : ℝ := q * f (p / q) + (1 - q) * f ((1 - p) / (1 - q))

/-! ### Supporting lines -/

/-- The supporting line of the function `(p, q) ↦ q f(p/q)` at a point. -/
private theorem exists_line {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    ∃ c s : ℝ, Q * f (P / Q) = c * Q + s * P ∧ ∀ p q, 0 ≤ p → 0 < q → c * q + s * p ≤ q * f (p / q) := by
  have hx : 0 < P / Q := div_pos hP hQ
  have hxi : P / Q ∈ interior (Set.Ici (0 : ℝ)) := by rw [interior_Ici]; exact hx
  set x := P / Q with hxdef
  set s := derivWithin f (Set.Ioi x) x
  have hline : ∀ y, 0 ≤ y → f x + s * (y - x) ≤ f y := by
    intro y hy
    rcases lt_trichotomy x y with h | h | h
    · have h1 := hf.rightDeriv_le_slope_of_mem_interior hxi hy h
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at h1
      linarith
    · rw [h]; simp
    · have h1 := (hf.slope_le_leftDeriv_of_mem_interior hy hxi h).trans
        (hf.leftDeriv_le_rightDeriv_of_mem_interior hxi)
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at h1
      linarith
  refine ⟨f x - s * x, s, ?_, fun p q hp hq => ?_⟩
  · have : P = x * Q := by rw [hxdef]; field_simp
    rw [this]; ring
  · have h := mul_le_mul_of_nonneg_left (hline (p / q) (by positivity)) hq.le
    have e : q * (f x + s * (p / q - x)) = (f x - s * x) * q + s * p := by field_simp; ring
    rwa [e] at h

/-- The divergence of two bits is nonnegative. -/
private theorem bitDiv_nonneg {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) {p q : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) : 0 ≤ bitDiv f p q := by
  obtain ⟨c, s, h1, h2⟩ := exists_line hf one_pos one_pos
  have h3 := h2 p q hp0.le hq0
  have h4 := h2 (1 - p) (1 - q) (by linarith) (by linarith)
  rw [div_one, hf1] at h1
  unfold bitDiv
  linarith

/-- The two data sets differ in the count of class `a` by a number `d`, which can be negative. -/
private theorem divergence_shift_le {K : ℕ} {σ : ℝ} (hσ : 0 < σ) (n : Fin K → ℝ) (a : Fin K) (d : ℝ) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) {B : ℝ}
    (hB : ∀ t, bitDiv f (normCDF (t + d / σ)) (normCDF t) ≤ B) :
    finDiv f (winProb σ (n + Pi.single a d)) (winProb σ n) ≤ B := by
  obtain _ | m := K
  · exact a.elim0
  set n' := n + Pi.single a d with hn'
  obtain rfl | hm := Nat.eq_zero_or_pos m
  · -- one class: it always wins
    have h1 := sum_winProb le_rfl hσ n
    have h2 := sum_winProb le_rfl hσ n'
    rw [Fin.sum_univ_one] at h1 h2
    rw [finDiv, Fin.sum_univ_one, h1, h2, div_one, hf1, mul_zero]
    exact (bitDiv_nonneg hf hf1 (normCDF_pos _) (normCDF_lt_one _) (normCDF_pos 0) (normCDF_lt_one _)).trans (hB 0)
  -- the supporting lines at the pairs of probabilities
  choose c s h1 h2 using fun j => exists_line hf (winProb_pos hσ n' j) (winProb_pos hσ n j)
  have hothers : (fun i => n' (a.succAbove i)) = fun i => n (a.succAbove i) := by
    ext i; simp [hn']
  have hthr : ∀ j y, thr σ n' a j y = thr σ n a j y + d / σ := by
    intro j y
    have e : n' (a.succAbove j) = n (a.succAbove j) := congrFun hothers j
    rw [thr, thr, e, hn', Pi.add_apply, Pi.single_eq_same]
    ring
  set π := Measure.pi fun _ : Fin m => gaussianReal 0 1
  set W := winSet σ fun i => n (a.succAbove i)
  have hq := winProb_self hm hσ n a
  have hp := winProb_self hm hσ n' a
  have hqj := winProb_other hσ n a
  have hpj := winProb_other hσ n' a
  simp only [hothers, hthr] at hp hpj
  have hi : ∀ j d, IntegrableOn (fun y => normCDF (thr σ n a j y + d)) (W j) π :=
    fun j d => integrable_normCDF_thr σ n a j d _
  have hi0 : ∀ j, IntegrableOn (fun y => normCDF (thr σ n a j y)) (W j) π := fun j => by
    simpa using hi j 0
  calc finDiv f (winProb σ n') (winProb σ n)
      = ∑ j, (c j * winProb σ n j + s j * winProb σ n' j) := by simp only [finDiv, h1]
    _ = ∑ j, ∫ y in W j, ((c a * normCDF (thr σ n a j y) + s a * normCDF (thr σ n a j y + d / σ)) +
          (c (a.succAbove j) * (1 - normCDF (thr σ n a j y)) +
            s (a.succAbove j) * (1 - normCDF (thr σ n a j y + d / σ)))) ∂π := by
        have e : ∀ j, ∫ y in W j, ((c a * normCDF (thr σ n a j y) + s a * normCDF (thr σ n a j y + d / σ)) +
          (c (a.succAbove j) * (1 - normCDF (thr σ n a j y)) +
            s (a.succAbove j) * (1 - normCDF (thr σ n a j y + d / σ)))) ∂π =
            (c a * ∫ y in W j, normCDF (thr σ n a j y) ∂π) +
            (s a * ∫ y in W j, normCDF (thr σ n a j y + d / σ) ∂π) +
            (c (a.succAbove j) * winProb σ n (a.succAbove j) +
              s (a.succAbove j) * winProb σ n' (a.succAbove j)) := by
          intro j
          have g1 := (hi0 j).const_mul (c a)
          have g2 := (hi j (d / σ)).const_mul (s a)
          have g3 : IntegrableOn (fun y => 1 - normCDF (thr σ n a j y)) (W j) π :=
            (integrable_const _).sub (hi0 j)
          have g4 : IntegrableOn (fun y => 1 - normCDF (thr σ n a j y + d / σ)) (W j) π :=
            (integrable_const _).sub (hi j _)
          rw [hqj, hpj, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
            ← integral_const_mul, ← integral_add g1 g2,
            ← integral_add (g3.const_mul _) (g4.const_mul _)]
          exact integral_add (g1.add g2) ((g3.const_mul _).add (g4.const_mul _))
        simp_rw [e]
        have hq' : ∑ j, ∫ y in W j, normCDF (thr σ n a j y) ∂π = winProb σ n a := hq.symm
        have hp' : ∑ j, ∫ y in W j, normCDF (thr σ n a j y + d / σ) ∂π = winProb σ n' a := hp.symm
        rw [Fin.sum_univ_succAbove _ a]
        refine Eq.symm ?_
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hq', hp']
    _ ≤ ∑ j, B * winProb σ (fun i => n (a.succAbove i)) j := by
        refine sum_le_sum fun j _ => ?_
        have hconst : B * winProb σ (fun i => n (a.succAbove i)) j = ∫ _ in W j, B ∂π := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
        rw [hconst]
        have g3 : IntegrableOn (fun y => 1 - normCDF (thr σ n a j y)) (W j) π :=
          (integrable_const _).sub (hi0 j)
        have g4 : IntegrableOn (fun y => 1 - normCDF (thr σ n a j y + d / σ)) (W j) π :=
          (integrable_const _).sub (hi j _)
        refine integral_mono ((((hi0 j).const_mul _).add ((hi j _).const_mul _)).add
          ((g3.const_mul _).add (g4.const_mul _))) (integrable_const _) fun y => ?_
        refine le_trans ?_ (hB (thr σ n a j y))
        exact add_le_add (h2 a _ _ (normCDF_pos _).le (normCDF_pos _))
          (h2 (a.succAbove j) _ _ (by linarith [normCDF_lt_one (thr σ n a j y + d / σ)])
            (by linarith [normCDF_lt_one (thr σ n a j y)]))
    _ = B := by rw [← mul_sum, sum_winProb hm hσ, mul_one]

/-- **One added vote.** The data sets have the counts `n + e_a` and `n`. -/
theorem vote_divergence_le {K : ℕ} {σ : ℝ} (hσ : 0 < σ) (n : Fin K → ℝ) (a : Fin K) {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0) {B : ℝ} (hB : ∀ t, bitDiv f (normCDF (t + 1 / σ)) (normCDF t) ≤ B) :
    finDiv f (winProb σ (n + Pi.single a 1)) (winProb σ n) ≤ B :=
  divergence_shift_le hσ n a 1 hf hf1 hB

/-- **One removed vote.** -/
theorem vote_divergence_le' {K : ℕ} {σ : ℝ} (hσ : 0 < σ) (n : Fin K → ℝ) (a : Fin K) {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0) {B : ℝ} (hB : ∀ t, bitDiv f (normCDF (t + 1 / σ)) (normCDF t) ≤ B) :
    finDiv f (winProb σ n) (winProb σ (n + Pi.single a 1)) ≤ B := by
  have h := divergence_shift_le hσ (n + Pi.single a 1) a (-1) hf hf1 (B := B) fun t => by
    -- the complement of the bit, with the threshold `-t`
    refine le_of_eq_of_le ?_ (hB (-t))
    have e1 : normCDF (-t + 1 / σ) = 1 - normCDF (t + -1 / σ) := by
      rw [← normCDF_neg]; congr 1; ring
    rw [e1, normCDF_neg]
    simp only [bitDiv, sub_sub_cancel]
    exact add_comm _ _
  rwa [add_assoc, ← Pi.single_add, add_neg_cancel, Pi.single_zero, add_zero] at h

/-- The moment of the order `α` for the bit with the threshold `t`. -/
noncomputable def bitMoment (α μ t : ℝ) : ℝ :=
  normCDF (t + μ) ^ α * normCDF t ^ (1 - α) + (1 - normCDF (t + μ)) ^ α * (1 - normCDF t) ^ (1 - α)

/-- The bit moment is never larger than the moment of the Gaussian mechanism. So the supremum over `t` is finite. -/
theorem bitMoment_le_gaussian {α : ℝ} (hα : 1 ≤ α) (μ t : ℝ) : bitMoment α μ t ≤ Real.exp (α * (α - 1) * μ ^ 2 / 2) := by
  have hint : Integrable (fun x => shiftLR μ x ^ α) (gaussianReal 0 1) :=
    (integrable_exp_lin (-μ * α) (-(μ ^ 2 / 2) * α)).congr (ae_of_all _ fun x => by
      simp only [shiftLR]; rw [← Real.exp_mul]; ring_nf)
  have h1 := cell_le hα μ (A := Set.Iic t) (normCDF_pos t)
    (by rw [setIntegral_shiftLR_Iic]; exact normCDF_pos _)
  have h2 := cell_le hα μ (A := Set.Ioi t)
    (by rw [gauss_real_Ioi]; linarith [normCDF_lt_one t])
    (by rw [setIntegral_shiftLR_Ioi]; linarith [normCDF_lt_one (t + μ)])
  rw [setIntegral_shiftLR_Iic] at h1
  rw [setIntegral_shiftLR_Ioi, gauss_real_Ioi] at h2
  have h3 := integral_add_compl (measurableSet_Iic (a := t)) hint
  rw [Set.compl_Iic] at h3
  have h4 : ∫ x, shiftLR μ x ^ α ∂(gaussianReal 0 1) = Real.exp (α * (α - 1) * μ ^ 2 / 2) := by
    rw [show (fun x => shiftLR μ x ^ α) = fun x => Real.exp (-μ * α * x + -(μ ^ 2 / 2) * α) from
      funext fun x => by simp only [shiftLR]; rw [← Real.exp_mul]; ring_nf, integral_exp_lin]
    ring_nf
  unfold bitMoment
  rw [← h4, ← h3]
  exact add_le_add h1 h2

/-- Two counts are adjacent if they differ by one vote. -/
def VoteAdj {K : ℕ} (n n' : Fin K → ℝ) : Prop := ∃ a, n' = n + Pi.single a 1 ∨ n = n' + Pi.single a 1

private theorem ratio_mul {α p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    q * ((p / q) ^ α - 1) = p ^ α * q ^ (1 - α) - q := by
  rw [mul_sub, mul_one, mul_comm, rpow_cell hp hq]

theorem vote_moment_le {K : ℕ} {σ : ℝ} (hσ : 0 < σ) {n n' : Fin K → ℝ} (h : VoteAdj n n') {α B : ℝ} (hα : 1 ≤ α)
    (hB : ∀ t, bitMoment α (1 / σ) t ≤ B) : ∑ j, winProb σ n j ^ α * winProb σ n' j ^ (1 - α) ≤ B := by
  -- the moment is the divergence of `f(x) = x^α - 1`, plus `1`
  have hf : ConvexOn ℝ (Set.Ici 0) fun x : ℝ => x ^ α - 1 :=
    (convexOn_rpow hα).sub (concaveOn_const 1 (convex_Ici 0))
  have hf1 : (fun x : ℝ => x ^ α - 1) 1 = 0 := by simp
  have hbit : ∀ t, bitDiv (fun x : ℝ => x ^ α - 1) (normCDF (t + 1 / σ)) (normCDF t) ≤ B - 1 := by
    intro t
    have h1 := hB t
    simp only [bitDiv]
    rw [ratio_mul (normCDF_pos _) (normCDF_pos _),
      ratio_mul (sub_pos.2 (normCDF_lt_one _)) (sub_pos.2 (normCDF_lt_one _))]
    unfold bitMoment at h1
    linarith
  have hdiv : finDiv (fun x : ℝ => x ^ α - 1) (winProb σ n) (winProb σ n') ≤ B - 1 := by
    obtain ⟨a, rfl | rfl⟩ := h
    · exact vote_divergence_le' hσ n a hf hf1 hbit
    · exact vote_divergence_le hσ n' a hf hf1 hbit
  have hK : 1 ≤ K := by
    obtain ⟨a, -⟩ := h
    exact a.pos
  simp only [finDiv] at hdiv
  simp_rw [fun j => ratio_mul (α := α) (winProb_pos hσ n j) (winProb_pos hσ n' j)] at hdiv
  rw [sum_sub_distrib, sum_winProb hK hσ] at hdiv
  linarith

/-- The law of the winners of `k` adaptive rounds. The counts of a round are a function of the winners before. -/
noncomputable def voteRun {K : ℕ} (σ : ℝ) : ∀ k : ℕ, (∀ i : ℕ, (Fin i → Fin K) → Fin K → ℝ) → (Fin k → Fin K) → ℝ
  | 0, _, _ => 1
  | k + 1, n, y => voteRun σ k n (Fin.init y) * winProb σ (n k (Fin.init y)) (y (Fin.last k))

private theorem voteRun_nonneg {K : ℕ} (σ : ℝ) (n : ∀ i : ℕ, (Fin i → Fin K) → Fin K → ℝ) :
    ∀ (k : ℕ) (y : Fin k → Fin K), 0 ≤ voteRun σ k n y
  | 0, _ => zero_le_one
  | k + 1, _ => mul_nonneg (voteRun_nonneg σ n k _) measureReal_nonneg

/-- **`k` adaptive rounds.** The Rényi divergence of the order `α > 1` is at most `k log B / (α - 1)`. -/
theorem adaptive_vote_moment_le {K : ℕ} {σ : ℝ} (hσ : 0 < σ) {n n' : ∀ i : ℕ, (Fin i → Fin K) → Fin K → ℝ}
    (h : ∀ i y, VoteAdj (n i y) (n' i y)) {α B : ℝ} (hα : 1 ≤ α) (hB : ∀ t, bitMoment α (1 / σ) t ≤ B) (k : ℕ) :
    ∑ y, voteRun σ k n y ^ α * voteRun σ k n' y ^ (1 - α) ≤ B ^ k := by
  induction k with
  | zero => simp [voteRun]
  | succ k ih =>
    -- sum over the last winner first
    rw [← (Fin.snocEquiv fun _ : Fin (k + 1) => Fin K).sum_comp, Fintype.sum_prod_type, sum_comm]
    have e : ∀ (y : Fin k → Fin K) (j : Fin K),
        voteRun σ (k + 1) n (Fin.snocEquiv (fun _ : Fin (k + 1) => Fin K) (j, y)) ^ α *
          voteRun σ (k + 1) n' (Fin.snocEquiv (fun _ : Fin (k + 1) => Fin K) (j, y)) ^ (1 - α) =
        (voteRun σ k n y ^ α * voteRun σ k n' y ^ (1 - α)) *
          (winProb σ (n k y) j ^ α * winProb σ (n' k y) j ^ (1 - α)) := by
      intro y j
      have hinit : Fin.init (Fin.snocEquiv (fun _ : Fin (k + 1) => Fin K) (j, y)) = y := by
        ext i; simp [Fin.init]
      have hlast : Fin.snocEquiv (fun _ : Fin (k + 1) => Fin K) (j, y) (Fin.last k) = j := by simp
      simp only [voteRun]
      rw [hinit, hlast]
      rw [Real.mul_rpow (voteRun_nonneg σ n k y) (winProb_pos hσ _ _).le,
        Real.mul_rpow (voteRun_nonneg σ n' k y) (winProb_pos hσ _ _).le]
      ring
    calc _ = ∑ y : Fin k → Fin K, (voteRun σ k n y ^ α * voteRun σ k n' y ^ (1 - α)) *
          ∑ j, winProb σ (n k y) j ^ α * winProb σ (n' k y) j ^ (1 - α) := by
          refine sum_congr rfl fun y _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun j _ => e y j
      _ ≤ ∑ y : Fin k → Fin K, (voteRun σ k n y ^ α * voteRun σ k n' y ^ (1 - α)) * B := by
          refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (vote_moment_le hσ (h k y) hα hB) ?_
          exact mul_nonneg (Real.rpow_nonneg (voteRun_nonneg σ n k y) _)
            (Real.rpow_nonneg (voteRun_nonneg σ n' k y) _)
      _ ≤ B ^ k * B := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right ih ((add_nonneg (mul_nonneg (Real.rpow_nonneg (normCDF_pos _).le _)
            (Real.rpow_nonneg (normCDF_pos _).le _)) (mul_nonneg (Real.rpow_nonneg (sub_nonneg.2 (normCDF_lt_one _).le) _)
            (Real.rpow_nonneg (sub_nonneg.2 (normCDF_lt_one _).le) _))).trans (hB 0))
      _ = B ^ (k + 1) := (pow_succ B k).symm

/-! ### Sharpness: many classes with the count `0` -/

private theorem exists_normCDF_eq {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : ∃ t, normCDF t = p := by
  obtain ⟨t, ht⟩ := Curve.exists_stdNormalCDF_eq (p := ENNReal.ofReal p) (by simpa using h0)
    (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 h1)
  exact ⟨t, by rw [normCDF_eq, ht, ENNReal.toReal_ofReal h0.le]⟩

/-- The normal tail decreases fast: `P(Z > b + s) ≤ e^{-sb} P(Z > b)`. -/
private theorem tail_shift_le {s : ℝ} (hs : 0 ≤ s) (b : ℝ) :
    1 - normCDF (b + s) ≤ Real.exp (-(s * b)) * (1 - normCDF b) := by
  rw [← setIntegral_shiftLR_Ioi, ← gauss_real_Ioi b, mul_comm, ← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_on (integrable_shiftLR s).integrableOn (integrable_const _) measurableSet_Ioi
    fun x hx => Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left (Set.mem_Ioi.1 hx).le hs
  nlinarith [sq_nonneg s]

/-- The largest of `m` standard normal variables concentrates at a number `b m`. -/
private theorem exists_quantile : ∃ b : ℕ → ℝ,
    (∀ s, 0 < s → Filter.Tendsto (fun m => normCDF (b m + s) ^ m) Filter.atTop (nhds 1)) ∧
    (∀ s, s < 0 → Filter.Tendsto (fun m => normCDF (b m + s) ^ m) Filter.atTop (nhds 0)) := by
  have hex : ∀ m : ℕ, ∃ b, 2 ≤ m → normCDF b = 1 - 1 / m := by
    intro m
    by_cases hm : 2 ≤ m
    · have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
      have h1 : (1 : ℝ) / m < 1 := by rw [div_lt_one (by linarith)]; linarith
      have h2 : (0 : ℝ) < 1 / m := by positivity
      obtain ⟨b, hb⟩ := exists_normCDF_eq (p := 1 - 1 / m) (by linarith) (by linarith)
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose b hb using hex
  have hbtop : Filter.Tendsto b Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.2 fun M => ?_
    have h1 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds (sub_pos.2 (normCDF_lt_one M)))
    filter_upwards [h1, Filter.eventually_ge_atTop 2] with m hm h2
    by_contra hlt
    have := normCDF_mono (not_le.1 hlt).le
    rw [hb m h2] at this
    linarith
  have hexp : ∀ s : ℝ, 0 < s → ∀ c : ℝ, Filter.Tendsto (fun m => s * (b m + c)) Filter.atTop Filter.atTop :=
    fun s hs c => (Filter.tendsto_atTop_add_const_right _ c hbtop).const_mul_atTop hs
  refine ⟨b, fun s hs => ?_, fun s hs => ?_⟩
  · -- `m P(Z > b + s) ≤ e^{-sb}`
    have hlow : Filter.Tendsto (fun m => 1 - Real.exp (-(s * (b m + 0)))) Filter.atTop (nhds 1) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hexp s hs 0)).const_sub 1
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
      (Filter.Eventually.of_forall fun m => pow_le_one₀ (normCDF_pos _).le (normCDF_lt_one _).le)
    filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    have hm0 : (0 : ℝ) < m := by positivity
    have h1 := tail_shift_le hs.le (b m)
    rw [hb m hm, sub_sub_cancel, mul_one_div, le_div_iff₀ hm0] at h1
    have h2 := one_add_mul_le_pow (a := normCDF (b m + s) - 1) (by linarith [normCDF_pos (b m + s)]) m
    rw [add_sub_cancel] at h2
    rw [add_zero]
    linarith
  · -- `m P(Z > b + s) ≥ e^{-s (b + s)}`
    have hup : Filter.Tendsto (fun m => Real.exp (-Real.exp (-s * (b m + s)))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_exp_atTop.comp (hexp (-s) (by linarith) s))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Filter.Eventually.of_forall fun m => pow_nonneg (normCDF_pos _).le _) ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    have hm0 : (0 : ℝ) < m := by positivity
    have h1 := tail_shift_le (by linarith : 0 ≤ -s) (b m + s)
    rw [add_neg_cancel_right, hb m hm, sub_sub_cancel, Real.exp_neg, inv_mul_eq_div,
      div_le_div_iff₀ hm0 (Real.exp_pos _), one_mul] at h1
    calc normCDF (b m + s) ^ m ≤ Real.exp (-(1 - normCDF (b m + s))) ^ m := by
          refine pow_le_pow_left₀ (normCDF_pos _).le ?_ m
          have := Real.add_one_le_exp (-(1 - normCDF (b m + s)))
          linarith
      _ = Real.exp (-((1 - normCDF (b m + s)) * m)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.2 (neg_le_neg h1)

/-- Class `0` has the count `σ u` and the other `m` classes have the count `0`. -/
private theorem winProb_single {σ : ℝ} (hσ : 0 < σ) (m : ℕ) (u : ℝ) :
    winProb σ (Pi.single 0 (σ * u) : Fin (m + 1) → ℝ) 0 = ∫ x, normCDF (u + x) ^ m ∂(gaussianReal 0 1) := by
  have hS : MeasurableSet {p : ℝ × (Fin m → ℝ) | ∀ j, p.2 j < u + p.1} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt (by fun_prop) (by fun_prop)
  have hset : winSet σ (Pi.single 0 (σ * u) : Fin (m + 1) → ℝ) 0 =
      {z | (z 0, fun i => z ((0 : Fin (m + 1)).succAbove i)) ∈ {p : ℝ × (Fin m → ℝ) | ∀ j, p.2 j < u + p.1}} := by
    ext z
    simp only [winSet, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.succ_ne_zero, ne_eq, not_true_eq_false,
      IsEmpty.forall_iff, true_and, not_false_eq_true, forall_const, Pi.single_eq_same, Fin.zero_succAbove,
      Pi.single_eq_of_ne, zero_add]
    refine forall_congr' fun j => ?_
    rw [← mul_add, mul_lt_mul_iff_right₀ hσ]
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussianReal 0 1) 0).measure_preimage
    hS.nullMeasurableSet
  rw [Measure.prod_apply hS] at h
  have hsec : ∀ x : ℝ, (Measure.pi fun _ : Fin m => gaussianReal 0 1)
      (Prod.mk x ⁻¹' {p : ℝ × (Fin m → ℝ) | ∀ j, p.2 j < u + p.1}) = ENNReal.ofReal (normCDF (u + x) ^ m) := by
    intro x
    have e : Prod.mk x ⁻¹' {p : ℝ × (Fin m → ℝ) | ∀ j, p.2 j < u + p.1} =
        Set.pi Set.univ fun _ : Fin m => Set.Iio (u + x) := by
      ext y; simp
    rw [e, Measure.pi_pi, prod_const, card_univ, Fintype.card_fin, ← gauss_real_Iio,
      ENNReal.ofReal_pow measureReal_nonneg, ofReal_measureReal]
  simp_rw [hsec] at h
  rw [winProb_eq, hset, measureReal_def]
  refine (congrArg ENNReal.toReal h).trans ?_
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => pow_nonneg (normCDF_pos _).le _)]
  exact ((continuous_normCDF.comp (continuous_const.add continuous_id)).pow m).aestronglyMeasurable

/-- The probability of class `0` goes to `Φ(t)`. -/
private theorem tendsto_winProb {b : ℕ → ℝ}
    (hb1 : ∀ s, 0 < s → Filter.Tendsto (fun m => normCDF (b m + s) ^ m) Filter.atTop (nhds 1))
    (hb0 : ∀ s, s < 0 → Filter.Tendsto (fun m => normCDF (b m + s) ^ m) Filter.atTop (nhds 0)) (t : ℝ) :
    Filter.Tendsto (fun m => ∫ x, normCDF (b m + t + x) ^ m ∂(gaussianReal 0 1)) Filter.atTop
      (nhds (normCDF t)) := by
  have hlim : normCDF t = ∫ x, (Set.Ioi (-t)).indicator (fun _ => (1 : ℝ)) x ∂(gaussianReal 0 1) := by
    rw [integral_indicator measurableSet_Ioi, setIntegral_const, gauss_real_Ioi, normCDF_neg]
    simp
  rw [hlim]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun m => ?_) (integrable_const _)
    (fun m => ae_of_all _ fun x => ?_) ?_
  · exact ((continuous_normCDF.comp (continuous_const.add continuous_id)).pow m).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (normCDF_pos _).le _)]
    exact pow_le_one₀ (normCDF_pos _).le (normCDF_lt_one _).le
  · have hne : ∀ᵐ x ∂(gaussianReal 0 1), x ≠ -t := by
      rw [ae_iff]; simpa using gauss_singleton (-t)
    filter_upwards [hne] with x hx
    simp_rw [add_assoc]
    rcases lt_or_gt_of_ne hx with h | h
    · rw [Set.indicator_of_notMem (by simpa using h.le)]
      exact hb0 _ (by linarith)
    · rw [Set.indicator_of_mem (by exact h)]
      exact hb1 _ (by linarith)

/-- Data processing: only the event that class `a` wins is released. -/
private theorem moment_two_point {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) {p q : Fin (m + 1) → ℝ} (hp : ∀ j, 0 < p j)
    (hq : ∀ j, 0 < q j) (hp1 : ∑ j, p j = 1) (hq1 : ∑ j, q j = 1) (a : Fin (m + 1)) :
    p a ^ α * q a ^ (1 - α) + (1 - p a) ^ α * (1 - q a) ^ (1 - α) ≤ ∑ j, p j ^ α * q j ^ (1 - α) := by
  have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [Fin.sum_univ_succAbove _ a] at hp1 hq1 ⊢
  have hP : 1 - p a = ∑ j, p (a.succAbove j) := by linarith
  have hQ : 1 - q a = ∑ j, q (a.succAbove j) := by linarith
  have hP0 : 0 < 1 - p a := by rw [hP]; exact sum_pos (fun j _ => hp _) univ_nonempty
  have hQ0 : 0 < 1 - q a := by rw [hQ]; exact sum_pos (fun j _ => hq _) univ_nonempty
  refine add_le_add le_rfl ?_
  refine le_trans (le_of_eq ?_) (sum_le_sum fun j _ =>
    rpow_tangent hα hP0 hQ0 (hp (a.succAbove j)).le (hq (a.succAbove j)))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, ← mul_sum, ← hP, ← hQ,
    div_mul_cancel₀ _ hQ0.ne', sub_self, mul_zero, add_zero, rpow_cell hP0 hQ0]

/-- **The bound is sharp over the number of classes**: for each threshold `t` there are counts for which the moment is almost the
moment of the bit. -/
theorem vote_moment_sharp {σ : ℝ} (hσ : 0 < σ) {α : ℝ} (hα : 1 < α) (t : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (K : ℕ) (n : Fin K → ℝ) (a : Fin K),
      bitMoment α (1 / σ) t - η ≤ ∑ j, winProb σ (n + Pi.single a 1) j ^ α * winProb σ n j ^ (1 - α) := by
  obtain ⟨b, hb1, hb0⟩ := exists_quantile
  have hQ := tendsto_winProb hb1 hb0 t
  have hP := tendsto_winProb hb1 hb0 (t + 1 / σ)
  have hlim := ((hP.rpow_const (p := α) (Or.inl (normCDF_pos _).ne')).mul
    (hQ.rpow_const (p := 1 - α) (Or.inl (normCDF_pos _).ne'))).add
    (((hP.const_sub 1).rpow_const (p := α) (Or.inl (sub_pos.2 (normCDF_lt_one _)).ne')).mul
      ((hQ.const_sub 1).rpow_const (p := 1 - α) (Or.inl (sub_pos.2 (normCDF_lt_one _)).ne')))
  obtain ⟨m, hm, hm1⟩ := ((hlim.eventually (lt_mem_nhds (sub_lt_self _ hη))).and
    (Filter.eventually_ge_atTop 1)).exists
  refine ⟨m + 1, Pi.single 0 (σ * (b m + t)), 0, ?_⟩
  have hadd : (Pi.single 0 (σ * (b m + t)) + Pi.single 0 1 : Fin (m + 1) → ℝ) =
      Pi.single 0 (σ * (b m + (t + 1 / σ))) := by
    rw [← Pi.single_add]; congr 1; field_simp; ring
  rw [hadd]
  refine le_trans ?_ (moment_two_point hm1 hα.le (winProb_pos hσ _) (winProb_pos hσ _)
    (sum_winProb (Nat.le_add_left 1 m) hσ _) (sum_winProb (Nat.le_add_left 1 m) hσ _) 0)
  rw [winProb_single hσ, winProb_single hσ]
  exact hm.le

/-- The information of one bit is at most `2/π` of the full information (known). -/
theorem sq_density_le (t : ℝ) : gaussianPDFReal 0 1 t ^ 2 ≤ 2 / Real.pi * (normCDF t * normCDF (-t)) := by
  -- `Φ(t) = e^{-t²/2} X` and `Φ(-t) = e^{-t²/2} Y` with the integrals `X`, `Y` of `e^{∓tx}` over `x ≤ 0`
  set X := ∫ x in Set.Iic (0 : ℝ), Real.exp (-t * x) ∂(gaussianReal 0 1) with hX
  set Y := ∫ x in Set.Iic (0 : ℝ), Real.exp (t * x) ∂(gaussianReal 0 1) with hY
  have hsplit : ∀ s : ℝ, normCDF s =
      Real.exp (-(s ^ 2 / 2)) * ∫ x in Set.Iic (0 : ℝ), Real.exp (-s * x) ∂(gaussianReal 0 1) := by
    intro s
    have h := setIntegral_shiftLR_Iic s 0
    rw [zero_add] at h
    rw [← h, ← integral_const_mul]
    congr 1
    ext x
    rw [shiftLR, ← Real.exp_add]
    ring_nf
  have h1 : normCDF t = Real.exp (-(t ^ 2 / 2)) * X := hsplit t
  have h2 : normCDF (-t) = Real.exp (-(t ^ 2 / 2)) * Y := by
    rw [hsplit (-t), neg_neg, neg_sq]
  have hXpos : 0 < X := by
    have := normCDF_pos t
    rw [h1] at this
    exact pos_of_mul_pos_right this (Real.exp_pos _).le
  have hhalf : (gaussianReal 0 1).real (Set.Iic (0 : ℝ)) = 1 / 2 := by
    have h := normCDF_neg 0
    rw [neg_zero] at h
    change normCDF 0 = 1 / 2
    linarith
  have hiX : IntegrableOn (fun x => Real.exp (-t * x)) (Set.Iic 0) (gaussianReal 0 1) :=
    (integrable_exp_mul_gaussianReal (-t)).integrableOn
  have hiY : IntegrableOn (fun x => Real.exp (t * x)) (Set.Iic 0) (gaussianReal 0 1) :=
    (integrable_exp_mul_gaussianReal t).integrableOn
  -- Cauchy–Schwarz: the quadratic `c² X - c + Y` is nonnegative
  have hquad : ∀ c : ℝ, 0 ≤ c ^ 2 * X - c + Y := by
    intro c
    have h : 0 ≤ ∫ x in Set.Iic (0 : ℝ),
        (c ^ 2 * Real.exp (-t * x) - 2 * c + Real.exp (t * x)) ∂(gaussianReal 0 1) := by
      refine integral_nonneg fun x => ?_
      have e1 : Real.exp (-t * x) = Real.exp (-t * x / 2) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have e2 : Real.exp (t * x) = Real.exp (t * x / 2) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have e3 : Real.exp (-t * x / 2) * Real.exp (t * x / 2) = 1 := by
        rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
      change 0 ≤ c ^ 2 * Real.exp (-t * x) - 2 * c + Real.exp (t * x)
      rw [e1, e2]
      have h := sq_nonneg (c * Real.exp (-t * x / 2) - Real.exp (t * x / 2))
      have h' : (c * Real.exp (-t * x / 2) - Real.exp (t * x / 2)) ^ 2 =
          c ^ 2 * Real.exp (-t * x / 2) ^ 2
            - 2 * c * (Real.exp (-t * x / 2) * Real.exp (t * x / 2)) + Real.exp (t * x / 2) ^ 2 := by
        ring
      rw [h', e3, mul_one] at h
      exact h
    have hi1 : IntegrableOn (fun x => c ^ 2 * Real.exp (-t * x)) (Set.Iic 0) (gaussianReal 0 1) :=
      hiX.const_mul _
    have hi2 : IntegrableOn (fun x => c ^ 2 * Real.exp (-t * x) - 2 * c) (Set.Iic 0)
      (gaussianReal 0 1) := hi1.sub (integrable_const _)
    rw [integral_add hi2 hiY,
      integral_sub hi1 (integrable_const _), integral_const_mul, setIntegral_const,
      hhalf, smul_eq_mul] at h
    linarith
  have hXY : 1 / 4 ≤ X * Y := by
    have h := mul_nonneg hXpos.le (hquad (1 / (2 * X)))
    have e : X * ((1 / (2 * X)) ^ 2 * X - 1 / (2 * X) + Y) = X * Y - 1 / 4 := by
      field_simp; ring
    linarith
  have hφ : gaussianPDFReal 0 1 t ^ 2 = 1 / (2 * Real.pi) * Real.exp (-(t ^ 2 / 2)) ^ 2 := by
    rw [gaussianPDFReal, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
    simp [neg_div]
  rw [hφ, h1, h2]
  have hE := sq_nonneg (Real.exp (-(t ^ 2 / 2)))
  have hpi := Real.pi_pos
  calc 1 / (2 * Real.pi) * Real.exp (-(t ^ 2 / 2)) ^ 2
      = 2 / Real.pi * Real.exp (-(t ^ 2 / 2)) ^ 2 * (1 / 4) := by field_simp; norm_num
    _ ≤ 2 / Real.pi * Real.exp (-(t ^ 2 / 2)) ^ 2 * (X * Y) := by gcongr
    _ = _ := by ring

end DPLean
