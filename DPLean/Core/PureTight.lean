import DPLean.Core.Subsampling
import DPLean.Core.Discrete

/-!
# Pure DP and sampling: the bounds are exact

This module proves that three upper bounds of the framework are exact.

* **Laplace noise.** A shift by `v` costs exactly `|v| / b` (`laplace_shift_iff`). So the
  Laplace mechanism with a pair that reaches the sensitivity `Δ` is `ε`-DP if and only
  if `Δ / b ≤ ε` (`laplace_mechanism_iff`).
* **Amplification by sampling.** The bound of `Indist.mix_amplify` is an equivalence
  (`mix_amplify_iff`): the pair `R`, `(1 - q) R + q Q` has the amplified parameters if
  and only if the pair `R`, `Q` has the original parameters. So no better amplified
  `δ` is possible for the amplified `ε`.
* **Composition of pure DP.** The sum `ε₁ + ε₂` is reached (`pureDP_composes_tight`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DPLean

/-! ### Laplace noise -/

/-- The Laplace mass of a half-line beyond a shift. -/
private lemma laplace_halfline {b : ℝ} (v : ℝ) {T S : Set ℝ} (hT : MeasurableSet T)
    (hS : MeasurableSet S) (hpre : (fun z => z + v) ⁻¹' S = T)
    (habs : ∀ x ∈ T, |x + v| = |x| + |v|) :
    laplaceMeasure b S = ENNReal.ofReal (Real.exp (-|v| / b)) * laplaceMeasure b T := by
  set f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-|x| / b) / (2 * b)) with hf
  have fm : Measurable f := by fun_prop
  rw [laplaceMeasure, withDensity_apply _ hS, withDensity_apply _ hT]
  have key : ∫⁻ y in S, f y = ∫⁻ x in T, f (x + v) := by
    rw [← lintegral_indicator hS, ← lintegral_indicator hT,
      ← lintegral_add_right_eq_self _ v]
    congr 1; funext x
    subst hpre
    rfl
  rw [key, ← lintegral_const_mul _ fm]
  refine setLIntegral_congr_fun hT (fun x hx => ?_)
  simp only [hf]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, habs x hx, ← mul_div_assoc, ← Real.exp_add]
  congr 3; ring

/-- The Laplace density is positive, so a set of positive Lebesgue measure has positive
Laplace mass. -/
private lemma laplace_pos {b : ℝ} (hb : 0 < b) {T : Set ℝ} (hT : MeasurableSet T)
    (hvol : volume T ≠ 0) : laplaceMeasure b T ≠ 0 := by
  rw [laplaceMeasure, withDensity_apply _ hT, ← pos_iff_ne_zero,
    setLIntegral_pos_iff (by fun_prop)]
  have : Function.support (fun x : ℝ => ENNReal.ofReal (Real.exp (-|x| / b) / (2 * b))) =
      Set.univ := by
    ext x
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le, Set.mem_univ,
      iff_true]
    positivity
  rw [this, Set.univ_inter]
  exact pos_iff_ne_zero.2 hvol

/-- **The Laplace shift bound is exact.** If the shifted pair is `ε`-pure DP close, then
`|v| / b ≤ ε`. -/
theorem laplace_shift_tight {b : ℝ} (hb : 0 < b) (v : ℝ) {ε : ℝ}
    (h : Indist (Curve.pureDP ε) (laplaceMeasure b)
      ((laplaceMeasure b).map fun z => z + v)) :
    |v| / b ≤ ε := by
  have := laplaceMeasure_isProbabilityMeasure hb
  -- a half-line `T` and its shift `S` with `P S = exp (-|v|/b) * P T` and `Q S = P T`
  obtain ⟨T, S, hT, hS, hpre, habs, hvol⟩ : ∃ T S : Set ℝ, MeasurableSet T ∧ MeasurableSet S ∧
      (fun z => z + v) ⁻¹' S = T ∧ (∀ x ∈ T, |x + v| = |x| + |v|) ∧ volume T ≠ 0 := by
    rcases le_total 0 v with hv | hv
    · refine ⟨Set.Ici 0, Set.Ici v, measurableSet_Ici, measurableSet_Ici, ?_, ?_, by simp⟩
      · ext x; simp
      · intro x hx
        simp only [Set.mem_Ici] at hx
        rw [abs_of_nonneg hx, abs_of_nonneg hv, abs_of_nonneg (by linarith)]
    · refine ⟨Set.Iic 0, Set.Iic v, measurableSet_Iic, measurableSet_Iic, ?_, ?_, by simp⟩
      · ext x; simp
      · intro x hx
        simp only [Set.mem_Iic] at hx
        rw [abs_of_nonpos hx, abs_of_nonpos hv, abs_of_nonpos (by linarith)]; ring
  have hS' := h hS
  rw [Measure.map_apply (measurable_add_const v) hS, hpre, laplace_halfline v hT hS hpre habs,
    Curve.pureDP_apply, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add] at hS'
  have hne : laplaceMeasure b T ≠ 0 := laplace_pos hb hT hvol
  have hfin : laplaceMeasure b T ≠ ⊤ := measure_ne_top _ _
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (ε + -|v| / b)) := by
    refine (ENNReal.mul_le_mul_iff_left hne hfin).1 ?_
    rwa [one_mul]
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,
    Real.one_le_exp_iff] at h1
  rw [neg_div] at h1
  linarith

/-- The exact pure DP parameter of a Laplace shift. -/
theorem laplace_shift_iff {b : ℝ} (hb : 0 < b) (v : ℝ) {ε : ℝ} :
    Indist (Curve.pureDP ε) (laplaceMeasure b) ((laplaceMeasure b).map fun z => z + v) ↔
      |v| / b ≤ ε :=
  ⟨laplace_shift_tight hb v,
    fun h => (laplace_shift_indist hb v).mono (Curve.approx_mono h le_rfl)⟩

/-- **A lower bound for the Laplace mechanism from one adjacent pair.** -/
theorem laplace_mechanism_lower {D : Type*} {b : ℝ} (hb : 0 < b) {Adj : D → D → Prop}
    {f : D → ℝ} {x y : D} (hxy : Adj x y) {ε : ℝ}
    (h : DP Adj (Curve.pureDP ε) ((laplaceNoise b hb).mech f)) :
    dist (f x) (f y) / b ≤ ε := by
  -- move the pair back by `f x`: it becomes the Laplace shift by `f y - f x`
  have hm := (h hxy).map (f := fun z => z - f x) (measurable_sub_const _)
  simp only [ShiftNoise.mech, laplaceNoise] at hm
  rw [Measure.map_map (measurable_sub_const _) (measurable_const_add _),
    Measure.map_map (measurable_sub_const _) (measurable_const_add _)] at hm
  have e1 : ((fun z => z - f x) ∘ fun z => f x + z) = id := by funext z; simp
  have e2 : ((fun z => z - f x) ∘ fun z => f y + z) = fun z => z + (f y - f x) := by
    funext z; simp; ring
  rw [e1, e2, Measure.map_id] at hm
  have := laplace_shift_tight hb _ hm
  rwa [Real.dist_eq, abs_sub_comm]

/-- **The best parameter of the Laplace mechanism.** If an adjacent pair reaches the
sensitivity `Δ`, the mechanism is `ε`-pure DP if and only if `Δ / b ≤ ε`. -/
theorem laplace_mechanism_iff {D : Type*} {b : ℝ} (hb : 0 < b) {Adj : D → D → Prop} {Δ : ℝ}
    {f : D → ℝ} (hf : Sens Adj Δ f) (hatt : ∃ x y, Adj x y ∧ dist (f x) (f y) = Δ) {ε : ℝ} :
    DP Adj (Curve.pureDP ε) ((laplaceNoise b hb).mech f) ↔ Δ / b ≤ ε := by
  constructor
  · intro h
    obtain ⟨x, y, hxy, hd⟩ := hatt
    rw [← hd]
    exact laplace_mechanism_lower hb hxy h
  · intro h a a' haa'
    exact (laplace_mechanism hb hf haa').mono (Curve.approx_mono h le_rfl)

/-! ### Amplification by sampling -/

/-- **Amplification by sampling is exact.** For `0 < q ≤ 1`, the pair `R`,
`(1 - q) R + q Q` is `(log (1 + q (e^ε - 1)), q δ)`-close if and only if the pair `R`,
`Q` is `(ε, δ)`-close. The direction from right to left is `Indist.mix_amplify`. -/
theorem mix_amplify_iff {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞}
    {R Q : Measure Ω} [IsFiniteMeasure R] {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    Indist (Curve.approx (Real.log (1 + q * (Real.exp ε - 1))) (ENNReal.ofReal q * δ))
        R (mix (ENNReal.ofReal q) R Q) ↔
      Indist (Curve.approx ε δ) R Q := by
  refine ⟨fun h S hS => ?_, Indist.mix_amplify hε hq0.le hq1⟩
  have hS' := h hS
  simp only [Curve.approx_apply, mix_apply] at hS' ⊢
  have h1 := Real.one_le_exp hε
  -- the amplified factor splits as `(1 - q) + q e^ε`
  have hc : ENNReal.ofReal (Real.exp (Real.log (1 + q * (Real.exp ε - 1))))
      = (1 - ENNReal.ofReal q) + ENNReal.ofReal q * ENNReal.ofReal (Real.exp ε) := by
    rw [Real.exp_log (by nlinarith), ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hq0.le,
      ← ENNReal.ofReal_mul hq0.le, ← ENNReal.ofReal_add (by linarith) (by positivity)]
    congr 1; ring
  rw [hc] at hS'
  have e : ((1 - ENNReal.ofReal q) + ENNReal.ofReal q * ENNReal.ofReal (Real.exp ε)) * R S
      + ENNReal.ofReal q * δ = (1 - ENNReal.ofReal q) * R S
        + ENNReal.ofReal q * (ENNReal.ofReal (Real.exp ε) * R S + δ) := by ring
  rw [e, ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)),
    ENNReal.mul_le_mul_iff_right (by simpa using hq0) ENNReal.ofReal_ne_top] at hS'
  exact hS'

/-! ### Composition of pure DP -/

/-- **Basic composition of pure DP is the best possible.** There are two stages, the
first `ε₁`-pure DP and the second `ε₂`-pure DP, such that the joint outputs are
`ε`-pure DP close only for `ε₁ + ε₂ ≤ ε`. The stages are two randomized responses. -/
theorem pureDP_composes_tight {ε₁ ε₂ : ℝ} (h₁ : 0 ≤ ε₁) (h₂ : 0 ≤ ε₂) :
    ∃ (P Q : Measure Bool) (κ η : Kernel Bool Bool),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ IsMarkovKernel κ ∧ IsMarkovKernel η ∧
      Indist (Curve.pureDP ε₁) P Q ∧ (∀ ω, Indist (Curve.pureDP ε₂) (κ ω) (η ω)) ∧
      ∀ ε : ℝ, Indist (Curve.pureDP ε) (P ⊗ₘ κ) (Q ⊗ₘ η) → ε₁ + ε₂ ≤ ε := by
  refine ⟨rr ε₁ false, rr ε₁ true, Kernel.const Bool (rr ε₂ false),
    Kernel.const Bool (rr ε₂ true), inferInstance, inferInstance, inferInstance, inferInstance,
    rr_indist h₁ _ _, fun ω => by simpa using rr_indist h₂ false true, fun ε h => ?_⟩
  -- the event `{(true, true)}` has the ratio `e^(ε₁ + ε₂)`
  have hS := h (measurableSet_singleton (true, true))
  rw [Measure.compProd_const, Measure.compProd_const, ← Set.singleton_prod_singleton,
    Measure.prod_prod, Measure.prod_prod, Curve.pureDP_apply] at hS
  simp only [rr_singleton, Bool.true_eq_false, ↓reduceIte] at hS
  have e₁ := Real.exp_pos ε₁
  have e₂ := Real.exp_pos ε₂
  have p₁ : 0 < 1 + Real.exp ε₁ := by positivity
  have p₂ : 0 < 1 + Real.exp ε₂ := by positivity
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hS
  have key : Real.exp ε₁ * Real.exp ε₂ ≤ Real.exp ε := by
    have := mul_le_mul_of_nonneg_right hS
      (by positivity : (0:ℝ) ≤ (1 + Real.exp ε₁) * (1 + Real.exp ε₂))
    field_simp at this
    linarith
  rw [← Real.exp_add, Real.exp_le_exp] at key
  exact key

end DPLean
