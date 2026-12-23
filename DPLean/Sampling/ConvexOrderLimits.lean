import DPLean.Sampling.ConvexOrder
import DPLean.OneDirection.Probit
import DPLean.Renyi.Basic

/-!
# The convex order of shifts: the link to measures, and a limit of the batch-size result

`mixGauss w v` is the mixture `∑ i, w i • N(v i, 1)`. For an order `α > 1` its Rényi divergence from `N(0, 1)` is
`log (mixMoment w v α) / (α - 1)` (`renyiLE_mixGauss_iff`). So the convex order of the shifts gives an order of the Rényi bounds (`renyiLE_mixGauss_of_convexLE`).

The limit. `stepTV a r` is the total variation distance between `N(0, 1)` and the mixture `(1 - r) N(0, 1) + r N(a, 1)`. This is the
value `δ` at `ε = 0`. With the ratio of noise to sampling rate fixed (`a = 1 / (c q)`), the distance is larger for a larger rate
(`stepTV_lt_of_rate_lt`; the probability meaning needs rates `0 < q ≤ 1`). So "a larger batch is at least as private" holds for
each Rényi order `α > 1` (`stepMoment_le_of_rate_le`) and for the Kullback–Leibler divergence (`stepEntropy_le_of_rate_le` in
`DPLean.Sampling.ConvexOrderKL`), but it does not hold at the point `ε = 0` of the `(ε, δ)` curve of one step.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace DPLean

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The mixture `∑ i, w i • N(v i, 1)` of shifted standard normal laws. -/
noncomputable def mixGauss (w v : ι → ℝ) : Measure ℝ := ∑ i, ENNReal.ofReal (w i) • gaussianReal (v i) 1

theorem isProbabilityMeasure_mixGauss {w v : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    IsProbabilityMeasure (mixGauss w v) := by
  refine ⟨?_⟩
  simp only [mixGauss, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hw i, hw1, ENNReal.ofReal_one]

/-! ### Helper lemmas: the density of the mixture -/

private lemma measurable_stepRatio' (a : ℝ) : Measurable (stepRatio a) := by unfold stepRatio; fun_prop

private lemma stepRatio_nonneg (a z : ℝ) : 0 ≤ stepRatio a z := (Real.exp_pos _).le

private lemma measurable_mixRatio (w v : ι → ℝ) : Measurable (mixRatio w v) := by
  unfold mixRatio
  exact Finset.measurable_fun_sum _ fun i _ => (measurable_stepRatio' (v i)).const_mul _

private lemma mixRatio_nonneg' {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (v : ι → ℝ) (z : ℝ) : 0 ≤ mixRatio w v z :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.exp_pos _).le

/-- The density of `N(a, 1)` with respect to `N(0, 1)` is `stepRatio a`. -/
private lemma gaussianReal_eq_withDensity_stepRatio (a : ℝ) :
    gaussianReal a 1 = (gaussianReal 0 1).withDensity fun z => ENNReal.ofReal (stepRatio a z) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (measurable_stepRatio' a).ennreal_ofReal]
  congr 1
  ext x
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, stepRatio]
  rw [mul_assoc (_)⁻¹, ← Real.exp_add]
  congr 2
  push_cast
  ring

/-- The density of the mixture with respect to `N(0, 1)` is `mixRatio`. -/
private lemma mixGauss_eq_withDensity {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (v : ι → ℝ) :
    mixGauss w v = (gaussianReal 0 1).withDensity fun z => ENNReal.ofReal (mixRatio w v z) := by
  ext s hs
  have e : ∀ z, ENNReal.ofReal (mixRatio w v z)
      = ∑ i, ENNReal.ofReal (w i) * ENNReal.ofReal (stepRatio (v i) z) := fun z => by
    rw [mixRatio, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hw i) (stepRatio_nonneg (v i) z)]
    exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_mul (hw i)
  have hm : ∀ i, Measurable fun z => ENNReal.ofReal (stepRatio (v i) z) := fun i =>
    (measurable_stepRatio' (v i)).ennreal_ofReal
  rw [withDensity_apply _ hs]
  simp only [e]
  rw [lintegral_finsetSum _ fun i _ => (hm i).const_mul _]
  simp only [mixGauss, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_const_mul _ (hm i), gaussianReal_eq_withDensity_stepRatio (v i), withDensity_apply _ hs]

private lemma integrable_stepRatio_rpow' (a s : ℝ) :
    Integrable (fun z => stepRatio a z ^ s) (gaussianReal 0 1) := by
  have h : ∀ z, stepRatio a z ^ s = Real.exp (-(s * a ^ 2 / 2)) * Real.exp (s * a * z) := fun z => by
    rw [stepRatio, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  simp only [h]
  exact (integrable_exp_mul_gaussianReal _).const_mul _

private lemma integrable_stepRatio (a : ℝ) : Integrable (stepRatio a) (gaussianReal 0 1) := by
  simpa using integrable_stepRatio_rpow' a 1

/-- Each `stepRatio` is in `L^α`, so the finite sum `mixRatio` is in `L^α`. -/
private lemma integrable_mixRatio_rpow {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (v : ι → ℝ) {α : ℝ} (hα : 1 < α) :
    Integrable (fun z => mixRatio w v z ^ α) (gaussianReal 0 1) := by
  have hα0 : 0 < α := by linarith
  have hp0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.2 hα0).ne'
  have hstep : ∀ i, MemLp (stepRatio (v i)) (ENNReal.ofReal α) (gaussianReal 0 1) := fun i => by
    rw [← integrable_norm_rpow_iff (measurable_stepRatio' (v i)).aestronglyMeasurable hp0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hα0.le]
    refine (integrable_stepRatio_rpow' (v i) α).congr (ae_of_all _ fun z => ?_)
    simp only [stepRatio, Real.norm_eq_abs, Real.abs_exp]
  have hsum : MemLp (mixRatio w v) (ENNReal.ofReal α) (gaussianReal 0 1) :=
    memLp_finsetSum _ fun i _ => (hstep i).const_mul (w i)
  have h := hsum.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hα0.le] at h
  refine h.congr (ae_of_all _ fun z => ?_)
  simp only [Real.norm_of_nonneg (mixRatio_nonneg' hw v z)]

/-- The Rényi bound for the mixture against the standard normal law is a bound for `mixMoment`. -/
theorem renyiLE_mixGauss_iff {w v : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {α : ℝ} (hα : 1 < α) (ε : ℝ) :
    RenyiLE α ε (mixGauss w v) (gaussianReal 0 1) ↔ mixMoment w v α ≤ Real.exp ((α - 1) * ε) := by
  have hα0 : 0 ≤ α := by linarith
  have h0 : ∀ z, 0 ≤ mixRatio w v z := fun z => mixRatio_nonneg' hw v z
  have hm : Measurable fun z => ENNReal.ofReal (mixRatio w v z) := (measurable_mixRatio w v).ennreal_ofReal
  have hd := mixGauss_eq_withDensity hw v
  have hint : ∫⁻ z, (mixGauss w v).rnDeriv (gaussianReal 0 1) z ^ α ∂(gaussianReal 0 1)
      = ENNReal.ofReal (mixMoment w v α) := by
    rw [mixMoment, ofReal_integral_eq_lintegral_ofReal (integrable_mixRatio_rpow hw v hα)
      (ae_of_all _ fun z => Real.rpow_nonneg (h0 z) α), hd]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_withDensity (gaussianReal 0 1) hm] with z hz
    rw [hz, ENNReal.ofReal_rpow_of_nonneg (h0 z) hα0]
  have hac : mixGauss w v ≪ gaussianReal 0 1 := by
    rw [hd]; exact withDensity_absolutelyContinuous _ _
  rw [RenyiLE, hint, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le]
  exact and_iff_right hac

/-- **Convex order of the shifts gives an order of the Rényi bounds.** -/
theorem renyiLE_mixGauss_of_convexLE {w v : ι → ℝ} {w' v' : κ → ℝ} (hw : ∀ i, 0 ≤ w i) (hw' : ∀ j, 0 ≤ w' j)
    (h : ConvexLE w v w' v') {α : ℝ} (hα : 1 < α) {ε : ℝ} (hR : RenyiLE α ε (mixGauss w' v') (gaussianReal 0 1)) :
    RenyiLE α ε (mixGauss w v) (gaussianReal 0 1) := by
  rw [renyiLE_mixGauss_iff hw' hα] at hR
  rw [renyiLE_mixGauss_iff hw hα]
  exact (mixMoment_le_of_convexLE hw hw' h hα.le).trans hR

/-- The total variation distance between `N(0, 1)` and the mixture `(1 - r) N(0, 1) + r N(a, 1)`. -/
noncomputable def stepTV (a r : ℝ) : ℝ := (∫ z, |(1 - r + r * stepRatio a z) - 1| ∂(gaussianReal 0 1)) / 2

/-! ### Helper lemmas: the total variation distance -/

private lemma setIntegral_stepRatio (a : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ z in s, stepRatio a z ∂(gaussianReal 0 1) = (gaussianReal a 1).real s := by
  rw [measureReal_def, gaussianReal_eq_withDensity_stepRatio a, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_stepRatio a).integrableOn
      (ae_of_all _ fun z => stepRatio_nonneg a z),
    ENNReal.toReal_ofReal (integral_nonneg fun z => stepRatio_nonneg a z)]

/-- `(2 Φ x - 1) / x` is strictly decreasing for `x > 0`, because `2 Φ - 1` is strictly concave on `[0, ∞)` and is `0` at `0`. -/
private lemma two_Phi_sub_one_mul_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    x * (2 * Phi y - 1) < y * (2 * Phi x - 1) := by
  have hy : 0 < y := hx.trans hxy
  have hc : StrictConcaveOn ℝ (Set.Ici 0) Phi := by
    refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) continuous_Phi.continuousOn ?_
    rw [interior_Ici]
    intro s hs t _ hst
    rw [(hasDerivAt_Phi s).deriv, (hasDerivAt_Phi t).deriv, phi_eq, phi_eq]
    have hs0 : (0 : ℝ) < s := hs
    gcongr
  have h0 : Phi 0 = 1 / 2 := by
    have h := Phi_neg 0
    rw [neg_zero] at h; linarith
  have h := hc.2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy.le) hy.ne
    (sub_pos.2 ((div_lt_one hy).2 hxy)) (div_pos hx hy) (sub_add_cancel 1 (x / y))
  simp only [smul_eq_mul, mul_zero, zero_add, h0, div_mul_cancel₀ x hy.ne'] at h
  have h2 := mul_lt_mul_of_pos_left h hy
  have e : y * ((1 - x / y) * (1 / 2) + x / y * Phi y) = (y - x) / 2 + x * Phi y := by field_simp
  rw [e] at h2
  linarith

theorem stepTV_eq {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) : stepTV a r = r * (2 * Phi (a / 2) - 1) := by
  have hi : Integrable (fun z => stepRatio a z - 1) (gaussianReal 0 1) :=
    (integrable_stepRatio a).sub (integrable_const 1)
  -- `|ρ - 1|` is two times the positive part minus `ρ - 1`
  have e : ∀ z, |(1 - r + r * stepRatio a z) - 1|
      = r * (2 * (Set.Ioi (a / 2)).indicator (fun z => stepRatio a z - 1) z - (stepRatio a z - 1)) := fun z => by
    rw [show (1 - r + r * stepRatio a z) - 1 = r * (stepRatio a z - 1) by ring, abs_mul, abs_of_nonneg hr]
    congr 1
    by_cases hz : a / 2 < z
    · have h1 : 1 ≤ stepRatio a z := Real.one_le_exp (by nlinarith)
      rw [Set.indicator_of_mem (Set.mem_Ioi.2 hz), abs_of_nonneg (by linarith)]; ring
    · have h1 : stepRatio a z ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [not_lt.1 hz])
      rw [Set.indicator_of_notMem (by simpa using hz), abs_of_nonpos (by linarith)]; ring
  have h1 : ∫ z, (stepRatio a z - 1) ∂(gaussianReal 0 1) = 0 := by
    have h := setIntegral_stepRatio a MeasurableSet.univ
    rw [setIntegral_univ, probReal_univ] at h
    rw [integral_sub (integrable_stepRatio a) (integrable_const 1), h]; simp
  have h2 : ∫ z in Set.Ioi (a / 2), (stepRatio a z - 1) ∂(gaussianReal 0 1) = 2 * Phi (a / 2) - 1 := by
    rw [integral_sub (integrable_stepRatio a).integrableOn (integrable_const 1),
      setIntegral_stepRatio a measurableSet_Ioi, gaussianReal_real_Ioi a, setIntegral_const, smul_eq_mul, mul_one,
      show (gaussianReal 0 1).real (Set.Ioi (a / 2)) = 1 - Phi (a / 2) by
        have h := gaussianReal_real_Ioi 0 (a / 2)
        rwa [zero_sub, Phi_neg] at h,
      show a - a / 2 = a / 2 by ring]
    ring
  rw [stepTV]
  simp only [e]
  rw [integral_const_mul, integral_sub ((hi.indicator measurableSet_Ioi).const_mul 2) hi, integral_const_mul,
    integral_indicator measurableSet_Ioi, h1, h2]
  ring

/-- **The limit of the batch-size result.** With `a = 1 / (c q)`, the total variation distance of one step is strictly larger for a
larger sampling rate `q`. -/
theorem stepTV_lt_of_rate_lt {c q₁ q₂ : ℝ} (hc : 0 < c) (hq₁ : 0 < q₁) (hq : q₁ < q₂) :
    stepTV (1 / (c * q₁)) q₁ < stepTV (1 / (c * q₂)) q₂ := by
  have hq₂ : 0 < q₂ := hq₁.trans hq
  rw [stepTV_eq (by positivity) hq₁.le, stepTV_eq (by positivity) hq₂.le]
  have hx₂ : 0 < 1 / (c * q₂) / 2 := by positivity
  have hlt : 1 / (c * q₂) / 2 < 1 / (c * q₁) / 2 := by gcongr
  have h := two_Phi_sub_one_mul_lt hx₂ hlt
  have e₁ : 1 / (c * q₁) / 2 = q₂ * (1 / (2 * c * q₁ * q₂)) := by field_simp
  have e₂ : 1 / (c * q₂) / 2 = q₁ * (1 / (2 * c * q₁ * q₂)) := by field_simp
  have hk : 0 < 1 / (2 * c * q₁ * q₂) := by positivity
  refine lt_of_mul_lt_mul_right ?_ hk.le
  calc _ = 1 / (c * q₂) / 2 * (2 * Phi (1 / (c * q₁) / 2) - 1) := by rw [e₂]; ring
    _ < 1 / (c * q₁) / 2 * (2 * Phi (1 / (c * q₂) / 2) - 1) := h
    _ = _ := by rw [e₁]; ring

end DPLean
