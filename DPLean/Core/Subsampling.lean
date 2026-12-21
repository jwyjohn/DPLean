import DPLean.Core.Composition

/-!
# Mixtures and subsampling

Sampling makes the output distribution a mixture. `mix q R P = (1 - q) • R + q • P`
is the output when a unit is sampled with probability `q`: `R` is the output when the
unit is not sampled and `P` the output when it is sampled.

Two cases matter, and they give different results:

* `Indist.mix_amplify`: the unsampled branch `R` is the output for the neighbouring
  data set. This is the classic amplification by subsampling: `ε` shrinks to
  `log (1 + q (e^ε - 1))` and `δ` to `q δ`.
* `Indist.mix_common`: the unsampled branch `R` is the same for both data sets, but
  `R` is not close to the sampled branches. This happens when the protected unit is
  inside a larger sampled unit (a record inside a sampled user). Then only `δ` shrinks
  to `q δ`. The `ε` does not shrink. We call this the *carrier effect*.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace DPLean

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The mixture `(1 - q) • R + q • P`. The sampling rate `q` must be at most 1 (the
subtraction in `ℝ≥0∞` is truncated). The module `Core/Sampling.lean` proves that a real
sampler (independent inclusion of each unit) gives such a mixture. -/
noncomputable def mix (q : ℝ≥0∞) (R P : Measure Ω) : Measure Ω := (1 - q) • R + q • P

theorem mix_apply (q : ℝ≥0∞) (R P : Measure Ω) (S : Set Ω) :
    mix q R P S = (1 - q) * R S + q * P S := by
  simp [mix]

theorem mix_isProbabilityMeasure (q : ℝ≥0∞) (hq : q ≤ 1) (R P : Measure Ω)
    [IsProbabilityMeasure R] [IsProbabilityMeasure P] : IsProbabilityMeasure (mix q R P) := by
  constructor
  rw [mix_apply, measure_univ, measure_univ, mul_one, mul_one]
  exact tsub_add_cancel_of_le hq

/-- Real-number core of `mix_amplify_symm`. Multiply by `a`; the gap is a sum of
nonnegative terms: `A q (a x + d - r) + q (a-1)^2 (1-q) r + q d (a-1)(1-q)`. -/
private lemma real_symm {r x d a q : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d) (ha : 1 ≤ a)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (h : r ≤ a * x + d) :
    r ≤ (1 + q * (a - 1)) * ((1 - q) * r + q * x) + q * d := by
  have hA : 0 ≤ (1 + q * (a - 1)) * q :=
    mul_nonneg (by nlinarith [mul_nonneg hq0 (by linarith : (0:ℝ) ≤ a - 1)]) hq0
  have ha0 : 0 < a := by linarith
  have key : 0 ≤ a * ((1 + q * (a - 1)) * ((1 - q) * r + q * x) + q * d - r) := by
    have e1 : 0 ≤ (1 + q * (a - 1)) * q * (a * x + d - r) := mul_nonneg hA (by linarith)
    have e2 : 0 ≤ q * (a - 1) ^ 2 * (1 - q) * r :=
      mul_nonneg (mul_nonneg (mul_nonneg hq0 (sq_nonneg (a - 1))) (by linarith)) hr
    have e3 : 0 ≤ q * d * ((a - 1) * (1 - q)) :=
      mul_nonneg (mul_nonneg hq0 hd) (mul_nonneg (by linarith) (by linarith))
    nlinarith [e1, e2, e3]
  have := (mul_nonneg_iff_of_pos_left ha0).1 key
  linarith

/-- `exp (log (1 + q (e^ε - 1))) = 1 + q (e^ε - 1)`. -/
private lemma exp_log_amplify {ε : ℝ} (hε : 0 ≤ ε) {q : ℝ} (hq0 : 0 ≤ q) :
    Real.exp (Real.log (1 + q * (Real.exp ε - 1))) = 1 + q * (Real.exp ε - 1) := by
  have h1 : 0 ≤ Real.exp ε - 1 := by linarith [Real.one_le_exp hε]
  exact Real.exp_log (by nlinarith [mul_nonneg hq0 h1])

/-- `1 - ofReal q = ofReal (1 - q)` in `ℝ≥0∞`. -/
private lemma one_sub_ofReal {q : ℝ} (hq0 : 0 ≤ q) :
    (1 : ℝ≥0∞) - ENNReal.ofReal q = ENNReal.ofReal (1 - q) := by
  rw [ENNReal.ofReal_sub _ hq0, ENNReal.ofReal_one]

namespace Indist

/-- **Carrier bound.** The unsampled branch `R` is the same for both data sets.
The sampled branches are `(ε, δ)`-close. Then the mixtures are `(ε, q δ)`-close.
Only `δ` gets the factor `q`. No property of `R` is needed. -/
theorem mix_common {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞} {P Q : Measure Ω}
    (h : Indist (Curve.approx ε δ) P Q) (q : ℝ≥0∞) (R : Measure Ω) :
    Indist (Curve.approx ε (q * δ)) (mix q R P) (mix q R Q) := by
  intro S hS
  have hQ := h hS
  simp only [Curve.approx_apply, mix_apply] at hQ ⊢
  have he : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε)
  calc (1 - q) * R S + q * Q S
      ≤ (1 - q) * R S + q * (ENNReal.ofReal (Real.exp ε) * P S + δ) := by gcongr
    _ ≤ ENNReal.ofReal (Real.exp ε) * ((1 - q) * R S) + q * (ENNReal.ofReal (Real.exp ε) * P S + δ) := by
        gcongr ?_ + _; exact le_mul_of_one_le_left zero_le he
    _ = ENNReal.ofReal (Real.exp ε) * ((1 - q) * R S + q * P S) + q * δ := by ring

/-- **Amplification by subsampling (add direction).** The unsampled branch `R` is the
first distribution itself. If the sampled branch `Q` is `(ε, δ)`-close to `R`, then
the mixture is `(log (1 + q (e^ε - 1)), q δ)`-close to `R`. -/
theorem mix_amplify {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞} {R Q : Measure Ω} {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (h : Indist (Curve.approx ε δ) R Q) :
    Indist (Curve.approx (Real.log (1 + q * (Real.exp ε - 1))) (ENNReal.ofReal q * δ))
      R (mix (ENNReal.ofReal q) R Q) := by
  intro S hS
  have hQ := h hS
  simp only [Curve.approx_apply, mix_apply] at hQ ⊢
  rw [exp_log_amplify hε hq0]
  have hc : (1 - ENNReal.ofReal q) + ENNReal.ofReal q * ENNReal.ofReal (Real.exp ε)
      = ENNReal.ofReal (1 + q * (Real.exp ε - 1)) := by
    have h1 := Real.one_le_exp hε
    rw [one_sub_ofReal hq0, ← ENNReal.ofReal_mul hq0,
      ← ENNReal.ofReal_add (by linarith) (by positivity)]
    congr 1; ring
  calc (1 - ENNReal.ofReal q) * R S + ENNReal.ofReal q * Q S
      ≤ (1 - ENNReal.ofReal q) * R S
          + ENNReal.ofReal q * (ENNReal.ofReal (Real.exp ε) * R S + δ) := by gcongr
    _ = ((1 - ENNReal.ofReal q) + ENNReal.ofReal q * ENNReal.ofReal (Real.exp ε)) * R S
          + ENNReal.ofReal q * δ := by ring
    _ = _ := by rw [hc]

/-- **Amplification by subsampling (remove direction).** If `R` is `(ε, δ)`-bounded by
the sampled branch `Q`, then `R` is `(log (1 + q (e^ε - 1)), q δ)`-bounded by the
mixture. -/
theorem mix_amplify_symm {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞} {R Q : Measure Ω}
    [IsFiniteMeasure R] [IsFiniteMeasure Q] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h : Indist (Curve.approx ε δ) Q R) :
    Indist (Curve.approx (Real.log (1 + q * (Real.exp ε - 1))) (ENNReal.ofReal q * δ))
      (mix (ENNReal.ofReal q) R Q) R := by
  intro S hS
  have hR := h hS
  simp only [Curve.approx_apply, mix_apply] at hR ⊢
  rw [exp_log_amplify hε hq0]
  have h1 := Real.one_le_exp hε
  -- Case `δ = ∞`.
  by_cases hδ : δ = ⊤
  · rcases hq0.eq_or_lt with hq | hq
    · subst hq; simp
    · rw [hδ, ENNReal.mul_top (by simpa using hq)]; simp
  -- Case `δ < ∞`: move to real numbers.
  have eR : R S = ENNReal.ofReal (R S).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have eQ : Q S = ENNReal.ofReal (Q S).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have eD : δ = ENNReal.ofReal δ.toReal := (ENNReal.ofReal_toReal hδ).symm
  rw [eR, eQ, eD] at hR
  rw [eR, eQ, eD, one_sub_ofReal hq0]
  set r := (R S).toReal
  set x := (Q S).toReal
  set d := δ.toReal
  have hr : 0 ≤ r := ENNReal.toReal_nonneg
  have hx : 0 ≤ x := ENNReal.toReal_nonneg
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hA : 0 ≤ 1 + q * (Real.exp ε - 1) := by nlinarith
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hd,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hR
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hq0,
    ← ENNReal.ofReal_add (by nlinarith) (by positivity), ← ENNReal.ofReal_mul hA,
    ← ENNReal.ofReal_mul hq0,
    ← ENNReal.ofReal_add (mul_nonneg hA (by nlinarith)) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (real_symm hr hd h1 hq0 hq1 hR)

end Indist

/-- The amplified `ε` is at most `ε`. -/
theorem log_amplify_le {ε : ℝ} (hε : 0 ≤ ε) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Real.log (1 + q * (Real.exp ε - 1)) ≤ ε := by
  have h1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hpos : 0 < 1 + q * (Real.exp ε - 1) := by nlinarith
  rw [Real.log_le_iff_le_exp hpos]
  nlinarith

/-- The amplified `ε` is at most `q * (e^ε - 1)`. For small `ε` this is about `q ε`. -/
theorem log_amplify_le_mul {ε : ℝ} (hε : 0 ≤ ε) {q : ℝ} (hq0 : 0 ≤ q) :
    Real.log (1 + q * (Real.exp ε - 1)) ≤ q * (Real.exp ε - 1) := by
  have h1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hpos : 0 < 1 + q * (Real.exp ε - 1) := by nlinarith
  have := Real.log_le_sub_one_of_pos hpos
  linarith

end DPLean
