import Mathlib

/-!
# Rényi divergence bounds

For probability measures `P`, `Q` and an order `α > 1`, `RenyiLE α ε P Q` says that the Rényi divergence of order `α` of `P` from
`Q` is at most `ε`. The definition uses the moment `∫ (dP/dQ)^α dQ ≤ e^((α - 1) ε)`, so no value `∞ - ∞` can occur. The definition
does not check that `P` and `Q` are probability measures or that `α > 1`. Each theorem must assume this.
-/

open MeasureTheory
open scoped ENNReal

namespace DPLean

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `D_α (P ‖ Q) ≤ ε`, for probability measures `P`, `Q` and an order `α > 1`. The definition is absolute continuity and a bound
for a moment. -/
def RenyiLE (α ε : ℝ) (P Q : Measure Ω) : Prop :=
  P ≪ Q ∧ ∫⁻ x, P.rnDeriv Q x ^ α ∂Q ≤ ENNReal.ofReal (Real.exp ((α - 1) * ε))

/-- Data processing for one event: `P(S)^α ≤ e^((α - 1) ε) Q(S)^(α - 1)`. -/
theorem RenyiLE.measure_rpow_le {α ε : ℝ} (hα : 1 < α) {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (h : RenyiLE α ε P Q) {S : Set Ω} (hS : MeasurableSet S) :
    P S ^ α ≤ ENNReal.ofReal (Real.exp ((α - 1) * ε)) * Q S ^ (α - 1) := by
  have hα0 : 0 < α := by linarith
  have hinv : 1 / α ≤ 1 := by
    rw [div_le_one hα0]; exact hα.le
  -- Hölder's inequality on `S` with the weights `1 / α` and `1 - 1 / α`
  have hhold := ENNReal.lintegral_mul_norm_pow_le (μ := Q.restrict S)
    (f := fun x => P.rnDeriv Q x ^ α) (g := fun _ => 1)
    ((Measure.measurable_rnDeriv P Q).pow_const α).aemeasurable aemeasurable_const
    (p := 1 / α) (q := 1 - 1 / α) (by positivity) (by linarith) (by ring)
  have hleft : ∫⁻ x in S, (P.rnDeriv Q x ^ α) ^ (1 / α) * (1 : ℝ≥0∞) ^ (1 - 1 / α) ∂Q = P S := by
    rw [← Measure.setLIntegral_rnDeriv h.1 S]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.one_rpow, mul_one, ← ENNReal.rpow_mul, mul_one_div_cancel hα0.ne',
      ENNReal.rpow_one]
  rw [hleft] at hhold
  simp only [lintegral_const, one_mul, Measure.restrict_apply_univ] at hhold
  calc P S ^ α
      ≤ ((∫⁻ x in S, P.rnDeriv Q x ^ α ∂Q) ^ (1 / α) * Q S ^ (1 - 1 / α)) ^ α :=
        ENNReal.rpow_le_rpow hhold hα0.le
    _ = (∫⁻ x in S, P.rnDeriv Q x ^ α ∂Q) * Q S ^ (α - 1) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hα0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hα0.ne', ENNReal.rpow_one, sub_mul, one_div_mul_cancel hα0.ne',
          one_mul]
    _ ≤ _ := by
        gcongr
        exact (setLIntegral_le_lintegral S _).trans h.2

/-- A larger bound. -/
theorem RenyiLE.mono {α ε ε' : ℝ} (hα : 1 < α) (hε : ε ≤ ε') {P Q : Measure Ω} (h : RenyiLE α ε P Q) :
    RenyiLE α ε' P Q := by
  refine ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))⟩
  exact mul_le_mul_of_nonneg_left hε (by linarith)

end DPLean
