import DPLean.Literature.ElsUlsRefute

/-!
# Conjecture 1 of Charles et al.: `T` steps, the infimum form

The conjecture (arXiv:2407.07737v1, Section 3) is stated "for all `ε`, `δ`, `T`, `p`, and `K`". The
file `ElsUlsRefute` proves a pointwise counterexample for `T` steps
(`conjecture_one_fails_steps`). This file states the `T`-step noise multipliers and
proves the counterexample in the infimum form.

The `T`-step outputs are the `T`-fold products of the one-step outputs. This is the
composition of the dominating pair with itself `T` times. It is the object of the
accountant of the paper. The product is a statement on the dominating pair; it does not
say that the training process is non-adaptive.

* `ElsDPSteps K T p ε δ s`, `UlsDPSteps T p ε δ s`: `T` steps with noise `s` are
  `(ε, δ)`-DP in both directions.
* `sigmaELSSteps K T p ε δ`, `sigmaULSSteps T p ε δ`: the infimum of the positive noise
  scales that are enough (in `ℝ≥0∞`; it is `⊤` if no noise scale is enough, and `0` if
  every positive noise scale is enough).
* **S1** `sigmaULSSteps_eq_zero`: if `δ ≥ 1 - (1 - p)^T`, then ULS needs no noise.
* **S2** `sigmaELSSteps_pos`: if `δ < 1 - (1 - p)^(K T)`, then ELS needs a positive noise.
* **S3**, **S4** `conjecture_one_literal_false_steps(_at)`: for `K ≥ 2`, `T ≥ 1`,
  `0 < p < 1`, `ε ≥ 0` and `δ = 1 - (1 - p)^T`, the inequality
  `σ_ELS ≤ K σ_ULS` is false.
* **S5** `elsDPSteps_one`, `ulsDPSteps_one`: for `T = 1` the definitions agree with the
  one-step definitions `ElsDP`, `UlsDP`.

Limits. The counterexample has `δ ≥ 1 - (1 - p)^T`. This is the probability that the
user is sampled at least once in `T` steps of ULS, so the ULS noise multiplier is `0`.
For a fixed `T` this `δ` is as small as we want when `p` is small. This file gives no
counterexample to the infimum comparison for `δ < 1 - (1 - p)^T`; the file
`ElsUlsInterior` proves one there.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DPLean.Literature

/-- `T` ELS steps with group size `K`, sampling rate `p` and noise `s` are `(ε, δ)`-DP in
both directions. The outputs are `T`-fold products. -/
def ElsDPSteps (K T : ℕ) (p ε : ℝ) (δ : ℝ≥0∞) (s : ℝ) : Prop :=
  SymIndist (Curve.approx ε δ) (Measure.pi fun _ : Fin T => gaussR 0 s)
    (Measure.pi fun _ : Fin T => elsOut K p s)

/-- `T` ULS steps with sampling rate `p` and noise `s` are `(ε, δ)`-DP in both
directions. The outputs are `T`-fold products. -/
def UlsDPSteps (T : ℕ) (p ε : ℝ) (δ : ℝ≥0∞) (s : ℝ) : Prop :=
  SymIndist (Curve.approx ε δ) (Measure.pi fun _ : Fin T => gaussR 0 s)
    (Measure.pi fun _ : Fin T => ulsOut p s)

/-- The `T`-step ELS noise multiplier: the infimum of the noise scales `s > 0` for which
`T` ELS steps are `(ε, δ)`-DP. -/
noncomputable def sigmaELSSteps (K T : ℕ) (p ε : ℝ) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ s : ℝ, ⨅ _ : 0 < s ∧ ElsDPSteps K T p ε δ s, ENNReal.ofReal s

/-- The `T`-step ULS noise multiplier. -/
noncomputable def sigmaULSSteps (T : ℕ) (p ε : ℝ) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ s : ℝ, ⨅ _ : 0 < s ∧ UlsDPSteps T p ε δ s, ENNReal.ofReal s

/-- **S1. ULS needs no noise when `δ ≥ 1 - (1 - p)^T`.** For `0 ≤ p ≤ 1`, `ε ≥ 0` and
`δ ≥ 1 - (1 - p)^T`: `T` ULS steps are `(ε, δ)`-DP at every noise scale, so the `T`-step
ULS noise multiplier is `0`. -/
theorem sigmaULSSteps_eq_zero (T : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ε : ℝ}
    (hε : 0 ≤ ε) {δ : ℝ≥0∞} (hδ : ENNReal.ofReal (1 - (1 - p) ^ T) ≤ δ) :
    sigmaULSSteps T p ε δ = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun r hr _ => ?_) zero_le
  rw [zero_add]
  have hr' : (0 : ℝ) < r := hr
  calc sigmaULSSteps T p ε δ ≤ ENNReal.ofReal r :=
        iInf₂_le (r : ℝ)
          ⟨hr', (uls_steps_dp T hp0 hp1 hε _).mono (Curve.approx_mono le_rfl hδ)⟩
    _ = r := ENNReal.ofReal_coe_nnreal

/-- **S2. ELS needs a positive noise when `δ < 1 - (1 - p)^(K T)`.** For `0 ≤ p ≤ 1`, any
`ε`, and `δ < 1 - (1 - p)^(K T)`: the `T`-step ELS noise multiplier is positive. (If no
noise scale is enough, the value is `⊤`.) -/
theorem sigmaELSSteps_pos (K T : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ε : ℝ)
    {δ : ℝ≥0∞} (hδ : δ < ENNReal.ofReal (1 - (1 - p) ^ (K * T))) :
    0 < sigmaELSSteps K T p ε δ := by
  obtain ⟨s₀, hs₀, h⟩ := els_steps_not_dp_low_noise K T hp0 hp1 ε hδ
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hs₀) (le_iInf₂ fun s hs => ?_)
  exact ENNReal.ofReal_le_ofReal (not_lt.mp fun hlt => h s hs.1 hlt hs.2.1)

/-- **S3. The literal `T`-step inequality fails.** For `0 ≤ p ≤ 1`, `ε ≥ 0` and
`1 - (1 - p)^T ≤ δ < 1 - (1 - p)^(K T)`: `σ_ELS ≤ K σ_ULS` is false for `T` steps. The
interval for `δ` is not empty if `K ≥ 2`, `T ≥ 1` and `0 < p < 1`. -/
theorem conjecture_one_literal_false_steps (K T : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞} (hδlo : ENNReal.ofReal (1 - (1 - p) ^ T) ≤ δ)
    (hδhi : δ < ENNReal.ofReal (1 - (1 - p) ^ (K * T))) :
    ¬ (sigmaELSSteps K T p ε δ ≤ K * sigmaULSSteps T p ε δ) := by
  rw [sigmaULSSteps_eq_zero T hp0 hp1 hε hδlo, mul_zero, nonpos_iff_eq_zero]
  exact (sigmaELSSteps_pos K T hp0 hp1 ε hδhi).ne'

/-- **S4. The literal `T`-step inequality fails at `δ = 1 - (1 - p)^T`.** For `K ≥ 2`,
`T ≥ 1`, `0 < p < 1` and `ε ≥ 0`. -/
theorem conjecture_one_literal_false_steps_at {K T : ℕ} (hK : 2 ≤ K) (hT : 1 ≤ T) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ¬ (sigmaELSSteps K T p ε (ENNReal.ofReal (1 - (1 - p) ^ T)) ≤
      K * sigmaULSSteps T p ε (ENNReal.ofReal (1 - (1 - p) ^ T))) := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hTK : T < K * T := by nlinarith
  have hlt : (1 - p) ^ (K * T) < (1 - p) ^ T := pow_lt_pow_right_of_lt_one₀ hq0 hq1 hTK
  exact conjecture_one_literal_false_steps K T hp0.le hp1.le hε le_rfl
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith [pow_le_one₀ hq0.le hq1.le (n := T)])).mpr
      (by linarith))

/-- A one-fold product pair satisfies a curve if and only if the pair itself does. The two
pairs are images of each other under the measurable equivalence `(Fin 1 → ℝ) ≃ᵐ ℝ`. -/
private theorem symIndist_pi_one_iff {c : Curve} {P Q : Measure ℝ} [SigmaFinite P]
    [SigmaFinite Q] :
    SymIndist c (Measure.pi fun _ : Fin 1 => P) (Measure.pi fun _ : Fin 1 => Q) ↔
      SymIndist c P Q := by
  have hP : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ)
      (Measure.pi fun _ : Fin 1 => P) P := measurePreserving_funUnique P (Fin 1)
  have hQ : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ)
      (Measure.pi fun _ : Fin 1 => Q) Q := measurePreserving_funUnique Q (Fin 1)
  constructor
  · intro h
    have h' := h.map hP.measurable
    rwa [hP.map_eq, hQ.map_eq] at h'
  · intro h
    have h' := h.map (hP.symm _).measurable
    rwa [(hP.symm _).map_eq, (hQ.symm _).map_eq] at h'

/-- **S5 (a). One step.** For `T = 1` and `0 ≤ p ≤ 1`, the `T`-step ELS statement is the
one-step statement `ElsDP`. -/
theorem elsDPSteps_one (K : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ε : ℝ) (δ : ℝ≥0∞)
    (s : ℝ) : ElsDPSteps K 1 p ε δ s ↔ ElsDP K p ε δ s := by
  have := Refute.elsOut_isProbabilityMeasure K hp0 hp1 s
  exact symIndist_pi_one_iff

/-- **S5 (b). One step.** For `T = 1` and `p ≤ 1`, the `T`-step ULS statement is the
one-step statement `UlsDP`. -/
theorem ulsDPSteps_one {p : ℝ} (hp1 : p ≤ 1) (ε : ℝ) (δ : ℝ≥0∞) (s : ℝ) :
    UlsDPSteps 1 p ε δ s ↔ UlsDP p ε δ s := by
  have : IsProbabilityMeasure (ulsOut p s) :=
    mix_isProbabilityMeasure _ (ENNReal.ofReal_le_one.mpr hp1) _ _
  exact symIndist_pi_one_iff

/-- **S5 (c). One step.** For `T = 1` and `0 ≤ p ≤ 1`, the `T`-step noise multipliers are
the one-step noise multipliers. -/
theorem sigmaSteps_one (K : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ε : ℝ) (δ : ℝ≥0∞) :
    sigmaELSSteps K 1 p ε δ = sigmaELS K p ε δ ∧ sigmaULSSteps 1 p ε δ = sigmaULS p ε δ := by
  simp only [sigmaELSSteps, sigmaELS, sigmaULSSteps, sigmaULS,
    elsDPSteps_one K hp0 hp1, ulsDPSteps_one hp1, and_self]

end DPLean.Literature
