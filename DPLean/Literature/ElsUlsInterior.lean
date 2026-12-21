import DPLean.Literature.ElsUlsSteps
import DPLean.Literature.ElsUlsPositive
import DPLean.Literature.ElsUlsInf
import DPLean.Core.ApproxTight

/-!
# Conjecture 1 of Charles et al.: counterexamples with a positive ULS noise multiplier

The low-noise counterexamples of `ElsUlsRefute` and `ElsUlsSteps` use
`δ ≥ 1 - (1 - p)^T`. There
ULS needs no noise at all (`σ_ULS = 0`), because `1 - (1 - p)^T` is the probability that
the user is sampled at least once in `T` ULS steps. This file removes that feature. It
proves counterexamples with `δ < 1 - (1 - p)^T`, where the ULS noise multiplier is
positive and finite.

Write `a_T = 1 - (1 - p)^T`.

* **M0** `symIndist_pi_tv`: if two probability measures are `(0, τ)`-close in both
  directions, then their `T`-fold products are `(0, 1 - (1 - τ)^T)`-close in both
  directions. This is the sharp composition law `approx_composes_sharp` at `ε = 0`.
* **M1** `uls_steps_dp_tv`: `T` ULS steps with noise `σ > 0` are `(ε, δ)`-DP with
  `δ = 1 - (1 - ulsTV p σ)^T`, for every `ε ≥ 0`.
* **M2** `ulsTV_lt`, `steps_delta_lt`: for `T ≥ 1` and `0 < p ≤ 1`, this `δ` is strictly
  below `a_T`.
* **M3**, **M4** `uls_steps_not_dp_low_noise`, `sigmaULSSteps_pos`: for `δ < a_T`, `T` ULS
  steps are not `(ε, δ)`-DP at low noise, so the ULS noise multiplier is positive.
* **M5** `conjecture_one_fails_steps_interior`: for every `K ≥ 2`, `T ≥ 1`, `0 < p < 1`
  and `ε ≥ 0` there is `δ < a_T` such that the ULS noise multiplier is positive and
  finite, and `σ_ELS ≤ K σ_ULS` is false.
* **M6** `conjecture_one_fails_interior`: the case `T = 1`, with the one-step
  definitions: `δ < p`.
* **M7** `conjecture_one_fails_steps_small_delta`: for every `K ≥ 2`, `T ≥ 1`, `ε ≥ 0`
  and `η > 0` there are a sampling rate `0 < p < 1` and `δ < η` with the same failure.
  So the value of `δ` can be as small as we want, if the sampling rate is small enough.

The idea of M5. Take `s₀` such that `T` ELS steps with noise below `s₀` are not
`(ε, a_T)`-DP (`els_steps_not_dp_low_noise`; this works because `a_T < a_{K T}`). Put
`σ = s₀ / (2 K)` and `δ = 1 - (1 - ulsTV p σ)^T < a_T`. ULS with noise `σ` is
`(ε, δ)`-DP, so `σ_ULS ≤ σ`. ELS with noise below `s₀ = 2 K σ` is not `(ε, δ)`-DP, so
`σ_ELS ≥ 2 K σ > K σ ≥ K σ_ULS`.

Part N adds the side conditions that a reader can ask for: `δ > 0`, and both noise
multipliers positive and finite.

* **N1** `sigmaELSSteps_lt_top`: for `δ > 0` the ELS noise multiplier is finite.
* **N2** `conjecture_one_fails_steps_nondegenerate`: M5 with `0 < δ` and with both
  multipliers positive and finite.
* **N3** `conjecture_one_inf_fails_nondegenerate`: one step, `K = 2`, a fixed sampling
  rate `0 < p < 1`: for every `η > 0` there are `ε > 0` and `0 < δ < η` such that both
  multipliers are positive and finite and `σ_ELS ≤ 2 σ_ULS` is false. This joins J3 of
  `ElsUlsInf` with M4.
* **N4** `conjecture_one_fails_steps_small_delta_nondegenerate`: M7 with the same side
  conditions.

Limits. M3 and M4 hold for every `δ < a_T`. In the counterexamples M5 to M7,
`δ = 1 - (1 - ulsTV p σ)^T` for a small noise `σ`; the theorems give no lower bound on the
gap `a_T - δ`. For a prescribed `δ` far below `a_T` at a fixed sampling rate and `T ≥ 2`,
the comparison of the two multipliers is open. (`a_T` is the probability that ULS ever
samples the user; in practice `δ` is much smaller than `p`.)
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DPLean.Literature

/-- One direction of `symIndist_pi_tv`, by induction on `T` with the sharp composition
law. -/
private theorem indist_pi_tv {P Q : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {τ : ℝ≥0∞} (h : Indist (Curve.approx 0 τ) P Q) : ∀ T : ℕ,
    Indist (Curve.approx 0 (1 - (1 - τ) ^ T)) (Measure.pi fun _ : Fin T => P)
      (Measure.pi fun _ : Fin T => Q)
  | 0 => by
    rw [pow_zero, tsub_self, Curve.approx_zero_zero, Measure.pi_of_empty,
      Measure.pi_of_empty]
    exact Indist.refl _
  | T + 1 => by
    have ih := indist_pi_tv h T
    have hP := MeasurePreserving.symm _
      (measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) => P) 0)
    have hQ := MeasurePreserving.symm _
      (measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) => Q) 0)
    have hc := (approx_composes_sharp.{0, 0} 0 0 τ (1 - (1 - τ) ^ T)).comp P Q
      (Kernel.const ℝ (Measure.pi fun _ : Fin T => P))
      (Kernel.const ℝ (Measure.pi fun _ : Fin T => Q)) h
      (fun ω => by simpa only [Kernel.const_apply] using ih)
    rw [Measure.compProd_const, Measure.compProd_const, add_zero,
      ENNReal.sub_sub_cancel ENNReal.one_ne_top (pow_le_one₀ zero_le tsub_le_self),
      ← pow_succ'] at hc
    rw [← hP.map_eq, ← hQ.map_eq]
    exact hc.map (MeasurableEquiv.measurable _)

/-- **M0. Products at `ε = 0`.** If two probability measures on `ℝ` are `(0, τ)`-close in
both directions, then their `T`-fold products are `(0, 1 - (1 - τ)^T)`-close in both
directions. -/
theorem symIndist_pi_tv {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {τ : ℝ≥0∞} (h : SymIndist (Curve.approx 0 τ) P Q) (T : ℕ) :
    SymIndist (Curve.approx 0 (1 - (1 - τ) ^ T)) (Measure.pi fun _ : Fin T => P)
      (Measure.pi fun _ : Fin T => Q) := by
  exact ⟨indist_pi_tv h.1 T, indist_pi_tv h.2 T⟩

/-- **M1. `T` ULS steps through the total variation.** For `0 ≤ p ≤ 1`, `σ > 0` and
`ε ≥ 0`, `T` ULS steps with noise `σ` are `(ε, 1 - (1 - ulsTV p σ)^T)`-DP in both
directions. -/
theorem uls_steps_dp_tv (T : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {σ : ℝ} (hσ : 0 < σ)
    {ε : ℝ} (hε : 0 ≤ ε) : UlsDPSteps T p ε (1 - (1 - ulsTV p σ) ^ T) σ := by
  have : IsProbabilityMeasure (ulsOut p σ) :=
    mix_isProbabilityMeasure _ (ENNReal.ofReal_le_one.mpr hp1) _ _
  exact (symIndist_pi_tv (uls_dp_tv hp0 hp1 hσ) T).mono (Curve.approx_mono hε le_rfl)

/-- **M2 (a).** For `p > 0`, the value `ulsTV p σ` is strictly below `p`, for every real
`σ`. (For `σ > 0` and `0 < p ≤ 1` it is the total variation distance of the ULS pair.) -/
theorem ulsTV_lt {p : ℝ} (hp0 : 0 < p) (σ : ℝ) :
    ulsTV p σ < ENNReal.ofReal p := by
  have hp : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have h1 : Curve.stdNormalCDF (1 / (2 * σ)) - Curve.stdNormalCDF (-(1 / (2 * σ))) < 1 :=
    tsub_le_self.trans_lt (Curve.stdNormalCDF_lt_one _)
  calc ulsTV p σ < ENNReal.ofReal p * 1 :=
        (ENNReal.mul_lt_mul_iff_right hp ENNReal.ofReal_ne_top).mpr h1
    _ = ENNReal.ofReal p := mul_one _

/-- The map `x ↦ 1 - x` is strictly decreasing on `[0, 1]` in `ℝ≥0∞`. -/
private theorem one_sub_lt_one_sub {a b : ℝ≥0∞} (hab : a < b) (hb : b ≤ 1) :
    1 - b < 1 - a := by
  refine not_le.mp fun hle => absurd hab (not_lt.mpr ?_)
  have h := tsub_le_tsub_left hle 1
  rwa [ENNReal.sub_sub_cancel ENNReal.one_ne_top hb,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top (hab.le.trans hb)] at h

/-- **M2 (b).** For `T ≥ 1` and `0 < p ≤ 1`, the `T`-step value
`1 - (1 - ulsTV p σ)^T` is strictly below `1 - (1 - p)^T`, for every real `σ`. -/
theorem steps_delta_lt {T : ℕ} (hT : 1 ≤ T) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (σ : ℝ) :
    1 - (1 - ulsTV p σ) ^ T < ENNReal.ofReal (1 - (1 - p) ^ T) := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have h1 : 1 - ENNReal.ofReal p < 1 - ulsTV p σ :=
    one_sub_lt_one_sub (ulsTV_lt hp0 σ) (ENNReal.ofReal_le_one.mpr hp1)
  have h2 : (1 - ENNReal.ofReal p) ^ T < (1 - ulsTV p σ) ^ T :=
    ENNReal.pow_lt_pow_left (by omega) h1
  have e : 1 - (1 - ENNReal.ofReal p) ^ T = ENNReal.ofReal (1 - (1 - p) ^ T) := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow hq0,
      ENNReal.ofReal_sub _ hp0.le, ENNReal.ofReal_one]
  rw [← e]
  exact one_sub_lt_one_sub h2 (pow_le_one₀ zero_le tsub_le_self)

/-- **M3. `T` ULS steps at low noise.** Let `0 ≤ p ≤ 1`, let `ε` be any real number, and
let `δ < 1 - (1 - p)^T`. Then there is `s₀ > 0` such that for every `0 < s < s₀`, `T` ULS
steps with noise `s` are not `(ε, δ)`-DP. -/
theorem uls_steps_not_dp_low_noise (T : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ε : ℝ)
    {δ : ℝ≥0∞} (hδ : δ < ENNReal.ofReal (1 - (1 - p) ^ T)) :
    ∃ s₀ > 0, ∀ s, 0 < s → s < s₀ → ¬ UlsDPSteps T p ε δ s := by
  -- ULS is ELS with group size `1`
  obtain ⟨s₀, hs₀, h⟩ := els_steps_not_dp_low_noise 1 T hp0 hp1 ε (δ := δ) (by rwa [one_mul])
  refine ⟨s₀, hs₀, fun s hs hlt hdp => h s hs hlt ?_⟩
  rw [elsOut_one hp0]
  exact hdp.1

/-- **M4. ULS needs a positive noise when `δ < 1 - (1 - p)^T`.** -/
theorem sigmaULSSteps_pos (T : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ε : ℝ)
    {δ : ℝ≥0∞} (hδ : δ < ENNReal.ofReal (1 - (1 - p) ^ T)) :
    0 < sigmaULSSteps T p ε δ := by
  obtain ⟨s₀, hs₀, h⟩ := uls_steps_not_dp_low_noise T hp0 hp1 ε hδ
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hs₀) (le_iInf₂ fun s hs => ?_)
  exact ENNReal.ofReal_le_ofReal (not_lt.mp fun hlt => h s hs.1 hlt hs.2)

/-- The construction of M5 with its witness. There is a noise scale `σ > 0` such that
`δ = 1 - (1 - ulsTV p σ)^T` has the properties of M5. -/
private theorem exists_interior_witness {K T : ℕ} (hK : 2 ≤ K) (hT : 1 ≤ T) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ δ : ℝ≥0∞, δ = 1 - (1 - ulsTV p σ) ^ T ∧
      δ < ENNReal.ofReal (1 - (1 - p) ^ T) ∧
      0 < sigmaULSSteps T p ε δ ∧ sigmaULSSteps T p ε δ < ⊤ ∧
      ¬ (sigmaELSSteps K T p ε δ ≤ K * sigmaULSSteps T p ε δ) := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hTK : T < K * T := by nlinarith
  have hpow : (1 - p) ^ (K * T) < (1 - p) ^ T := pow_lt_pow_right_of_lt_one₀ hq0 hq1 hTK
  have ha : ENNReal.ofReal (1 - (1 - p) ^ T) < ENNReal.ofReal (1 - (1 - p) ^ (K * T)) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith [pow_le_one₀ hq0.le hq1.le (n := T)])).mpr
      (by linarith)
  -- below the noise `s₀`, ELS fails at `a_T`
  obtain ⟨s₀, hs₀, hfail⟩ := els_steps_not_dp_low_noise K T hp0.le hp1.le ε ha
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hσ : 0 < s₀ / (2 * K) := by positivity
  have hδ := steps_delta_lt hT hp0 hp1.le (s₀ / (2 * K))
  -- ULS is fine with noise `σ = s₀ / (2 K)`
  have hU : sigmaULSSteps T p ε (1 - (1 - ulsTV p (s₀ / (2 * K))) ^ T) ≤
      ENNReal.ofReal (s₀ / (2 * K)) :=
    iInf₂_le (s₀ / (2 * K)) ⟨hσ, uls_steps_dp_tv T hp0.le hp1.le hσ hε⟩
  -- ELS needs noise at least `s₀ = 2 K σ`
  have hE : ENNReal.ofReal s₀ ≤
      sigmaELSSteps K T p ε (1 - (1 - ulsTV p (s₀ / (2 * K))) ^ T) := by
    refine le_iInf₂ fun s hs => ENNReal.ofReal_le_ofReal (not_lt.mp fun hlt => ?_)
    exact hfail s hs.1 hlt (hs.2.1.mono (Curve.approx_mono le_rfl hδ.le))
  refine ⟨_, hσ, _, rfl, hδ, sigmaULSSteps_pos T hp0.le hp1.le ε hδ,
    hU.trans_lt ENNReal.ofReal_lt_top, fun hle => ?_⟩
  have e : (K : ℝ≥0∞) * ENNReal.ofReal (s₀ / (2 * K)) = ENNReal.ofReal (s₀ / 2) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hK0.le]
    congr 1
    field_simp
  have hlt : ENNReal.ofReal (s₀ / 2) < ENNReal.ofReal s₀ :=
    (ENNReal.ofReal_lt_ofReal_iff hs₀).mpr (half_lt_self hs₀)
  have h1 : ENNReal.ofReal s₀ ≤ ENNReal.ofReal (s₀ / 2) := by
    rw [← e]
    exact hE.trans (hle.trans (by gcongr))
  exact absurd h1 (not_le.mpr hlt)

/-- **M5. The `T`-step inequality fails with a positive ULS noise multiplier.** For
`K ≥ 2`, `T ≥ 1`, `0 < p < 1` and `ε ≥ 0` there is `δ < 1 - (1 - p)^T` such that the
`T`-step ULS noise multiplier is positive and finite, and `σ_ELS ≤ K σ_ULS` is false. -/
theorem conjecture_one_fails_steps_interior {K T : ℕ} (hK : 2 ≤ K) (hT : 1 ≤ T) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ δ : ℝ≥0∞, δ < ENNReal.ofReal (1 - (1 - p) ^ T) ∧
      0 < sigmaULSSteps T p ε δ ∧ sigmaULSSteps T p ε δ < ⊤ ∧
      ¬ (sigmaELSSteps K T p ε δ ≤ K * sigmaULSSteps T p ε δ) := by
  obtain ⟨_, _, δ, _, h⟩ := exists_interior_witness hK hT hp0 hp1 hε
  exact ⟨δ, h⟩

/-- **M6. One step, with a positive ULS noise multiplier.** For `K ≥ 2`, `0 < p < 1` and
`ε ≥ 0` there is `δ < p` such that the one-step ULS noise multiplier is positive and
finite, and `σ_ELS(ε, δ) ≤ K σ_ULS(ε, δ)` is false. -/
theorem conjecture_one_fails_interior {K : ℕ} (hK : 2 ≤ K) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ δ : ℝ≥0∞, δ < ENNReal.ofReal p ∧ 0 < sigmaULS p ε δ ∧ sigmaULS p ε δ < ⊤ ∧
      ¬ (sigmaELS K p ε δ ≤ K * sigmaULS p ε δ) := by
  obtain ⟨δ, h1, h2, h3, h4⟩ := conjecture_one_fails_steps_interior hK le_rfl hp0 hp1 hε
  obtain ⟨eE, eU⟩ := sigmaSteps_one K hp0.le hp1.le ε δ
  rw [pow_one, sub_sub_cancel] at h1
  rw [eU] at h2 h3
  rw [eE, eU] at h4
  exact ⟨δ, h1, h2, h3, h4⟩

/-- For every `η > 0` there is a sampling rate `0 < p < 1` with `1 - (1 - p)^T < η`. -/
private theorem exists_rate_lt (T : ℕ) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ ENNReal.ofReal (1 - (1 - p) ^ T) < η := by
  -- `1 - (1 - p)^T` tends to `0` when `p` tends to `0`
  have hT0 : Tendsto (fun p : ℝ => ENNReal.ofReal (1 - (1 - p) ^ T)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun p : ℝ => ENNReal.ofReal (1 - (1 - p) ^ T) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have h0 := hc.tendsto 0
    simp only [sub_zero, one_pow, sub_self, ENNReal.ofReal_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hI : ∀ᶠ p : ℝ in 𝓝[>] 0, p ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨p, hpη, hp0, hp1⟩ := ((hT0.eventually_lt_const hη).and hI).exists
  exact ⟨p, hp0, hp1, hpη⟩

/-- **M7. Small `δ` at a small sampling rate.** For `K ≥ 2`, `T ≥ 1`, `ε ≥ 0` and every
`η > 0` there are a sampling rate `0 < p < 1` and `δ < η` such that the `T`-step ULS
noise multiplier is positive and finite, and `σ_ELS ≤ K σ_ULS` is false. -/
theorem conjecture_one_fails_steps_small_delta {K T : ℕ} (hK : 2 ≤ K) (hT : 1 ≤ T) {ε : ℝ}
    (hε : 0 ≤ ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ ∃ δ : ℝ≥0∞, δ < η ∧ 0 < sigmaULSSteps T p ε δ ∧
      sigmaULSSteps T p ε δ < ⊤ ∧
      ¬ (sigmaELSSteps K T p ε δ ≤ K * sigmaULSSteps T p ε δ) := by
  obtain ⟨p, hp0, hp1, hpη⟩ := exists_rate_lt T hη
  obtain ⟨δ, h1, h2⟩ := conjecture_one_fails_steps_interior hK hT hp0 hp1 hε
  exact ⟨p, hp0, hp1, δ, h1.trans hpη, h2⟩

/-! ### Part N. Both noise multipliers are positive and finite -/

/-- **One ELS step through the total variation.** For `K ≥ 1`, `0 ≤ p ≤ 1` and `s > 0`, one
ELS step with noise `K s` is `(0, ulsTV 1 s)`-DP in both directions. After division by `K`
the ELS output is a mixture of `N(j / K, s²)` with `0 ≤ j / K ≤ 1`, and each part is within
total variation `ulsTV 1 s` of `N(0, s²)`. -/
private theorem els_dp_tv {K : ℕ} (hK : 1 ≤ K) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {s : ℝ}
    (hs : 0 < s) : ElsDP K p 0 (ulsTV 1 s) (K * s) := by
  have hK0 : (0 : ℝ) < K := by positivity
  -- the mixture weights have sum `1`
  have hw : ∑ j ∈ Finset.range (K + 1), ENNReal.ofReal (binomW K p j) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => binomW_nonneg K hp0 hp1 j), sum_binomW,
      ENNReal.ofReal_one]
  have hgauss (x : ℝ) : Paper.gaussOut s hs x = gaussR x s := by
    simp only [Paper.gaussOut, ShiftNoise.mech, ShiftNoise.ofGDP, id]
    rw [Paper.isoGaussian_real, gaussianReal_map_const_add, zero_add]
  have htv : deltaGauss 0 (1 / s) = ulsTV 1 s := by
    simp only [deltaGauss, ulsTV, neg_zero, zero_div, zero_add, zero_sub, Real.exp_zero,
      ENNReal.ofReal_one, one_mul]
    rw [div_div, mul_comm s 2]
  -- each part of the mixture is close to `N(0, s²)`
  have hj : ∀ j ∈ Finset.range (K + 1),
      SymIndist (Curve.approx 0 (ulsTV 1 s)) (gaussR 0 s) (gaussR (j / (K : ℝ)) s) := by
    intro j hj
    have hle : (j : ℝ) ≤ K := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hdist : dist (0 : ℝ) (j / (K : ℝ)) ≤ 1 := by
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ hK0,
        one_mul]
      exact hle
    rw [← htv, ← hgauss, ← hgauss]
    exact ⟨Paper.gaussOut_indist hs one_pos hdist le_rfl,
      Paper.gaussOut_indist hs one_pos (by rwa [dist_comm]) le_rfl⟩
  constructor
  · refine (indist_els_scale_iff hK _ _ _).mpr fun S hS => ?_
    simp only [elsScaled, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    refine (Finset.sum_le_sum fun j h => mul_le_mul_right ((hj j h).1 hS) _).trans ?_
    rw [← Finset.sum_mul, hw, one_mul]
  · refine (indist_els_scale_iff' hK _ _ _).mpr fun S hS => ?_
    have hu := Finset.sum_le_sum fun j h =>
      mul_le_mul_right ((hj j h).2 hS) (ENNReal.ofReal (binomW K p j))
    simp only [Curve.approx_apply, Real.exp_zero, ENNReal.ofReal_one, one_mul, mul_add,
      Finset.sum_add_distrib, ← Finset.sum_mul, hw] at hu
    simpa only [Curve.approx_apply, Real.exp_zero, ENNReal.ofReal_one, one_mul, elsScaled,
      Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul] using hu

/-- **N1. ELS needs only a finite noise when `δ > 0`.** For `K ≥ 1`, `0 ≤ p ≤ 1`, `ε ≥ 0`
and `δ > 0`, some positive noise scale makes `T` ELS steps `(ε, δ)`-DP in both
directions. So the `T`-step ELS noise multiplier is finite. -/
theorem sigmaELSSteps_lt_top {K : ℕ} (hK : 1 ≤ K) (T : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    sigmaELSSteps K T p ε δ < ⊤ := by
  have hlim : Tendsto (fun s : ℝ => 1 - (1 - ulsTV 1 s) ^ T) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.sub tendsto_const_nhds (tendsto_ulsTV_atTop 1)
      (Or.inl ENNReal.one_ne_top)
    have h2 := ENNReal.Tendsto.sub tendsto_const_nhds (ENNReal.Tendsto.pow (n := T) h1)
      (Or.inl ENNReal.one_ne_top)
    simpa using h2
  obtain ⟨s, hsδ, hs⟩ :=
    ((hlim.eventually_lt_const hδ).and (eventually_gt_atTop 0)).exists
  have hK0 : (0 : ℝ) < K := by positivity
  have := elsOut_isProbabilityMeasure K hp0 hp1 (K * s)
  have hdp : ElsDPSteps K T p ε δ (K * s) :=
    (symIndist_pi_tv (els_dp_tv hK hp0 hp1 hs) T).mono (Curve.approx_mono hε hsδ.le)
  exact (iInf₂_le (K * s) ⟨mul_pos hK0 hs, hdp⟩).trans_lt ENNReal.ofReal_lt_top

/-- For `T ≥ 1`, `p > 0` and `σ > 0`, the value `1 - (1 - ulsTV p σ)^T` is positive. -/
private theorem steps_delta_pos {T : ℕ} (hT : 1 ≤ T) {p : ℝ} (hp0 : 0 < p) {σ : ℝ}
    (hσ : 0 < σ) : 0 < 1 - (1 - ulsTV p σ) ^ T := by
  have hτ : 0 < ulsTV p σ := by
    have hpos : 0 < 1 / (2 * σ) := by positivity
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hp0).ne'
      (tsub_pos_of_lt (Curve.stdNormalCDF_strictMono (by linarith))).ne'
  have hlt : 1 - ulsTV p σ < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hτ.ne'
  exact tsub_pos_of_lt (pow_lt_one₀ zero_le hlt (by omega))

/-- **N2. M5 with all side conditions.** For `K ≥ 2`, `T ≥ 1`, `0 < p < 1` and `ε ≥ 0`
there is `δ` with `0 < δ < 1 - (1 - p)^T` such that both `T`-step noise multipliers are
positive and finite, and `σ_ELS ≤ K σ_ULS` is false. -/
theorem conjecture_one_fails_steps_nondegenerate {K T : ℕ} (hK : 2 ≤ K) (hT : 1 ≤ T)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ δ < ENNReal.ofReal (1 - (1 - p) ^ T) ∧
      0 < sigmaULSSteps T p ε δ ∧ sigmaULSSteps T p ε δ < ⊤ ∧
      0 < sigmaELSSteps K T p ε δ ∧ sigmaELSSteps K T p ε δ < ⊤ ∧
      ¬ (sigmaELSSteps K T p ε δ ≤ K * sigmaULSSteps T p ε δ) := by
  obtain ⟨σ, hσ, δ, hδeq, hδlt, hU0, hUtop, hfail⟩ :=
    exists_interior_witness hK hT hp0 hp1 hε
  have hδ0 : 0 < δ := hδeq ▸ steps_delta_pos hT hp0 hσ
  refine ⟨δ, hδ0, hδlt, hU0, hUtop, ?_,
    sigmaELSSteps_lt_top (by omega) T hp0.le hp1.le hε hδ0, hfail⟩
  exact pos_iff_ne_zero.mpr fun h0 => hfail (h0 ▸ zero_le)

/-- **N3. One step, `K = 2`, a fixed sampling rate, small `δ`, positive `ε`.** For
`0 < p < 1` and every `η > 0` there are `ε > 0` and `δ` with `0 < δ < η` and `δ < p` such
that both one-step noise multipliers are positive and finite, and
`σ_ELS(ε, δ) ≤ 2 σ_ULS(ε, δ)` is false. -/
theorem conjecture_one_inf_fails_nondegenerate {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ≥0∞, 0 < δ ∧ δ < η ∧ δ < ENNReal.ofReal p ∧
      0 < sigmaULS p ε δ ∧ sigmaULS p ε δ < ⊤ ∧
      0 < sigmaELS 2 p ε δ ∧ sigmaELS 2 p ε δ < ⊤ ∧
      ¬ (sigmaELS 2 p ε δ ≤ 2 * sigmaULS p ε δ) := by
  obtain ⟨ε, hε, δ, hδ0, hδ, hfail⟩ := conjecture_one_inf_fails_pos_eps_small_delta hp0 hp1
    (lt_min hη (ENNReal.ofReal_pos.mpr hp0))
  have hδp : δ < ENNReal.ofReal p := hδ.trans_le (min_le_right _ _)
  obtain ⟨eE, eU⟩ := sigmaSteps_one 2 hp0.le hp1.le ε δ
  refine ⟨ε, hε, δ, hδ0, hδ.trans_le (min_le_left _ _), hδp, ?_, ?_, ?_, ?_, hfail⟩
  · rw [← eU]
    exact sigmaULSSteps_pos 1 hp0.le hp1.le ε (by rwa [pow_one, sub_sub_cancel])
  · refine lt_top_iff_ne_top.mpr fun h => hfail ?_
    rw [h, ENNReal.mul_top two_ne_zero]
    exact le_top
  · exact pos_iff_ne_zero.mpr fun h0 => hfail (h0 ▸ zero_le)
  · rw [← eE]
    exact sigmaELSSteps_lt_top one_le_two 1 hp0.le hp1.le hε.le hδ0

/-- **N4. M7 with all side conditions.** For `K ≥ 2`, `T ≥ 1`, `ε ≥ 0` and every `η > 0`
there are a sampling rate `0 < p < 1` and `δ` with `0 < δ < η` such that both `T`-step
noise multipliers are positive and finite, and `σ_ELS ≤ K σ_ULS` is false. -/
theorem conjecture_one_fails_steps_small_delta_nondegenerate {K T : ℕ} (hK : 2 ≤ K)
    (hT : 1 ≤ T) {ε : ℝ} (hε : 0 ≤ ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ ∃ δ : ℝ≥0∞, 0 < δ ∧ δ < η ∧
      0 < sigmaULSSteps T p ε δ ∧ sigmaULSSteps T p ε δ < ⊤ ∧
      0 < sigmaELSSteps K T p ε δ ∧ sigmaELSSteps K T p ε δ < ⊤ ∧
      ¬ (sigmaELSSteps K T p ε δ ≤ K * sigmaULSSteps T p ε δ) := by
  obtain ⟨p, hp0, hp1, hpη⟩ := exists_rate_lt T hη
  obtain ⟨δ, hδ0, hδ, h⟩ := conjecture_one_fails_steps_nondegenerate hK hT hp0 hp1 hε
  exact ⟨p, hp0, hp1, δ, hδ0, hδ.trans hpη, h⟩

end DPLean.Literature
