import DPLean.Literature.ElsUlsDefs
import DPLean.Paper.Result6Gauss

/-!
# Example-level against user-level sampling: counterexamples for one step

Charles, Ganesh, McKenna, McMahan, Mitchell, Pillutla, Rush (arXiv:2407.07737v1, Section 3) state
**Conjecture 1**: "Let `G_ULS = G_ELS = K`, and `p = q`. For all `ε`, `δ`, `T`, `p`, and
`K`, `σ_ELS ≤ K σ_ULS`." The objects are in `DPLean.Literature.ElsUlsDefs`: the pair
`N(0, s²)`, `elsOut K p s` for ELS and the pair `N(0, s²)`, `ulsOut p s` for ULS.

This file shows that the literal statement fails for some parameters. All results are
machine-checked. The main facts:

* One step, low noise (`conjecture_one_fails_low_noise`, `conjecture_one_literal_false`).
  Let `K ≥ 2`, `0 < p < 1`, `ε ≥ 0`, and `p ≤ δ < 1 - (1 - p)^K`. ULS is `(ε, δ)`-DP at
  every noise scale, because the two ULS outputs differ only with probability `p`. So
  `σ_ULS(ε, δ) = 0`. ELS is not `(ε, δ)`-DP at small noise, because the user is in the
  batch with probability `1 - (1 - p)^K > δ`, and then the output is near `1` or above. So
  `σ_ELS(ε, δ) > 0`, and `σ_ELS ≤ K σ_ULS` is false. The case `δ = p` is always in this
  range (`..._at_p`).
* One step, `K = 2`, `ε = 0`, every noise scale (`conjecture_one_fails_tv`). For every
  `σ > 0` and `0 < p < 1`, ULS with noise `σ` is `(0, δ)`-DP with
  `δ = ulsTV p σ = p (Φ(1/(2σ)) - Φ(-1/(2σ)))` (this value is the total variation
  distance of the ULS pair; this file proves only the upper bound), but ELS with noise
  `2σ` is not `(0, δ)`-DP. Here the threshold `1` gives equality, and a threshold a little
  below `1` gives a strictly larger gap, because the density ratio of the ELS pair is
  larger than `1` at the point `1`.
* `T` steps (`uls_steps_dp`, `els_steps_not_dp_low_noise`, `conjecture_one_fails_steps`).
  For `K ≥ 2`, `T ≥ 1`, `0 < p < 1`, `ε ≥ 0`, there are `δ` (we take
  `δ = 1 - (1 - p)^T`) and `σ > 0` such that `T` ULS steps with noise `σ` are
  `(ε, δ)`-DP, but `T` ELS steps with noise `K σ` are not.

What this file does NOT prove:

* The counterexamples of this file use `δ ≥ p` (one step), `δ = 1 - (1 - p)^T` (`T`
  steps), or `ε = 0`. A value `δ ≥ 1 - (1 - p)^T` is not always large: for a fixed `T` it
  is as small as we want when `p` is small. Its feature is that ULS needs no noise there.
* Stronger counterexamples are in other files: the infimum form and small positive `ε`
  (`ElsUlsInf`), the `T`-step infimum form (`ElsUlsSteps`), and `δ < 1 - (1 - p)^T` with
  a positive ULS noise multiplier (`ElsUlsInterior`).
* Nothing about the practical range of parameters (many steps, a fixed ordinary sampling
  rate, `δ` far below `1 - (1 - p)^T`, moderate `ε`). The conjecture may be true there.
  The files only show that the literal "for all" statement needs extra conditions.
* This file does not establish an all-noise analogue of `conjecture_one_fails_tv` for
  `T ≥ 2`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DPLean.Literature

open Curve

/-! ### R0. Helpers -/

/-! The helpers are in the namespace `Refute`, to avoid name clashes with other files. -/

namespace Refute

/-- The mass of the closed half-line `[t, ∞)` under `N(m, s²)` is `Φ((m - t) / s)`. -/
private theorem gaussianReal_Ici' {σ : ℝ} (hσ : 0 < σ) (μ t : ℝ) :
    gaussianReal μ (σ ^ 2).toNNReal (Set.Ici t) = Curve.stdNormalCDF ((μ - t) / σ) := by
  have h2 := gaussianReal_map_const_sub (μ := 0) (v := (σ ^ 2).toNNReal) μ
  rw [sub_zero, ← Paper.isoGaussian_real, isoGaussian, Paper.stdGaussian_real,
    Measure.map_map (by fun_prop) (by fun_prop)] at h2
  rw [← h2, Measure.map_apply (by fun_prop) measurableSet_Ici, Curve.stdNormalCDF]
  congr 1
  ext z
  simp only [Set.mem_preimage, Function.comp_apply, Set.mem_Ici, Set.mem_Iic, smul_eq_mul]
  rw [le_div_iff₀ hσ]
  constructor <;> intro h <;> linarith

/-- For `s > 0`, the mass of the open half-line `(t, ∞)` under `N(m, s²)` is
`Φ((m - t) / s)`. -/
theorem gaussR_Ioi {s : ℝ} (hs : 0 < s) (m t : ℝ) :
    gaussR m s (Set.Ioi t) = stdNormalCDF ((m - t) / s) := by
  have hv : (s ^ 2).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity
  have := nullSingletonClass_gaussianReal (μ := m) hv
  rw [gaussR, measure_congr (Ioi_ae_eq_Ici' (measure_singleton t)), gaussianReal_Ici' hs]

/-- The ELS output gives the set `S` the binomial mixture of the Gaussian masses. -/
theorem elsOut_apply (K : ℕ) (p s : ℝ) (S : Set ℝ) :
    elsOut K p s S =
      ∑ j ∈ Finset.range (K + 1), ENNReal.ofReal (binomW K p j) * gaussR (j : ℝ) s S := by
  simp [elsOut, Measure.coe_finsetSum, Finset.sum_apply]

/-- For `s > 0`, the mass of `(t, ∞)` under the ELS output is
`Σ_j b_j Φ((j - t) / s)`. -/
theorem elsOut_Ioi {s : ℝ} (hs : 0 < s) (K : ℕ) (p t : ℝ) :
    elsOut K p s (Set.Ioi t) =
      ∑ j ∈ Finset.range (K + 1),
        ENNReal.ofReal (binomW K p j) * stdNormalCDF (((j : ℝ) - t) / s) := by
  rw [elsOut_apply]
  simp only [gaussR_Ioi hs]

/-- For `0 ≤ p ≤ 1`, each binomial weight is non-negative. -/
theorem binomW_nonneg (K : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) :
    0 ≤ binomW K p j := by
  unfold binomW
  have : 0 ≤ 1 - p := by linarith
  positivity

/-- The binomial weights sum to `1`. -/
theorem sum_binomW (K : ℕ) (p : ℝ) : ∑ j ∈ Finset.range (K + 1), binomW K p j = 1 := by
  have h := (add_pow p (1 - p) K).symm
  rw [add_sub_cancel, one_pow] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold binomW
  ring

/-- The weight of `j = 0` is `(1 - p)^K`. -/
theorem binomW_zero (K : ℕ) (p : ℝ) : binomW K p 0 = (1 - p) ^ K := by
  simp [binomW]

/-- For `K ≥ 2` and `0 < p < 1`: `p < 1 - (1 - p)^K`. So the interval of `δ` in the
main theorems is not empty. -/
theorem lt_one_sub_one_sub_pow {K : ℕ} (hK : 2 ≤ K) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p < 1 - (1 - p) ^ K := by
  have h0 : 0 < 1 - p := by linarith
  have h1 : 1 - p < 1 := by linarith
  have hle : (1 - p) ^ K ≤ (1 - p) ^ 2 := pow_le_pow_of_le_one h0.le h1.le hK
  have hlt : (1 - p) ^ 2 < 1 - p := by nlinarith
  linarith

end Refute

open Refute

/-! ### R1. ULS with `δ ≥ p` -/

/-- **ULS is private when `δ ≥ p`.** For `p ≤ 1`, `ε ≥ 0` and `δ ≥ p`, one ULS step
is `(ε, δ)`-indistinguishable in both directions, at every noise scale `s` (also
`s ≤ 0`). The reason, for `0 ≤ p`: the two outputs differ only on the sampled branch,
which has probability `p`. For `p < 0` the weight `ENNReal.ofReal p` is `0`, and the two
outputs are equal. -/
theorem uls_dp_of_le {p : ℝ} (hp1 : p ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    {δ : ℝ≥0∞} (hδ : ENNReal.ofReal p ≤ δ) (s : ℝ) : UlsDP p ε δ s := by
  set q := ENNReal.ofReal p
  have hq1 : q ≤ 1 := ENNReal.ofReal_le_one.mpr hp1
  have he : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε)
  have hP : ∀ S, gaussR 0 s S ≤ ENNReal.ofReal (Real.exp ε) * gaussR 0 s S :=
    fun S => le_mul_of_one_le_left zero_le he
  constructor
  · intro S _
    rw [ulsOut, mix_apply, approx_apply]
    calc (1 - q) * gaussR 0 s S + q * gaussR 1 s S ≤ 1 * gaussR 0 s S + q * 1 := by
          gcongr
          · exact tsub_le_self
          · exact prob_le_one
      _ ≤ ENNReal.ofReal (Real.exp ε) * gaussR 0 s S + δ := by
          rw [one_mul, mul_one]; exact add_le_add (hP S) hδ
  · intro S _
    rw [ulsOut, mix_apply, approx_apply]
    calc gaussR 0 s S = (1 - q) * gaussR 0 s S + q * gaussR 0 s S := by
          rw [← add_mul, tsub_add_cancel_of_le hq1, one_mul]
      _ ≤ ((1 - q) * gaussR 0 s S + q * gaussR 1 s S) + q * 1 := by
          gcongr
          · exact le_self_add
          · exact prob_le_one
      _ ≤ ENNReal.ofReal (Real.exp ε) * ((1 - q) * gaussR 0 s S + q * gaussR 1 s S) + δ := by
          rw [mul_one]; exact add_le_add (le_mul_of_one_le_left zero_le he) hδ

/-! ### R2. ELS at low noise -/

/-- The ELS mass of `(1/2, ∞)` is at least `(1 - (1 - p)^K) Φ(1/(2s))`: every term with
`j ≥ 1` has `j - 1/2 ≥ 1/2`. -/
private theorem elsOut_Ioi_half_ge {s : ℝ} (hs : 0 < s) (K : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    ENNReal.ofReal (1 - (1 - p) ^ K) * stdNormalCDF (1 / (2 * s)) ≤
      elsOut K p s (Set.Ioi (1 / 2)) := by
  rw [elsOut_Ioi hs, Finset.sum_range_succ']
  have hsum : 1 - (1 - p) ^ K = ∑ j ∈ Finset.range K, binomW K p (j + 1) := by
    have := sum_binomW K p
    rw [Finset.sum_range_succ', binomW_zero] at this
    linarith
  rw [hsum, ENNReal.ofReal_sum_of_nonneg (fun j _ => binomW_nonneg K hp0 hp1 _),
    Finset.sum_mul]
  refine le_add_right (Finset.sum_le_sum fun j _ => ?_)
  gcongr
  apply stdNormalCDF_mono
  rw [← div_div]
  gcongr
  push_cast
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  linarith

/-- **ELS is not private at low noise.** Let `0 ≤ p ≤ 1`, let `ε` be any real number, and
let `δ < 1 - (1 - p)^K`. Then there is `s₀ > 0` such that for every noise scale
`0 < s < s₀`, the pair `N(0, s²)`, `elsOut K p s` is not `(ε, δ)`-indistinguishable in
the direction "`elsOut` bounded by `N(0, s²)`". The test set is `(1/2, ∞)`. -/
theorem els_not_dp_low_noise (K : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ε : ℝ)
    {δ : ℝ≥0∞} (hδ : δ < ENNReal.ofReal (1 - (1 - p) ^ K)) :
    ∃ s₀ > 0, ∀ s, 0 < s → s < s₀ →
      ¬ Indist (Curve.approx ε δ) (gaussR 0 s) (elsOut K p s) := by
  set A := ENNReal.ofReal (1 - (1 - p) ^ K)
  set c := ENNReal.ofReal (Real.exp ε)
  have hlim1 : Tendsto (fun x : ℝ => c * stdNormalCDF (-x) + δ) atTop (𝓝 δ) := by
    have h0 : Tendsto (fun x : ℝ => stdNormalCDF (-x)) atTop (𝓝 0) :=
      tendsto_stdNormalCDF_atBot.comp tendsto_neg_atTop_atBot
    have := (ENNReal.Tendsto.const_mul h0 (Or.inr (ENNReal.ofReal_ne_top (r := Real.exp ε)))).add
      (tendsto_const_nhds (x := δ))
    simpa using this
  have hlim2 : Tendsto (fun x : ℝ => A * stdNormalCDF x) atTop (𝓝 A) := by
    have := ENNReal.Tendsto.const_mul tendsto_stdNormalCDF_atTop
      (Or.inr (ENNReal.ofReal_ne_top (r := 1 - (1 - p) ^ K)))
    simpa using this
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hlim1.eventually_lt hlim2 hδ)
  have hm : 0 < max X 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨1 / (2 * max X 1), by positivity, fun s hs hs0 h => ?_⟩
  have hx : X ≤ 1 / (2 * s) := by
    rw [lt_div_iff₀ (by positivity)] at hs0
    rw [le_div_iff₀ (by positivity)]
    nlinarith [le_max_left X 1]
  have key := hX _ hx
  have h1 := h (measurableSet_Ioi (a := (1 / 2 : ℝ)))
  rw [approx_apply, gaussR_Ioi hs] at h1
  have e : (0 - 1 / 2) / s = -(1 / (2 * s)) := by
    rw [zero_sub, neg_div, div_div]
  rw [e] at h1
  exact absurd (key.trans_le (elsOut_Ioi_half_ge hs K hp0 hp1)) (not_lt.mpr h1)

/-- **ELS fails `(ε, δ)`-DP at low noise.** Same hypotheses as `els_not_dp_low_noise`.
For every `0 < s < s₀`, one ELS step with noise `s` is not `(ε, δ)`-DP. -/
theorem els_not_elsDP_low_noise (K : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ε : ℝ)
    {δ : ℝ≥0∞} (hδ : δ < ENNReal.ofReal (1 - (1 - p) ^ K)) :
    ∃ s₀ > 0, ∀ s, 0 < s → s < s₀ → ¬ ElsDP K p ε δ s := by
  obtain ⟨s₀, hs₀, h⟩ := els_not_dp_low_noise K hp0 hp1 ε hδ
  exact ⟨s₀, hs₀, fun s hs hss hdp => h s hs hss hdp.1⟩

/-! ### R3. The one-step statement fails at low noise -/

/-- **The one-step form of Conjecture 1 fails at low noise.** Let `K ≥ 2`, `0 < p < 1`,
`ε ≥ 0`, and `p ≤ δ < 1 - (1 - p)^K`. Then there is a noise scale `σ > 0` such that
ULS with noise `σ` is `(ε, δ)`-DP, but ELS with noise `K σ` is not. -/
theorem conjecture_one_fails_low_noise {K : ℕ} (hK : 2 ≤ K) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞} (hδp : ENNReal.ofReal p ≤ δ)
    (hδ : δ < ENNReal.ofReal (1 - (1 - p) ^ K)) :
    ∃ σ, 0 < σ ∧ ¬ ElsLeUls K p ε δ σ := by
  obtain ⟨s₀, hs₀, h⟩ := els_not_elsDP_low_noise K hp0.le hp1.le ε hδ
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  refine ⟨s₀ / (2 * K), by positivity, fun hc => ?_⟩
  have hels := hc (uls_dp_of_le hp1.le hε hδp _)
  have e : (K : ℝ) * (s₀ / (2 * K)) = s₀ / 2 := by field_simp
  rw [e] at hels
  exact h _ (by positivity) (by linarith) hels

/-- **The case `δ = p`.** For `K ≥ 2`, `0 < p < 1` and `ε ≥ 0`, there is a noise scale
`σ > 0` such that ULS with noise `σ` is `(ε, p)`-DP, but ELS with noise `K σ` is not. -/
theorem conjecture_one_fails_low_noise_at_p {K : ℕ} (hK : 2 ≤ K) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ σ, 0 < σ ∧ ¬ ElsLeUls K p ε (ENNReal.ofReal p) σ := by
  have h := lt_one_sub_one_sub_pow hK hp0 hp1
  exact conjecture_one_fails_low_noise hK hp0 hp1 hε le_rfl
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr h)

/-! ### R4. The noise multipliers -/

/-- **The ULS multiplier is zero when `δ ≥ p`.** For `p ≤ 1`, `ε ≥ 0` and `δ ≥ p`:
`σ_ULS(ε, δ) = 0`. Every noise scale `s > 0` is enough. -/
theorem sigmaULS_eq_zero {p : ℝ} (hp1 : p ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞}
    (hδ : ENNReal.ofReal p ≤ δ) : sigmaULS p ε δ = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun r hr _ => ?_) zero_le
  rw [zero_add]
  have hr' : (0 : ℝ) < r := hr
  calc sigmaULS p ε δ ≤ ENNReal.ofReal r :=
        iInf₂_le (r : ℝ) ⟨hr', uls_dp_of_le hp1 hε hδ _⟩
    _ = r := ENNReal.ofReal_coe_nnreal

/-- **The ELS multiplier is positive when `δ < 1 - (1 - p)^K`.** For `0 ≤ p ≤ 1`, any
`ε`, and `δ < 1 - (1 - p)^K`: `σ_ELS(ε, δ) > 0`. (If no noise scale is enough, the
value is `⊤`.) -/
theorem sigmaELS_pos (K : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ε : ℝ)
    {δ : ℝ≥0∞}
    (hδ : δ < ENNReal.ofReal (1 - (1 - p) ^ K)) : 0 < sigmaELS K p ε δ := by
  obtain ⟨s₀, hs₀, h⟩ := els_not_elsDP_low_noise K hp0 hp1 ε hδ
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hs₀) (le_iInf₂ fun s hs => ?_)
  exact ENNReal.ofReal_le_ofReal (not_lt.mp fun hlt => h s hs.1 hlt hs.2)

/-- **The literal one-step inequality fails.** For `0 ≤ p ≤ 1`, `ε ≥ 0` and
`p ≤ δ < 1 - (1 - p)^K`: `σ_ELS(ε, δ) ≤ K σ_ULS(ε, δ)` is false. The interval for `δ`
is not empty if `K ≥ 2` and `0 < p < 1` (see `lt_one_sub_one_sub_pow`). -/
theorem conjecture_one_literal_false (K : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ε : ℝ}
    (hε : 0 ≤ ε) {δ : ℝ≥0∞} (hδp : ENNReal.ofReal p ≤ δ)
    (hδ : δ < ENNReal.ofReal (1 - (1 - p) ^ K)) :
    ¬ (sigmaELS K p ε δ ≤ K * sigmaULS p ε δ) := by
  rw [sigmaULS_eq_zero hp1 hε hδp, mul_zero, nonpos_iff_eq_zero]
  exact (sigmaELS_pos K hp0 hp1 ε hδ).ne'

/-- **The literal inequality fails at `δ = p`.** For `K ≥ 2`, `0 < p < 1` and `ε ≥ 0`:
`σ_ELS(ε, p) ≤ K σ_ULS(ε, p)` is false. -/
theorem conjecture_one_literal_false_at_p {K : ℕ} (hK : 2 ≤ K) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ¬ (sigmaELS K p ε (ENNReal.ofReal p) ≤ K * sigmaULS p ε (ENNReal.ofReal p)) := by
  have h := lt_one_sub_one_sub_pow hK hp0 hp1
  exact conjecture_one_literal_false K hp0.le hp1.le hε le_rfl
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr h)

/-! ### R5. `K = 2`, `ε = 0`: the inequality fails at every noise scale -/

/-- The value `p (Φ(1/(2σ)) - Φ(-1/(2σ)))`. For `σ > 0` and `0 ≤ p ≤ 1` it is the total
variation distance of the ULS pair with noise `σ`. This file proves the upper bound
(`uls_dp_tv`). The matching lower bound comes from the event `(1/2, ∞)`; it is not
restated here. -/
noncomputable def ulsTV (p σ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal p * (stdNormalCDF (1 / (2 * σ)) - stdNormalCDF (-(1 / (2 * σ))))

/-- On the real line, the library Gaussian output `gaussOut s hs y` is `N(y, s²)`. -/
private theorem gaussOut_real {s : ℝ} (hs : 0 < s) (y : ℝ) :
    Paper.gaussOut s hs y = gaussR y s := by
  simp only [Paper.gaussOut, ShiftNoise.mech, ShiftNoise.ofGDP, id]
  rw [Paper.isoGaussian_real, gaussianReal_map_const_add, zero_add]

/-- **R5a. ULS at `ε = 0`.** For `σ > 0` and `0 ≤ p ≤ 1`, one ULS step with noise `σ` is
`(0, ulsTV p σ)`-indistinguishable in both directions. -/
theorem uls_dp_tv {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {σ : ℝ} (hσ : 0 < σ) :
    UlsDP p 0 (ulsTV p σ) σ := by
  have h := Paper.prop6_no_carrier_gauss_symm (E := ℝ) hp0 hp1 le_rfl one_pos hσ
    (y := 0) (y' := 1) (by simp)
  simp only [gaussOut_real] at h
  have e1 : Real.log (1 + p * (Real.exp 0 - 1)) = 0 := by simp
  have e2 : deltaGauss 0 (1 / σ) =
      stdNormalCDF (1 / (2 * σ)) - stdNormalCDF (-(1 / (2 * σ))) := by
    simp only [deltaGauss, neg_zero, zero_div, zero_add, zero_sub, Real.exp_zero,
      ENNReal.ofReal_one, one_mul]
    rw [div_div, mul_comm σ 2]
  rw [e1, e2] at h
  exact h

/-- A pointwise lower bound for Gaussian densities: if `c ≤ (2 m x - m²) / (2 v)`, then
`e^c φ_0(x) ≤ φ_m(x)`. -/
private theorem gaussianPDF_ge {v : ℝ≥0} (hv : 0 < (v : ℝ)) {m x c : ℝ}
    (hc : c ≤ (2 * m * x - m ^ 2) / (2 * v)) :
    ENNReal.ofReal (Real.exp c) * gaussianPDF 0 v x ≤ gaussianPDF m v x := by
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (Real.exp_pos c).le]
  apply ENNReal.ofReal_le_ofReal
  unfold gaussianPDFReal
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have e : -(x - m) ^ 2 / (2 * v) - (-(x - 0) ^ 2 / (2 * v)) =
      (2 * m * x - m ^ 2) / (2 * v) := by
    field_simp; ring
  linarith

/-- The set version of `gaussianPDF_ge`: `e^c N(0, s²)(I) ≤ N(m, s²)(I)` if the
pointwise condition holds on `I`. -/
private theorem gaussR_ge {s : ℝ} (hs : 0 < s) {I : Set ℝ} {m c : ℝ}
    (hc : ∀ x ∈ I, c ≤ (2 * m * x - m ^ 2) / (2 * s ^ 2)) :
    ENNReal.ofReal (Real.exp c) * gaussR 0 s I ≤ gaussR m s I := by
  have hv : (s ^ 2).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity
  have hvr : (((s ^ 2).toNNReal : ℝ)) = s ^ 2 := Real.coe_toNNReal _ (sq_nonneg s)
  rw [gaussR, gaussR, gaussianReal_apply _ hv, gaussianReal_apply _ hv,
    ← lintegral_const_mul _ (measurable_gaussianPDF _ _)]
  refine setLIntegral_mono (measurable_gaussianPDF _ _) fun x hx => ?_
  exact gaussianPDF_ge (by rw [hvr]; positivity) (by rw [hvr]; exact hc x hx)

/-- The binomial weights for `K = 2`. -/
private theorem binomW_two (p : ℝ) :
    binomW 2 p 0 = (1 - p) ^ 2 ∧ binomW 2 p 1 = 2 * p * (1 - p) ∧ binomW 2 p 2 = p ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [binomW]

/-- The density ratio of the ELS output for `K = 2` on `(1 - h, 1]`: the ELS mass is at
least `F(h)` times the mass of `N(0, s²)`. -/
private theorem els2_ge {s : ℝ} (hs : 0 < s) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : ℝ) :
    ENNReal.ofReal ((1 - p) ^ 2 + 2 * p * (1 - p) * Real.exp ((1 - 2 * h) / (2 * s ^ 2)) +
        p ^ 2 * Real.exp ((-4 * h) / (2 * s ^ 2))) * gaussR 0 s (Set.Ioc (1 - h) 1) ≤
      elsOut 2 p s (Set.Ioc (1 - h) 1) := by
  rw [elsOut_apply]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat]
  obtain ⟨b0, b1, b2⟩ := binomW_two p
  rw [b0, b1, b2]
  have hs2 : 0 < 2 * s ^ 2 := by positivity
  have h1 := gaussR_ge hs (I := Set.Ioc (1 - h) 1) (m := 1) (c := (1 - 2 * h) / (2 * s ^ 2))
    (fun x hx => div_le_div_of_nonneg_right (by nlinarith [hx.1]) hs2.le)
  have h2 := gaussR_ge hs (I := Set.Ioc (1 - h) 1) (m := 2) (c := (-4 * h) / (2 * s ^ 2))
    (fun x hx => div_le_div_of_nonneg_right (by nlinarith [hx.1]) hs2.le)
  have hq : 0 ≤ 1 - p := by linarith
  have hB : 0 ≤ 2 * p * (1 - p) := by positivity
  have hC : 0 ≤ p ^ 2 := by positivity
  set P := gaussR 0 s (Set.Ioc (1 - h) 1)
  calc _ = ENNReal.ofReal ((1 - p) ^ 2) * P +
        ENNReal.ofReal (2 * p * (1 - p)) *
          (ENNReal.ofReal (Real.exp ((1 - 2 * h) / (2 * s ^ 2))) * P) +
        ENNReal.ofReal (p ^ 2) * (ENNReal.ofReal (Real.exp ((-4 * h) / (2 * s ^ 2))) * P) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul hB, ENNReal.ofReal_mul hC]
        ring
    _ ≤ _ := add_le_add (add_le_add le_rfl (mul_le_mul_right h1 _)) (mul_le_mul_right h2 _)

/-- The exact value at the threshold `1`: `P(1, ∞) + ulsTV p σ = Q(1, ∞)` for the pair
`P = N(0, (2σ)²)` and `Q = elsOut 2 p (2σ)`. -/
private theorem els2_identity {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    gaussR 0 (2 * σ) (Set.Ioi 1) + ulsTV p σ = elsOut 2 p (2 * σ) (Set.Ioi 1) := by
  have hs : 0 < 2 * σ := by positivity
  rw [gaussR_Ioi hs, elsOut_Ioi hs, ulsTV]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat]
  obtain ⟨b0, b1, b2⟩ := binomW_two p
  rw [b0, b1, b2]
  have e0 : ((0 : ℝ) - 1) / (2 * σ) = -(1 / (2 * σ)) := by ring
  have e1 : ((1 : ℝ) - 1) / (2 * σ) = 0 := by ring
  have e2 : ((2 : ℝ) - 1) / (2 * σ) = 1 / (2 * σ) := by ring
  rw [e0, e1, e2, stdNormalCDF_neg]
  -- the value `Φ(0) = 1/2`
  have hz : stdNormalCDF 0 = ENNReal.ofReal (1 / 2) := by
    have hn := stdNormalCDF_neg 0
    rw [neg_zero] at hn
    set z := (stdNormalCDF 0).toReal
    have hzt : stdNormalCDF 0 = ENNReal.ofReal z :=
      (ENNReal.ofReal_toReal ((stdNormalCDF_lt_one 0).trans ENNReal.one_lt_top).ne).symm
    have hz0 : 0 ≤ z := ENNReal.toReal_nonneg
    have hz1 : z ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by rw [ENNReal.ofReal_one]; exact stdNormalCDF_le_one 0)
    rw [hzt, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hz0,
      ENNReal.ofReal_eq_ofReal_iff hz0 (by linarith)] at hn
    rw [hzt]
    congr 1
    linarith
  -- the value `Φ(1/(2σ)) = a` with `1/2 ≤ a ≤ 1`
  set A := stdNormalCDF (1 / (2 * σ))
  set a := A.toReal
  have hAt : A = ENNReal.ofReal a :=
    (ENNReal.ofReal_toReal ((stdNormalCDF_lt_one _).trans ENNReal.one_lt_top).ne).symm
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have ha1 : a ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact stdNormalCDF_le_one _)
  have hah : 1 / 2 ≤ a := by
    have : stdNormalCDF 0 ≤ A := stdNormalCDF_mono (by positivity)
    rw [hz, hAt, ENNReal.ofReal_le_ofReal_iff ha0] at this
    exact this
  rw [hz, hAt, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ ha0,
    ← ENNReal.ofReal_sub _ (by linarith : (0 : ℝ) ≤ 1 - a)]
  have hq : 0 ≤ 1 - p := by linarith
  rw [← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_add (by linarith) (by nlinarith),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by nlinarith) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- There is `h > 0` with `F(h) > 1`, where `F` is the density ratio bound of `els2_ge`.
The reason: `F` is continuous and `F(0) = (1-p)² + 2p(1-p) e^{1/(2s²)} + p² > 1`. -/
private theorem exists_ratio_gt_one {s : ℝ} (hs : 0 < s) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    ∃ h : ℝ, 0 < h ∧
      1 < (1 - p) ^ 2 + 2 * p * (1 - p) * Real.exp ((1 - 2 * h) / (2 * s ^ 2)) +
        p ^ 2 * Real.exp ((-4 * h) / (2 * s ^ 2)) := by
  set F : ℝ → ℝ := fun h => (1 - p) ^ 2 +
    2 * p * (1 - p) * Real.exp ((1 - 2 * h) / (2 * s ^ 2)) +
    p ^ 2 * Real.exp ((-4 * h) / (2 * s ^ 2)) with hF
  have hc : Continuous F := by rw [hF]; fun_prop
  have hF0 : 1 < F 0 := by
    have e : F 0 = (1 - p) ^ 2 + 2 * p * (1 - p) * Real.exp (1 / (2 * s ^ 2)) + p ^ 2 := by
      simp [hF]
    have hexp : 1 < Real.exp (1 / (2 * s ^ 2)) := Real.one_lt_exp_iff.mpr (by positivity)
    have hpq : 0 < 2 * p * (1 - p) := by
      have : 0 < 1 - p := by linarith
      positivity
    rw [e]
    nlinarith [mul_pos hpq (sub_pos.mpr hexp)]
  obtain ⟨r, hr, hball⟩ :=
    Metric.eventually_nhds_iff.mp ((hc.tendsto 0).eventually_const_lt hF0)
  refine ⟨r / 2, by positivity, hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  linarith

/-- **R5b. ELS with `K = 2` at noise `2σ` is not `(0, ulsTV p σ)`-private.** For `σ > 0`
and `0 < p < 1`, the pair `N(0, (2σ)²)`, `elsOut 2 p (2σ)` is not
`(0, ulsTV p σ)`-indistinguishable in the direction "`elsOut` bounded by `N(0, (2σ)²)`".
The test set is `(1 - h, ∞)` for a small `h > 0`. -/
theorem els_two_not_dp_tv {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ Indist (Curve.approx 0 (ulsTV p σ)) (gaussR 0 (2 * σ)) (elsOut 2 p (2 * σ)) := by
  intro hI
  have hs : 0 < 2 * σ := by positivity
  obtain ⟨h, hh, hF⟩ := exists_ratio_gt_one hs hp0 hp1
  have ht : 1 - h ≤ 1 := by linarith
  have hU : Set.Ioi (1 - h) = Set.Ioc (1 - h) 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi ht).symm
  have hD : Disjoint (Set.Ioc (1 - h) 1) (Set.Ioi 1) := Set.Ioc_disjoint_Ioi le_rfl
  have hPt := measure_union hD measurableSet_Ioi (μ := gaussR 0 (2 * σ))
  have hQt := measure_union hD measurableSet_Ioi (μ := elsOut 2 p (2 * σ))
  rw [← hU] at hPt hQt
  -- `P(I) > 0`: the mass of `(1 - h, ∞)` is larger than the mass of `(1, ∞)`
  have hPI : gaussR 0 (2 * σ) (Set.Ioc (1 - h) 1) ≠ 0 := by
    intro h0
    rw [h0, zero_add, gaussR_Ioi hs, gaussR_Ioi hs] at hPt
    have hlt : (0 - 1) / (2 * σ) < (0 - (1 - h)) / (2 * σ) := by gcongr; linarith
    exact (stdNormalCDF_strictMono hlt).ne hPt.symm
  have hPItop : gaussR 0 (2 * σ) (Set.Ioc (1 - h) 1) ≠ ⊤ := measure_ne_top _ _
  have hQ1top : elsOut 2 p (2 * σ) (Set.Ioi 1) ≠ ⊤ := by
    rw [elsOut_Ioi hs]
    exact ENNReal.sum_ne_top.mpr fun j _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((stdNormalCDF_lt_one _).trans ENNReal.one_lt_top).ne
  -- the test set `(1 - h, ∞)`
  have h1 := hI (measurableSet_Ioi (a := 1 - h))
  rw [approx_apply, Real.exp_zero, ENNReal.ofReal_one, one_mul, hPt, hQt, add_assoc,
    els2_identity hσ hp0.le hp1.le] at h1
  have h2 := ENNReal.le_of_add_le_add_right hQ1top h1
  have h3 := els2_ge hs hp0.le hp1.le h
  have h4 : gaussR 0 (2 * σ) (Set.Ioc (1 - h) 1) <
      ENNReal.ofReal ((1 - p) ^ 2 + 2 * p * (1 - p) *
        Real.exp ((1 - 2 * h) / (2 * (2 * σ) ^ 2)) +
        p ^ 2 * Real.exp ((-4 * h) / (2 * (2 * σ) ^ 2))) *
        gaussR 0 (2 * σ) (Set.Ioc (1 - h) 1) := by
    conv_lhs => rw [← one_mul (gaussR 0 (2 * σ) (Set.Ioc (1 - h) 1))]
    exact (ENNReal.mul_lt_mul_iff_left hPI hPItop).mpr (ENNReal.one_lt_ofReal.mpr hF)
  exact lt_irrefl _ (h4.trans_le (h3.trans h2))

/-- **R5c. The one-step form of Conjecture 1 fails for `K = 2`, `ε = 0`, at every noise
scale.** For `σ > 0` and `0 < p < 1`: ULS with noise `σ` is `(0, ulsTV p σ)`-DP, but ELS
with noise `2σ` is not. -/
theorem conjecture_one_fails_tv {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ ElsLeUls 2 p 0 (ulsTV p σ) σ := by
  intro h
  have hels := h (uls_dp_tv hp0.le hp1.le hσ)
  have e : ((2 : ℕ) : ℝ) * σ = 2 * σ := by norm_num
  rw [e] at hels
  exact els_two_not_dp_tv hσ hp0 hp1 hels.1

/-! ### R6. `T` steps -/

/-- For `0 ≤ p ≤ 1`, the ELS output is a probability measure. -/
theorem Refute.elsOut_isProbabilityMeasure (K : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : ℝ) :
    IsProbabilityMeasure (elsOut K p s) := by
  constructor
  rw [elsOut_apply]
  simp only [measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => binomW_nonneg K hp0 hp1 j), sum_binomW,
    ENNReal.ofReal_one]

/-- For `y ∈ [0, 1]`: `1 - ofReal (1 - y) = ofReal y`. -/
private theorem one_sub_ofReal_one_sub {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    1 - ENNReal.ofReal (1 - y) = ENNReal.ofReal y := by
  rw [ENNReal.ofReal_sub _ hy0, ENNReal.ofReal_one,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top (ENNReal.ofReal_le_one.mpr hy1)]

/-- **R6 (ii). `T` ELS steps at low noise.** Let `0 ≤ p ≤ 1`, let `ε` be any real
number, and let `δ < 1 - (1 - p)^(K T)`. Then there is `s₀ > 0` such that for every
`0 < s < s₀`, the `T`-fold products of `N(0, s²)` and of `elsOut K p s` are not
`(ε, δ)`-indistinguishable in the direction "ELS bounded by the Gaussian". The test set:
some coordinate is larger than `1/2`. -/
theorem els_steps_not_dp_low_noise (K T : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ε : ℝ)
    {δ : ℝ≥0∞} (hδ : δ < ENNReal.ofReal (1 - (1 - p) ^ (K * T))) :
    ∃ s₀ > 0, ∀ s, 0 < s → s < s₀ →
      ¬ Indist (Curve.approx ε δ) (Measure.pi fun _ : Fin T => gaussR 0 s)
        (Measure.pi fun _ : Fin T => elsOut K p s) := by
  set A := ENNReal.ofReal (1 - (1 - p) ^ K)
  set c := ENNReal.ofReal (Real.exp ε)
  have hq0 : 0 ≤ 1 - p := by linarith
  have hy1 : (1 - p) ^ K ≤ 1 := pow_le_one₀ hq0 (by linarith)
  -- the limit of the lower bound for the ELS mass
  have hL : 1 - (1 - A) ^ T = ENNReal.ofReal (1 - (1 - p) ^ (K * T)) := by
    rw [one_sub_ofReal_one_sub (by positivity) hy1, ← ENNReal.ofReal_pow (by positivity),
      ← pow_mul, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
  have hlim1 : Tendsto (fun x : ℝ => c * (T * stdNormalCDF (-x)) + δ) atTop (𝓝 δ) := by
    have h0 : Tendsto (fun x : ℝ => stdNormalCDF (-x)) atTop (𝓝 0) :=
      tendsto_stdNormalCDF_atBot.comp tendsto_neg_atTop_atBot
    have h1 := ENNReal.Tendsto.const_mul h0 (Or.inr (ENNReal.natCast_ne_top T))
    have h2 := (ENNReal.Tendsto.const_mul h1
      (Or.inr (ENNReal.ofReal_ne_top (r := Real.exp ε)))).add (tendsto_const_nhds (x := δ))
    simpa using h2
  have hlim2 : Tendsto (fun x : ℝ => 1 - (1 - A * stdNormalCDF x) ^ T) atTop
      (𝓝 (ENNReal.ofReal (1 - (1 - p) ^ (K * T)))) := by
    have h1 := ENNReal.Tendsto.const_mul tendsto_stdNormalCDF_atTop
      (Or.inr (ENNReal.ofReal_ne_top (r := 1 - (1 - p) ^ K)))
    rw [mul_one] at h1
    have h2 := ENNReal.Tendsto.sub tendsto_const_nhds h1 (Or.inl ENNReal.one_ne_top)
    have h3 := ENNReal.Tendsto.sub tendsto_const_nhds (ENNReal.Tendsto.pow (n := T) h2)
      (Or.inl ENNReal.one_ne_top)
    rwa [hL] at h3
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hlim1.eventually_lt hlim2 hδ)
  have hm : 0 < max X 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨1 / (2 * max X 1), by positivity, fun s hs hs0 h => ?_⟩
  have hx : X ≤ 1 / (2 * s) := by
    rw [lt_div_iff₀ (by positivity)] at hs0
    rw [le_div_iff₀ (by positivity)]
    nlinarith [le_max_left X 1]
  have key := hX _ hx
  have hQ1 := elsOut_isProbabilityMeasure K hp0 hp1 s
  -- the test set: the complement of the box `(-∞, 1/2]^T`
  set B : Set (Fin T → ℝ) := Set.univ.pi fun _ => Set.Iic (1 / 2)
  have hB : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Iic
  have h1 := h hB.compl
  rw [approx_apply] at h1
  -- the Gaussian mass of the test set: union bound over the coordinates
  have hP : (Measure.pi fun _ : Fin T => gaussR 0 s) Bᶜ ≤
      T * stdNormalCDF (-(1 / (2 * s))) := by
    have hsub : Bᶜ ⊆ ⋃ i : Fin T, Function.eval i ⁻¹' Set.Ioi (1 / 2) := by
      intro x hx
      simp only [B, Set.mem_compl_iff, Set.mem_univ_pi, Set.mem_Iic, not_forall,
        not_le] at hx
      obtain ⟨i, hi⟩ := hx
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
    have he : ∀ i : Fin T, (Measure.pi fun _ : Fin T => gaussR 0 s)
        (Function.eval i ⁻¹' Set.Ioi (1 / 2)) = stdNormalCDF (-(1 / (2 * s))) := by
      intro i
      rw [(measurePreserving_eval (fun _ : Fin T => gaussR 0 s) i).measure_preimage
        measurableSet_Ioi.nullMeasurableSet, gaussR_Ioi hs, zero_sub, neg_div, div_div]
    simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      le_refl]
  -- the ELS mass of the test set
  have hQ : 1 - (1 - A * stdNormalCDF (1 / (2 * s))) ^ T ≤
      (Measure.pi fun _ : Fin T => elsOut K p s) Bᶜ := by
    rw [prob_compl_eq_one_sub hB, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    gcongr
    have hc : elsOut K p s (Set.Iic (1 / 2)) = 1 - elsOut K p s (Set.Ioi (1 / 2)) := by
      rw [← prob_compl_eq_one_sub measurableSet_Ioi, Set.compl_Ioi]
    rw [hc]
    exact tsub_le_tsub_left (elsOut_Ioi_half_ge hs K hp0 hp1) 1
  have h2 : c * (Measure.pi fun _ : Fin T => gaussR 0 s) Bᶜ + δ ≤
      c * (T * stdNormalCDF (-(1 / (2 * s)))) + δ := by gcongr
  exact absurd (key.trans_le (hQ.trans (h1.trans h2))) (lt_irrefl _)

/-- If `c • μ ≤ ν` for two probability measures and `c ≤ 1`, then `μ` and `ν` are
`(ε, 1 - c)`-indistinguishable in both directions, for every `ε ≥ 0`. -/
private theorem symIndist_of_smul_le {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : ℝ≥0∞} (hc : c ≤ 1)
    (h : c • μ ≤ ν) {ε : ℝ} (hε : 0 ≤ ε) : SymIndist (approx ε (1 - c)) μ ν := by
  have he : ∀ x : ℝ≥0∞, x ≤ ENNReal.ofReal (Real.exp ε) * x := fun x =>
    le_mul_of_one_le_left zero_le (by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε))
  have hle : ∀ S, c * μ S ≤ ν S := fun S => by
    simpa only [Measure.smul_apply, smul_eq_mul] using Measure.le_iff'.mp h S
  constructor
  · intro S hS
    rw [approx_apply]
    have h1 : ν S + c ≤ μ S + 1 := by
      calc ν S + c = ν S + (c * μ Sᶜ + c * μ S) := by
            rw [← mul_add, add_comm (μ Sᶜ), measure_add_measure_compl hS, measure_univ,
              mul_one]
        _ = (ν S + c * μ Sᶜ) + c * μ S := by ring
        _ ≤ (ν S + ν Sᶜ) + μ S := by
            gcongr
            · exact hle _
            · exact mul_le_of_le_one_left zero_le hc
        _ = μ S + 1 := by rw [measure_add_measure_compl hS, measure_univ, add_comm]
    have h2 : ν S ≤ μ S + (1 - c) := by
      have hcne : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hc
      rw [← AddLECancellable.add_tsub_assoc_of_le (ENNReal.cancel_of_ne hcne) hc]
      exact ENNReal.le_sub_of_add_le_right hcne h1
    exact h2.trans (add_le_add (he _) le_rfl)
  · intro S _
    rw [approx_apply]
    calc μ S = c * μ S + (1 - c) * μ S := by
          rw [← add_mul, add_tsub_cancel_of_le hc, one_mul]
      _ ≤ ν S + (1 - c) := by
          gcongr
          · exact hle S
          · exact mul_le_of_le_one_right zero_le prob_le_one
      _ ≤ _ := add_le_add (he _) le_rfl

/-- If `c • μ ≤ ν`, then `c^T • μ^T ≤ ν^T` for the `T`-fold product measures. -/
private theorem pi_smul_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {c : ℝ≥0∞} (h : c • μ ≤ ν) : ∀ T : ℕ,
    c ^ T • Measure.pi (fun _ : Fin T => μ) ≤ Measure.pi (fun _ : Fin T => ν)
  | 0 => by
    rw [pow_zero, one_smul, Measure.pi_of_empty, Measure.pi_of_empty]
  | T + 1 => by
    have ih := pi_smul_le h T
    have hμ := MeasurePreserving.symm _
      (measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) => μ) 0)
    have hν := MeasurePreserving.symm _
      (measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) => ν) 0)
    rw [← hμ.map_eq, ← hν.map_eq,
      ← Measure.map_smul _ (MeasurableEquiv.measurable _).aemeasurable]
    refine Measure.map_mono ?_ (MeasurableEquiv.measurable _)
    rw [pow_succ', ← smul_smul, ← Measure.prod_smul_right (c ^ T), ← Measure.prod_smul_left c]
    exact Measure.prod_mono h ih

/-- **R6 (i). `T` ULS steps.** For `0 ≤ p ≤ 1`, `ε ≥ 0` and every noise scale `s`, the
`T`-fold products of `N(0, s²)` and of the ULS output are
`(ε, 1 - (1 - p)^T)`-indistinguishable in both directions. The reason: the ULS output is
at least `(1 - p)` times `N(0, s²)`, so its product is at least `(1 - p)^T` times the
Gaussian product. -/
theorem uls_steps_dp (T : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (s : ℝ) :
    SymIndist (Curve.approx ε (ENNReal.ofReal (1 - (1 - p) ^ T)))
      (Measure.pi fun _ : Fin T => gaussR 0 s) (Measure.pi fun _ : Fin T => ulsOut p s) := by
  have hU : IsProbabilityMeasure (ulsOut p s) :=
    mix_isProbabilityMeasure _ (ENNReal.ofReal_le_one.mpr hp1) _ _
  have hle : (1 - ENNReal.ofReal p) • gaussR 0 s ≤ ulsOut p s :=
    Measure.le_iff'.mpr fun S => by
      rw [ulsOut, mix_apply, Measure.smul_apply, smul_eq_mul]; exact le_self_add
  have hc : (1 - ENNReal.ofReal p) ^ T ≤ 1 := pow_le_one₀ zero_le tsub_le_self
  have h := symIndist_of_smul_le hc (pi_smul_le hle T) hε
  have hq0 : 0 ≤ 1 - p := by linarith
  have e : 1 - (1 - ENNReal.ofReal p) ^ T = ENNReal.ofReal (1 - (1 - p) ^ T) := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow hq0,
      ENNReal.ofReal_sub _ hp0, ENNReal.ofReal_one]
  rwa [e] at h

/-- **R6 (iii). The `T`-step form of Conjecture 1 fails for some `δ`.** Let `K ≥ 2`,
`T ≥ 1`, `0 < p < 1` and `ε ≥ 0`. There are `δ` and `σ > 0` such that the `T`-fold ULS
pair with noise `σ` is `(ε, δ)`-indistinguishable in both directions, but the `T`-fold
ELS pair with noise `K σ` is not `(ε, δ)`-indistinguishable (direction "ELS bounded by the
Gaussian"). The proof takes `δ = 1 - (1 - p)^T`. -/
theorem conjecture_one_fails_steps {K T : ℕ} (hK : 2 ≤ K) (hT : 1 ≤ T) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ δ : ℝ≥0∞, ∃ σ : ℝ, 0 < σ ∧
      SymIndist (Curve.approx ε δ) (Measure.pi fun _ : Fin T => gaussR 0 σ)
        (Measure.pi fun _ : Fin T => ulsOut p σ) ∧
      ¬ Indist (Curve.approx ε δ) (Measure.pi fun _ : Fin T => gaussR 0 (K * σ))
        (Measure.pi fun _ : Fin T => elsOut K p (K * σ)) := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hTK : T < K * T := by nlinarith
  have hlt : (1 - p) ^ (K * T) < (1 - p) ^ T := pow_lt_pow_right_of_lt_one₀ hq0 hq1 hTK
  have hδ : ENNReal.ofReal (1 - (1 - p) ^ T) < ENNReal.ofReal (1 - (1 - p) ^ (K * T)) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith [pow_le_one₀ hq0.le hq1.le (n := T)])).mpr
      (by linarith)
  obtain ⟨s₀, hs₀, h⟩ := els_steps_not_dp_low_noise K T hp0.le hp1.le ε hδ
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  refine ⟨_, s₀ / (2 * K), by positivity, uls_steps_dp T hp0.le hp1.le hε _, ?_⟩
  have e : (K : ℝ) * (s₀ / (2 * K)) = s₀ / 2 := by field_simp
  rw [e]
  exact h _ (by positivity) (by linarith)

end DPLean.Literature
