import DPLean.Literature.ElsUlsRefute
import DPLean.Literature.ElsUlsPositive

/-!
# Conjecture 1 of Charles et al.: the infimum form for small `δ`

The objects are in `DPLean.Literature.ElsUlsDefs`. The file `ElsUlsRefute` proves two
one-step counterexamples to the literal statement `σ_ELS ≤ K σ_ULS`:

* the infimum form fails when `p ≤ δ < 1 - (1 - p)^K` (there `σ_ULS = 0`); here `δ` is
  at least the sampling rate `p`;
* the pointwise form fails for `K = 2`, `ε = 0`, `0 < p < 1` at every noise scale
  `σ > 0`, with `δ = ulsTV p σ` (`conjecture_one_fails_tv`).

This file joins the two. For `K = 2` and `ε = 0`, the **infimum form** fails for values of
`δ` that are as small as we want (`conjecture_one_inf_fails_small_delta`).

The proof uses only public theorems of the two files. Step 1: at noise `2σ`, ELS fails
`(0, δ)`-DP for every `δ` a little above `ulsTV p σ`, because the failure at
`δ = ulsTV p σ` is strict (`els_two_not_dp_above_tv`). Step 2: more noise never hurts
(`elsDP_mono_noise`), so `σ_ELS(0, δ) ≥ 2σ` (`sigmaELS_ge_of_not`). Step 3: `ulsTV p ·` is
continuous, so for `δ > ulsTV p σ` some noise `σ' < σ` is enough for ULS, and
`σ_ULS(0, δ) ≤ σ' < σ` (`exists_lt_ulsTV_lt`).

The same holds for small positive `ε` (part J). The failure of ELS at noise `2σ` is a
strict inequality on one test set, and `e^ε` is continuous at `ε = 0`. So for each such
`δ` there is `ε₀ > 0` such that the infimum form fails for every `0 ≤ ε < ε₀`
(`conjecture_one_inf_fails_pos_eps`). So there are counterexamples with `ε > 0` and `δ`
as small as we want (`conjecture_one_inf_fails_pos_eps_small_delta`).

What this file does NOT prove: it gives no small-`δ` counterexample for `K > 2` or for
`T ≥ 2` steps. The theorems
give no value for `ε₀`, and they do not find the largest `ε` for which a counterexample
exists: J2 gives only a sufficient interval. A numerical example (not a theorem): for
`K = 2`, `p = 0.5`, `ε = 1`, `δ = 0.4999` the one-step infimum form fails, so `ε` does
not have to be near `0`. The complete range in which the one-step statement holds for
`0 < δ < p` is open. The results show that a restriction to small `δ`, or to `ε > 0`, is
not enough to make the literal statement true.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DPLean.Literature

/-- **I1. The failure of ELS at noise `2σ` has slack.** For `σ > 0` and `0 < p < 1` there
is `δ₀ > ulsTV p σ` such that for every `δ < δ₀`, one ELS step with `K = 2` and noise `2σ`
is not `(0, δ)`-DP. -/
theorem els_two_not_dp_above_tv {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ δ₀ : ℝ≥0∞, ulsTV p σ < δ₀ ∧ ∀ δ, δ < δ₀ → ¬ ElsDP 2 p 0 δ (2 * σ) := by
  have h := els_two_not_dp_tv hσ hp0 hp1
  simp only [Indist, not_forall] at h
  obtain ⟨S, hS, hlt⟩ := h
  rw [not_le, Curve.approx_apply, Real.exp_zero, ENNReal.ofReal_one, one_mul] at hlt
  have hP : gaussR 0 (2 * σ) S ≠ ⊤ := measure_ne_top _ _
  refine ⟨elsOut 2 p (2 * σ) S - gaussR 0 (2 * σ) S, ?_, fun δ hδ hdp => ?_⟩
  · exact lt_tsub_iff_left.mpr hlt
  · have h1 := hdp.1 hS
    rw [Curve.approx_apply, Real.exp_zero, ENNReal.ofReal_one, one_mul] at h1
    have hle : gaussR 0 (2 * σ) S ≤ elsOut 2 p (2 * σ) S :=
      le_trans le_self_add hlt.le
    have h2 : gaussR 0 (2 * σ) S + δ < elsOut 2 p (2 * σ) S := by
      calc gaussR 0 (2 * σ) S + δ
          < gaussR 0 (2 * σ) S + (elsOut 2 p (2 * σ) S - gaussR 0 (2 * σ) S) :=
            ENNReal.add_lt_add_left hP hδ
        _ = elsOut 2 p (2 * σ) S := add_tsub_cancel_of_le hle
    exact absurd h1 (not_le.mpr h2)

/-- **I2. A lower bound for the ELS noise multiplier.** If one ELS step with noise `s` is
not `(ε, δ)`-DP, then no smaller positive noise is enough, so `σ_ELS(ε, δ) ≥ s`. -/
theorem sigmaELS_ge_of_not {K : ℕ} {p ε : ℝ} {δ : ℝ≥0∞} {s : ℝ}
    (h : ¬ ElsDP K p ε δ s) : ENNReal.ofReal s ≤ sigmaELS K p ε δ := by
  refine le_iInf₂ fun s' hs' => ENNReal.ofReal_le_ofReal ?_
  by_contra hlt
  exact h (elsDP_mono_noise hs'.1.le (not_le.mp hlt).le hs'.2)

/-- **I3. An upper bound for the ULS noise multiplier.** If one ULS step with noise
`s > 0` is `(ε, δ)`-DP, then `σ_ULS(ε, δ) ≤ s`. -/
theorem sigmaULS_le_of {p ε : ℝ} {δ : ℝ≥0∞} {s : ℝ} (hs : 0 < s) (h : UlsDP p ε δ s) :
    sigmaULS p ε δ ≤ ENNReal.ofReal s := by
  exact iInf₂_le s ⟨hs, h⟩

/-- The map `σ ↦ ulsTV p σ` along a filter on which `1 / (2σ)` converges. -/
private theorem tendsto_ulsTV_of {p : ℝ} {l : Filter ℝ} {a : ℝ}
    (hf : Tendsto (fun σ => 1 / (2 * σ)) l (𝓝 a)) :
    Tendsto (fun σ : ℝ => ulsTV p σ) l
      (𝓝 (ENNReal.ofReal p * (Curve.stdNormalCDF a - Curve.stdNormalCDF (-a)))) := by
  have h1 := (Curve.continuous_stdNormalCDF.tendsto a).comp hf
  have h2 := (Curve.continuous_stdNormalCDF.tendsto (-a)).comp hf.neg
  have h3 := ENNReal.Tendsto.sub h1 h2
    (Or.inl ((Curve.stdNormalCDF_lt_one _).trans ENNReal.one_lt_top).ne)
  exact ENNReal.Tendsto.const_mul h3 (Or.inr ENNReal.ofReal_ne_top)

/-- **I4. The ULS total variation tends to `0` when the noise grows.** -/
theorem tendsto_ulsTV_atTop (p : ℝ) : Tendsto (fun σ : ℝ => ulsTV p σ) atTop (𝓝 0) := by
  have hf : Tendsto (fun σ : ℝ => 1 / (2 * σ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)
  have := tendsto_ulsTV_of (p := p) hf
  simpa [neg_zero, tsub_self, mul_zero] using this

/-- **I5. A little less noise is still enough above the total variation.** For `σ > 0`
and `δ > ulsTV p σ` there is a noise scale `0 < σ' < σ` with `ulsTV p σ' < δ`. The reason:
`ulsTV p ·` is continuous at `σ`. -/
theorem exists_lt_ulsTV_lt {σ : ℝ} (hσ : 0 < σ) (p : ℝ) {δ : ℝ≥0∞} (h : ulsTV p σ < δ) :
    ∃ σ', 0 < σ' ∧ σ' < σ ∧ ulsTV p σ' < δ := by
  have hf : Tendsto (fun s : ℝ => 1 / (2 * s)) (𝓝[<] σ) (𝓝 (1 / (2 * σ))) := by
    have : ContinuousAt (fun s : ℝ => 1 / (2 * s)) σ := by
      fun_prop (disch := positivity)
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  have hT := tendsto_ulsTV_of (p := p) hf
  have hev : ∀ᶠ s in 𝓝[<] σ, ulsTV p s < δ := hT.eventually_lt_const h
  have hpos : ∀ᶠ s in 𝓝[<] σ, s ∈ Set.Ioo 0 σ := Ioo_mem_nhdsLT hσ
  obtain ⟨s, hs1, hs2⟩ := (hev.and hpos).exists
  exact ⟨s, hs2.1, hs2.2, hs1⟩

/-- **I6. The infimum form fails for `K = 2`, `ε = 0`, just above the total variation.**
For `σ > 0` and `0 < p < 1` there is `δ₀ > ulsTV p σ` such that for every `δ` with
`ulsTV p σ < δ < δ₀`: `σ_ELS(0, δ) ≤ 2 σ_ULS(0, δ)` is false. For such `δ` we have
`σ_ULS(0, δ) < σ` and `σ_ELS(0, δ) ≥ 2σ`. -/
theorem conjecture_one_inf_fails_tv {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    ∃ δ₀ : ℝ≥0∞, ulsTV p σ < δ₀ ∧ ∀ δ, ulsTV p σ < δ → δ < δ₀ →
      ¬ (sigmaELS 2 p 0 δ ≤ 2 * sigmaULS p 0 δ) := by
  obtain ⟨δ₀, hδ₀, hnot⟩ := els_two_not_dp_above_tv hσ hp0 hp1
  refine ⟨δ₀, hδ₀, fun δ hlo hhi hle => ?_⟩
  -- ELS needs noise at least `2σ`
  have hE : ENNReal.ofReal (2 * σ) ≤ sigmaELS 2 p 0 δ :=
    sigmaELS_ge_of_not (hnot δ hhi)
  -- ULS is fine with some noise `σ' < σ`
  obtain ⟨σ', hσ'0, hσ'σ, hσ'δ⟩ := exists_lt_ulsTV_lt hσ p hlo
  have hU : UlsDP p 0 δ σ' :=
    (uls_dp_tv hp0.le hp1.le hσ'0).mono (Curve.approx_mono le_rfl hσ'δ.le)
  have hU' : sigmaULS p 0 δ ≤ ENNReal.ofReal σ' := sigmaULS_le_of hσ'0 hU
  have hlt : ENNReal.ofReal (2 * σ') < ENNReal.ofReal (2 * σ) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal σ' = ENNReal.ofReal (2 * σ') := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have : sigmaELS 2 p 0 δ < sigmaELS 2 p 0 δ :=
    calc sigmaELS 2 p 0 δ ≤ 2 * sigmaULS p 0 δ := hle
      _ ≤ 2 * ENNReal.ofReal σ' := by gcongr
      _ = ENNReal.ofReal (2 * σ') := h2
      _ < ENNReal.ofReal (2 * σ) := hlt
      _ ≤ sigmaELS 2 p 0 δ := hE
  exact lt_irrefl _ this

/-- **I7. The infimum form fails for `K = 2`, `ε = 0`, for arbitrarily small `δ`.** For
`0 < p < 1` and every `η > 0` there is `δ` with `0 < δ < η` such that
`σ_ELS(0, δ) ≤ 2 σ_ULS(0, δ)` is false. -/
theorem conjecture_one_inf_fails_small_delta {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ, 0 < δ ∧ δ < η ∧ ¬ (sigmaELS 2 p 0 δ ≤ 2 * sigmaULS p 0 δ) := by
  -- a noise scale `σ > 0` with `ulsTV p σ < η`
  obtain ⟨σ, hση, hσ⟩ :=
    (((tendsto_ulsTV_atTop p).eventually_lt_const hη).and (eventually_gt_atTop 0)).exists
  obtain ⟨δ₀, hδ₀, hfail⟩ := conjecture_one_inf_fails_tv hσ hp0 hp1
  obtain ⟨δ, hlo, hhi⟩ := exists_between (lt_min hδ₀ hση)
  exact ⟨δ, lt_of_le_of_lt zero_le hlo, hhi.trans_le (min_le_right _ _),
    hfail δ hlo (hhi.trans_le (min_le_left _ _))⟩

/-! ### J. Small positive `ε` -/

/-- **J1. The failure of ELS at noise `2σ` persists for small `ε`.** For `σ > 0` and
`0 < p < 1` there is `δ₀ > ulsTV p σ` such that for every `δ < δ₀` there is `ε₀ > 0` with:
for every `ε < ε₀`, one ELS step with `K = 2` and noise `2σ` is not `(ε, δ)`-DP. -/
theorem els_two_not_dp_pos_eps {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ δ₀ : ℝ≥0∞, ulsTV p σ < δ₀ ∧ ∀ δ, δ < δ₀ →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, ε < ε₀ → ¬ ElsDP 2 p ε δ (2 * σ) := by
  have h := els_two_not_dp_tv hσ hp0 hp1
  simp only [Indist, not_forall] at h
  obtain ⟨S, hS, hlt⟩ := h
  rw [not_le, Curve.approx_apply, Real.exp_zero, ENNReal.ofReal_one, one_mul] at hlt
  have hP : gaussR 0 (2 * σ) S ≠ ⊤ := measure_ne_top _ _
  refine ⟨elsOut 2 p (2 * σ) S - gaussR 0 (2 * σ) S, lt_tsub_iff_left.mpr hlt,
    fun δ hδ => ?_⟩
  -- the bound on `S` is continuous in `ε`, and the failure at `ε = 0` is strict
  have hT : Tendsto (fun ε : ℝ => ENNReal.ofReal (Real.exp ε) * gaussR 0 (2 * σ) S + δ)
      (𝓝[>] 0) (𝓝 (gaussR 0 (2 * σ) S + δ)) := by
    have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal (Real.exp ε)) (𝓝[>] 0) (𝓝 1) := by
      have h0 := (ENNReal.continuous_ofReal.comp Real.continuous_exp).tendsto 0
      simp only [Function.comp_def, Real.exp_zero, ENNReal.ofReal_one] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have h2 := (ENNReal.Tendsto.mul_const h1 (Or.inr hP)).add_const δ
    rwa [one_mul] at h2
  obtain ⟨ε₀, hlt₀, hε₀⟩ :=
    ((hT.eventually_lt_const (lt_tsub_iff_left.mp hδ)).and self_mem_nhdsWithin).exists
  refine ⟨ε₀, hε₀, fun ε hε hdp => ?_⟩
  have h1 := hdp.1 hS
  rw [Curve.approx_apply] at h1
  have h2 : ENNReal.ofReal (Real.exp ε) * gaussR 0 (2 * σ) S + δ ≤
      ENNReal.ofReal (Real.exp ε₀) * gaussR 0 (2 * σ) S + δ := by gcongr
  exact absurd (h1.trans h2) (not_le.mpr hlt₀)

/-- **J2. The infimum form fails for `K = 2` and small `ε ≥ 0`, just above the total
variation.** For `σ > 0` and `0 < p < 1` there is `δ₀ > ulsTV p σ` such that for every `δ`
with `ulsTV p σ < δ < δ₀` there is `ε₀ > 0` with: for every `0 ≤ ε < ε₀`,
`σ_ELS(ε, δ) ≤ 2 σ_ULS(ε, δ)` is false. -/
theorem conjecture_one_inf_fails_pos_eps {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    ∃ δ₀ : ℝ≥0∞, ulsTV p σ < δ₀ ∧ ∀ δ, ulsTV p σ < δ → δ < δ₀ →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 ≤ ε → ε < ε₀ →
        ¬ (sigmaELS 2 p ε δ ≤ 2 * sigmaULS p ε δ) := by
  obtain ⟨δ₀, hδ₀, hnot⟩ := els_two_not_dp_pos_eps hσ hp0 hp1
  refine ⟨δ₀, hδ₀, fun δ hlo hhi => ?_⟩
  obtain ⟨ε₀, hε₀, hnotε⟩ := hnot δ hhi
  refine ⟨ε₀, hε₀, fun ε hε hεlt hle => ?_⟩
  -- ELS needs noise at least `2σ`
  have hE : ENNReal.ofReal (2 * σ) ≤ sigmaELS 2 p ε δ := sigmaELS_ge_of_not (hnotε ε hεlt)
  -- ULS is fine with some noise `σ' < σ`
  obtain ⟨σ', hσ'0, hσ'σ, hσ'δ⟩ := exists_lt_ulsTV_lt hσ p hlo
  have hU : UlsDP p ε δ σ' :=
    (uls_dp_tv hp0.le hp1.le hσ'0).mono (Curve.approx_mono hε hσ'δ.le)
  have hU' : sigmaULS p ε δ ≤ ENNReal.ofReal σ' := sigmaULS_le_of hσ'0 hU
  have hlt : ENNReal.ofReal (2 * σ') < ENNReal.ofReal (2 * σ) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal σ' = ENNReal.ofReal (2 * σ') := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have : sigmaELS 2 p ε δ < sigmaELS 2 p ε δ :=
    calc sigmaELS 2 p ε δ ≤ 2 * sigmaULS p ε δ := hle
      _ ≤ 2 * ENNReal.ofReal σ' := by gcongr
      _ = ENNReal.ofReal (2 * σ') := h2
      _ < ENNReal.ofReal (2 * σ) := hlt
      _ ≤ sigmaELS 2 p ε δ := hE
  exact lt_irrefl _ this

/-- **J3. The infimum form fails for `K = 2` with `ε > 0` and arbitrarily small `δ`.** For
`0 < p < 1` and every `η > 0` there are `ε > 0` and `δ` with `0 < δ < η` such that
`σ_ELS(ε, δ) ≤ 2 σ_ULS(ε, δ)` is false. -/
theorem conjecture_one_inf_fails_pos_eps_small_delta {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ≥0∞, 0 < δ ∧ δ < η ∧
      ¬ (sigmaELS 2 p ε δ ≤ 2 * sigmaULS p ε δ) := by
  -- a noise scale `σ > 0` with `ulsTV p σ < η`
  obtain ⟨σ, hση, hσ⟩ :=
    (((tendsto_ulsTV_atTop p).eventually_lt_const hη).and (eventually_gt_atTop 0)).exists
  obtain ⟨δ₀, hδ₀, hfail⟩ := conjecture_one_inf_fails_pos_eps hσ hp0 hp1
  obtain ⟨δ, hlo, hhi⟩ := exists_between (lt_min hδ₀ hση)
  obtain ⟨ε₀, hε₀, hfailε⟩ := hfail δ hlo (hhi.trans_le (min_le_left _ _))
  exact ⟨ε₀ / 2, half_pos hε₀, δ, lt_of_le_of_lt zero_le hlo,
    hhi.trans_le (min_le_right _ _), hfailε _ (half_pos hε₀).le (half_lt_self hε₀)⟩

end DPLean.Literature
