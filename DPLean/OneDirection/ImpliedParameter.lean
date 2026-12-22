import DPLean.OneDirection.ImpliedGDP

/-!
# The implied GDP parameter as a function

`gdpProfile ε μ` is the GDP profile with the correct value at `μ = 0`. For two probability
measures with `H_ε(P ‖ Q) < 1` there is exactly one `μ ≥ 0` with `H_ε(P ‖ Q) = gdpProfile ε μ`.
This `μ` is `impliedGDP P Q ε`. The main theorem: for Gaussian noise with a random shift, the
function `ε ↦ impliedGDP M N ε` is monotone on the full real line.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

/-- The `(ε, δ)` profile of `μ`-GDP, with the value `(1 - e^ε)₊` at `μ = 0`. -/
noncomputable def gdpProfile (ε μ : ℝ) : ℝ≥0∞ :=
  if μ = 0 then ENNReal.ofReal (1 - Real.exp ε) else deltaGauss ε μ

/-! ### The profile as a call price -/

/-- At `μ = 0` the call price is `(1 - c)₊`. -/
lemma gaussCall_zero (c : ℝ) : gaussCall 0 c = max (1 - c) 0 := by
  simp [gaussCall]

/-- One formula for the profile at each `μ ≥ 0`. -/
lemma gdpProfile_eq_ofReal {μ : ℝ} (hμ : 0 ≤ μ) (ε : ℝ) :
    gdpProfile ε μ = ENNReal.ofReal (gaussCall μ (Real.exp ε)) := by
  rcases hμ.eq_or_lt with rfl | hμ
  · rw [gdpProfile, ite_eq_left rfl, gaussCall_zero]
    rcases le_total (1 - Real.exp ε) 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    · rw [max_eq_left h]
  · rw [gdpProfile, ite_eq_right hμ.ne', ofReal_gaussCall hμ]

lemma gdpProfile_of_pos {μ : ℝ} (hμ : 0 < μ) (ε : ℝ) : gdpProfile ε μ = deltaGauss ε μ :=
  ite_eq_right hμ.ne'

/-- The price is close to `(1 - c)₊` for small `μ`. -/
lemma abs_gaussCall_sub_zero_le {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (c : ℝ) :
    |gaussCall μ c - gaussCall 0 c| ≤ 3 / 2 * μ := by
  have hi : ∀ m, Integrable (fun x => max (gstep m x - c) 0) (gaussianReal 0 1) := fun m =>
    ((integrable_gstep m).sub (integrable_const c)).pos_part
  have h0 : ∀ x, gstep 0 x = 1 := fun x => by simp [gstep]
  have e : gaussCall μ c - gaussCall 0 c
      = ∫ x, (max (gstep μ x - c) 0 - max (gstep 0 x - c) 0) ∂(gaussianReal 0 1) :=
    (integral_sub (hi μ) (hi 0)).symm
  rw [e]
  refine (abs_integral_le_integral_abs).trans (le_trans ?_ (integral_abs_gstep_sub_one hμ hμ1))
  refine integral_mono ((hi μ).sub (hi 0)).abs
    ((integrable_gstep μ).sub (integrable_const 1)).abs fun x => ?_
  have h := abs_max_sub_max_le_abs (gstep μ x - c) (gstep 0 x - c) 0
  have e1 : gstep μ x - c - (gstep 0 x - c) = gstep μ x - 1 := by rw [h0]; ring
  rwa [e1] at h

/-- The call price is continuous in `μ` on `[0, ∞)`. -/
lemma continuousOn_gaussCall_Ici (c : ℝ) : ContinuousOn (fun μ => gaussCall μ c) (Ici 0) := by
  intro μ hμ
  rcases (mem_Ici.1 hμ).eq_or_lt with rfl | hμ
  · rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
    have hlin : Tendsto (fun μ : ℝ => 3 / 2 * μ) (𝓝[≥] 0) (𝓝 0) := by
      have : Continuous fun μ : ℝ => 3 / 2 * μ := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlin
    filter_upwards [Icc_mem_nhdsGE (zero_lt_one' ℝ)] with ν hν
    rcases hν.1.eq_or_lt with rfl | h
    · simp
    · exact abs_gaussCall_sub_zero_le h hν.2 c
  · exact ((continuousOn_gaussCall c).continuousAt (Ioi_mem_nhds hμ)).continuousWithinAt

/-- The call price is strictly increasing in `μ` on `[0, ∞)`. -/
lemma gaussCall_strictMonoOn_Ici {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (fun μ => gaussCall μ c) (Ici 0) := by
  intro μ₁ h1 μ₂ _ h12
  rcases (mem_Ici.1 h1).eq_or_lt with rfl | h1
  · -- the value at `0` is the limit of smaller values
    have hlim : Tendsto (fun μ => gaussCall μ c) (𝓝[>] 0) (𝓝 (gaussCall 0 c)) :=
      ((continuousOn_gaussCall_Ici c) 0 self_mem_Ici).mono_left
        (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have h2 : (0 : ℝ) < μ₂ / 2 := half_pos h12
    refine lt_of_le_of_lt (le_of_tendsto hlim ?_)
      (gaussCall_strictMono hc h2 (half_lt_self h12))
    filter_upwards [Ioo_mem_nhdsGT h2] with ν hν using (gaussCall_strictMono hc hν.1 hν.2).le
  · exact gaussCall_strictMono hc h1 h12

/-- The call price tends to `1` for large `μ`. -/
lemma tendsto_gaussCall_atTop (ε : ℝ) :
    Tendsto (fun μ => gaussCall μ (Real.exp ε)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun μ : ℝ => -ε / μ) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun μ : ℝ => μ / 2) atTop atTop := tendsto_id.atTop_div_const two_pos
  have hp := tendsto_Phi_atTop.comp (h1.add_atTop h2)
  have hm := tendsto_Phi_atBot.comp (h1.add_atBot (tendsto_neg_atTop_atBot.comp h2))
  have h := hp.sub (hm.const_mul (Real.exp ε))
  rw [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with μ hμ
  rw [gaussCall_eq hμ, sub_eq_add_neg (-ε / μ)]
  rfl

/-- The symmetry of the Gaussian pair, with the point `μ = 0`. -/
lemma gaussCall_neg_of_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (ε : ℝ) :
    gaussCall μ (Real.exp ε) = 1 - Real.exp ε + Real.exp ε * gaussCall μ (Real.exp (-ε)) := by
  rcases hμ.eq_or_lt with rfl | hμ
  · have e : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
    rw [gaussCall_zero, gaussCall_zero, mul_max_of_nonneg _ _ (Real.exp_pos ε).le, mul_sub, e,
      mul_one, mul_zero, ← max_add_add_left]
    rw [max_comm]
    congr 1 <;> ring
  · exact gaussCall_neg hμ ε

theorem gdpProfile_strictMonoOn (ε : ℝ) : StrictMonoOn (gdpProfile ε) (Ici 0) := by
  intro μ₁ h1 μ₂ h2 h12
  rw [gdpProfile_eq_ofReal h1, gdpProfile_eq_ofReal h2]
  have h := gaussCall_strictMonoOn_Ici (Real.exp_pos ε) h1 h2 h12
  exact (ENNReal.ofReal_lt_ofReal_iff ((gaussCall_nonneg _ _).trans_lt h)).2 h

theorem continuousOn_gdpProfile (ε : ℝ) : ContinuousOn (gdpProfile ε) (Ici 0) :=
  (ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_gaussCall_Ici (Real.exp ε))).congr
    fun _ hμ => gdpProfile_eq_ofReal hμ ε

lemma tendsto_gdpProfile_atTop (ε : ℝ) : Tendsto (gdpProfile ε) atTop (𝓝 1) := by
  have h := (ENNReal.continuous_ofReal.tendsto 1).comp (tendsto_gaussCall_atTop ε)
  rw [ENNReal.ofReal_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with μ hμ using (gdpProfile_eq_ofReal hμ ε).symm

/-! ### General facts on the divergence of two probability measures -/

section Pair

variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}

/-- The full space gives the lower bound `(1 - e^ε)₊`. -/
lemma ofReal_one_sub_exp_le_hockeyStick [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ε : ℝ) : ENNReal.ofReal (1 - Real.exp ε) ≤ hockeyStick ε P Q := by
  have h := apply_le_hockeyStick ε P Q MeasurableSet.univ
  rw [measure_univ, measure_univ, mul_one] at h
  rw [ENNReal.ofReal_sub _ (Real.exp_pos ε).le, ENNReal.ofReal_one]
  exact tsub_le_iff_left.2 h

lemma hockeyStick_le_one [IsProbabilityMeasure P] (ε : ℝ) : hockeyStick ε P Q ≤ 1 :=
  iSup₂_le fun _ _ => tsub_le_self.trans prob_le_one

/-- Exchange of the two measures: a bound `a` at `-ε` gives the bound `1 - e^ε + e^ε a` at `ε`. -/
lemma hockeyStick_swap_le_ofReal [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε a : ℝ}
    (ha : 0 ≤ a) (h : hockeyStick (-ε) P Q ≤ ENNReal.ofReal a) :
    hockeyStick ε Q P ≤ ENNReal.ofReal (1 - Real.exp ε + Real.exp ε * a) := by
  have e : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
  -- the new bound is not negative
  have h0 : 0 ≤ 1 - Real.exp ε + Real.exp ε * a := by
    have h1 := (ENNReal.ofReal_le_ofReal_iff ha).1
      ((ofReal_one_sub_exp_le_hockeyStick (-ε)).trans h)
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos ε).le
    linear_combination h2 + e
  rw [hockeyStick_le_iff, indist_approx_iff] at h ⊢
  intro S hS
  -- use the bound for the complement of `S`
  have hc := h Sᶜ hS.compl
  rw [← ofReal_measureReal, ← ofReal_measureReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_add (by positivity) ha] at hc
  rw [← ofReal_measureReal, ← ofReal_measureReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_add (by positivity) h0]
  rw [ENNReal.ofReal_le_ofReal_iff (add_nonneg (by positivity) ha),
    probReal_compl_eq_one_sub hS, probReal_compl_eq_one_sub hS] at hc
  refine ENNReal.ofReal_le_ofReal ?_
  have hm := mul_le_mul_of_nonneg_left hc (Real.exp_pos ε).le
  linear_combination hm + (1 - Q.real S) * e

/-- **Exchange of the two measures, exact form**: `H_ε(Q ‖ P) = 1 - e^ε + e^ε H_{-ε}(P ‖ Q)`. -/
lemma toReal_hockeyStick_swap [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (ε : ℝ) :
    (hockeyStick ε Q P).toReal
      = 1 - Real.exp ε + Real.exp ε * (hockeyStick (-ε) P Q).toReal := by
  have hle : ∀ (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (ε : ℝ),
      (hockeyStick ε Q P).toReal
        ≤ 1 - Real.exp ε + Real.exp ε * (hockeyStick (-ε) P Q).toReal := by
    intro P Q _ _ ε
    have hf : hockeyStick (-ε) P Q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
      (hockeyStick_le_one _)
    have h := hockeyStick_swap_le_ofReal ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hf).ge
    refine ENNReal.toReal_le_of_le_ofReal ?_ h
    have h1 := (ENNReal.ofReal_le_iff_le_toReal hf).1
      (ofReal_one_sub_exp_le_hockeyStick (P := P) (Q := Q) (-ε))
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos ε).le
    have e : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
    linear_combination h2 + e
  refine le_antisymm (hle P Q ε) ?_
  have h := hle Q P (-ε)
  rw [neg_neg] at h
  have h2 := mul_le_mul_of_nonneg_left h (Real.exp_pos ε).le
  have e : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
  linear_combination h2 + ((hockeyStick ε Q P).toReal - 1) * e

/-- The parameter `μ` of `(P, Q)` at `-ε` is the parameter of `(Q, P)` at `ε`. -/
lemma hockeyStick_swap_eq_gdpProfile [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε μ : ℝ} (hμ : 0 ≤ μ) (h : hockeyStick (-ε) P Q = gdpProfile (-ε) μ) :
    hockeyStick ε Q P = gdpProfile ε μ := by
  have hf : hockeyStick ε Q P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hockeyStick_le_one _)
  rw [← ENNReal.ofReal_toReal hf, toReal_hockeyStick_swap (P := P) (Q := Q), h,
    gdpProfile_eq_ofReal hμ, gdpProfile_eq_ofReal hμ, ENNReal.toReal_ofReal (gaussCall_nonneg _ _),
    ← gaussCall_neg_of_nonneg hμ]

/-- If `Q` is absolutely continuous with respect to `P`, then `H_ε(P ‖ Q) < 1`. -/
lemma hockeyStick_lt_one_of_absolutelyContinuous [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hQP : Q ≪ P) (ε : ℝ) : hockeyStick ε P Q < 1 := by
  -- a set with small `P` has `Q` less than `1/2`
  have hden : ∀ S, Q S = ∫⁻ x in S, Q.rnDeriv P x ∂P := fun S => by
    rw [← withDensity_apply' _ S, Measure.withDensity_rnDeriv_eq _ _ hQP]
  obtain ⟨η, hη, hsmall⟩ := exists_pos_setLIntegral_lt_of_measure_lt (μ := P)
    (f := Q.rnDeriv P) (Measure.lintegral_rnDeriv_lt_top Q P).ne (ε := 2⁻¹) (by simp)
  simp_rw [← hden] at hsmall
  set c := ENNReal.ofReal (Real.exp ε) with hc
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos ε)).ne'
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  -- the uniform gap
  set t := min η (c * 2⁻¹) with ht
  have ht0 : t ≠ 0 := (lt_min hη (ENNReal.mul_pos hc0 (by simp))).ne'
  refine lt_of_le_of_lt (iSup₂_le fun S hS => ?_)
    (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero ht0)
  by_cases hPS : P Sᶜ < η
  · -- `Q S > 1/2`, so the second term is at least `c / 2`
    have h1 : 2⁻¹ ≤ Q S := by
      have h2 : Q S = 1 - Q Sᶜ := by
        rw [prob_compl_eq_one_sub hS, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
      rw [h2, ← ENNReal.one_sub_inv_two]
      exact tsub_le_tsub_left (hsmall _ hPS).le _
    exact tsub_le_tsub prob_le_one ((min_le_right _ _).trans (by gcongr))
  · -- `P S ≤ 1 - η`
    refine tsub_le_self.trans ?_
    have h2 : P S = 1 - P Sᶜ := by
      rw [prob_compl_eq_one_sub hS, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
    rw [h2]
    exact tsub_le_tsub_left ((min_le_left _ _).trans (not_lt.1 hPS)) _

end Pair

/-! ### The implied parameter -/

/-- Existence and uniqueness of the implied parameter at one `ε`. -/
theorem existsUnique_impliedGDP {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε : ℝ} (h : hockeyStick ε P Q < 1) :
    ∃! μ : ℝ, 0 ≤ μ ∧ hockeyStick ε P Q = gdpProfile ε μ := by
  -- intermediate value theorem on `[0, b]`, where the profile at `b` is above the divergence
  obtain ⟨b, hb, hb0⟩ := (((tendsto_gdpProfile_atTop ε).eventually (lt_mem_nhds h)).and
    (eventually_ge_atTop 0)).exists
  have h0 : gdpProfile ε 0 ≤ hockeyStick ε P Q := by
    rw [gdpProfile, ite_eq_left rfl]; exact ofReal_one_sub_exp_le_hockeyStick ε
  obtain ⟨μ, hμ, hμe⟩ := intermediate_value_Icc hb0
    ((continuousOn_gdpProfile ε).mono Icc_subset_Ici_self) ⟨h0, hb.le⟩
  refine ⟨μ, ⟨hμ.1, hμe.symm⟩, fun ν hν => ?_⟩
  exact (gdpProfile_strictMonoOn ε).injOn (mem_Ici.2 hν.1) (mem_Ici.2 hμ.1)
    (hν.2.symm.trans hμe.symm)

open Classical in
/-- The implied GDP parameter of the pair `(P, Q)` at `ε` (and `0` if there is none). -/
noncomputable def impliedGDP {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) (ε : ℝ) : ℝ :=
  if h : ∃ μ : ℝ, 0 ≤ μ ∧ hockeyStick ε P Q = gdpProfile ε μ then h.choose else 0

/-- The implied parameter has the defining property if the divergence is less than `1`. -/
lemma impliedGDP_spec_of_lt_one {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε : ℝ} (h : hockeyStick ε P Q < 1) :
    0 ≤ impliedGDP P Q ε ∧ hockeyStick ε P Q = gdpProfile ε (impliedGDP P Q ε) := by
  have hex := (existsUnique_impliedGDP P Q h).exists
  rw [impliedGDP, dite_eq_left hex]
  exact hex.choose_spec

/-- A parameter with the defining property is the implied parameter. -/
lemma impliedGDP_eq_of_eq {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω} {ε μ : ℝ}
    (hμ : 0 ≤ μ) (h : hockeyStick ε P Q = gdpProfile ε μ) : impliedGDP P Q ε = μ := by
  have hex : ∃ μ : ℝ, 0 ≤ μ ∧ hockeyStick ε P Q = gdpProfile ε μ := ⟨μ, hμ, h⟩
  rw [impliedGDP, dite_eq_left hex]
  exact (gdpProfile_strictMonoOn ε).injOn (mem_Ici.2 hex.choose_spec.1) (mem_Ici.2 hμ)
    (hex.choose_spec.2.symm.trans h)

variable {ι : Type*} [Fintype ι]

/-- The centred noise is absolutely continuous with respect to each shifted noise. -/
lemma noisePi_absolutelyContinuous_shift (s : ι → ℝ≥0) (hs : ∀ i, s i ≠ 0) (v : ι → ℝ) :
    noisePi s ≪ Measure.pi fun i => gaussianReal (v i) (s i ^ 2) := by
  rw [noisePi_eq_map s hs, ← map_scale_pi s hs v]
  refine Measure.AbsolutelyContinuous.map ?_ (scaleEquiv s hs).measurable
  rw [pi_gaussian_eq_withDensity fun i => v i / s i]
  refine withDensity_absolutelyContinuous' ?_ (ae_of_all _ fun x => ?_)
  · exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_expo.comp (measurable_const.prodMk measurable_id)))).aemeasurable
  · exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

/-- The centred noise is absolutely continuous with respect to the noise with a random shift. -/
lemma noisePi_absolutelyContinuous_shiftMix (π : Measure (ι → ℝ)) [IsProbabilityMeasure π]
    (s : ι → ℝ≥0) (hs : ∀ i, s i ≠ 0) : noisePi s ≪ shiftMix π s := by
  refine Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_
  have hm : Measurable fun v : ι → ℝ => (Measure.pi fun i => gaussianReal (v i) (s i ^ 2)) S :=
    (Measure.measurable_coe hS).comp (measurable_pi_gaussian _)
  rw [shiftMix_apply _ _ hS, lintegral_eq_zero_iff hm] at h0
  obtain ⟨v, hv⟩ := h0.exists
  exact noisePi_absolutelyContinuous_shift s hs v hv

theorem hockeyStick_shiftMix_lt_one (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] (s : ι → ℝ≥0)
    (hs : ∀ i, s i ≠ 0) (ε : ℝ) : hockeyStick ε (shiftMix π s) (noisePi s) < 1 := by
  have := isProbabilityMeasure_noisePi s
  have := isProbabilityMeasure_shiftMix π s
  exact hockeyStick_lt_one_of_absolutelyContinuous (noisePi_absolutelyContinuous_shiftMix π s hs) ε

theorem impliedGDP_spec (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] (s : ι → ℝ≥0)
    (hs : ∀ i, s i ≠ 0) (ε : ℝ) :
    0 ≤ impliedGDP (shiftMix π s) (noisePi s) ε ∧
      hockeyStick ε (shiftMix π s) (noisePi s) =
        gdpProfile ε (impliedGDP (shiftMix π s) (noisePi s) ε) := by
  have := isProbabilityMeasure_noisePi s
  have := isProbabilityMeasure_shiftMix π s
  exact impliedGDP_spec_of_lt_one (hockeyStick_shiftMix_lt_one π s hs ε)

/-- **The implied GDP parameter is monotone in `ε`**, on the full real line, for each law of the
random shift. -/
theorem monotone_impliedGDP (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] (s : ι → ℝ≥0)
    (hs : ∀ i, s i ≠ 0) : Monotone (impliedGDP (shiftMix π s) (noisePi s)) := by
  intro ε ε₀ hε
  obtain ⟨h0, h1⟩ := impliedGDP_spec π s hs ε
  obtain ⟨h0', h1'⟩ := impliedGDP_spec π s hs ε₀
  -- each `m` above the parameter at `ε₀` is a certificate at `ε₀`, so it is one at `ε`
  refine le_of_forall_gt_imp_ge_of_dense fun m hm => ?_
  have hm0 := h0'.trans_lt hm
  have hcert : hockeyStick ε₀ (shiftMix π s) (noisePi s) ≤ deltaGauss ε₀ m := by
    rw [h1', ← gdpProfile_of_pos hm0]
    exact (gdpProfile_strictMonoOn ε₀ (mem_Ici.2 h0') (mem_Ici.2 hm0.le) hm).le
  have h := one_point_certificate π s hs hm0 hε hcert
  rw [h1, ← gdpProfile_of_pos hm0] at h
  exact ((gdpProfile_strictMonoOn ε).le_iff_le (mem_Ici.2 h0) (mem_Ici.2 hm0.le)).1 h

/-- The parameter of the add direction at `ε` is the one of the remove direction at `-ε`. With
`monotone_impliedGDP` this contains the one-direction theorem: `μ(-ε) ≤ μ(ε)` for `ε ≥ 0`. -/
theorem impliedGDP_add (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] (s : ι → ℝ≥0)
    (hs : ∀ i, s i ≠ 0) (ε : ℝ) :
    impliedGDP (noisePi s) (shiftMix π s) ε = impliedGDP (shiftMix π s) (noisePi s) (-ε) := by
  have := isProbabilityMeasure_noisePi s
  have := isProbabilityMeasure_shiftMix π s
  obtain ⟨h0, h1⟩ := impliedGDP_spec π s hs (-ε)
  exact impliedGDP_eq_of_eq h0 (hockeyStick_swap_eq_gdpProfile h0 h1)

end DPLean
