import DPLean.OneDirection.StrictCrossing

/-!
# The exact range of the implied GDP parameter

Let `N` be Gaussian noise with finitely many independent coordinates and standard deviations `s i > 0`. Let `M` be the law of an
independent random shift `V` plus this noise. Put `U = V / s`: each coordinate of the shift is divided by its standard deviation.
Two numbers decide which GDP curves cross the privacy curve of `(M, N)`:

* `innerRadius` `r`: the distance from `0` to the convex hull of the support of `U`;
* `outerRadius` `a`: the essential supremum of `‖U‖` (it can be `∞`).

If `V` is not constant, then `r < a`, and for each `μ > 0`:

* `μ ≤ r`: the `μ`-GDP curve is strictly below the privacy curve at all points;
* `r < μ < a`: the curves cross exactly once, and strictly;
* `a ≤ μ`: the `μ`-GDP curve is strictly above the privacy curve at all points.

So the implied GDP parameter has the limits `r` (for `ε → -∞`) and `a` (for `ε → ∞`), and it is strictly increasing where it is
positive. The crossing of deterministic batches and Poisson sampling at the rate `1 / T`, for `T ≥ 2`, was published earlier by
the SOTA project (see `DPSGDCrossing.lean`).

Examples with unit shifts and one common noise `σ > 0`:

* independent Poisson sampling with a rate `q < 1`: `r = 0`, because the shift is zero with a positive probability;
* the same with `q = 1`: `r = a = √T / σ`;
* random allocation of one participation to `T` steps: `r = 1 / (σ √T)` and `a = 1 / σ`. For `T = 1` they are equal.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace DPLean

variable {ι : Type*} [Fintype ι]

/-- The law of the shift in units of the noise, on the Euclidean space. All `s i` must be positive: a coordinate with `s i = 0`
becomes zero here, because `v / 0 = 0` in Lean. -/
noncomputable def whitened (π : Measure (ι → ℝ)) (s : ι → ℝ≥0) : Measure (EuclideanSpace ℝ ι) :=
  π.map fun v => WithLp.toLp 2 fun i => v i / (s i : ℝ)

/-- The distance from `0` to the convex hull of the support of the whitened shift. -/
noncomputable def innerRadius (π : Measure (ι → ℝ)) (s : ι → ℝ≥0) : ℝ :=
  Metric.infDist 0 (convexHull ℝ (whitened π s).support)

/-- The essential supremum of the norm of the whitened shift. -/
noncomputable def outerRadius (π : Measure (ι → ℝ)) (s : ι → ℝ≥0) : ℝ≥0∞ :=
  essSup (fun u => ‖u‖ₑ) (whitened π s)

/-- A vector of coordinates as a point of the Euclidean space. -/
private noncomputable abbrev toE (v : ι → ℝ) : EuclideanSpace ℝ ι := WithLp.toLp 2 v

omit [Fintype ι] in
private lemma measurable_toE : Measurable (toE : (ι → ℝ) → EuclideanSpace ℝ ι) := by
  unfold toE; fun_prop

private lemma expo_eq_inner (v x : ι → ℝ) : expo v x = ⟪toE v, toE x⟫ - ‖toE v‖ ^ 2 / 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, expo, Finset.sum_sub_distrib,
    Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

/-- A linear functional of norm `1` of a standard Gaussian vector is a standard Gaussian. -/
private lemma map_inner_stdPi {c : EuclideanSpace ℝ ι} (hc : ‖c‖ = 1) :
    (stdPi ι).map (fun x => ⟪c, toE x⟫) = gaussianReal 0 1 := by
  have h1 : (fun x : ι → ℝ => ⟪c, toE x⟫) = (innerSL ℝ c) ∘ toE := rfl
  rw [h1, ← Measure.map_map (by fun_prop) measurable_toE, stdPi, map_pi_eq_stdGaussian,
    IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
    innerSL_apply_norm, hc]
  simp

private lemma pi_gaussian_eq_map_add (v : ι → ℝ) :
    (Measure.pi fun i => gaussianReal (v i) 1) = (stdPi ι).map (fun x => x + v) := by
  have h2 : ∀ i, (gaussianReal 0 1).map (fun x => x + v i) = gaussianReal (v i) 1 := by
    intro i; rw [gaussianReal_map_add_const, zero_add]
  have : ∀ i, SigmaFinite ((gaussianReal 0 1).map (fun x => x + v i)) := by
    intro i; rw [h2]; infer_instance
  have h3 : (fun x : ι → ℝ => x + v) = fun x i => x i + v i := rfl
  rw [h3, stdPi, Measure.pi_map_pi (f := fun i x => x + v i) (fun i => by fun_prop)]
  simp_rw [h2]

/-- The probability of a half-space under a shifted Gaussian law. -/
private lemma halfspace_shift {c : EuclideanSpace ℝ ι} (hc : ‖c‖ = 1) (v : ι → ℝ) (z : ℝ) :
    (Measure.pi fun i => gaussianReal (v i) 1) {x | z < ⟪c, toE x⟫}
      = ENNReal.ofReal (Phi (⟪c, toE v⟫ - z)) := by
  have hm : Measurable fun x : ι → ℝ => ⟪c, toE x⟫ := by
    have := measurable_toE (ι := ι); fun_prop
  have hS : MeasurableSet {x : ι → ℝ | z < ⟪c, toE x⟫} := measurableSet_lt measurable_const hm
  rw [pi_gaussian_eq_map_add, Measure.map_apply (by fun_prop) hS, ← gaussianReal_real_Ioi,
    ofReal_measureReal]
  have h4 : gaussianReal ⟪c, toE v⟫ 1 = (gaussianReal 0 1).map (fun x => x + ⟪c, toE v⟫) := by
    rw [gaussianReal_map_add_const, zero_add]
  rw [h4, ← map_inner_stdPi hc, Measure.map_map (by fun_prop) hm,
    Measure.map_apply (by fun_prop) measurableSet_Ioi]
  congr 1
  ext x
  simp [toE, inner_add_right]

private lemma halfspace_stdPi {c : EuclideanSpace ℝ ι} (hc : ‖c‖ = 1) (z : ℝ) :
    stdPi ι {x | z < ⟪c, toE x⟫} = ENNReal.ofReal (Phi (-z)) := by
  have h := halfspace_shift hc 0 z
  have h0 : toE (0 : ι → ℝ) = 0 := rfl
  rwa [h0, inner_zero_right, zero_sub] at h

/-- The privacy curve of one shift. -/
private lemma hockeyStick_shift_one (v : ι → ℝ) (ε : ℝ) :
    hockeyStick ε (Measure.pi fun i => gaussianReal (v i) 1) (stdPi ι) = gdpProfile ε ‖toE v‖ := by
  have hme : Measurable (expo v) := measurable_expo.comp (measurable_const.prodMk measurable_id)
  have hint : Integrable (fun x => Real.exp (expo v x)) (stdPi ι) := by
    refine ⟨(Real.measurable_exp.comp hme).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (Real.exp_pos _).le)]
    have h := congrArg (fun m => m univ) (pi_gaussian_eq_withDensity v)
    simp only [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    rw [← h]; exact ENNReal.one_lt_top
  have key : ∫ x, max (Real.exp (expo v x) - Real.exp ε) 0 ∂(stdPi ι)
      = gaussCall ‖toE v‖ (Real.exp ε) := by
    rcases eq_or_ne (toE v) 0 with h0 | h0
    · have hv : ∀ x, expo v x = 0 := fun x => by rw [expo_eq_inner, h0]; simp
      have : IsProbabilityMeasure (stdPi ι) := by unfold stdPi; infer_instance
      simp [hv, h0, gaussCall_zero]
    · have hn : 0 < ‖toE v‖ := norm_pos_iff.2 h0
      have hc : ‖(‖toE v‖⁻¹ • toE v)‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      rw [gaussCall, ← map_inner_stdPi hc, integral_map]
      · refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [expo_eq_inner, real_inner_smul_left]
        rw [mul_inv_cancel_left₀ hn.ne']
      · have := measurable_toE (ι := ι); fun_prop
      · fun_prop
  rw [gdpProfile_eq_ofReal (norm_nonneg _), ← key, pi_gaussian_eq_withDensity v]
  exact le_antisymm (hockeyStick_withDensity_le hint ε) (le_hockeyStick_remove hme hint ε)

/-! ### Reduction to unit noise -/

/-- The law of the shift in units of the noise, on the space of coordinates. -/
private noncomputable def scaled (π : Measure (ι → ℝ)) (s : ι → ℝ≥0) : Measure (ι → ℝ) :=
  π.map fun v i => v i / (s i : ℝ)

omit [Fintype ι] in
private lemma isProb_scaled (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] (s : ι → ℝ≥0) :
    IsProbabilityMeasure (scaled π s) := by
  unfold scaled; infer_instance

private lemma curve_eq_unit (π : Measure (ι → ℝ)) (s : ι → ℝ≥0) (hs : ∀ i, s i ≠ 0) (ε : ℝ) :
    hockeyStick ε (shiftMix π s) (noisePi s)
      = hockeyStick ε (shiftMix (scaled π s) fun _ => 1) (stdPi ι) := by
  rw [noisePi_eq_map s hs, shiftMix_eq_map π s hs, hockeyStick_map_equiv]; rfl

omit [Fintype ι] in
private lemma whitened_eq (π : Measure (ι → ℝ)) (s : ι → ℝ≥0) :
    whitened π s = (scaled π s).map toE := by
  rw [scaled, Measure.map_map measurable_toE (by fun_prop)]; rfl

omit [Fintype ι] in
private lemma isProb_whitened (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] (s : ι → ℝ≥0) :
    IsProbabilityMeasure (whitened π s) := by
  unfold whitened; infer_instance

/-- An upper bound for almost all shifts is an upper bound for the mixture. -/
private lemma unit_upper (ρ : Measure (ι → ℝ)) [IsProbabilityMeasure ρ] {μ : ℝ} (hμ : 0 < μ)
    (h : ∀ᵐ v ∂ρ, ‖toE v‖ ≤ μ) (ε : ℝ) :
    hockeyStick ε (shiftMix ρ fun _ => 1) (stdPi ι) ≤ deltaGauss ε μ := by
  rw [hockeyStick_le_iff, indist_approx_iff]
  intro S hS
  rw [shiftMix_apply _ _ hS]
  simp only [one_pow]
  calc ∫⁻ v, (Measure.pi fun i => gaussianReal (v i) 1) S ∂ρ
      ≤ ∫⁻ _, (ENNReal.ofReal (Real.exp ε) * stdPi ι S + deltaGauss ε μ) ∂ρ := by
        refine lintegral_mono_ae ?_
        filter_upwards [h] with v hv
        refine (apply_le_hockeyStick ε _ (stdPi ι) hS).trans ?_
        rw [hockeyStick_shift_one, ← gdpProfile_of_pos hμ]
        gcongr
        exact (gdpProfile_strictMonoOn ε).monotoneOn (mem_Ici.2 (norm_nonneg _))
          (mem_Ici.2 hμ.le) hv
    _ = _ := by simp

/-- The bound from one half-space. -/
private lemma unit_halfspace (ρ : Measure (ι → ℝ)) {c : EuclideanSpace ℝ ι} (hc : ‖c‖ = 1) {m : ℝ}
    {B : Set (ι → ℝ)} (hB : MeasurableSet B) (hm : ∀ v ∈ B, m ≤ ⟪c, toE v⟫) (z ε : ℝ) :
    ρ B * ENNReal.ofReal (Phi (m - z)) ≤ ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (Phi (-z))
      + hockeyStick ε (shiftMix ρ fun _ => 1) (stdPi ι) := by
  have hmc : Measurable fun x : ι → ℝ => ⟪c, toE x⟫ := by
    have := measurable_toE (ι := ι); fun_prop
  have hS : MeasurableSet {x : ι → ℝ | z < ⟪c, toE x⟫} := measurableSet_lt measurable_const hmc
  rw [← halfspace_stdPi hc z]
  refine le_trans ?_ (apply_le_hockeyStick ε _ _ hS)
  rw [shiftMix_apply _ _ hS, mul_comm, ← setLIntegral_const]
  simp only [one_pow]
  refine (setLIntegral_mono' hB fun v hv => ?_).trans (setLIntegral_le_lintegral _ _)
  rw [halfspace_shift hc]
  exact ENNReal.ofReal_le_ofReal (Phi_strictMono.monotone (by linarith [hm v hv]))

/-! ### The radii -/

private lemma innerRadius_nonneg (π : Measure (ι → ℝ)) (s : ι → ℝ≥0) : 0 ≤ innerRadius π s :=
  Metric.infDist_nonneg

private lemma ae_norm_le_of_outerRadius_le {π : Measure (ι → ℝ)} {s : ι → ℝ≥0} {μ : ℝ}
    (hμ : 0 ≤ μ) (h : outerRadius π s ≤ ENNReal.ofReal μ) : ∀ᵐ u ∂(whitened π s), ‖u‖ ≤ μ := by
  filter_upwards [ae_le_essSup (f := fun u => ‖u‖ₑ) (μ := whitened π s)] with u hu
  have h1 := hu.trans h
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hμ] at h1

/-- **Upper bound.** The curve is at most the GDP curve of each parameter `μ ≥ a`. -/
theorem curve_le_of_outerRadius_le (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] (s : ι → ℝ≥0)
    (hs : ∀ i, s i ≠ 0) {μ : ℝ} (hμ : 0 < μ) (h : outerRadius π s ≤ ENNReal.ofReal μ) (ε : ℝ) :
    hockeyStick ε (shiftMix π s) (noisePi s) ≤ deltaGauss ε μ := by
  have := isProb_scaled π s
  rw [curve_eq_unit π s hs]
  refine unit_upper _ hμ ?_ ε
  have h1 := ae_norm_le_of_outerRadius_le hμ.le h
  rw [whitened_eq] at h1
  exact ae_of_ae_map measurable_toE.aemeasurable h1

/-- The bound from one half-space, for the original pair. -/
private lemma curve_halfspace (π : Measure (ι → ℝ)) (s : ι → ℝ≥0) (hs : ∀ i, s i ≠ 0)
    {c : EuclideanSpace ℝ ι} (hc : ‖c‖ = 1) {m : ℝ} {B : Set (EuclideanSpace ℝ ι)}
    (hB : MeasurableSet B) (hm : ∀ u ∈ B, m ≤ ⟪c, u⟫) (z ε : ℝ) :
    whitened π s B * ENNReal.ofReal (Phi (m - z))
      ≤ ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (Phi (-z))
        + hockeyStick ε (shiftMix π s) (noisePi s) := by
  rw [curve_eq_unit π s hs, whitened_eq, Measure.map_apply measurable_toE hB]
  exact unit_halfspace _ hc (measurable_toE hB) (fun v hv => hm _ hv) z ε

/-- **Lower bound.** The curve is at least the GDP curve of each parameter `μ ≤ r`. The proof uses one half-space. -/
theorem le_curve_of_le_innerRadius (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] (s : ι → ℝ≥0)
    (hs : ∀ i, s i ≠ 0) {μ : ℝ} (hμ : 0 < μ) (h : μ ≤ innerRadius π s) (ε : ℝ) :
    deltaGauss ε μ ≤ hockeyStick ε (shiftMix π s) (noisePi s) := by
  have := isProb_whitened π s
  -- the point `w` of the closed convex hull with the smallest norm
  set K := closure (convexHull ℝ (whitened π s).support) with hK
  have hne : (whitened π s).support.Nonempty :=
    Measure.nonempty_support (IsProbabilityMeasure.ne_zero _)
  have hKne : K.Nonempty := (hne.mono (subset_convexHull ℝ _)).closure
  have hKc : Convex ℝ K := (convex_convexHull ℝ _).closure
  obtain ⟨w, hwK, hw⟩ := exists_norm_eq_iInf_of_complete_convex hKne isClosed_closure.isComplete
    hKc 0
  have hin := (norm_eq_iInf_iff_real_inner_le_zero hKc hwK).1 hw
  have hwn : μ ≤ ‖w‖ := by
    rw [innerRadius, ← Metric.infDist_closure] at h
    have := Metric.infDist_le_dist_of_mem (x := (0 : EuclideanSpace ℝ ι)) hwK
    rw [dist_zero_left] at this
    exact h.trans this
  have hw0 : 0 < ‖w‖ := hμ.trans_le hwn
  set ρ := ‖w‖ with hρ
  have hc : ‖(ρ⁻¹ • w)‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hw0.le, inv_mul_cancel₀ hw0.ne']
  -- the half-space contains the support
  have hsup : ∀ u ∈ (whitened π s).support, ρ ≤ ⟪ρ⁻¹ • w, u⟫ := by
    intro u hu
    have h1 := hin u (subset_closure (subset_convexHull ℝ _ hu))
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq, ← hρ] at h1
    rw [real_inner_smul_left, ← div_eq_inv_mul, le_div_iff₀ hw0]
    nlinarith
  have hB : MeasurableSet {u : EuclideanSpace ℝ ι | ρ ≤ ⟪ρ⁻¹ • w, u⟫} :=
    measurableSet_le measurable_const (by fun_prop)
  have hB1 : whitened π s {u : EuclideanSpace ℝ ι | ρ ≤ ⟪ρ⁻¹ • w, u⟫} = 1 := by
    rw [← mem_ae_iff_prob_eq_one hB]
    filter_upwards [Measure.support_mem_ae (μ := whitened π s)] with u hu using hsup u hu
  have key := curve_halfspace π s hs hc hB (fun u hu => hu) (ε / ρ + ρ / 2) ε
  rw [hB1, one_mul, ofReal_Phi, ofReal_Phi] at key
  have hmono : deltaGauss ε μ ≤ deltaGauss ε ρ := by
    rw [← gdpProfile_of_pos hμ, ← gdpProfile_of_pos hw0]
    exact (gdpProfile_strictMonoOn ε).monotoneOn (mem_Ici.2 hμ.le) (mem_Ici.2 hw0.le) hwn
  refine hmono.trans ?_
  rw [deltaGauss, tsub_le_iff_left]
  convert key using 3
  · ring
  · congr 1; ring

/-! ### Gaussian tails -/

/-- The comparison of the tails of `N(0, 1)` and `N(m, 1)`. -/
private lemma exp_mul_Phi_neg_le {m : ℝ} (hm : 0 < m) (z : ℝ) :
    Real.exp (m * z - m ^ 2 / 2) * Phi (-z) ≤ Phi (m - z) := by
  have h := gaussCall_nonneg m (Real.exp (m * z - m ^ 2 / 2))
  rw [gaussCall_eq hm] at h
  have e1 : -(m * z - m ^ 2 / 2) / m + m / 2 = m - z := by field_simp; ring
  have e2 : -(m * z - m ^ 2 / 2) / m - m / 2 = -z := by field_simp; ring
  rw [e1, e2] at h
  linarith

private lemma Phi_sub_le {d x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) :
    Phi (-x - d) ≤ Real.exp (-(d ^ 2 / 2)) * Phi (-x) := by
  have h := exp_mul_Phi_neg_le hd (x + d)
  have e1 : d - (x + d) = -x := by ring
  have e2 : -(x + d) = -x - d := by ring
  rw [e1, e2] at h
  have h1 : Real.exp (d ^ 2 / 2) ≤ Real.exp (d * (x + d) - d ^ 2 / 2) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg hd.le hx])
  have h2 := (mul_le_mul_of_nonneg_right h1 (Phi_pos (-x - d)).le).trans h
  rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h2

/-- A Gaussian tail with a larger rate is eventually smaller, also with a constant factor. -/
private lemma eventually_Phi_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) (A B : ℝ) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ t in atTop, Phi (-(b * t) + B) < η * Phi (-(a * t) + A) := by
  have h1 : Tendsto (fun t => a * t) atTop atTop := tendsto_id.const_mul_atTop ha
  have h2 : Tendsto (fun t => (b - a) * t) atTop atTop :=
    tendsto_id.const_mul_atTop (sub_pos.2 hab)
  filter_upwards [h1.eventually_ge_atTop A,
    h2.eventually_gt_atTop (max 2 (-Real.log η) + B - A)] with t ht1 ht2
  set d := (b - a) * t - B + A with hd
  have hd2 : 2 < d := by have := le_max_left 2 (-Real.log η); linarith
  have hd3 : -Real.log η < d := by have := le_max_right 2 (-Real.log η); linarith
  have h := Phi_sub_le (d := d) (x := a * t - A) (by linarith) (by linarith)
  have e1 : -(a * t - A) - d = -(b * t) + B := by rw [hd]; ring
  have e2 : -(a * t - A) = -(a * t) + A := by ring
  rw [e1, e2] at h
  refine h.trans_lt (mul_lt_mul_of_pos_right ?_ (Phi_pos _))
  calc Real.exp (-(d ^ 2 / 2)) < Real.exp (Real.log η) := Real.exp_lt_exp.2 (by nlinarith)
    _ = η := Real.exp_log hη

/-- The choice of the half-space: the penalty is at most one half of the gain. -/
private lemma half_tail {m p : ℝ} (hm : 0 < m) (hp : 0 < p) (ε : ℝ) :
    Real.exp ε * Phi (-((ε + m ^ 2 / 2 + Real.log (2 / p)) / m))
      ≤ p / 2 * Phi (m - (ε + m ^ 2 / 2 + Real.log (2 / p)) / m) := by
  set z := (ε + m ^ 2 / 2 + Real.log (2 / p)) / m with hz
  have h := exp_mul_Phi_neg_le hm z
  have e : m * z - m ^ 2 / 2 = ε + Real.log (2 / p) := by rw [hz]; field_simp; ring
  rw [e, Real.exp_add, Real.exp_log (by positivity)] at h
  calc Real.exp ε * Phi (-z) = p / 2 * (Real.exp ε * (2 / p) * Phi (-z)) := by field_simp
    _ ≤ _ := by gcongr

/-- A lower bound of the Gaussian call price by a Gaussian tail. -/
private lemma half_tail_le_gaussCall {μ : ℝ} (hμ : 0 < μ) (ε : ℝ) :
    1 / 2 * Phi (μ - (ε + μ ^ 2 / 2 + Real.log (2 / 1)) / μ) ≤ gaussCall μ (Real.exp ε) := by
  have h1 := half_tail hμ one_pos ε
  set z := (ε + μ ^ 2 / 2 + Real.log (2 / 1)) / μ
  have h2 := stdNormalCDF_shift_le hμ ε (-z)
  rw [← ofReal_gaussCall hμ, ← ofReal_Phi, ← ofReal_Phi, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le (Phi_pos _).le) (gaussCall_nonneg _ _),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg (Real.exp_pos _).le (Phi_pos _).le)
      (gaussCall_nonneg _ _)), neg_add_eq_sub] at h2
  linarith

/-! ### The two ends -/

/-- Right end: for `μ < a` the curve is strictly above the GDP curve at some point. -/
theorem exists_gdp_lt_curve (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] (s : ι → ℝ≥0)
    (hs : ∀ i, s i ≠ 0) {μ : ℝ} (hμ : 0 < μ) (h : ENNReal.ofReal μ < outerRadius π s) :
    ∃ ε, deltaGauss ε μ < hockeyStick ε (shiftMix π s) (noisePi s) := by
  have := isProb_whitened π s
  -- a point of the support with a norm larger than `μ`
  obtain ⟨u₀, hu₀, hn⟩ : ∃ u₀ ∈ (whitened π s).support, μ < ‖u₀‖ := by
    by_contra! hcon
    refine h.not_ge (essSup_le_of_ae_le _ ?_)
    filter_upwards [Measure.support_mem_ae (μ := whitened π s)] with u hu
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hcon u hu)
  have hn0 : 0 < ‖u₀‖ := hμ.trans hn
  set c := ‖u₀‖⁻¹ • u₀ with hcdef
  have hc : ‖c‖ = 1 := by rw [hcdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0.ne']
  obtain ⟨m, hμm, hmn⟩ := exists_between hn
  have hm0 : 0 < m := hμ.trans hμm
  -- the part of the shifts with a large component in the direction `c`
  set B : Set (EuclideanSpace ℝ ι) := {u | m < ⟪c, u⟫} with hBdef
  have hBo : IsOpen B := isOpen_lt continuous_const (by fun_prop)
  have hB0 : 0 < whitened π s B := by
    refine (Measure.mem_support_iff_forall u₀).1 hu₀ B (hBo.mem_nhds ?_)
    rw [hBdef, mem_ofPred_eq, hcdef, real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
      inv_mul_cancel_left₀ hn0.ne']
    exact hmn
  set p := (whitened π s B).toReal with hpdef
  have hp : 0 < p := ENNReal.toReal_pos hB0.ne' (measure_ne_top _ _)
  have hpB : whitened π s B = ENNReal.ofReal p := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  -- compare the two tails for a large `ε`
  obtain ⟨ε, hε⟩ := (eventually_Phi_lt (a := m⁻¹) (b := μ⁻¹) (inv_pos.2 hm0)
    (inv_strictAnti₀ hμ hμm) (m / 2 - Real.log (2 / p) / m) (μ / 2) (half_pos hp)).exists
  refine ⟨ε, ?_⟩
  set z := (ε + m ^ 2 / 2 + Real.log (2 / p)) / m with hz
  have e1 : -(m⁻¹ * ε) + (m / 2 - Real.log (2 / p) / m) = m - z := by rw [hz]; field_simp; ring
  have e2 : -(μ⁻¹ * ε) + μ / 2 = -ε / μ + μ / 2 := by ring
  rw [e1, e2] at hε
  have hhalf := half_tail hm0 hp ε
  rw [← hz] at hhalf
  have key := curve_halfspace π s hs hc hBo.measurableSet (fun u hu => le_of_lt hu) z ε
  have hle : ENNReal.ofReal (p / 2 * Phi (m - z)) ≤ hockeyStick ε (shiftMix π s) (noisePi s) := by
    rw [hpB, ← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at key
    refine (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 (le_trans ?_ key)
    rw [← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le (Phi_pos _).le)
      (mul_nonneg (half_pos hp).le (Phi_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine lt_of_lt_of_le ?_ hle
  rw [← ofReal_gaussCall hμ, ENNReal.ofReal_lt_ofReal_iff (mul_pos (half_pos hp) (Phi_pos _))]
  refine lt_of_le_of_lt ?_ hε
  rw [gaussCall_eq hμ]
  linarith [mul_pos (Real.exp_pos ε) (Phi_pos (-ε / μ - μ / 2))]

/-- The slopes of the affine functions below `log (lr ρ)`. -/
private def slopes (ρ : Measure (ι → ℝ)) : Set (EuclideanSpace ℝ ι) :=
  {m | ∃ k : ℝ, ∀ x : ι → ℝ, k + ⟪m, toE x⟫ ≤ Real.log (lr ρ x)}

private lemma convex_slopes (ρ : Measure (ι → ℝ)) : Convex ℝ (slopes ρ) := by
  rintro m₁ ⟨k₁, h₁⟩ m₂ ⟨k₂, h₂⟩ a b ha hb hab
  refine ⟨a * k₁ + b * k₂, fun x => ?_⟩
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc _ = a * (k₁ + ⟪m₁, toE x⟫) + b * (k₂ + ⟪m₂, toE x⟫) := by ring
    _ ≤ a * Real.log (lr ρ x) + b * Real.log (lr ρ x) :=
      add_le_add (mul_le_mul_of_nonneg_left (h₁ x) ha) (mul_le_mul_of_nonneg_left (h₂ x) hb)
    _ = _ := by rw [← add_mul, hab, one_mul]

/-- Each point of the support is a limit of slopes. The slope is the mean of the shift on a small ball. -/
private lemma support_subset_closure_slopes (ρ : Measure (ι → ℝ)) [IsProbabilityMeasure ρ] :
    (ρ.map toE).support ⊆ closure (slopes ρ) := by
  have hprob : IsProbabilityMeasure (ρ.map toE) := inferInstance
  intro u₀ hu₀
  rw [Metric.mem_closure_iff]
  intro η hη
  set W := ρ.map toE with hW
  set B := Metric.closedBall u₀ (η / 2) with hBdef
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB0 : W B ≠ 0 := ((Measure.mem_support_iff_forall u₀).1 hu₀ B
    (Metric.closedBall_mem_nhds u₀ (half_pos hη))).ne'
  have hBr : 0 < W.real B := ENNReal.toReal_pos hB0 (measure_ne_top _ _)
  have : NeZero (W.restrict B) := ⟨by rwa [Ne, Measure.restrict_eq_zero]⟩
  have hcomp : IsCompact B := isCompact_closedBall _ _
  have hid : IntegrableOn (fun u => u) B W := continuous_id.continuousOn.integrableOn_compact hcomp
  set m := ⨍ u in B, u ∂W with hm
  have hmB : m ∈ B := (convex_closedBall u₀ (η / 2)).average_mem Metric.isClosed_closedBall
    (ae_restrict_mem hBm) hid
  refine ⟨m, ⟨Real.log (W.real B) - (‖u₀‖ + η / 2) ^ 2 / 2, fun x => ?_⟩, ?_⟩
  · set y := toE x with hy
    -- the likelihood ratio as an integral over the Euclidean space
    have hlr : lr ρ x = ∫ u, Real.exp (⟪u, y⟫ - ‖u‖ ^ 2 / 2) ∂W := by
      rw [hW, integral_map measurable_toE.aemeasurable (by fun_prop), lr]
      simp only [expo_eq_inner, hy]
    have hint : Integrable (fun u => Real.exp (⟪u, y⟫ - ‖u‖ ^ 2 / 2)) W := by
      refine Integrable.of_bound (by fun_prop) (Real.exp (‖y‖ ^ 2 / 2)) (ae_of_all _ fun u => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.2 ?_
      nlinarith [real_inner_le_norm u y, sq_nonneg (‖u‖ - ‖y‖)]
    have hexp : IntegrableOn (fun u => Real.exp ⟪u, y⟫) B W :=
      (by fun_prop : Continuous fun u : EuclideanSpace ℝ ι => Real.exp ⟪u, y⟫).continuousOn
        |>.integrableOn_compact hcomp
    -- Jensen's inequality on the ball
    have hconv : ConvexOn ℝ univ fun u : EuclideanSpace ℝ ι => Real.exp ⟪u, y⟫ := by
      have h := convexOn_exp.comp_linearMap (innerSL ℝ y).toLinearMap
      refine h.congr fun u _ => ?_
      simp [real_inner_comm]
    have hJ : Real.exp ⟪m, y⟫ ≤ ⨍ u in B, Real.exp ⟪u, y⟫ ∂W :=
      hconv.map_average_le (by fun_prop) isClosed_univ (ae_of_all _ fun _ => mem_univ _) hid hexp
    rw [setAverage_eq, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hBr] at hJ
    have hlow : Real.exp (-((‖u₀‖ + η / 2) ^ 2 / 2)) * ∫ u in B, Real.exp ⟪u, y⟫ ∂W ≤ lr ρ x := by
      rw [hlr, ← integral_const_mul]
      refine le_trans (setIntegral_mono_on (hexp.const_mul _) hint.integrableOn hBm fun u hu => ?_)
        (setIntegral_le_integral hint (ae_of_all _ fun u => (Real.exp_pos _).le))
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 : ‖u‖ ≤ ‖u₀‖ + η / 2 := by
        have h2 := Metric.mem_closedBall.1 hu
        rw [dist_eq_norm] at h2
        have h3 := norm_add_le (u - u₀) u₀
        rw [sub_add_cancel] at h3
        linarith
      nlinarith [norm_nonneg u]
    rw [Real.le_log_iff_exp_le (lr_pos' ρ x)]
    refine le_trans ?_ hlow
    rw [show Real.log (W.real B) - (‖u₀‖ + η / 2) ^ 2 / 2 + ⟪m, y⟫
      = -((‖u₀‖ + η / 2) ^ 2 / 2) + (⟪m, y⟫ + Real.log (W.real B)) by ring, Real.exp_add,
      Real.exp_add, Real.exp_log hBr]
    gcongr
  · rw [dist_comm]
    exact (Metric.mem_closedBall.1 hmB).trans_lt (half_lt_self hη)

/-- A tail bound for a linear functional of a standard Gaussian vector. -/
private lemma stdPi_inner_lt_le {m : EuclideanSpace ℝ ι} {a t : ℝ} (hma : ‖m‖ ≤ a)
    (ht : 0 ≤ t) : stdPi ι {x | ⟪m, toE x⟫ < -t} ≤ ENNReal.ofReal (Phi (-(t / a))) := by
  rcases eq_or_ne m 0 with rfl | hm
  · have : {x : ι → ℝ | ⟪(0 : EuclideanSpace ℝ ι), toE x⟫ < -t} = ∅ := by
      ext x; simp [ht]
    rw [this, measure_empty]; exact zero_le
  · have hn : 0 < ‖m‖ := norm_pos_iff.2 hm
    have hc : ‖(-(‖m‖⁻¹ • m))‖ = 1 := by
      rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have hset : {x : ι → ℝ | ⟪m, toE x⟫ < -t} = {x | t / ‖m‖ < ⟪-(‖m‖⁻¹ • m), toE x⟫} := by
      ext x
      rw [mem_ofPred_eq, mem_ofPred_eq, inner_neg_left, real_inner_smul_left, ← div_eq_inv_mul,
        ← neg_div, div_lt_div_iff_of_pos_right hn]
      constructor <;> intro h <;> linarith
    rw [hset, halfspace_stdPi hc]
    refine ENNReal.ofReal_le_ofReal (Phi_strictMono.monotone (neg_le_neg ?_))
    gcongr

/-- The reversed divergence is at most a Gaussian tail with the rate of a slope. -/
private lemma reversed_le (ρ : Measure (ι → ℝ)) [IsProbabilityMeasure ρ]
    {m : EuclideanSpace ℝ ι} {k : ℝ} (hk : ∀ x : ι → ℝ, k + ⟪m, toE x⟫ ≤ Real.log (lr ρ x))
    {a : ℝ} (hma : ‖m‖ ≤ a) {ε : ℝ} (hε : 0 ≤ ε + k) :
    hockeyStick ε (stdPi ι) (shiftMix ρ fun _ => 1) ≤ ENNReal.ofReal (Phi (-((ε + k) / a))) := by
  rw [hockeyStick_le_iff, indist_approx_iff]
  intro S hS
  set T := {x : ι → ℝ | ⟪m, toE x⟫ < -(ε + k)} with hT
  have hTm : MeasurableSet T := by
    have := measurable_toE (ι := ι)
    exact measurableSet_lt (by fun_prop) measurable_const
  have h1 : stdPi ι (S \ T) ≤ ENNReal.ofReal (Real.exp ε) * shiftMix ρ (fun _ => 1) S := by
    calc stdPi ι (S \ T) = ∫⁻ _ in S \ T, 1 ∂(stdPi ι) := by simp
      _ ≤ ∫⁻ x in S \ T, ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (lr ρ x) ∂(stdPi ι) := by
        refine setLIntegral_mono' (hS.diff hTm) fun x hx => ?_
        have hx2 : -(ε + k) ≤ ⟪m, toE x⟫ := not_lt.1 hx.2
        have h3 : -ε ≤ Real.log (lr ρ x) := by linarith [hk x]
        rw [Real.le_log_iff_exp_le (lr_pos' ρ x), Real.exp_neg, inv_le_iff_one_le_mul₀'
          (Real.exp_pos _)] at h3
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal h3
      _ = ENNReal.ofReal (Real.exp ε) * shiftMix ρ (fun _ => 1) (S \ T) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, shiftMix_one_eq',
          withDensity_apply _ (hS.diff hTm)]
      _ ≤ _ := by gcongr; exact sdiff_subset
  calc stdPi ι S ≤ stdPi ι (S \ T) + stdPi ι T := by
        refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
        by_cases h : x ∈ T
        exacts [Or.inr h, Or.inl ⟨hx, h⟩]
    _ ≤ _ := add_le_add h1 (stdPi_inner_lt_le hma hε)

/-- Left end: for `μ > r` the curve is strictly below the GDP curve at some point. -/
theorem exists_curve_lt_gdp (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] (s : ι → ℝ≥0)
    (hs : ∀ i, s i ≠ 0) {μ : ℝ} (h : innerRadius π s < μ) :
    ∃ ε, hockeyStick ε (shiftMix π s) (noisePi s) < deltaGauss ε μ := by
  have hμ : 0 < μ := (innerRadius_nonneg π s).trans_lt h
  have hW := isProb_whitened π s
  have hρ := isProb_scaled π s
  have hN : IsProbabilityMeasure (stdPi ι) := by unfold stdPi; infer_instance
  have hM := isProbabilityMeasure_shiftMix (scaled π s) fun _ => 1
  set ρ := scaled π s
  -- a slope with a norm less than `μ`
  have hne : (convexHull ℝ (whitened π s).support).Nonempty :=
    (Measure.nonempty_support (IsProbabilityMeasure.ne_zero _)).mono (subset_convexHull ℝ _)
  obtain ⟨y, hy, hyμ⟩ := (Metric.infDist_lt_iff hne).1 h
  have hycl : y ∈ closure (slopes ρ) := by
    refine convexHull_min ?_ (convex_slopes ρ).closure hy
    rw [whitened_eq]
    exact support_subset_closure_slopes ρ
  obtain ⟨m, ⟨k, hk⟩, hmy⟩ := Metric.mem_closure_iff.1 hycl (μ - dist 0 y) (sub_pos.2 hyμ)
  have hmμ : ‖m‖ < μ := by
    have h1 := dist_triangle 0 y m
    rw [dist_zero_left m] at h1
    linarith
  obtain ⟨a, hma, haμ⟩ := exists_between hmμ
  have ha : 0 < a := (norm_nonneg m).trans_lt hma
  -- compare the two tails for a large `t = -ε`
  obtain ⟨t, ht, htk⟩ := ((eventually_Phi_lt (a := μ⁻¹) (b := a⁻¹) (inv_pos.2 hμ)
    (inv_strictAnti₀ ha haμ) (μ / 2 - Real.log (2 / 1) / μ) (-(k / a)) (one_half_pos (α := ℝ))).and
      (eventually_ge_atTop (-k))).exists
  have e1 : -(a⁻¹ * t) + -(k / a) = -((t + k) / a) := by ring
  have e2 : -(μ⁻¹ * t) + (μ / 2 - Real.log (2 / 1) / μ)
      = μ - (t + μ ^ 2 / 2 + Real.log (2 / 1)) / μ := by field_simp; ring
  rw [e1, e2] at ht
  have hrev := reversed_le ρ hk hma.le (ε := t) (by linarith)
  have hrev' : (hockeyStick t (stdPi ι) (shiftMix ρ fun _ => 1)).toReal < gaussCall μ (Real.exp t) :=
    ((ENNReal.toReal_le_of_le_ofReal (Phi_pos _).le hrev).trans_lt ht).trans_le
      (half_tail_le_gaussCall hμ t)
  refine ⟨-t, ?_⟩
  rw [curve_eq_unit π s hs, ← ofReal_gaussCall hμ, ENNReal.lt_ofReal_iff_toReal_lt
    (ne_top_of_le_ne_top ENNReal.one_ne_top (hockeyStick_le_one _)),
    toReal_hockeyStick_swap (P := stdPi ι), gaussCall_neg hμ, neg_neg]
  have := mul_lt_mul_of_pos_left hrev' (Real.exp_pos (-t))
  linarith

/-- If the shift is not constant, the inner radius is strictly smaller than the outer radius. -/
theorem innerRadius_lt_outerRadius (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] (s : ι → ℝ≥0)
    (hs : ∀ i, s i ≠ 0) (hnc : ∀ v, π ≠ Measure.dirac v) :
    ENNReal.ofReal (innerRadius π s) < outerRadius π s := by
  have := isProb_whitened π s
  by_contra! hcon
  have hr := innerRadius_nonneg π s
  have hae := ae_norm_le_of_outerRadius_le hr hcon
  set r := innerRadius π s with hrdef
  -- the support is in the ball with the radius `r`, and its convex hull is outside the open ball
  have hle : ∀ u ∈ (whitened π s).support, ‖u‖ ≤ r := by
    have h1 : (whitened π s).support ⊆ Metric.closedBall 0 r :=
      Measure.support_subset_of_isClosed Metric.isClosed_closedBall (by
        filter_upwards [hae] with u hu using by simpa using hu)
    intro u hu
    simpa using h1 hu
  have hge : ∀ u ∈ convexHull ℝ (whitened π s).support, r ≤ ‖u‖ := by
    intro u hu
    have h1 := Metric.infDist_le_dist_of_mem (x := (0 : EuclideanSpace ℝ ι)) hu
    rwa [dist_zero_left] at h1
  obtain ⟨u₀, hu₀⟩ : (whitened π s).support.Nonempty :=
    Measure.nonempty_support (IsProbabilityMeasure.ne_zero _)
  -- so the support is one point
  have hone : ∀ u ∈ (whitened π s).support, u = u₀ := by
    intro u hu
    by_contra hne
    have h1 := norm_combo_lt_of_ne (hle u hu) (hle u₀ hu₀) hne (one_half_pos (α := ℝ))
      (one_half_pos (α := ℝ)) (by norm_num)
    exact h1.not_ge (hge _ (convex_convexHull ℝ _ (subset_convexHull ℝ _ hu)
      (subset_convexHull ℝ _ hu₀) (by norm_num) (by norm_num) (by norm_num)))
  have hW : ∀ᵐ u ∂(whitened π s), u = u₀ := by
    filter_upwards [Measure.support_mem_ae (μ := whitened π s)] with u hu using hone u hu
  have hπ : ∀ᵐ v ∂π, v = fun i => (s i : ℝ) * u₀ i := by
    have hm : Measurable fun v : ι → ℝ =>
      (WithLp.toLp 2 fun i => v i / (s i : ℝ) : EuclideanSpace ℝ ι) := by fun_prop
    have h1 := ae_of_ae_map hm.aemeasurable hW
    filter_upwards [h1] with v hv
    ext i
    have h2 : v i / (s i : ℝ) = u₀ i := by rw [← hv]
    rw [← h2, mul_div_cancel₀ _ (NNReal.coe_ne_zero.2 (hs i))]
  refine hnc (fun i => (s i : ℝ) * u₀ i) ?_
  calc π = π.map id := Measure.map_id.symm
    _ = π.map fun _ i => (s i : ℝ) * u₀ i := Measure.map_congr hπ
    _ = _ := by rw [Measure.map_const, measure_univ, one_smul]

/-- A constant shift gives a GDP curve. So the assumption in the next theorems is necessary. -/
theorem curve_dirac (v : ι → ℝ) (s : ι → ℝ≥0) (hs : ∀ i, s i ≠ 0) (ε : ℝ) :
    hockeyStick ε (shiftMix (Measure.dirac v) s) (noisePi s)
      = gdpProfile ε ‖(WithLp.toLp 2 fun i => v i / (s i : ℝ) : EuclideanSpace ℝ ι)‖ := by
  rw [curve_eq_unit _ s hs, scaled, Measure.map_dirac' (by fun_prop), shiftMix,
    Measure.dirac_bind (measurable_pi_gaussian _)]
  simp only [one_pow]
  exact hockeyStick_shift_one _ ε

/-! ### Classification -/

/-- **Classification, `μ ≤ r`.** -/
theorem gdp_lt_curve_of_le_innerRadius (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] (s : ι → ℝ≥0)
    (hs : ∀ i, s i ≠ 0) (hnc : ∀ v, π ≠ Measure.dirac v) {μ : ℝ} (hμ : 0 < μ) (h : μ ≤ innerRadius π s) (ε : ℝ) :
    deltaGauss ε μ < hockeyStick ε (shiftMix π s) (noisePi s) := by
  refine (le_curve_of_le_innerRadius π s hs hμ h ε).lt_of_ne fun heq => ?_
  -- the curves are different, so an equality at `ε` contradicts the lower bound to the left of `ε`
  obtain ⟨ε', hε'⟩ := exists_gdp_lt_curve π s hs hμ
    ((ENNReal.ofReal_le_ofReal h).trans_lt (innerRadius_lt_outerRadius π s hs hnc))
  have h1 := (strict_single_crossing π s hs hμ heq.symm ⟨ε', hε'.ne'⟩).1 (ε - 1) (by linarith)
  exact h1.not_ge (le_curve_of_le_innerRadius π s hs hμ h (ε - 1))

/-- **Classification, `a ≤ μ`.** -/
theorem curve_lt_gdp_of_outerRadius_le (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] (s : ι → ℝ≥0)
    (hs : ∀ i, s i ≠ 0) (hnc : ∀ v, π ≠ Measure.dirac v) {μ : ℝ} (hμ : 0 < μ)
    (h : outerRadius π s ≤ ENNReal.ofReal μ) (ε : ℝ) :
    hockeyStick ε (shiftMix π s) (noisePi s) < deltaGauss ε μ := by
  refine (curve_le_of_outerRadius_le π s hs hμ h ε).lt_of_ne fun heq => ?_
  -- the curves are different, so an equality at `ε` contradicts the upper bound to the right of `ε`
  obtain ⟨ε', hε'⟩ := exists_curve_lt_gdp π s hs (μ := μ)
    ((ENNReal.ofReal_lt_ofReal_iff hμ).1 ((innerRadius_lt_outerRadius π s hs hnc).trans_le h))
  have h1 := (strict_single_crossing π s hs hμ heq ⟨ε', hε'.ne⟩).2 (ε + 1) (by linarith)
  exact h1.not_ge (curve_le_of_outerRadius_le π s hs hμ h (ε + 1))

private lemma integrable_lr (ρ : Measure (ι → ℝ)) [IsProbabilityMeasure ρ] :
    Integrable (lr ρ) (stdPi ι) := by
  have hm : StronglyMeasurable (lr ρ) :=
    (Real.measurable_exp.comp (measurable_expo (ι := ι))).stronglyMeasurable.integral_prod_left'
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have h := (isProbabilityMeasure_shiftMix ρ fun _ => 1).measure_univ
  rw [shiftMix_one_eq', withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (lr_pos' ρ x).le), h]
  exact ENNReal.one_lt_top

/-- The privacy curve is continuous. -/
private lemma continuous_curve (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] (s : ι → ℝ≥0)
    (hs : ∀ i, s i ≠ 0) : Continuous fun ε => hockeyStick ε (shiftMix π s) (noisePi s) := by
  have := isProb_scaled π s
  have hint := integrable_lr (scaled π s)
  simp_rw [curve_eq_unit π s hs, hockeyStick_one_eq]
  refine ENNReal.continuous_ofReal.comp (continuous_of_dominated
    (bound := fun x => lr (scaled π s) x) (fun ε => ?_) (fun ε => ae_of_all _ fun x => ?_) hint
    (ae_of_all _ fun x => by fun_prop))
  · exact (hint.sub (integrable_const _)).pos_part.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [Real.exp_pos ε]) (lr_pos' _ x).le

private lemma continuous_deltaGauss_left {μ : ℝ} (hμ : 0 < μ) :
    Continuous fun ε => deltaGauss ε μ := by
  simp_rw [← ofReal_gaussCall hμ, gaussCall_eq hμ]
  have := continuous_Phi
  exact ENNReal.continuous_ofReal.comp (by fun_prop)

/-- **Classification, `r < μ < a`.** There is exactly one crossing point, and the crossing is strict. -/
theorem existsUnique_crossing (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] (s : ι → ℝ≥0)
    (hs : ∀ i, s i ≠ 0) {μ : ℝ} (hμ : 0 < μ) (h1 : innerRadius π s < μ)
    (h2 : ENNReal.ofReal μ < outerRadius π s) :
    ∃! ε₀ : ℝ, hockeyStick ε₀ (shiftMix π s) (noisePi s) = deltaGauss ε₀ μ ∧
      (∀ ε < ε₀, hockeyStick ε (shiftMix π s) (noisePi s) < deltaGauss ε μ) ∧
      ∀ ε > ε₀, deltaGauss ε μ < hockeyStick ε (shiftMix π s) (noisePi s) := by
  obtain ⟨ε₁, hε₁⟩ := exists_curve_lt_gdp π s hs h1
  obtain ⟨ε₂, hε₂⟩ := exists_gdp_lt_curve π s hs hμ h2
  obtain ⟨ε₀, h0⟩ := intermediate_value_univ₂ (continuous_curve π s hs)
    (continuous_deltaGauss_left hμ) hε₁.le hε₂.le
  refine ⟨ε₀, ⟨h0, strict_single_crossing π s hs hμ h0 ⟨ε₁, hε₁.ne⟩⟩, ?_⟩
  rintro ε' ⟨h', hl, hr⟩
  rcases lt_trichotomy ε' ε₀ with hlt | heq | hgt
  · exact absurd h0 (hr ε₀ hlt).ne'
  · exact heq
  · exact absurd h0 (hl ε₀ hgt).ne

/-! ### The limits of the implied parameter -/

private lemma lt_impliedGDP {π : Measure (ι → ℝ)} [IsProbabilityMeasure π] {s : ι → ℝ≥0}
    (hs : ∀ i, s i ≠ 0) {μ ε : ℝ} (hμ : 0 < μ)
    (h : deltaGauss ε μ < hockeyStick ε (shiftMix π s) (noisePi s)) :
    μ < impliedGDP (shiftMix π s) (noisePi s) ε := by
  obtain ⟨h0, h1⟩ := impliedGDP_spec π s hs ε
  rw [h1, ← gdpProfile_of_pos hμ] at h
  exact ((gdpProfile_strictMonoOn ε).lt_iff_lt (mem_Ici.2 hμ.le) (mem_Ici.2 h0)).1 h

private lemma impliedGDP_lt {π : Measure (ι → ℝ)} [IsProbabilityMeasure π] {s : ι → ℝ≥0}
    (hs : ∀ i, s i ≠ 0) {μ ε : ℝ} (hμ : 0 < μ)
    (h : hockeyStick ε (shiftMix π s) (noisePi s) < deltaGauss ε μ) :
    impliedGDP (shiftMix π s) (noisePi s) ε < μ := by
  obtain ⟨h0, h1⟩ := impliedGDP_spec π s hs ε
  rw [h1, ← gdpProfile_of_pos hμ] at h
  exact ((gdpProfile_strictMonoOn ε).lt_iff_lt (mem_Ici.2 h0) (mem_Ici.2 hμ.le)).1 h

/-- The implied parameter is at least the inner radius. -/
private lemma innerRadius_le_impliedGDP (π : Measure (ι → ℝ)) [IsProbabilityMeasure π]
    (s : ι → ℝ≥0) (hs : ∀ i, s i ≠ 0) (ε : ℝ) :
    innerRadius π s ≤ impliedGDP (shiftMix π s) (noisePi s) ε := by
  rcases (innerRadius_nonneg π s).eq_or_lt with h | h
  · rw [← h]; exact (impliedGDP_spec π s hs ε).1
  · by_contra! hcon
    obtain ⟨h0, h1⟩ := impliedGDP_spec π s hs ε
    have h2 := le_curve_of_le_innerRadius π s hs h le_rfl ε
    rw [h1, ← gdpProfile_of_pos h] at h2
    exact h2.not_gt (gdpProfile_strictMonoOn ε (mem_Ici.2 h0) (mem_Ici.2 h.le) hcon)

/-- **The range of the implied GDP parameter, left end.** -/
theorem tendsto_impliedGDP_atBot (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] (s : ι → ℝ≥0)
    (hs : ∀ i, s i ≠ 0) :
    Tendsto (impliedGDP (shiftMix π s) (noisePi s)) atBot (𝓝 (innerRadius π s)) := by
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun ε =>
    hb.trans_le (innerRadius_le_impliedGDP π s hs ε), fun b hb => ?_⟩
  obtain ⟨ε₀, h0⟩ := exists_curve_lt_gdp π s hs hb
  filter_upwards [eventually_le_atBot ε₀] with ε hε
  exact (monotone_impliedGDP π s hs hε).trans_lt
    (impliedGDP_lt hs ((innerRadius_nonneg π s).trans_lt hb) h0)

/-- The implied parameter is at most the outer radius. -/
private lemma impliedGDP_le_outerRadius (π : Measure (ι → ℝ)) [IsProbabilityMeasure π]
    (s : ι → ℝ≥0) (hs : ∀ i, s i ≠ 0) (ε : ℝ) :
    ENNReal.ofReal (impliedGDP (shiftMix π s) (noisePi s) ε) ≤ outerRadius π s := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  rcases eq_or_ne b ⊤ with rfl | hbt
  · exact le_top
  have hb0 : 0 < b.toReal := ENNReal.toReal_pos ((zero_le).trans_lt hb).ne' hbt
  obtain ⟨h0, h1⟩ := impliedGDP_spec π s hs ε
  have h2 := curve_le_of_outerRadius_le π s hs hb0 (by rw [ENNReal.ofReal_toReal hbt]; exact hb.le) ε
  rw [h1, ← gdpProfile_of_pos hb0] at h2
  rw [← ENNReal.ofReal_toReal hbt]
  exact ENNReal.ofReal_le_ofReal
    (((gdpProfile_strictMonoOn ε).le_iff_le (mem_Ici.2 h0) (mem_Ici.2 hb0.le)).1 h2)

/-- **The range of the implied GDP parameter, right end.** The limit can be `∞`. -/
theorem tendsto_impliedGDP_atTop (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] (s : ι → ℝ≥0)
    (hs : ∀ i, s i ≠ 0) :
    Tendsto (fun ε => ENNReal.ofReal (impliedGDP (shiftMix π s) (noisePi s) ε)) atTop (𝓝 (outerRadius π s)) := by
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => Eventually.of_forall fun ε =>
    (impliedGDP_le_outerRadius π s hs ε).trans_lt hb⟩
  obtain ⟨c, hbc, hca⟩ := exists_between hb
  have hct : c ≠ ⊤ := ne_top_of_lt hca
  have hc0 : 0 < c.toReal := ENNReal.toReal_pos ((zero_le).trans_lt hbc).ne' hct
  obtain ⟨ε₀, h0⟩ := exists_gdp_lt_curve π s hs hc0 (by rwa [ENNReal.ofReal_toReal hct])
  filter_upwards [eventually_ge_atTop ε₀] with ε hε
  refine hbc.trans_le ?_
  rw [← ENNReal.ofReal_toReal hct]
  exact ENNReal.ofReal_le_ofReal
    ((lt_impliedGDP hs hc0 h0).le.trans (monotone_impliedGDP π s hs hε))

/-! ### Shifts with finitely many values -/

omit [Fintype ι] in
private lemma whitened_finite {K : Type*} [Fintype K] (w : K → ℝ≥0∞) (a : K → ι → ℝ)
    (s : ι → ℝ≥0) :
    whitened (∑ k, w k • Measure.dirac (a k)) s = ∑ k, w k • Measure.dirac
      (WithLp.toLp 2 fun i => a k i / (s i : ℝ) : EuclideanSpace ℝ ι) := by
  have hm : Measurable fun v : ι → ℝ =>
    (WithLp.toLp 2 fun i => v i / (s i : ℝ) : EuclideanSpace ℝ ι) := by fun_prop
  rw [whitened, ← Measure.mapₗ_apply_of_measurable hm, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Measure.mapₗ_apply_of_measurable hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_dirac' hm]

/-- An event with one of the points has a positive measure. -/
private lemma finite_pos {K E : Type*} [Fintype K] [MeasurableSpace E] {w : K → ℝ≥0∞}
    (hw : ∀ k, w k ≠ 0) (u : K → E) {k : K} {U : Set E} (hU : u k ∈ U) :
    0 < (∑ k, w k • Measure.dirac (u k)) U := by
  rw [Measure.finsetSum_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun k => (w k • Measure.dirac (u k)) U)
    (fun _ _ => zero_le) (Finset.mem_univ k))
  rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem hU, mul_one]
  exact pos_iff_ne_zero.2 (hw k)

private lemma finite_ae_range {K E : Type*} [Fintype K] [MeasurableSpace E]
    [MeasurableSingletonClass E] (w : K → ℝ≥0∞) (u : K → E) :
    ∀ᵐ x ∂(∑ k, w k • Measure.dirac (u k)), x ∈ range u := by
  rw [ae_iff, Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hm : MeasurableSet {x | x ∉ range u} := (finite_range u).measurableSet.compl
  rw [Measure.smul_apply, Measure.dirac_apply' _ hm, indicator_of_notMem (by simp), smul_zero]

set_option linter.unusedVariables false in
/-- The inner radius of a shift with finitely many values: the distance from `0` to the convex hull of the scaled values. Each
value in the list has a positive weight, and the sum of the weights is `1`. The scaled values are in units of the noise if all
`s i` are positive. -/
theorem innerRadius_finite {K : Type*} [Fintype K] (w : K → ℝ≥0∞) (hw : ∀ k, w k ≠ 0) (hw1 : ∑ k, w k = 1)
    (a : K → ι → ℝ) (s : ι → ℝ≥0) :
    innerRadius (∑ k, w k • Measure.dirac (a k)) s
      = Metric.infDist 0 (convexHull ℝ (range fun k => (WithLp.toLp 2 fun i => a k i / (s i : ℝ) : EuclideanSpace ℝ ι))) := by
  rw [innerRadius, whitened_finite]
  congr 2
  refine Subset.antisymm (Measure.support_subset_of_isClosed (finite_range _).isClosed
    (finite_ae_range w _)) ?_
  rintro _ ⟨k, rfl⟩
  exact (Measure.mem_support_iff_forall _).2 fun U hU => finite_pos hw _ (mem_of_mem_nhds hU)

set_option linter.unusedVariables false in
/-- The outer radius of a shift with finitely many values: the largest norm of the scaled values. The conditions are the same as
for `innerRadius_finite`. -/
theorem outerRadius_finite {K : Type*} [Fintype K] (w : K → ℝ≥0∞) (hw : ∀ k, w k ≠ 0) (hw1 : ∑ k, w k = 1)
    (a : K → ι → ℝ) (s : ι → ℝ≥0) :
    outerRadius (∑ k, w k • Measure.dirac (a k)) s
      = ⨆ k, ‖(WithLp.toLp 2 fun i => a k i / (s i : ℝ) : EuclideanSpace ℝ ι)‖ₑ := by
  rw [outerRadius, whitened_finite]
  set u : K → EuclideanSpace ℝ ι := fun k => WithLp.toLp 2 fun i => a k i / (s i : ℝ)
  refine le_antisymm (essSup_le_of_ae_le _ ?_) (iSup_le fun k => ?_)
  · filter_upwards [finite_ae_range w u] with x hx
    obtain ⟨k, rfl⟩ := hx
    exact le_iSup (fun k => ‖u k‖ₑ) k
  · by_contra! hcon
    have h1 := ae_iff.1 (ae_le_essSup (f := fun x : EuclideanSpace ℝ ι => ‖x‖ₑ)
      (μ := ∑ k, w k • Measure.dirac (u k)))
    exact (finite_pos hw u (k := k) (by simpa using hcon)).ne' h1

/-- **Random allocation.** One participation is allocated to one of `T ≥ 1` steps, each with probability `1 / T`, and the noise is
`σ > 0`. The inner radius is `1 / (σ √T)` and the outer radius is `1 / σ`. They are equal for `T = 1`. With
`tendsto_impliedGDP_atBot` and `tendsto_impliedGDP_atTop` these are the limits of the implied GDP parameter. -/
theorem randomAllocation_radii {T : ℕ} [NeZero T] {σ : ℝ≥0} (hσ : σ ≠ 0) :
    innerRadius (∑ t : Fin T, (T : ℝ≥0∞)⁻¹ • Measure.dirac (Pi.single t (1 : ℝ))) (fun _ => σ) = 1 / (σ * √T) ∧
      outerRadius (∑ t : Fin T, (T : ℝ≥0∞)⁻¹ • Measure.dirac (Pi.single t (1 : ℝ))) (fun _ => σ)
        = ENNReal.ofReal (1 / σ) := by
  have hσ0 : (0 : ℝ) < σ := by positivity
  have hT0 : (0 : ℝ) < T := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne T)
  have hw : ∀ _ : Fin T, (T : ℝ≥0∞)⁻¹ ≠ 0 := fun _ => ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top T)
  have hw1 : ∑ _ : Fin T, (T : ℝ≥0∞)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (by exact_mod_cast NeZero.ne T) (ENNReal.natCast_ne_top T)]
  set e : Fin T → EuclideanSpace ℝ (Fin T) := fun t =>
    WithLp.toLp 2 fun i => (Pi.single t (1 : ℝ) : Fin T → ℝ) i / ((σ : ℝ≥0) : ℝ) with he
  have hei : ∀ t i, e t i = if i = t then (1 : ℝ) / σ else 0 := by
    intro t i
    simp only [he, Pi.single_apply]
    split_ifs <;> simp
  have hen : ∀ t, ‖e t‖ = 1 / σ := by
    intro t
    rw [EuclideanSpace.norm_eq]
    simp only [hei, Real.norm_eq_abs, sq_abs]
    simp [Real.sqrt_sq hσ0.le]
  constructor
  · rw [innerRadius_finite _ hw hw1]
    change Metric.infDist 0 (convexHull ℝ (range e)) = _
    have hsum : ∀ y ∈ convexHull ℝ (range e), ∑ i, y i = 1 / σ := by
      intro y hy
      have hconv : Convex ℝ {y : EuclideanSpace ℝ (Fin T) | ∑ i, y i = 1 / σ} := by
        intro x hx y hy a b _ _ hab
        simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum] at hx hy ⊢
        rw [hx, hy, ← add_mul, hab, one_mul]
      refine convexHull_min ?_ hconv hy
      rintro _ ⟨t, rfl⟩
      simp [hei]
    apply le_antisymm
    · -- the mean of the points
      set y : EuclideanSpace ℝ (Fin T) := ∑ t, (T : ℝ)⁻¹ • e t with hy
      have hyK : y ∈ convexHull ℝ (range e) := by
        refine (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity) ?_
          (fun t _ => subset_convexHull ℝ _ (mem_range_self t))
        simp [hT0.ne']
      have hyi : ∀ i, y i = 1 / (T * σ) := by
        intro i
        simp only [hy, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, hei, smul_eq_mul]
        simp [mul_comm]
      have hyn : ‖y‖ = 1 / (σ * √T) := by
        rw [EuclideanSpace.norm_eq]
        simp only [hyi, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        rw [show (T : ℝ) * (1 / (T * σ)) ^ 2 = (1 / (σ * √T)) ^ 2 by
          rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hT0.le]; field_simp]
        exact Real.sqrt_sq (by positivity)
      rw [← hyn, ← dist_zero_left]
      exact Metric.infDist_le_dist_of_mem hyK
    · refine (Metric.le_infDist (convexHull_nonempty_iff.2 (range_nonempty e))).2 fun y hy => ?_
      rw [dist_zero_left, EuclideanSpace.norm_eq]
      refine Real.le_sqrt_of_sq_le ?_
      have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => y i)
      rw [hsum y hy, Finset.card_univ, Fintype.card_fin] at h1
      simp only [Real.norm_eq_abs, sq_abs]
      rw [div_pow, mul_pow, Real.sq_sqrt hT0.le]
      rw [div_pow, one_pow] at h1
      rw [one_pow, ← div_div, div_le_iff₀ hT0]
      linarith
  · rw [outerRadius_finite _ hw hw1]
    change ⨆ k, ‖e k‖ₑ = _
    simp_rw [← ofReal_norm, hen]
    exact iSup_const

end DPLean
