import DPLean.OneDirection.ConvexLLR
import DPLean.Core.Subsampling

/-!
# Gaussian noise with a random shift

`shiftMix π s` is the law of `v + noise`, where `v` has the law `π` on `ι → ℝ` and the noise
is an independent Gaussian vector with standard deviation `s i` in coordinate `i`.
`hockeyStick ε P Q` is the hockey-stick divergence `sup_S (P S - e^ε Q S)`.

Main results: for each `ε ≥ 0`, removal (`shiftMix` against the centred noise) dominates
addition (the centred noise against `shiftMix`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

/-- The hockey-stick divergence `sup_S (P S - e^ε Q S)`. -/
noncomputable def hockeyStick {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (P Q : Measure Ω) :
    ℝ≥0∞ :=
  ⨆ (S : Set Ω) (_ : MeasurableSet S), P S - ENNReal.ofReal (Real.exp ε) * Q S

/-- `hockeyStick ε P Q ≤ δ` says that `P S ≤ e^ε Q S + δ` for each event `S`. -/
theorem hockeyStick_le_iff {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} {P Q : Measure Ω}
    {δ : ℝ≥0∞} : hockeyStick ε P Q ≤ δ ↔ Indist (Curve.approx ε δ) Q P := by
  rw [indist_approx_iff]
  simp only [hockeyStick, iSup_le_iff, tsub_le_iff_left]

section Helpers

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The hockey-stick bound for one event. -/
lemma apply_le_hockeyStick (ε : ℝ) (P Q : Measure Ω) {S : Set Ω}
    (hS : MeasurableSet S) :
    P S ≤ ENNReal.ofReal (Real.exp ε) * Q S + hockeyStick ε P Q :=
  indist_approx_iff.1 (hockeyStick_le_iff.1 le_rfl) S hS

/-- Post-processing does not increase the hockey-stick divergence. -/
lemma hockeyStick_map_le (ε : ℝ) (P Q : Measure Ω) {T : Ω → Ω'} (hT : Measurable T) :
    hockeyStick ε (P.map T) (Q.map T) ≤ hockeyStick ε P Q :=
  hockeyStick_le_iff.2 ((hockeyStick_le_iff.1 le_rfl).map hT)

/-- A measurable equivalence keeps the hockey-stick divergence. -/
lemma hockeyStick_map_equiv (ε : ℝ) (P Q : Measure Ω) (e : Ω ≃ᵐ Ω') :
    hockeyStick ε (P.map e) (Q.map e) = hockeyStick ε P Q := by
  refine le_antisymm (hockeyStick_map_le ε P Q e.measurable) ?_
  have h := hockeyStick_map_le ε (P.map e) (Q.map e) e.symm.measurable
  simpa using h

/-- Addition side: the divergence of `N` against `e^ψ N` is at most `∫ (1 - e^ε e^ψ)₊ dN`. -/
lemma hockeyStick_add_le {N : Measure Ω} [IsFiniteMeasure N] {ψ : Ω → ℝ}
    (hψ : Measurable ψ) (ε : ℝ) :
    hockeyStick ε N (N.withDensity fun x => ENNReal.ofReal (Real.exp (ψ x)))
      ≤ ENNReal.ofReal (∫ x, max (1 - Real.exp ε * Real.exp (ψ x)) 0 ∂N) := by
  have hm : Measurable fun x => max (1 - Real.exp ε * Real.exp (ψ x)) 0 := by fun_prop
  have hi : Integrable (fun x => max (1 - Real.exp ε * Real.exp (ψ x)) 0) N := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [mul_pos (Real.exp_pos ε) (Real.exp_pos (ψ x))]) zero_le_one
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => le_max_right _ _),
    hockeyStick_le_iff, indist_approx_iff]
  intro S hS
  rw [withDensity_apply _ hS, ← lintegral_const_mul _ (by fun_prop)]
  calc N S = ∫⁻ _ in S, 1 ∂N := by simp
    _ ≤ ∫⁻ x in S, (ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (Real.exp (ψ x))
          + ENNReal.ofReal (max (1 - Real.exp ε * Real.exp (ψ x)) 0)) ∂N := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos ε).le,
          ← ENNReal.ofReal_add (by positivity) (le_max_right _ _), ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        linarith [le_max_left (1 - Real.exp ε * Real.exp (ψ x)) 0]
    _ = _ + ∫⁻ x in S, ENNReal.ofReal (max (1 - Real.exp ε * Real.exp (ψ x)) 0) ∂N :=
        lintegral_add_left (by fun_prop) _
    _ ≤ _ := by gcongr; exact Measure.restrict_le_self

/-- Removal side: the divergence of `e^ψ N` against `N` is at least `∫ (e^ψ - e^ε)₊ dN`. -/
lemma le_hockeyStick_remove {N : Measure Ω} [IsFiniteMeasure N] {ψ : Ω → ℝ}
    (hψ : Measurable ψ) (hint : Integrable (fun x => Real.exp (ψ x)) N) (ε : ℝ) :
    ENNReal.ofReal (∫ x, max (Real.exp (ψ x) - Real.exp ε) 0 ∂N)
      ≤ hockeyStick ε (N.withDensity fun x => ENNReal.ofReal (Real.exp (ψ x))) N := by
  have hS : MeasurableSet {x | ε < ψ x} := measurableSet_lt measurable_const hψ
  have hi : Integrable (fun x => max (Real.exp (ψ x) - Real.exp ε) 0) N :=
    (hint.sub (integrable_const _)).pos_part
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => le_max_right _ _)]
  refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (S : Set Ω) (_ : MeasurableSet S) =>
    (N.withDensity fun x => ENNReal.ofReal (Real.exp (ψ x))) S
      - ENNReal.ofReal (Real.exp ε) * N S) {x | ε < ψ x} hS)
  rw [withDensity_apply _ hS, ← setLIntegral_const, ← lintegral_sub measurable_const
    (by simp [ENNReal.mul_eq_top]), ← lintegral_indicator hS]
  · refine lintegral_congr fun x => ?_
    by_cases hx : ε < ψ x
    · rw [indicator_of_mem (by exact hx), ← ENNReal.ofReal_sub _ (Real.exp_pos ε).le,
        max_eq_left (by simpa using (Real.exp_lt_exp.2 hx).le)]
    · rw [indicator_of_notMem (by exact hx),
        max_eq_right (by simpa using not_lt.1 hx), ENNReal.ofReal_zero]
  · refine (ae_restrict_iff' hS).2 (ae_of_all _ fun x hx => ?_)
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_of_lt hx))

end Helpers

variable {ι : Type*} [Fintype ι]

/-- The centred Gaussian noise with standard deviation `s i` in coordinate `i`. -/
noncomputable def noisePi (s : ι → ℝ≥0) : Measure (ι → ℝ) :=
  Measure.pi fun i => gaussianReal 0 (s i ^ 2)

/-- The law of a random shift plus Gaussian noise. -/
noncomputable def shiftMix (π : Measure (ι → ℝ)) (s : ι → ℝ≥0) : Measure (ι → ℝ) :=
  π.bind fun v => Measure.pi fun i => gaussianReal (v i) (s i ^ 2)

/-- The shifted Gaussian law depends measurably on the shift. -/
lemma measurable_pi_gaussian (w : ι → ℝ≥0) :
    Measurable fun v : ι → ℝ => Measure.pi fun i => gaussianReal (v i) (w i) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := pi univ '' pi univ fun _ : ι => {s : Set ℝ | MeasurableSet s})
    generateFrom_pi.symm isPiSystem_pi ?_
  rintro _ ⟨t, ht, rfl⟩
  simp_rw [Measure.pi_pi]
  refine Finset.measurable_prod _ fun i _ => ?_
  have h1 : Measurable fun v : ι → ℝ => gaussianReal (v i) (w i) := by fun_prop
  have h2 : MeasurableSet (t i) := ht i trivial
  exact (Measure.measurable_coe h2).comp h1

/-- The value of `shiftMix` on an event. -/
lemma shiftMix_apply (π : Measure (ι → ℝ)) (s : ι → ℝ≥0) {S : Set (ι → ℝ)}
    (hS : MeasurableSet S) :
    shiftMix π s S = ∫⁻ v, (Measure.pi fun i => gaussianReal (v i) (s i ^ 2)) S ∂π :=
  Measure.bind_apply hS (measurable_pi_gaussian _).aemeasurable

/-! ### Scaling to unit noise -/

/-- The coordinatewise scaling by nonzero factors. -/
noncomputable def scaleEquiv (s : ι → ℝ≥0) (hs : ∀ i, s i ≠ 0) :
    (ι → ℝ) ≃ᵐ (ι → ℝ) :=
  MeasurableEquiv.piCongrRight fun i =>
    MeasurableEquiv.mulLeft₀ (s i : ℝ) (NNReal.coe_ne_zero.2 (hs i))

lemma map_scale_pi (s : ι → ℝ≥0) (hs : ∀ i, s i ≠ 0) (v : ι → ℝ) :
    (Measure.pi fun i => gaussianReal (v i / s i) 1).map (scaleEquiv s hs)
      = Measure.pi fun i => gaussianReal (v i) (s i ^ 2) := by
  have h1 : ∀ i, (gaussianReal (v i / s i) 1).map (fun x => (s i : ℝ) * x)
      = gaussianReal (v i) (s i ^ 2) := by
    intro i
    rw [gaussianReal_map_const_mul, mul_div_cancel₀ _ (NNReal.coe_ne_zero.2 (hs i))]
    congr 1
    ext; simp
  have h2 : ⇑(scaleEquiv s hs) = fun (x : ι → ℝ) i => (s i : ℝ) * x i := rfl
  have : ∀ i, SigmaFinite ((gaussianReal (v i / s i) 1).map (fun x => (s i : ℝ) * x)) := by
    intro i; rw [h1]; infer_instance
  rw [h2, Measure.pi_map_pi (f := fun i x => (s i : ℝ) * x) (fun i => by fun_prop)]
  simp_rw [h1]

lemma noisePi_eq_map (s : ι → ℝ≥0) (hs : ∀ i, s i ≠ 0) :
    noisePi s = (stdPi ι).map (scaleEquiv s hs) := by
  have h := map_scale_pi s hs 0
  simp only [Pi.zero_apply, zero_div] at h
  exact h.symm

lemma shiftMix_eq_map (π : Measure (ι → ℝ)) (s : ι → ℝ≥0) (hs : ∀ i, s i ≠ 0) :
    shiftMix π s
      = (shiftMix (π.map fun v i => v i / s i) fun _ => 1).map (scaleEquiv s hs) := by
  ext S hS
  have hd : Measurable fun (v : ι → ℝ) i => v i / (s i : ℝ) := by fun_prop
  rw [Measure.map_apply (scaleEquiv s hs).measurable hS, shiftMix_apply _ _ hS,
    shiftMix_apply _ _ ((scaleEquiv s hs).measurable hS), lintegral_map ?_ hd]
  · refine lintegral_congr fun v => ?_
    rw [← map_scale_pi s hs v, Measure.map_apply (scaleEquiv s hs).measurable hS]
    simp
  · exact (Measure.measurable_coe ((scaleEquiv s hs).measurable hS)).comp
      (measurable_pi_gaussian _)

/-! ### The density of a shifted Gaussian -/

lemma gaussianReal_eq_withDensity (a : ℝ) :
    gaussianReal a 1 = (gaussianReal 0 1).withDensity
      fun x => ENNReal.ofReal (Real.exp (a * x - a ^ 2 / 2)) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  ext x
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal]
  rw [mul_assoc (_)⁻¹, ← Real.exp_add]
  congr 2
  push_cast
  ring

/-- The exponent of the likelihood ratio of the shift `v` at the point `x`. -/
noncomputable def expo (v x : ι → ℝ) : ℝ := ∑ i, (v i * x i - v i ^ 2 / 2)

lemma measurable_expo : Measurable fun p : (ι → ℝ) × (ι → ℝ) => expo p.1 p.2 := by
  unfold expo; fun_prop

lemma pi_gaussian_eq_withDensity (v : ι → ℝ) :
    (Measure.pi fun i => gaussianReal (v i) 1)
      = (stdPi ι).withDensity fun x => ENNReal.ofReal (Real.exp (expo v x)) := by
  refine Measure.pi_eq fun t ht => ?_
  have hi : ∀ i, Integrable (fun x => Real.exp (v i * x - v i ^ 2 / 2))
      ((gaussianReal 0 1).restrict (t i)) := by
    intro i
    have h := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (v i)).mul_const
      (Real.exp (-(v i ^ 2 / 2)))
    refine (h.congr (ae_of_all _ fun x => ?_)).restrict
    simp only [← Real.exp_add]; congr 1
  have hprod : ∀ x : ι → ℝ, Real.exp (expo v x) = ∏ i, Real.exp (v i * x i - v i ^ 2 / 2) :=
    fun x => Real.exp_sum _ _
  rw [withDensity_apply _ (MeasurableSet.univ_pi ht), stdPi, Measure.restrict_pi_pi]
  simp_rw [hprod]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hi)
    (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le),
    integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun i x => Real.exp (v i * x - v i ^ 2 / 2)),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg fun x => (Real.exp_pos _).le]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_eq_withDensity (v i), withDensity_apply _ (ht i),
    ofReal_integral_eq_lintegral_ofReal (hi i) (ae_of_all _ fun x => (Real.exp_pos _).le)]

/-! ### Bounded shifts: the log-likelihood ratio is convex and Lipschitz -/

/-- The likelihood ratio of the mixture. -/
noncomputable def lr (π : Measure (ι → ℝ)) (x : ι → ℝ) : ℝ :=
  ∫ v, Real.exp (expo v x) ∂π

lemma measurable_exp_expo (x : ι → ℝ) :
    Measurable fun v : ι → ℝ => Real.exp (expo v x) :=
  Real.measurable_exp.comp (measurable_expo.comp (measurable_id.prodMk measurable_const))

/-- The exponent is Lipschitz in `x`, with the constant `card ι * R`. -/
lemma expo_le_add {R : ℝ} {v : ι → ℝ} (hv : ∀ i, |v i| ≤ R) (x y : ι → ℝ) :
    expo v x ≤ expo v y + Fintype.card ι * R * dist x y := by
  have h : expo v x - expo v y = ∑ i, v i * (x i - y i) := by
    rw [expo, expo, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, v i * (x i - y i) ≤ ∑ _i : ι, R * dist x y := by
    refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (hv i) (by simpa [Real.dist_eq] using dist_le_pi_dist x y i)
      (abs_nonneg _) ((abs_nonneg _).trans (hv i))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc] at h2
  linarith

/-- The exponent is affine in `x`. -/
lemma expo_combo (v x y : ι → ℝ) {a b : ℝ} (hab : a + b = 1) :
    expo v (a • x + b • y) = a * expo v x + b * expo v y := by
  simp only [expo, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination (v i ^ 2 / 2) * hab

section Bounded

variable {π : Measure (ι → ℝ)} [IsProbabilityMeasure π] {R : ℝ}

lemma integrable_exp_expo (hR : ∀ᵐ v ∂π, ∀ i, |v i| ≤ R) (x : ι → ℝ) :
    Integrable (fun v => Real.exp (expo v x)) π := by
  refine Integrable.of_bound (measurable_exp_expo x).aestronglyMeasurable
    (Real.exp (Fintype.card ι * R * dist x 0)) ?_
  filter_upwards [hR] with v hv
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.2 ((expo_le_add hv x 0).trans ?_)
  have : expo v 0 ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => ?_
    simp only [Pi.zero_apply, mul_zero, zero_sub]
    nlinarith [sq_nonneg (v i)]
  linarith

lemma lr_pos (hR : ∀ᵐ v ∂π, ∀ i, |v i| ≤ R) (x : ι → ℝ) : 0 < lr π x :=
  integral_exp_pos (integrable_exp_expo hR x)

/-- `log (lr π)` is convex. -/
lemma convexOn_log_lr (hR : ∀ᵐ v ∂π, ∀ i, |v i| ≤ R) :
    ConvexOn ℝ univ fun x => Real.log (lr π x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hA := lr_pos hR x
  have hB := lr_pos hR y
  have hIx := (integrable_exp_expo hR x).const_mul (a / lr π x)
  have hIy := (integrable_exp_expo hR y).const_mul (b / lr π y)
  simp only [smul_eq_mul]
  set A := Real.log (lr π x) with hAdef
  set B := Real.log (lr π y) with hBdef
  -- convexity of `exp`, for each shift `v`
  have key : ∀ v : ι → ℝ, Real.exp (expo v (a • x + b • y)) * Real.exp (-(a * A + b * B))
      ≤ a / lr π x * Real.exp (expo v x) + b / lr π y * Real.exp (expo v y) := by
    intro v
    have h := convexOn_exp.2 (mem_univ (expo v x - A)) (mem_univ (expo v y - B)) ha hb hab
    simp only [smul_eq_mul] at h
    rw [Real.exp_sub, Real.exp_sub, hAdef, hBdef, Real.exp_log hA, Real.exp_log hB] at h
    rw [expo_combo v x y hab, ← Real.exp_add, hAdef, hBdef]
    calc _ = _ := by congr 1; ring
      _ ≤ _ := h
      _ = _ := by ring
  have hle : lr π (a • x + b • y) * Real.exp (-(a * A + b * B)) ≤ 1 := by
    rw [lr, ← integral_mul_const]
    refine (integral_mono ((integrable_exp_expo hR _).mul_const _) (hIx.add hIy) key).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hIx hIy, integral_const_mul, integral_const_mul]
    change a / lr π x * lr π x + b / lr π y * lr π y ≤ 1
    rw [div_mul_cancel₀ _ hA.ne', div_mul_cancel₀ _ hB.ne', hab]
  rw [Real.log_le_iff_le_exp (lr_pos hR _)]
  rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at hle

/-- `log (lr π)` is Lipschitz. -/
lemma lipschitz_log_lr (hR : ∀ᵐ v ∂π, ∀ i, |v i| ≤ R) :
    LipschitzWith (Real.toNNReal (Fintype.card ι * R)) fun x => Real.log (lr π x) := by
  refine LipschitzWith.of_le_add_mul _ fun x y => ?_
  have h : lr π x ≤ Real.exp (Fintype.card ι * R * dist x y) * lr π y := by
    rw [lr, lr, ← integral_const_mul]
    refine integral_mono_ae (integrable_exp_expo hR x)
      ((integrable_exp_expo hR y).const_mul _) ?_
    filter_upwards [hR] with v hv
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [expo_le_add hv x y])
  have h2 := Real.log_le_log (lr_pos hR x) h
  rw [Real.log_mul (Real.exp_pos _).ne' (lr_pos hR y).ne', Real.log_exp] at h2
  have h3 : Fintype.card ι * R * dist x y
      ≤ (Real.toNNReal (Fintype.card ι * R) : ℝ) * dist x y := by
    gcongr; exact Real.le_coe_toNNReal _
  linarith

/-- The unit-noise mixture has the density `exp (log (lr π))`. -/
lemma shiftMix_one_eq (hR : ∀ᵐ v ∂π, ∀ i, |v i| ≤ R) :
    shiftMix π (fun _ => 1)
      = (stdPi ι).withDensity fun x => ENNReal.ofReal (Real.exp (Real.log (lr π x))) := by
  ext S hS
  rw [shiftMix_apply _ _ hS, withDensity_apply _ hS]
  simp only [one_pow]
  simp_rw [pi_gaussian_eq_withDensity, withDensity_apply _ hS]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun x => ?_
    rw [Real.exp_log (lr_pos hR x), lr, ofReal_integral_eq_lintegral_ofReal
      (integrable_exp_expo hR x) (ae_of_all _ fun v => (Real.exp_pos _).le)]
  · exact (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp measurable_expo)).aemeasurable

/-- Unit noise, bounded shifts. -/
lemma hockeyStick_unit (hR : ∀ᵐ v ∂π, ∀ i, |v i| ≤ R) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε (stdPi ι) (shiftMix π fun _ => 1)
      ≤ hockeyStick ε (shiftMix π fun _ => 1) (stdPi ι) := by
  have hlip := lipschitz_log_lr hR
  have hψ : Measurable fun x => Real.log (lr π x) := hlip.continuous.measurable
  have hprob : IsProbabilityMeasure (shiftMix π fun _ : ι => 1) := by
    constructor
    rw [shiftMix_apply _ _ MeasurableSet.univ]
    simp
  have hone : ∫⁻ x, ENNReal.ofReal (Real.exp (Real.log (lr π x))) ∂(stdPi ι) = 1 := by
    have h := hprob.measure_univ
    rwa [shiftMix_one_eq hR, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  have hint : Integrable (fun x => Real.exp (Real.log (lr π x))) (stdPi ι) := by
    refine ⟨(Real.measurable_exp.comp hψ).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (Real.exp_pos _).le), hone]
    exact ENNReal.one_lt_top
  have hnorm : ∫ x, Real.exp (Real.log (lr π x)) ∂(stdPi ι) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (Real.exp_pos _).le)
      hint.aestronglyMeasurable, hone, ENNReal.toReal_one]
  rw [shiftMix_one_eq hR]
  refine (hockeyStick_add_le hψ ε).trans (le_trans ?_ (le_hockeyStick_remove hψ hint ε))
  exact ENNReal.ofReal_le_ofReal
    (convex_llr_one_direction (convexOn_log_lr hR) hlip hint hnorm (Real.one_le_exp hε))

end Bounded

/-- **Theorem B, bounded shifts.** -/
theorem hockeyStick_shiftMix_of_bounded (π : Measure (ι → ℝ)) [IsProbabilityMeasure π]
    {R : ℝ} (hR : ∀ᵐ v ∂π, ∀ i, |v i| ≤ R) (s : ι → ℝ≥0) (hs : ∀ i, s i ≠ 0) {ε : ℝ}
    (hε : 0 ≤ ε) :
    hockeyStick ε (noisePi s) (shiftMix π s) ≤ hockeyStick ε (shiftMix π s) (noisePi s) := by
  have hd : Measurable fun (v : ι → ℝ) i => v i / (s i : ℝ) := by fun_prop
  rw [noisePi_eq_map s hs, shiftMix_eq_map π s hs, hockeyStick_map_equiv, hockeyStick_map_equiv]
  refine hockeyStick_unit (R := ∑ i, |R| / s i) ?_ hε
  have hm : MeasurableSet {v : ι → ℝ | ∀ i, |v i| ≤ ∑ i, |R| / s i} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
  rw [ae_map_iff hd.aemeasurable hm]
  filter_upwards [hR] with v hv i
  rw [abs_div, NNReal.abs_eq]
  calc |v i| / (s i : ℝ) ≤ |R| / s i :=
        div_le_div_of_nonneg_right ((hv i).trans (le_abs_self R)) (s i).coe_nonneg
    _ ≤ _ := Finset.single_le_sum (f := fun i => |R| / (s i : ℝ))
      (fun i _ => by positivity) (Finset.mem_univ i)

/-! ### General shifts: truncation -/

/-- Conditioning the shift on an event `B` changes each probability by at most `π Bᶜ`. -/
lemma shiftMix_cond_le (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] (s : ι → ℝ≥0)
    {B : Set (ι → ℝ)} (hB : MeasurableSet B) (hB0 : π B ≠ 0) {S : Set (ι → ℝ)}
    (hS : MeasurableSet S) :
    shiftMix π s S ≤ shiftMix (π[|B]) s S + π Bᶜ ∧
      shiftMix (π[|B]) s S ≤ shiftMix π s S + π Bᶜ := by
  have := cond_isProbabilityMeasure (μ := π) hB0
  rw [shiftMix_apply _ _ hS, shiftMix_apply _ _ hS]
  set f : (ι → ℝ) → ℝ≥0∞ := fun v => (Measure.pi fun i => gaussianReal (v i) (s i ^ 2)) S
  have hf1 : ∀ v, f v ≤ 1 := fun v => prob_le_one
  have hBle : π B ≤ 1 := prob_le_one
  have hsplit : ∫⁻ v in B, f v ∂π + ∫⁻ v in Bᶜ, f v ∂π = ∫⁻ v, f v ∂π :=
    lintegral_add_compl f hB
  have hcond : π B * ∫⁻ v, f v ∂(π[|B]) = ∫⁻ v in B, f v ∂π := by
    rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hB0 (measure_ne_top _ _), one_mul]
  have hI : ∫⁻ v, f v ∂(π[|B]) ≤ 1 :=
    (lintegral_mono hf1).trans (by simp)
  constructor
  · rw [← hsplit, ← hcond]
    refine add_le_add (mul_le_of_le_one_left' hBle) ?_
    calc ∫⁻ v in Bᶜ, f v ∂π ≤ ∫⁻ _ in Bᶜ, 1 ∂π := lintegral_mono hf1
      _ = π Bᶜ := by simp
  · calc ∫⁻ v, f v ∂(π[|B]) = (π B + π Bᶜ) * ∫⁻ v, f v ∂(π[|B]) := by
          rw [measure_add_measure_compl hB, measure_univ, one_mul]
      _ = ∫⁻ v in B, f v ∂π + π Bᶜ * ∫⁻ v, f v ∂(π[|B]) := by rw [add_mul, hcond]
      _ ≤ _ := add_le_add (setLIntegral_le_lintegral _ _) (mul_le_of_le_one_right' hI)

/-- **Theorem B.** For each law `π` of the random shift and each `ε ≥ 0`, removal
dominates addition. -/
theorem hockeyStick_shiftMix (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] (s : ι → ℝ≥0)
    (hs : ∀ i, s i ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε (noisePi s) (shiftMix π s) ≤ hockeyStick ε (shiftMix π s) (noisePi s) := by
  -- the boxes `B n` and their probabilities
  set B : ℕ → Set (ι → ℝ) := fun n => {v | ∀ i, |v i| ≤ n} with hBdef
  have hBm : ∀ n, MeasurableSet (B n) := fun n => by
    simp only [hBdef, ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
  have hmono : Monotone B := fun m n hmn v hv i =>
    (hv i).trans (by exact_mod_cast hmn)
  have hU : ⋃ n, B n = univ := by
    refine eq_univ_of_forall fun v => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (∑ i, |v i|)
    exact ⟨n, fun i => (Finset.single_le_sum (f := fun i => |v i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans hn⟩
  have h1 : Tendsto (fun n => π (B n)) atTop (𝓝 1) := by
    have h := tendsto_measure_iUnion_atTop (μ := π) hmono
    rwa [hU, measure_univ] at h
  have h0 : Tendsto (fun n => π (B n)ᶜ) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) h1
      (Or.inl ENNReal.one_ne_top)
    simpa [prob_compl_eq_one_sub (hBm _)] using h
  -- the bound with the error of the truncation
  set c := ENNReal.ofReal (Real.exp ε) with hc
  have hbound : ∀ᶠ n in atTop, hockeyStick ε (noisePi s) (shiftMix π s)
      ≤ hockeyStick ε (shiftMix π s) (noisePi s) + (1 + c) * π (B n)ᶜ := by
    filter_upwards [h1.eventually_ne one_ne_zero] with n hn
    have := cond_isProbabilityMeasure (μ := π) hn
    have hae : ∀ᵐ v ∂(π[|B n]), ∀ i, |v i| ≤ (n : ℝ) := ae_cond_mem (hBm n)
    have hbd := hockeyStick_shiftMix_of_bounded (π[|B n]) hae s hs hε
    -- the removal side
    have hrem : hockeyStick ε (shiftMix (π[|B n]) s) (noisePi s)
        ≤ hockeyStick ε (shiftMix π s) (noisePi s) + π (B n)ᶜ := by
      rw [hockeyStick_le_iff, indist_approx_iff]
      intro S hS
      calc _ ≤ shiftMix π s S + π (B n)ᶜ := (shiftMix_cond_le π s (hBm n) hn hS).2
        _ ≤ (c * noisePi s S + hockeyStick ε (shiftMix π s) (noisePi s)) + π (B n)ᶜ := by
          gcongr; exact apply_le_hockeyStick ε _ _ hS
        _ = _ := add_assoc _ _ _
    -- the addition side
    rw [hockeyStick_le_iff, indist_approx_iff]
    intro S hS
    calc noisePi s S
        ≤ c * shiftMix (π[|B n]) s S + hockeyStick ε (noisePi s) (shiftMix (π[|B n]) s) :=
          apply_le_hockeyStick ε _ _ hS
      _ ≤ c * (shiftMix π s S + π (B n)ᶜ)
          + (hockeyStick ε (shiftMix π s) (noisePi s) + π (B n)ᶜ) := by
          gcongr
          · exact (shiftMix_cond_le π s (hBm n) hn hS).2
          · exact hbd.trans hrem
      _ = _ := by rw [← hc]; ring
  have hlim : Tendsto (fun n => hockeyStick ε (shiftMix π s) (noisePi s)
      + (1 + c) * π (B n)ᶜ) atTop (𝓝 (hockeyStick ε (shiftMix π s) (noisePi s))) := by
    have h := (ENNReal.Tendsto.const_mul (a := 1 + c) h0
      (Or.inr (by simp [hc]))).const_add (hockeyStick ε (shiftMix π s) (noisePi s))
    simpa using h
  exact ge_of_tendsto hlim hbound

end DPLean
