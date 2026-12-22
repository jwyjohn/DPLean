import DPLean.Core.NormalCDF
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The normal CDF, its inverse, and the probit mean

Real-valued versions of the standard normal CDF `Phi`, its density `phi` and its inverse
`probit`. The *probit mean* of a function `h` under a probability measure `μ` is
`probit (∫ Phi (h x) dμ)`. It is the quantity in the functional form of Ehrhard's
inequality.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

/-- The standard normal CDF, with real values. -/
noncomputable def Phi (x : ℝ) : ℝ := (gaussianReal 0 1).real (Iic x)

/-- The standard normal density. -/
noncomputable def phi (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

theorem phi_eq (x : ℝ) : phi x = (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [phi, gaussianPDFReal]

theorem phi_pos (x : ℝ) : 0 < phi x := by
  exact gaussianPDFReal_pos 0 1 x one_ne_zero

theorem continuous_phi : Continuous phi := by
  have h : phi = fun x => (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := funext phi_eq
  rw [h]
  fun_prop

theorem phi_neg (x : ℝ) : phi (-x) = phi x := by
  rw [phi_eq, phi_eq, neg_sq]

theorem hasDerivAt_phi (x : ℝ) : HasDerivAt phi (-x * phi x) x := by
  have h : phi = fun x => (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := funext phi_eq
  have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
    have h2 := ((hasDerivAt_pow 2 x).neg).div_const 2
    refine h2.congr_deriv ?_
    norm_num
    ring
  have h3 := (h1.exp).const_mul (√(2 * Real.pi))⁻¹
  rw [h]
  refine h3.congr_deriv ?_
  ring

/-- The normal CDF is the integral of the density. -/
private theorem Phi_eq_integral (x : ℝ) : Phi x = ∫ t in Iic x, phi t := by
  unfold Phi
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic
      fun t _ => gaussianPDFReal_nonneg 0 1 t)]
  rfl

/-- The normal CDF is the real value of `Curve.stdNormalCDF`. -/
private theorem Phi_eq_toReal (x : ℝ) : Phi x = (Curve.stdNormalCDF x).toReal := rfl

private theorem stdNormalCDF_ne_top (x : ℝ) : Curve.stdNormalCDF x ≠ ⊤ :=
  ne_top_of_lt (Curve.stdNormalCDF_lt_one x)

theorem hasDerivAt_Phi (x : ℝ) : HasDerivAt Phi (phi x) x := by
  -- `Φ y = Φ 0 + ∫ t in 0..y, φ t`, and `φ` is continuous
  have h : Phi = fun y => Phi 0 + ∫ t in (0 : ℝ)..y, phi t := by
    funext y
    have hi : ∀ z : ℝ, IntegrableOn phi (Iic z) := fun z =>
      (integrable_gaussianPDFReal 0 1).integrableOn
    rw [Phi_eq_integral, Phi_eq_integral, ← intervalIntegral.integral_Iic_sub_Iic (hi 0) (hi y)]
    ring
  rw [h]
  exact ((continuous_phi.integral_hasStrictDerivAt 0 x).hasDerivAt).const_add _

theorem Phi_pos (x : ℝ) : 0 < Phi x := by
  exact ENNReal.toReal_pos (Curve.stdNormalCDF_pos x).ne' (stdNormalCDF_ne_top x)

theorem Phi_lt_one (x : ℝ) : Phi x < 1 := by
  have h := (ENNReal.toReal_lt_toReal (stdNormalCDF_ne_top x) ENNReal.one_ne_top).2
    (Curve.stdNormalCDF_lt_one x)
  rwa [ENNReal.toReal_one] at h

theorem Phi_strictMono : StrictMono Phi := by
  intro x y hxy
  exact (ENNReal.toReal_lt_toReal (stdNormalCDF_ne_top x) (stdNormalCDF_ne_top y)).2
    (Curve.stdNormalCDF_strictMono hxy)

theorem continuous_Phi : Continuous Phi := by
  exact continuous_iff_continuousAt.2 fun x => (hasDerivAt_Phi x).continuousAt

theorem tendsto_Phi_atBot : Tendsto Phi atBot (𝓝 0) := by
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp Curve.tendsto_stdNormalCDF_atBot
  rwa [ENNReal.toReal_zero] at h

theorem tendsto_Phi_atTop : Tendsto Phi atTop (𝓝 1) := by
  have h := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp Curve.tendsto_stdNormalCDF_atTop
  rwa [ENNReal.toReal_one] at h

theorem Phi_neg (x : ℝ) : Phi (-x) = 1 - Phi x := by
  rw [Phi_eq_toReal, Phi_eq_toReal, Curve.stdNormalCDF_neg,
    ENNReal.toReal_sub_of_le (Curve.stdNormalCDF_le_one x) ENNReal.one_ne_top,
    ENNReal.toReal_one]

/-- The link with the `ℝ≥0∞`-valued CDF of `Core/NormalCDF.lean`. -/
theorem ofReal_Phi (x : ℝ) : ENNReal.ofReal (Phi x) = Curve.stdNormalCDF x := by
  rw [Phi_eq_toReal, ENNReal.ofReal_toReal (stdNormalCDF_ne_top x)]

/-- The inverse of `Phi` on `(0, 1)`. Outside `(0, 1)` the value has no meaning. -/
noncomputable def probit : ℝ → ℝ := Function.invFun Phi

@[simp] theorem probit_Phi (x : ℝ) : probit (Phi x) = x := by
  exact Function.leftInverse_invFun Phi_strictMono.injective x

theorem Phi_probit {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : Phi (probit p) = p := by
  -- intermediate value theorem
  have hrange : p ∈ range Phi := by
    refine mem_range_of_exists_le_of_exists_ge continuous_Phi ?_ ?_
    · obtain ⟨a, ha⟩ := (tendsto_Phi_atBot.eventually (gt_mem_nhds h0)).exists
      exact ⟨a, ha.le⟩
    · obtain ⟨b, hb⟩ := (tendsto_Phi_atTop.eventually (lt_mem_nhds h1)).exists
      exact ⟨b, hb.le⟩
  exact Function.invFun_eq hrange

theorem probit_le_probit {p q : ℝ} (h0 : 0 < p) (hpq : p ≤ q) (h1 : q < 1) :
    probit p ≤ probit q := by
  rw [← Phi_strictMono.le_iff_le, Phi_probit h0 (hpq.trans_lt h1),
    Phi_probit (h0.trans_le hpq) h1]
  exact hpq

/-- The inverse `probit` is continuous at each point of `(0, 1)`: for `ε > 0` the values
between `Φ (Φ⁻¹ p - ε)` and `Φ (Φ⁻¹ p + ε)` go to the `ε`-neighbourhood of `Φ⁻¹ p`. -/
private theorem continuousAt_probit {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    ContinuousAt probit p := by
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hl : Phi (probit p - ε) < p := by
    conv_rhs => rw [← Phi_probit h0 h1]
    exact Phi_strictMono (by linarith)
  have hr : p < Phi (probit p + ε) := by
    conv_lhs => rw [← Phi_probit h0 h1]
    exact Phi_strictMono (by linarith)
  filter_upwards [Ioo_mem_nhds h0 h1, Ioo_mem_nhds hl hr] with q hq hq'
  rw [← Phi_probit hq.1 hq.2] at hq'
  have h2 := Phi_strictMono.lt_iff_lt.1 hq'.1
  have h3 := Phi_strictMono.lt_iff_lt.1 hq'.2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem hasDerivAt_probit {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    HasDerivAt probit (phi (probit p))⁻¹ p := by
  refine HasDerivAt.of_local_left_inverse (continuousAt_probit h0 h1)
    (hasDerivAt_Phi (probit p)) (phi_pos _).ne' ?_
  filter_upwards [Ioo_mem_nhds h0 h1] with q hq
  exact Phi_probit hq.1 hq.2

theorem continuousOn_probit : ContinuousOn probit (Ioo 0 1) := by
  exact fun p hp => (hasDerivAt_probit hp.1 hp.2).continuousAt.continuousWithinAt

/-- The derivative of `p ↦ Φ (Φ⁻¹ p + a)` is `φ (u + a) / φ u = exp (-a u - a² / 2)`,
with `u = Φ⁻¹ p`. -/
private theorem hasDerivAt_Phi_probit_add (a : ℝ) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    HasDerivAt (fun p => Phi (probit p + a)) (Real.exp (-a * probit p - a ^ 2 / 2)) p := by
  have h := (hasDerivAt_Phi (probit p + a)).comp p ((hasDerivAt_probit h0 h1).add_const a)
  refine h.congr_deriv ?_
  rw [← div_eq_mul_inv, div_eq_iff (phi_pos _).ne', phi_eq, phi_eq, mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- For `a ≥ 0` the map `p ↦ Φ (Φ⁻¹ p + a)` is concave on `(0, 1)`. -/
theorem concaveOn_Phi_probit_add {a : ℝ} (ha : 0 ≤ a) :
    ConcaveOn ℝ (Ioo 0 1) (fun p => Phi (probit p + a)) := by
  have hd : ∀ p ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun p => Phi (probit p + a))
      (Real.exp (-a * probit p - a ^ 2 / 2)) p := fun p hp => hasDerivAt_Phi_probit_add a hp.1 hp.2
  refine AntitoneOn.concaveOn_of_deriv (convex_Ioo 0 1)
    (fun p hp => (hd p hp).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioo]
    exact fun p hp => (hd p hp).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    intro p hp q hq hpq
    rw [(hd p hp).deriv, (hd q hq).deriv, Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_left (probit_le_probit hp.1 hpq hq.2) ha
    linarith

/-- The tangent line of the concave map `p ↦ Φ (Φ⁻¹ p + a)` at `p₀` is above the map. -/
private theorem Phi_probit_add_le_tangent {a : ℝ} (ha : 0 ≤ a) {p₀ p : ℝ}
    (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1) :
    Phi (probit p + a) ≤
      Phi (probit p₀ + a) + Real.exp (-a * probit p₀ - a ^ 2 / 2) * (p - p₀) := by
  have hc := concaveOn_Phi_probit_add ha
  have hd := hasDerivAt_Phi_probit_add a hp₀.1 hp₀.2
  rcases lt_trichotomy p₀ p with hlt | rfl | hlt
  · have h := hc.slope_le_of_hasDerivAt hp₀ hp hlt hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hlt)] at h
    linarith
  · simp
  · have h := hc.le_slope_of_hasDerivAt hp hp₀ hlt hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hlt)] at h
    linarith

section ProbitMean

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The probit mean `Φ⁻¹ (∫ Φ (h x) dμ)`. -/
noncomputable def probitMean (μ : Measure Ω) (h : Ω → ℝ) : ℝ := probit (∫ x, Phi (h x) ∂μ)

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem integrable_Phi {h : Ω → ℝ} (hh : Measurable h) : Integrable (fun x => Phi (h x)) μ := by
  refine Integrable.of_bound (continuous_Phi.measurable.comp hh).aestronglyMeasurable 1
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Phi_pos _).le]
  exact (Phi_lt_one _).le

theorem integral_Phi_pos {h : Ω → ℝ} (hh : Measurable h) : 0 < ∫ x, Phi (h x) ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (Phi_pos _).le) (integrable_Phi hh)]
  have hs : Function.support (fun x => Phi (h x)) = univ :=
    eq_univ_of_forall fun x => (Phi_pos _).ne'
  rw [hs, measure_univ]
  exact one_pos

theorem integral_Phi_lt_one {h : Ω → ℝ} (hh : Measurable h) : ∫ x, Phi (h x) ∂μ < 1 := by
  -- `1 - Φ (h x) = Φ (-h x)`, and the integral of the right side is positive
  have h1 := integral_Phi_pos (μ := μ) hh.neg
  have h2 : ∫ x, Phi ((-h) x) ∂μ = 1 - ∫ x, Phi (h x) ∂μ := by
    simp only [Pi.neg_apply, Phi_neg]
    rw [integral_sub (integrable_const 1) (integrable_Phi hh)]
    simp
  linarith

theorem Phi_probitMean {h : Ω → ℝ} (hh : Measurable h) :
    Phi (probitMean μ h) = ∫ x, Phi (h x) ∂μ := by
  exact Phi_probit (integral_Phi_pos hh) (integral_Phi_lt_one hh)

theorem probitMean_const (a : ℝ) : probitMean μ (fun _ => a) = a := by
  simp [probitMean]

theorem probitMean_mono {h h' : Ω → ℝ} (hh : Measurable h) (hh' : Measurable h')
    (hle : ∀ x, h x ≤ h' x) : probitMean μ h ≤ probitMean μ h' := by
  refine probit_le_probit (integral_Phi_pos hh) ?_ (integral_Phi_lt_one hh')
  exact integral_mono (integrable_Phi hh) (integrable_Phi hh')
    fun x => Phi_strictMono.monotone (hle x)

/-- The probit mean is 1-Lipschitz under shifts. -/
theorem probitMean_add_le {h : Ω → ℝ} (hh : Measurable h) {a : ℝ} (ha : 0 ≤ a) :
    probitMean μ (fun x => h x + a) ≤ probitMean μ h + a := by
  have hh' : Measurable fun x => h x + a := hh.add_const a
  rw [← Phi_strictMono.le_iff_le, Phi_probitMean hh']
  have hp₀ : (∫ x, Phi (h x) ∂μ) ∈ Ioo (0 : ℝ) 1 := ⟨integral_Phi_pos hh, integral_Phi_lt_one hh⟩
  have hi := integrable_Phi (μ := μ) hh
  set p₀ := ∫ x, Phi (h x) ∂μ with hp₀_def
  set m := Real.exp (-a * probit p₀ - a ^ 2 / 2)
  have hi2 : Integrable (fun x => m * (Phi (h x) - p₀)) μ :=
    (hi.sub (integrable_const p₀)).const_mul m
  -- integrate the tangent line inequality at `p₀`
  calc ∫ x, Phi (h x + a) ∂μ
      ≤ ∫ x, (Phi (probit p₀ + a) + m * (Phi (h x) - p₀)) ∂μ := by
        refine integral_mono (integrable_Phi hh') ((integrable_const _).add hi2) fun x => ?_
        have h1 := Phi_probit_add_le_tangent ha hp₀ ⟨Phi_pos (h x), Phi_lt_one (h x)⟩
        rwa [probit_Phi] at h1
    _ = Phi (probit p₀ + a) := by
        rw [integral_add (integrable_const _) hi2, integral_const_mul,
          integral_sub hi (integrable_const p₀), ← hp₀_def]
        simp

theorem probitMean_le_add {h h' : Ω → ℝ} (hh : Measurable h) (hh' : Measurable h') {a : ℝ}
    (ha : 0 ≤ a) (hle : ∀ x, h' x ≤ h x + a) : probitMean μ h' ≤ probitMean μ h + a := by
  exact (probitMean_mono hh' (hh.add_const a) hle).trans (probitMean_add_le hh ha)

end ProbitMean

end DPLean
