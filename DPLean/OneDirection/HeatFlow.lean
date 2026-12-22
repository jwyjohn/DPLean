import DPLean.OneDirection.Probit

/-!
# The Gaussian heat flow in the probit scale

For a Lipschitz function `h : ℝ → ℝ` put
`flow h t x = Φ⁻¹ (∫ Φ (h (x + √t g)) dγ(g))`, where `γ = N(0, 1)`.
This file proves the regularity of the flow and its equation
`∂ₜ U = (∂ₓₓ U - U (∂ₓ U)²) / 2` for `t > 0`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

/-! ### The heat equation for Gaussian averages of a bounded function -/

/-- The Gaussian average of `f` at scale `√t` around `x`. -/
noncomputable def heatAvg (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ g, f (x + √t * g) ∂(gaussianReal 0 1)

/-- The measure on `ℝ` with density `w` with respect to the Lebesgue measure. -/
private noncomputable def wMeas (w : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun y => ENNReal.ofReal (w y))

private lemma integral_wMeas {w : ℝ → ℝ} (hw : Measurable w) (hw0 : ∀ y, 0 ≤ w y) (g : ℝ → ℝ) :
    ∫ y, g y ∂(wMeas w) = ∫ y, w y * g y := by
  rw [wMeas, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  simp [ENNReal.toReal_ofReal (hw0 _)]

private lemma integrable_wMeas {w : ℝ → ℝ} (hw : Measurable w) (hw0 : ∀ y, 0 ≤ w y)
    {g : ℝ → ℝ} (h : Integrable (fun y => w y * g y)) : Integrable g (wMeas w) := by
  rw [wMeas, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
  simpa [ENNReal.toReal_ofReal (hw0 _)] using h

/-- The Gaussian average as an integral against the heat kernel. -/
theorem heatAvg_eq (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) (hf : Measurable f) :
    heatAvg f t x = (√(2 * Real.pi * t))⁻¹ * ∫ y, f y * Real.exp (-(y - x) ^ 2 / (2 * t)) := by
  have hv : t.toNNReal ≠ 0 := by simpa using ht
  have hmap : (gaussianReal 0 1).map (fun g => x + √t * g) = gaussianReal x t.toNNReal := by
    have h1 : (fun g : ℝ => x + √t * g) = (fun g => x + g) ∘ (fun g => √t * g) := rfl
    rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    congr 1
    · simp
    · ext; simp [Real.sq_sqrt ht.le, ht.le]
  have h2 : heatAvg f t x = ∫ y, f y ∂(gaussianReal x t.toNNReal) := by
    rw [← hmap, integral_map (by fun_prop) hf.aestronglyMeasurable]; rfl
  rw [h2, integral_gaussianReal_eq_integral_smul hv, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [gaussianPDFReal, Real.coe_toNNReal _ ht.le, smul_eq_mul]
  ring

private lemma integrable_mul_exp_sq {f : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y)
    (hf1 : ∀ y, f y ≤ 1) (x : ℝ) {s : ℝ} (hs : s < 0) :
    Integrable (fun y => f y * Real.exp (s * (y - x) ^ 2)) := by
  have h1 : Integrable (fun y : ℝ => Real.exp (s * (y - x) ^ 2)) := by
    have := (integrable_exp_neg_mul_sq (neg_pos.2 hs)).comp_sub_right x
    simpa using this
  refine h1.mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hf0 y) (Real.exp_pos _).le)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (hf1 y)

/-- The Gaussian average has two derivatives in space and one in time, and the heat equation
`F_t = F_xx / 2` holds. -/
theorem heatAvg_heat_equation {f : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y)
    (hf1 : ∀ y, f y ≤ 1) {t : ℝ} (ht : 0 < t) :
    ∃ F1 F2 : ℝ → ℝ, (∀ x, HasDerivAt (heatAvg f t) (F1 x) x) ∧
      (∀ x, HasDerivAt F1 (F2 x) x) ∧
      ∀ x, HasDerivAt (fun τ => heatAvg f τ x) (F2 x / 2) t := by
  -- the moments `m n z = ∫ f(y) exp(-y²/(2t)) yⁿ exp(z y) dy`
  set w : ℝ → ℝ := fun y => f y * Real.exp (-y ^ 2 / (2 * t)) with hwdef
  have hw : Measurable w := by fun_prop
  have hw0 : ∀ y, 0 ≤ w y := fun y => mul_nonneg (hf0 y) (Real.exp_pos _).le
  -- completion of the square
  have hsq : ∀ x y : ℝ, w y * Real.exp (x / t * y) =
      Real.exp (x ^ 2 / (2 * t)) * (f y * Real.exp (-1 / (2 * t) * (y - x) ^ 2)) := by
    intro x y
    have : Real.exp (-y ^ 2 / (2 * t)) * Real.exp (x / t * y) =
        Real.exp (x ^ 2 / (2 * t)) * Real.exp (-1 / (2 * t) * (y - x) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
    simp only [hwdef]
    linear_combination f y * this
  have hs0 : -1 / (2 * t) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hint : ∀ z : ℝ, z ∈ interior (integrableExpSet (fun y : ℝ => y) (wMeas w)) := by
    have : integrableExpSet (fun y : ℝ => y) (wMeas w) = univ := by
      refine eq_univ_of_forall fun z => integrable_wMeas hw hw0 ?_
      have h := (integrable_mul_exp_sq hf hf0 hf1 (z * t) hs0).const_mul
        (Real.exp ((z * t) ^ 2 / (2 * t)))
      refine h.congr (Eventually.of_forall fun y => ?_)
      have := hsq (z * t) y
      rw [mul_div_assoc, div_self ht.ne', mul_one] at this
      exact this.symm
    intro z; rw [this]; simp
  set m : ℕ → ℝ → ℝ := fun n z => ∫ y, y ^ n * Real.exp (z * y) ∂(wMeas w) with hmdef
  have hm : ∀ n z, HasDerivAt (m n) (m (n + 1) z) z := fun n z =>
    hasDerivAt_integral_pow_mul_exp_real (hint z) n
  have hmi : ∀ n z, Integrable (fun y : ℝ => y ^ n * Real.exp (z * y)) (wMeas w) := fun n z =>
    integrable_pow_mul_exp_of_mem_interior_integrableExpSet (hint z) n
  set k : ℝ := (√(2 * Real.pi * t))⁻¹ with hk
  -- the Gaussian average in terms of `m 0`
  have hF : ∀ x, heatAvg f t x = k * (Real.exp (-x ^ 2 / (2 * t)) * m 0 (x / t)) := by
    intro x
    rw [heatAvg_eq f ht x hf, hmdef]
    simp only [pow_zero, one_mul]
    rw [integral_wMeas hw hw0]
    simp_rw [hsq x]
    rw [integral_const_mul, ← mul_assoc (Real.exp _), ← Real.exp_add]
    have : -x ^ 2 / (2 * t) + x ^ 2 / (2 * t) = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    congr 2; ring
  have hE : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2 / (2 * t)))
      (Real.exp (-x ^ 2 / (2 * t)) * (-x / t)) x := by
    intro x
    have h := (((hasDerivAt_pow 2 x).neg).div_const (2 * t)).exp
    convert! h using 1
    simp; field_simp
  have hmx : ∀ n x, HasDerivAt (fun x => m n (x / t)) (m (n + 1) (x / t) * (1 / t)) x :=
    fun n x => HasDerivAt.comp (h₂ := m n) x (hm n (x / t)) ((hasDerivAt_id x).div_const t)
  refine ⟨fun x => k * (Real.exp (-x ^ 2 / (2 * t)) *
      (m 1 (x / t) * (1 / t) - x / t * m 0 (x / t))),
    fun x => k * (Real.exp (-x ^ 2 / (2 * t)) * ((m 2 (x / t) - 2 * x * m 1 (x / t)
      + x ^ 2 * m 0 (x / t)) / t ^ 2 - m 0 (x / t) / t)), ?_, ?_, ?_⟩
  · intro x
    have h := ((hE x).mul (hmx 0 x)).const_mul k
    rw [funext hF]
    convert! h using 1
    ring
  · intro x
    have h := ((hE x).mul (((hmx 1 x).mul_const (1 / t)).sub
      (((hasDerivAt_id x).div_const t).mul (hmx 0 x)))).const_mul k
    convert! h using 1
    simp only [Pi.sub_apply, Pi.mul_apply, id_eq]
    field_simp
    ring
  · intro x
    -- the time derivative: `S s = ∫ f(y) exp(s (y-x)²) dy` at `s = -1/(2t)`
    have hintS : -1 / (2 * t) ∈
        interior (integrableExpSet (fun y : ℝ => (y - x) ^ 2) (wMeas f)) := by
      refine mem_interior.2 ⟨Iio 0, fun s hs => ?_, isOpen_Iio, hs0⟩
      exact integrable_wMeas hf hf0 (integrable_mul_exp_sq hf hf0 hf1 x hs)
    have hS := hasDerivAt_integral_pow_mul_exp_real hintS 0
    set S : ℝ → ℝ := fun s => ∫ y, ((y - x) ^ 2) ^ 0 * Real.exp (s * (y - x) ^ 2) ∂(wMeas f)
      with hSdef
    set S1 : ℝ := ∫ y, ((y - x) ^ 2) ^ (0 + 1) * Real.exp (-1 / (2 * t) * (y - x) ^ 2) ∂(wMeas f)
      with hS1def
    have hS1 : S1 = Real.exp (-x ^ 2 / (2 * t)) *
        (m 2 (x / t) - 2 * x * m 1 (x / t) + x ^ 2 * m 0 (x / t)) := by
      have e1 : m 2 (x / t) - 2 * x * m 1 (x / t) + x ^ 2 * m 0 (x / t) =
          ∫ y, (y - x) ^ 2 * Real.exp (x / t * y) ∂(wMeas w) := by
        simp only [hmdef]
        have i2 := hmi 2 (x / t)
        have i1 := (hmi 1 (x / t)).const_mul (2 * x)
        have i0 := (hmi 0 (x / t)).const_mul (x ^ 2)
        have i21 : Integrable (fun y : ℝ => y ^ 2 * Real.exp (x / t * y) -
          2 * x * (y ^ 1 * Real.exp (x / t * y))) (wMeas w) := i2.sub i1
        rw [← integral_const_mul, ← integral_const_mul, ← integral_sub i2 i1,
          ← integral_add i21 i0]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only
        ring
      rw [e1, hS1def, integral_wMeas hf hf0, integral_wMeas hw hw0, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have h3 : Real.exp (-x ^ 2 / (2 * t)) * Real.exp (x ^ 2 / (2 * t)) = 1 := by
        rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
      simp only [zero_add, pow_one]
      linear_combination (-Real.exp (-x ^ 2 / (2 * t)) * (y - x) ^ 2) * hsq x y -
        (y - x) ^ 2 * f y * Real.exp (-1 / (2 * t) * (y - x) ^ 2) * h3
    -- the Gaussian average in terms of `S`
    have hFS : ∀ τ : ℝ, 0 < τ →
        heatAvg f τ x = (√(2 * Real.pi * τ))⁻¹ * S (-1 / (2 * τ)) := by
      intro τ hτ
      rw [heatAvg_eq f hτ x hf, hSdef]
      simp only
      rw [integral_wMeas hf hf0]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [pow_zero, one_mul]
      congr 2; ring
    have hpos : 0 < 2 * Real.pi * t := by positivity
    have hk0 : k ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hpos).ne'
    have hS0 : S (-1 / (2 * t)) = Real.exp (-x ^ 2 / (2 * t)) * m 0 (x / t) :=
      mul_left_cancel₀ hk0 ((hFS t ht).symm.trans (hF x))
    have hks : HasDerivAt (fun τ : ℝ => (√(2 * Real.pi * τ))⁻¹) (-k / (2 * t)) t := by
      have h := ((((hasDerivAt_id t).const_mul (2 * Real.pi)).sqrt hpos.ne').inv
        (Real.sqrt_pos.2 hpos).ne')
      convert! h using 1
      simp only [id_eq, hk, Real.sq_sqrt hpos.le]
      have := (Real.sqrt_pos.2 hpos).ne'
      field_simp
    have hin : HasDerivAt (fun τ : ℝ => -1 / (2 * τ)) (1 / (2 * t ^ 2)) t := by
      have h := (((hasDerivAt_id t).const_mul 2).inv (by simpa using ht.ne')).const_mul (-1)
      convert! h using 1
      simp; field_simp
    have hcomp : HasDerivAt (fun τ => S (-1 / (2 * τ))) (S1 * (1 / (2 * t ^ 2))) t :=
      HasDerivAt.comp (h₂ := S) t hS hin
    have h := hks.mul hcomp
    have hev : (fun τ => heatAvg f τ x) =ᶠ[𝓝 t]
        ((fun τ : ℝ => (√(2 * Real.pi * τ))⁻¹) * fun τ => S (-1 / (2 * τ))) := by
      filter_upwards [lt_mem_nhds ht] with τ hτ using hFS τ hτ
    refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [hS0, hS1, ← hk]
    field_simp
    ring
/-! ### The flow -/

/-- The heat flow of `h` in the probit scale. -/
noncomputable def flow (h : ℝ → ℝ) (t x : ℝ) : ℝ :=
  probitMean (gaussianReal 0 1) (fun g => h (x + √t * g))

theorem flow_zero (h : ℝ → ℝ) (x : ℝ) : flow h 0 x = h x := by
  simp [flow, probitMean_const]

theorem flow_one_zero (h : ℝ → ℝ) : flow h 1 0 = probitMean (gaussianReal 0 1) h := by
  simp [flow]

variable {h : ℝ → ℝ} {Λ : ℝ≥0}

/-- `Phi (flow h t x)` is the Gaussian average of `Phi ∘ h`. -/
private lemma Phi_flow (hh : Measurable h) (t x : ℝ) :
    Phi (flow h t x) = heatAvg (fun y => Phi (h y)) t x :=
  Phi_probitMean (hh.comp (by fun_prop))

private lemma heatAvg_mem (hh : Measurable h) (t x : ℝ) :
    heatAvg (fun y => Phi (h y)) t x ∈ Ioo (0 : ℝ) 1 := by
  rw [← Phi_flow hh]; exact ⟨Phi_pos _, Phi_lt_one _⟩

/-- The derivatives of the flow for `t > 0`, by the chain rule from the heat equation. -/
private lemma flow_derivs (hh : Measurable h) {t : ℝ} (ht : 0 < t) :
    ∃ U1 U2 : ℝ → ℝ, (∀ x, HasDerivAt (flow h t) (U1 x) x) ∧
      (∀ x, HasDerivAt U1 (U2 x) x) ∧
      ∀ x, HasDerivAt (fun τ => flow h τ x) ((U2 x - flow h t x * U1 x ^ 2) / 2) t := by
  obtain ⟨F1, F2, h1, h2, h3⟩ := heatAvg_heat_equation
    (continuous_Phi.measurable.comp hh) (fun y => (Phi_pos (h y)).le)
    (fun y => (Phi_lt_one (h y)).le) ht
  have hU : ∀ x, HasDerivAt (flow h t) ((phi (flow h t x))⁻¹ * F1 x) x := fun x =>
    HasDerivAt.comp (h₂ := probit) x
      (hasDerivAt_probit (heatAvg_mem hh t x).1 (heatAvg_mem hh t x).2) (h1 x)
  have hne : ∀ x, phi (flow h t x) ≠ 0 := fun x => (phi_pos _).ne'
  refine ⟨fun x => (phi (flow h t x))⁻¹ * F1 x,
    fun x => flow h t x * ((phi (flow h t x))⁻¹ * F1 x) ^ 2 + (phi (flow h t x))⁻¹ * F2 x,
    hU, fun x => ?_, fun x => ?_⟩
  · have hp : HasDerivAt (fun x => phi (flow h t x))
        (-flow h t x * phi (flow h t x) * ((phi (flow h t x))⁻¹ * F1 x)) x :=
      HasDerivAt.comp (h₂ := phi) x (hasDerivAt_phi _) (hU x)
    refine ((hp.fun_inv (hne x)).fun_mul (h2 x)).congr_deriv ?_
    have := hne x
    field_simp
  · have ht' : HasDerivAt (fun τ => flow h τ x) ((phi (flow h t x))⁻¹ * (F2 x / 2)) t :=
      HasDerivAt.comp (h₂ := probit) t
        (hasDerivAt_probit (heatAvg_mem hh t x).1 (heatAvg_mem hh t x).2) (h3 x)
    refine ht'.congr_deriv ?_
    ring

/-- The flow is jointly continuous. (For `t < 0` we have `√t = 0`.) -/
theorem continuous_flow (hh : LipschitzWith Λ h) :
    Continuous (fun p : ℝ × ℝ => flow h p.1 p.2) := by
  have hc := hh.continuous
  have hF : Continuous (fun p : ℝ × ℝ => heatAvg (fun y => Phi (h y)) p.1 p.2) := by
    refine continuous_of_dominated (bound := fun _ => 1) (fun p => ?_) (fun p => ?_)
      (integrable_const _) ?_
    · exact (continuous_Phi.comp (hc.comp (by fun_prop))).aestronglyMeasurable
    · refine Eventually.of_forall fun g => ?_
      rw [Real.norm_of_nonneg (Phi_pos _).le]
      exact (Phi_lt_one _).le
    · exact Eventually.of_forall fun g => continuous_Phi.comp (hc.comp (by fun_prop))
  exact continuousOn_probit.comp_continuous hF fun p => heatAvg_mem hc.measurable p.1 p.2

/-- The flow keeps the Lipschitz constant. -/
theorem lipschitzWith_flow (hh : LipschitzWith Λ h) (t : ℝ) : LipschitzWith Λ (flow h t) := by
  have hm : ∀ x, Measurable (fun g => h (x + √t * g)) := fun x =>
    hh.continuous.measurable.comp (by fun_prop)
  refine LipschitzWith.of_le_add_mul Λ fun x y => ?_
  refine probitMean_le_add (hm y) (hm x) (by positivity) fun g => ?_
  have h1 := hh.dist_le_mul (x + √t * g) (y + √t * g)
  rw [dist_add_right, Real.dist_eq] at h1
  linarith [le_abs_self (h (x + √t * g) - h (y + √t * g))]

theorem differentiable_flow (hh : LipschitzWith Λ h) {t : ℝ} (ht : 0 < t) :
    Differentiable ℝ (flow h t) := by
  obtain ⟨U1, U2, h1, -, -⟩ := flow_derivs hh.continuous.measurable ht
  exact fun x => (h1 x).differentiableAt

theorem abs_deriv_flow_le (hh : LipschitzWith Λ h) (t x : ℝ) : |deriv (flow h t) x| ≤ Λ := by
  simpa using norm_deriv_le_of_lipschitz (x₀ := x) (lipschitzWith_flow hh t)

theorem differentiable_deriv_flow (hh : LipschitzWith Λ h) {t : ℝ} (ht : 0 < t) :
    Differentiable ℝ (deriv (flow h t)) := by
  obtain ⟨U1, U2, h1, h2, -⟩ := flow_derivs hh.continuous.measurable ht
  rw [funext fun x => (h1 x).deriv]
  exact fun x => (h2 x).differentiableAt

/-- The equation of the flow. -/
theorem hasDerivAt_flow_time (hh : LipschitzWith Λ h) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun τ => flow h τ x)
      ((deriv (deriv (flow h t)) x - flow h t x * (deriv (flow h t) x) ^ 2) / 2) t := by
  obtain ⟨U1, U2, h1, h2, h3⟩ := flow_derivs hh.continuous.measurable ht
  rw [funext fun x => (h1 x).deriv, (h2 x).deriv]
  exact h3 x

end DPLean
