import DPLean.OneDirection.Probit

/-!
# One-dimensional comparison

A law `ν` on the line with `∫ eˢ dν = 1` is the law of a log-likelihood ratio under the
null hypothesis. If the probit of the CDF of `ν` is concave, then `ν` is the law of a
convex increasing function of one standard Gaussian. Then, for `c ≥ 1`, the call price
`∫ (eˢ - c)₊ dν` is at least the reversed quantity `∫ (1 - c eˢ)₊ dν`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

/-! ### The two payoff functions -/

/-- The payoff `(eˢ - c)₊ - (1 - c eˢ)₊`. -/
noncomputable def payA (c s : ℝ) : ℝ :=
  max (Real.exp s - c) 0 - max (1 - c * Real.exp s) 0

/-- The payoff `payA` minus the martingale part `eˢ - 1`. -/
noncomputable def payB (c s : ℝ) : ℝ := payA c s - (Real.exp s - 1)

/-- Reflection rule for `payA`. -/
lemma payA_neg (c u : ℝ) : payA c (-u) = -(Real.exp (-u) * payA c u) := by
  have h1 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  have hp : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
  unfold payA
  rw [mul_sub, mul_max_of_nonneg _ _ hp, mul_max_of_nonneg _ _ hp]
  have e1 : Real.exp (-u) * (Real.exp u - c) = 1 - c * Real.exp (-u) := by
    rw [mul_sub, h1]; ring
  have e2 : Real.exp (-u) * (1 - c * Real.exp u) = Real.exp (-u) - c := by
    linear_combination (-c) * h1
  rw [e1, e2, mul_zero]
  ring

/-- Reflection rule for `payB`. -/
lemma payB_neg (c u : ℝ) : payB c (-u) = -(Real.exp (-u) * payB c u) := by
  have h1 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  unfold payB
  rw [payA_neg]
  linear_combination (-1 : ℝ) * h1

lemma payA_mono {c : ℝ} (hc : 0 ≤ c) : Monotone (payA c) := by
  intro s t hst
  have h : Real.exp s ≤ Real.exp t := Real.exp_le_exp.2 hst
  unfold payA
  gcongr

/-- `payA` is zero between `-log c` and `log c`. -/
lemma payA_eq_zero {c s : ℝ} (hc : 1 ≤ c) (h1 : -Real.log c ≤ s) (h2 : s ≤ Real.log c) :
    payA c s = 0 := by
  have hc0 : 0 < c := by linarith
  have e1 : Real.exp s ≤ c := by
    rw [← Real.exp_log hc0]; exact Real.exp_le_exp.2 h2
  have e2 : c⁻¹ ≤ Real.exp s := by
    rw [← Real.exp_log hc0, ← Real.exp_neg]; exact Real.exp_le_exp.2 h1
  have e3 : 1 ≤ c * Real.exp s := by
    calc (1 : ℝ) = c * c⁻¹ := by field_simp
      _ ≤ c * Real.exp s := by gcongr
  unfold payA
  rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_zero]

lemma payA_of_ge {c s : ℝ} (hc : 1 ≤ c) (h : Real.log c ≤ s) :
    payA c s = Real.exp s - c := by
  have hc0 : 0 < c := by linarith
  have e1 : c ≤ Real.exp s := by
    calc c = Real.exp (Real.log c) := (Real.exp_log hc0).symm
      _ ≤ _ := Real.exp_le_exp.2 h
  unfold payA
  rw [max_eq_left (by linarith), max_eq_right (by nlinarith), sub_zero]

lemma payA_of_le {c s : ℝ} (hc : 1 ≤ c) (h : s ≤ -Real.log c) :
    payA c s = c * Real.exp s - 1 := by
  have hc0 : 0 < c := by linarith
  have e1 : Real.exp s ≤ c⁻¹ := by
    calc Real.exp s ≤ Real.exp (-Real.log c) := Real.exp_le_exp.2 h
      _ = c⁻¹ := by rw [Real.exp_neg, Real.exp_log hc0]
  have e2 : c * Real.exp s ≤ 1 := by
    calc c * Real.exp s ≤ c * c⁻¹ := by gcongr
      _ = 1 := by field_simp
  have e3 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
  unfold payA
  rw [max_eq_right (by linarith), max_eq_left (by linarith)]
  ring

/-- The position of `t` relative to `s` that the tangent line construction gives. -/
def Between (ε s t : ℝ) : Prop :=
  (ε ≤ t ∧ t ≤ s) ∨ (t ≤ s ∧ s ≤ -ε) ∨ (-ε ≤ s ∧ s ≤ t ∧ t ≤ ε)

lemma payA_le_of_between {c s t : ℝ} (hc : 1 ≤ c) (h : Between (Real.log c) s t) :
    payA c t ≤ payA c s := by
  rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h1, h2, h3⟩
  · exact payA_mono (by linarith) h
  · exact payA_mono (by linarith) h
  · rw [payA_eq_zero hc h1 (h2.trans h3), payA_eq_zero hc (h1.trans h2) h3]

lemma payB_le_of_between {c s t : ℝ} (hc : 1 ≤ c) (h : Between (Real.log c) s t) :
    payB c t ≤ payB c s := by
  unfold payB
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rw [payA_of_ge hc h1, payA_of_ge hc (h1.trans h2)]; linarith
  · rw [payA_of_le hc h2, payA_of_le hc (h1.trans h2)]
    have := Real.exp_le_exp.2 h1
    nlinarith
  · rw [payA_eq_zero hc h1 (h2.trans h3), payA_eq_zero hc (h1.trans h2) h3]
    have := Real.exp_le_exp.2 h2
    linarith

lemma payB_nonneg {c u : ℝ} (hc : 1 ≤ c) (hu : u ≤ 0) : 0 ≤ payB c u := by
  have hl : 0 ≤ Real.log c := Real.log_nonneg hc
  have h1 : Real.exp u ≤ 1 := Real.exp_le_one_iff.2 hu
  unfold payB
  rcases le_total u (-Real.log c) with h | h
  · rw [payA_of_le hc h]; nlinarith [Real.exp_pos u]
  · rw [payA_eq_zero hc h (hu.trans hl)]; linarith

lemma payB_nonpos {c u : ℝ} (hc : 1 ≤ c) (hu : 0 ≤ u) : payB c u ≤ 0 := by
  have h := payB_nonneg hc (neg_nonpos.2 hu)
  rw [payB_neg] at h
  have := Real.exp_pos (-u)
  by_contra hcon
  push Not at hcon
  nlinarith [mul_pos this hcon]

lemma measurable_payA (c : ℝ) : Measurable (payA c) := by unfold payA; fun_prop

lemma measurable_payB (c : ℝ) : Measurable (payB c) := by
  unfold payB; have := measurable_payA c; fun_prop

section Integrable

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}

lemma integrable_call (hf : Integrable (fun x => Real.exp (f x)) μ) (c : ℝ) :
    Integrable (fun x => max (Real.exp (f x) - c) 0) μ :=
  (hf.sub (integrable_const c)).pos_part

lemma integrable_put (hf : Integrable (fun x => Real.exp (f x)) μ) (c : ℝ) :
    Integrable (fun x => max (1 - c * Real.exp (f x)) 0) μ :=
  ((integrable_const (1 : ℝ)).sub (hf.const_mul c)).pos_part

lemma integrable_payA (hf : Integrable (fun x => Real.exp (f x)) μ) (c : ℝ) :
    Integrable (fun x => payA c (f x)) μ :=
  (integrable_call hf c).sub (integrable_put hf c)

lemma integrable_payB (hf : Integrable (fun x => Real.exp (f x)) μ) (c : ℝ) :
    Integrable (fun x => payB c (f x)) μ :=
  (integrable_payA hf c).sub (hf.sub (integrable_const 1))

end Integrable

/-! ### Gaussian computations -/

lemma integrable_exp_affine (a m : ℝ) :
    Integrable (fun x => Real.exp (a * x + m)) (gaussianReal 0 1) := by
  simp_rw [Real.exp_add]
  exact (integrable_exp_mul_gaussianReal a).mul_const _

lemma integral_gaussian_eq (f : ℝ → ℝ) :
    ∫ x, f x ∂(gaussianReal 0 1) = ∫ x, phi x * f x := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]; rfl

lemma integrable_gaussian_iff (f : ℝ → ℝ) :
    Integrable f (gaussianReal 0 1) ↔ Integrable (fun x => phi x * f x) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp [phi]

/-- The reflection `x ↦ -2 m / a - x` sends `u = a x + m` to `-u` and changes the density by the
factor `exp (κ u)` with `κ = -2 m / a²`. -/
lemma phi_reflect {a : ℝ} (ha : 0 < a) (m x : ℝ) :
    phi (-2 * m / a - x) = phi x * Real.exp (-2 * m / a ^ 2 * (a * x + m)) := by
  rw [phi_eq, phi_eq, mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- If `J (-u) = - e^{-u} J u` and `e^{(κ - 1) u} J u ≤ J u`, then the mean of `J (a G + m)` is
nonnegative. -/
lemma integral_affine_nonneg {J : ℝ → ℝ} (hJ : ∀ u, J (-u) = -(Real.exp (-u) * J u))
    {a : ℝ} (ha : 0 < a) (m : ℝ)
    (hle : ∀ u, Real.exp ((-2 * m / a ^ 2 - 1) * u) * J u ≤ J u)
    (hint : Integrable (fun x => J (a * x + m)) (gaussianReal 0 1)) :
    0 ≤ ∫ x, J (a * x + m) ∂(gaussianReal 0 1) := by
  rw [integral_gaussian_eq]
  rw [integrable_gaussian_iff] at hint
  set g : ℝ → ℝ := fun x => phi x * J (a * x + m) with hg
  have hrefl : ∀ x, g (-2 * m / a - x) =
      -(phi x * (Real.exp ((-2 * m / a ^ 2 - 1) * (a * x + m)) * J (a * x + m))) := by
    intro x
    have e1 : a * (-2 * m / a - x) + m = -(a * x + m) := by field_simp; ring
    have e2 : Real.exp ((-2 * m / a ^ 2 - 1) * (a * x + m)) =
        Real.exp (-2 * m / a ^ 2 * (a * x + m)) * Real.exp (-(a * x + m)) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [hg]
    rw [e1, hJ, phi_reflect ha, e2]
    ring
  have h1 : ∫ x, g (-2 * m / a - x) = ∫ x, g x := integral_sub_left_eq_self g volume _
  have h2 : Integrable (fun x => g (-2 * m / a - x)) := hint.comp_sub_left _
  have h3 : ∫ x, -g (-2 * m / a - x) ≤ ∫ x, g x := by
    refine integral_mono h2.neg hint fun x => ?_
    simp only [hrefl, neg_neg]
    exact mul_le_mul_of_nonneg_left (hle _) (phi_pos x).le
  rw [integral_neg, h1] at h3
  linarith

/-- For every affine function of a standard Gaussian, one of the two payoffs has a nonnegative
mean. -/
lemma affine_dichotomy {a : ℝ} (ha : 0 < a) (m : ℝ) {c : ℝ} (hc : 1 ≤ c) :
    0 ≤ ∫ x, payA c (a * x + m) ∂(gaussianReal 0 1) ∨
      0 ≤ ∫ x, payB c (a * x + m) ∂(gaussianReal 0 1) := by
  rcases le_total (-(a ^ 2 / 2)) m with hm | hm
  · left
    have key : 0 ≤ ∫ x, payA c (a * x + -(a ^ 2 / 2)) ∂(gaussianReal 0 1) := by
      refine integral_affine_nonneg (payA_neg c) ha _ (fun u => le_of_eq ?_)
        (integrable_payA (integrable_exp_affine a _) c)
      have : -2 * -(a ^ 2 / 2) / a ^ 2 - 1 = 0 := by field_simp; ring
      rw [this]; simp
    refine key.trans (integral_mono (integrable_payA (integrable_exp_affine a _) c)
      (integrable_payA (integrable_exp_affine a _) c) fun x => ?_)
    exact payA_mono (by linarith) (by linarith)
  · right
    refine integral_affine_nonneg (payB_neg c) ha _ (fun u => ?_)
      (integrable_payB (integrable_exp_affine a _) c)
    have hκ : 0 ≤ -2 * m / a ^ 2 - 1 := by
      rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith
    rcases le_total u 0 with hu | hu
    · have h1 : Real.exp ((-2 * m / a ^ 2 - 1) * u) ≤ 1 :=
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hκ hu)
      exact mul_le_of_le_one_left (payB_nonneg hc hu) h1
    · have h1 : 1 ≤ Real.exp ((-2 * m / a ^ 2 - 1) * u) :=
        Real.one_le_exp (mul_nonneg hκ hu)
      nlinarith [payB_nonpos hc hu]

/-! ### The probit of the CDF -/

section Rho

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {ρ : ℝ → ℝ}

lemma rho_mono (hν : ∀ k, ν.real (Iic k) = Phi (ρ k)) : Monotone ρ := by
  intro x y hxy
  rw [← Phi_strictMono.le_iff_le, ← hν, ← hν]
  exact measureReal_mono (Iic_subset_Iic.2 hxy)

lemma rho_tendsto_atTop (hν : ∀ k, ν.real (Iic k) = Phi (ρ k)) :
    Tendsto ρ atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone (rho_mono hν) fun M => ?_
  have h1 : Tendsto (fun k => ν.real (Iic k)) atTop (𝓝 1) := by
    simp_rw [← cdf_eq_real]
    exact tendsto_cdf_atTop ν
  obtain ⟨k, hk⟩ := (h1.eventually (lt_mem_nhds (Phi_lt_one M))).exists
  rw [hν] at hk
  exact ⟨k, (Phi_strictMono.lt_iff_lt.1 hk).le⟩

lemma rho_tendsto_atBot (hν : ∀ k, ν.real (Iic k) = Phi (ρ k)) :
    Tendsto ρ atBot atBot := by
  refine tendsto_atBot_atBot_of_monotone (rho_mono hν) fun M => ?_
  have h1 : Tendsto (fun k => ν.real (Iic k)) atBot (𝓝 0) := by
    simp_rw [← cdf_eq_real]
    exact tendsto_cdf_atBot ν
  obtain ⟨k, hk⟩ := (h1.eventually (gt_mem_nhds (Phi_pos M))).exists
  rw [hν] at hk
  exact ⟨k, (Phi_strictMono.lt_iff_lt.1 hk).le⟩

lemma rho_strictMono (hρ : ConcaveOn ℝ univ ρ) (hν : ∀ k, ν.real (Iic k) = Phi (ρ k)) :
    StrictMono ρ := by
  refine (rho_mono hν).strictMono_of_injective ?_
  have key : ∀ x y, x < y → ρ x ≠ ρ y := by
    intro x y hxy heq
    obtain ⟨z, hz, hyz⟩ := (((rho_tendsto_atTop hν).eventually_gt_atTop (ρ y)).and
      (eventually_gt_atTop y)).exists
    have h := hρ.slope_anti_adjacent (mem_univ x) (mem_univ z) hxy hyz
    rw [heq, sub_self, zero_div] at h
    have : 0 < (ρ z - ρ y) / (z - y) := div_pos (by linarith) (by linarith)
    linarith
  intro x y h
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (key x y hxy)
  · exact hxy
  · exact absurd h.symm (key y x hxy)

/-- `ν` is the law of `ρ⁻¹ (G)`. -/
lemma exists_quantile (hρ : ConcaveOn ℝ univ ρ)
    (hν : ∀ k, ν.real (Iic k) = Phi (ρ k)) :
    ∃ F : ℝ → ℝ, Measurable F ∧ (∀ x, ρ (F x) = x) ∧ ν = (gaussianReal 0 1).map F := by
  have hcont : Continuous ρ := by
    rw [← continuousOn_univ]; exact hρ.continuousOn isOpen_univ
  have hsurj := hcont.surjective (rho_tendsto_atTop hν) (rho_tendsto_atBot hν)
  let e := (rho_strictMono hρ hν).orderIsoOfSurjective ρ hsurj
  have hmeas : Measurable e.symm := e.symm.monotone.measurable
  refine ⟨e.symm, hmeas, fun x => e.apply_symm_apply x, ?_⟩
  refine Measure.ext_of_Iic _ _ fun k => ?_
  rw [Measure.map_apply hmeas measurableSet_Iic]
  have hset : e.symm ⁻¹' (Iic k) = Iic (ρ k) := by
    ext x
    exact e.symm_apply_le
  rw [hset, ← measureReal_eq_measureReal_iff, hν]
  rfl

/-- The chord of `ρ⁻¹` through the points at heights `-ε` and `ε`. -/
lemma exists_line (hρ : ConcaveOn ℝ univ ρ) (hν : ∀ k, ν.real (Iic k) = Phi (ρ k))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a m : ℝ, 0 < a ∧ ∀ s, Between ε s (a * ρ s + m) := by
  have hmono := rho_strictMono hρ hν
  have hpq : ρ (-ε) < ρ ε := hmono (by linarith)
  have hd : 0 < ρ ε - ρ (-ε) := by linarith
  set p := ρ (-ε) with hp
  set q := ρ ε with hq
  refine ⟨2 * ε / (q - p), -ε - 2 * ε / (q - p) * p, by positivity, fun s => ?_⟩
  set a := 2 * ε / (q - p) with ha
  have ha0 : 0 < a := by positivity
  have had : a * (q - p) = 2 * ε := by rw [ha]; field_simp
  rcases le_total ε s with h1 | h1
  · -- right of the chord
    left
    have hqs : q ≤ ρ s := hmono.monotone h1
    refine ⟨by nlinarith, ?_⟩
    rcases h1.eq_or_lt with rfl | h1
    · linarith
    have h := hρ.slope_anti_adjacent (mem_univ (-ε)) (mem_univ s) (by linarith) h1
    rw [← hp, ← hq, div_le_div_iff₀ (by linarith) (by linarith)] at h
    have h' : a * (ρ s - q) ≤ s - ε := by
      have : (a * (ρ s - q)) * (2 * ε) ≤ (s - ε) * (2 * ε) := by
        have := mul_le_mul_of_nonneg_left h ha0.le
        nlinarith
      exact le_of_mul_le_mul_right this (by linarith)
    linarith
  rcases le_total s (-ε) with h2 | h2
  · -- left of the chord
    right; left
    refine ⟨?_, h2⟩
    rcases h2.eq_or_lt with rfl | h2
    · linarith
    have h := hρ.slope_anti_adjacent (mem_univ s) (mem_univ ε) h2 (by linarith)
    rw [← hp, ← hq, div_le_div_iff₀ (by linarith) (by linarith)] at h
    have h' : -ε - s ≤ a * (p - ρ s) := by
      have : (-ε - s) * (2 * ε) ≤ (a * (p - ρ s)) * (2 * ε) := by
        have := mul_le_mul_of_nonneg_left h ha0.le
        nlinarith
      exact le_of_mul_le_mul_right this (by linarith)
    linarith
  · -- on the chord
    right; right
    have hsq : ρ s ≤ q := hmono.monotone h1
    refine ⟨h2, ?_, by nlinarith⟩
    rcases h2.eq_or_lt with rfl | h2
    · linarith
    rcases h1.eq_or_lt with rfl | h1
    · linarith
    have h := hρ.slope_anti_adjacent (mem_univ (-ε)) (mem_univ ε) h2 h1
    rw [← hp, ← hq, div_le_div_iff₀ (by linarith) (by linarith)] at h
    have h' : s + ε ≤ a * (ρ s - p) := by
      have h3 : (q - p) * (s + ε) ≤ (ρ s - p) * (2 * ε) := by nlinarith
      have : (s + ε) * (2 * ε) ≤ (a * (ρ s - p)) * (2 * ε) := by
        have := mul_le_mul_of_nonneg_left h3 ha0.le
        nlinarith
      exact le_of_mul_le_mul_right this (by linarith)
    linarith

end Rho

theorem compare_of_concave_probit {ν : Measure ℝ} [IsProbabilityMeasure ν] {ρ : ℝ → ℝ}
    (hρ : ConcaveOn ℝ univ ρ) (hν : ∀ k, ν.real (Iic k) = Phi (ρ k))
    (hint : Integrable (fun s => Real.exp s) ν) (hnorm : ∫ s, Real.exp s ∂ν = 1) {c : ℝ}
    (hc : 1 ≤ c) :
    ∫ s, max (1 - c * Real.exp s) 0 ∂ν ≤ ∫ s, max (Real.exp s - c) 0 ∂ν := by
  -- both payoffs have the same mean under `ν`, and this mean is the difference of the two sides
  have hA : ∫ s, payA c s ∂ν =
      ∫ s, max (Real.exp s - c) 0 ∂ν - ∫ s, max (1 - c * Real.exp s) 0 ∂ν :=
    integral_sub (integrable_call (f := id) hint c) (integrable_put (f := id) hint c)
  have hAB : ∫ s, payB c s ∂ν = ∫ s, payA c s ∂ν := by
    have h1 : ∫ s, payB c s ∂ν = ∫ s, payA c s ∂ν - ∫ s, (Real.exp s - 1) ∂ν :=
      integral_sub (integrable_payA (f := id) hint c) (hint.sub (integrable_const 1))
    rw [h1, integral_sub hint (integrable_const 1), hnorm]
    simp
  suffices h : 0 ≤ ∫ s, payA c s ∂ν by linarith
  rcases hc.eq_or_lt with rfl | hc1
  · -- `c = 1`: the second payoff is identically zero
    have h0 : ∀ s, payB 1 s = 0 := by
      intro s
      unfold payB payA
      rcases le_total (Real.exp s) 1 with h | h
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    rw [← hAB]; simp [h0]
  -- `c > 1`: compare with the chord
  obtain ⟨F, hFm, hF, hmap⟩ := exists_quantile hρ hν
  obtain ⟨a, m, ha, hline⟩ := exists_line hρ hν (Real.log_pos hc1)
  have hline' : ∀ x, Between (Real.log c) (F x) (a * x + m) := by
    intro x; have := hline (F x); rwa [hF] at this
  have hintF : Integrable (fun x => Real.exp (F x)) (gaussianReal 0 1) := by
    rw [hmap] at hint
    exact (integrable_map_measure hint.aestronglyMeasurable hFm.aemeasurable).1 hint
  have hAF : ∫ s, payA c s ∂ν = ∫ x, payA c (F x) ∂(gaussianReal 0 1) := by
    rw [hmap, integral_map hFm.aemeasurable (measurable_payA c).aestronglyMeasurable]
  have hBF : ∫ s, payB c s ∂ν = ∫ x, payB c (F x) ∂(gaussianReal 0 1) := by
    rw [hmap, integral_map hFm.aemeasurable (measurable_payB c).aestronglyMeasurable]
  rcases affine_dichotomy ha m hc with h | h
  · rw [hAF]
    exact h.trans (integral_mono (integrable_payA (integrable_exp_affine a m) c)
      (integrable_payA hintF c) fun x => payA_le_of_between hc (hline' x))
  · rw [← hAB, hBF]
    exact h.trans (integral_mono (integrable_payB (integrable_exp_affine a m) c)
      (integrable_payB hintF c) fun x => payB_le_of_between hc (hline' x))

end DPLean
