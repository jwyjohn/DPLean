import DPLean.OneDirection.RandomShift
import DPLean.Core.GaussianProfile

/-!
# The implied GDP parameter is monotone

Let `M` be Gaussian noise with a random shift and `N` the centred noise. One can write
`H_ε(M ‖ N) = δ_Gauss(ε; μ)` (with the value `(1 - e^ε)₊` at `μ = 0`, see `gdpProfile`) and call
`μ` the *implied GDP parameter* at `ε`.
This file proves, in comparison form, that this parameter does not decrease in `ε`, over all real
`ε`: a GDP bound that holds at `ε₀` holds at each `ε ≤ ε₀`, and a GDP curve that is at most the
true curve at `ε₀` is at most the true curve at each `ε ≥ ε₀`. (`ImpliedParameter.lean` proves
that the parameter exists and is unique, and that it is a monotone function of `ε`.)

Consequences for DP training:

* one certified point `(ε₀, δ₀)` of the privacy curve gives a GDP bound for the full range
  `ε ≤ ε₀` (`one_point_certificate`), and for the add direction for all `ε ≥ -ε₀`
  (`one_point_certificate_add`);
* a GDP curve that fits the privacy curve at `ε₀` is not an upper bound above `ε₀` in general: it
  is at most the true curve for each `ε ≥ ε₀` (`gdp_fit_is_optimistic`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

/-- The call price `∫ (e^{μx - μ²/2} - c)₊ dγ` of the pair `N(μ, 1)`, `N(0, 1)`. -/
noncomputable def gaussCall (μ c : ℝ) : ℝ :=
  ∫ x, max (Real.exp (μ * x - μ ^ 2 / 2) - c) 0 ∂(gaussianReal 0 1)

/-! ### The Gaussian call price -/

lemma gaussCall_nonneg (μ c : ℝ) : 0 ≤ gaussCall μ c :=
  integral_nonneg fun _ => le_max_right _ _

/-- The upper tail of `N(m, 1)`. -/
lemma gaussianReal_real_Ioi (m k : ℝ) : (gaussianReal m 1).real (Ioi k) = Phi (m - k) := by
  have h : (gaussianReal 0 1).map (fun x => m - x) = gaussianReal m 1 := by
    rw [gaussianReal_map_const_sub, sub_zero]
  have hS : (fun x : ℝ => m - x) ⁻¹' Ioi k = Iio (m - k) := by
    ext x; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [← h, map_measureReal_apply (by fun_prop) measurableSet_Ioi, hS, Phi]
  exact measureReal_congr Iio_ae_eq_Iic

/-- The closed form of the Gaussian call price. -/
lemma gaussCall_eq {μ : ℝ} (hμ : 0 < μ) (ε : ℝ) :
    gaussCall μ (Real.exp ε) =
      Phi (-ε / μ + μ / 2) - Real.exp ε * Phi (-ε / μ - μ / 2) := by
  set k : ℝ := ε / μ + μ / 2 with hk
  have hμk : μ * k = ε + μ ^ 2 / 2 := by rw [hk]; field_simp
  have hpt : ∀ x : ℝ, max (Real.exp (μ * x - μ ^ 2 / 2) - Real.exp ε) 0
      = (Ioi k).indicator (fun x => gstep μ x - Real.exp ε) x := by
    intro x
    by_cases hx : k < x
    · rw [indicator_of_mem (by exact hx), gstep, max_eq_left]
      have := mul_lt_mul_of_pos_left hx hμ
      rw [sub_nonneg, Real.exp_le_exp]; linarith
    · rw [indicator_of_notMem (by exact hx), max_eq_right]
      have := mul_le_mul_of_nonneg_left (not_lt.1 hx) hμ.le
      rw [sub_nonpos, Real.exp_le_exp]; linarith
  have hd : ∫ x in Ioi k, gstep μ x ∂(gaussianReal 0 1) = (gaussianReal μ 1).real (Ioi k) := by
    rw [measureReal_def, gaussianReal_eq_withDensity μ, withDensity_apply _ measurableSet_Ioi,
      integral_eq_lintegral_of_nonneg_ae (f := gstep μ) (ae_of_all _ fun x => (Real.exp_pos _).le)
        (integrable_gstep μ).aestronglyMeasurable.restrict]
    rfl
  unfold gaussCall
  simp_rw [hpt]
  rw [integral_indicator measurableSet_Ioi,
    integral_sub (integrable_gstep μ).integrableOn (integrable_const _), hd,
    gaussianReal_real_Ioi, setIntegral_const, gaussianReal_real_Ioi, smul_eq_mul, mul_comm]
  congr 2
  · rw [hk]; ring_nf
  · rw [hk]; ring_nf

/-- `gaussCall` is the GDP profile. -/
theorem ofReal_gaussCall {μ : ℝ} (hμ : 0 < μ) (ε : ℝ) :
    ENNReal.ofReal (gaussCall μ (Real.exp ε)) = deltaGauss ε μ := by
  rw [gaussCall_eq hμ, ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos _).le (Phi_pos _).le),
    ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_Phi, ofReal_Phi, deltaGauss]

/-- The derivative of the Gaussian price in `μ` is `φ (-ε/μ + μ/2)`. -/
lemma hasDerivAt_gaussCall (ε : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    HasDerivAt (fun μ => gaussCall μ (Real.exp ε)) (phi (-ε / μ + μ / 2)) μ := by
  have h1 : HasDerivAt (fun μ : ℝ => -ε / μ) (ε / μ ^ 2) μ := by
    refine ((hasDerivAt_const μ (-ε)).div (hasDerivAt_id μ) hμ.ne').congr_deriv ?_
    simp
  have h2 : HasDerivAt (fun μ : ℝ => μ / 2) (1 / 2) μ := (hasDerivAt_id μ).div_const 2
  have hp := (hasDerivAt_Phi (-ε / μ + μ / 2)).comp μ (h1.add h2)
  have hm := ((hasDerivAt_Phi (-ε / μ - μ / 2)).comp μ (h1.sub h2)).const_mul (Real.exp ε)
  have hphi : phi (-ε / μ + μ / 2) = Real.exp ε * phi (-ε / μ - μ / 2) := by
    rw [phi_eq, phi_eq, mul_left_comm, ← Real.exp_add]
    congr 2
    field_simp
    ring
  have h : HasDerivAt (fun μ => Phi (-ε / μ + μ / 2) - Real.exp ε * Phi (-ε / μ - μ / 2))
      (phi (-ε / μ + μ / 2)) μ := by
    refine (hp.sub hm).congr_deriv ?_
    rw [← mul_assoc, ← hphi]
    ring
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hμ] with ν hν using gaussCall_eq hν ε

theorem gaussCall_strictMono {c : ℝ} (hc : 0 < c) {μ₁ μ₂ : ℝ} (h1 : 0 < μ₁) (h12 : μ₁ < μ₂) :
    gaussCall μ₁ c < gaussCall μ₂ c := by
  have hd := fun (μ : ℝ) (hμ : 0 < μ) => hasDerivAt_gaussCall (Real.log c) hμ
  simp only [Real.exp_log hc] at hd
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
    (fun μ hμ => (hd μ hμ).continuousAt.continuousWithinAt) (fun μ hμ => ?_)
    (mem_Ioi.2 h1) (mem_Ioi.2 (h1.trans h12)) h12
  rw [interior_Ioi] at hμ
  rw [(hd μ hμ).deriv]
  exact phi_pos _

theorem continuousOn_gaussCall (c : ℝ) : ContinuousOn (fun μ => gaussCall μ c) (Ioi 0) := by
  rcases le_or_gt c 0 with hc | hc
  · -- for `c ≤ 0` the price is the constant `1 - c`
    have h : ∀ μ, gaussCall μ c = 1 - c := by
      intro μ
      have : ∀ x, max (Real.exp (μ * x - μ ^ 2 / 2) - c) 0 = gstep μ x - c := fun x =>
        max_eq_left (by linarith [Real.exp_pos (μ * x - μ ^ 2 / 2)])
      simp only [gaussCall, this]
      rw [integral_sub (integrable_gstep μ) (integrable_const c), integral_gstep]
      simp
    simp_rw [h]
    exact continuousOn_const
  · intro μ hμ
    have hd := hasDerivAt_gaussCall (Real.log c) hμ
    simp only [Real.exp_log hc] at hd
    exact hd.continuousAt.continuousWithinAt

/-- **Single crossing on the line.** Let the probit of the CDF of `ν` be concave and
`∫ eˢ dν = 1`. If the call price of `ν` is below the Gaussian price at the strike `c₂`, then
it is at most the Gaussian price at each smaller strike `c₁`. -/
theorem single_crossing_of_concave_probit {ν : Measure ℝ} [IsProbabilityMeasure ν] {ρ : ℝ → ℝ}
    (hρ : ConcaveOn ℝ univ ρ) (hν : ∀ k, ν.real (Iic k) = Phi (ρ k))
    (hint : Integrable (fun s => Real.exp s) ν) (hnorm : ∫ s, Real.exp s ∂ν = 1) {μ : ℝ}
    (hμ : 0 < μ) {c₁ c₂ : ℝ} (h0 : 0 < c₁) (h12 : c₁ ≤ c₂)
    (h : ∫ s, max (Real.exp s - c₂) 0 ∂ν < gaussCall μ c₂) :
    ∫ s, max (Real.exp s - c₁) 0 ∂ν ≤ gaussCall μ c₁ := by
  -- `ν` is the law of `F G`; `ℓ` is the Gaussian log-likelihood ratio
  obtain ⟨F, hFm, hF, hmap⟩ := exists_quantile hρ hν
  have hρm := rho_strictMono hρ hν
  have hFmono : Monotone F := fun x y hxy => by
    rw [← hρm.le_iff_le, hF, hF]; exact hxy
  set γ := gaussianReal 0 1 with hγ
  set ℓ : ℝ → ℝ := fun x => μ * x - μ ^ 2 / 2 with hℓ
  have hℓm : ∀ {x y}, x ≤ y → ℓ x ≤ ℓ y := fun {x y} hxy => by
    simp only [hℓ]; linarith [mul_le_mul_of_nonneg_left hxy hμ.le]
  have hc2 : 0 < c₂ := h0.trans_le h12
  -- the points `x₁`, `x₂` with `exp (ℓ xᵢ) = cᵢ`
  have hx : ∀ c : ℝ, 0 < c → Real.exp (ℓ (Real.log c / μ + μ / 2)) = c := by
    intro c hc
    have : ℓ (Real.log c / μ + μ / 2) = Real.log c := by simp only [hℓ]; field_simp; ring
    rw [this, Real.exp_log hc]
  set x₁ := Real.log c₁ / μ + μ / 2
  set x₂ := Real.log c₂ / μ + μ / 2
  have hx1 : Real.exp (ℓ x₁) = c₁ := hx c₁ h0
  have hx2 : Real.exp (ℓ x₂) = c₂ := hx c₂ hc2
  -- integrability and the call prices of `ν`
  have hintF : Integrable (fun x => Real.exp (F x)) γ := by
    rw [hmap] at hint
    exact (integrable_map_measure hint.aestronglyMeasurable hFm.aemeasurable).1 hint
  have hnormF : ∫ x, Real.exp (F x) ∂γ = 1 := by
    rw [← hnorm, hmap, integral_map hFm.aemeasurable Real.measurable_exp.aestronglyMeasurable]
  have hintℓ : Integrable (fun x => Real.exp (ℓ x)) γ := integrable_gstep μ
  have hnormℓ : ∫ x, Real.exp (ℓ x) ∂γ = 1 := integral_gstep μ
  have hcall : ∀ c, ∫ s, max (Real.exp s - c) 0 ∂ν = ∫ x, max (Real.exp (F x) - c) 0 ∂γ := by
    intro c
    rw [hmap, integral_map hFm.aemeasurable (by fun_prop)]
  have hG : ∀ c, gaussCall μ c = ∫ x, max (Real.exp (ℓ x) - c) 0 ∂γ := fun c => rfl
  rw [hcall, hG] at h ⊢
  by_cases hB : ∀ y ≤ x₁, ℓ y ≤ F y
  · -- `F` is above `ℓ` on the left: compare the put prices at `c₁`
    have hle : ∀ x, max (Real.exp (F x) - c₁) 0 - (Real.exp (F x) - c₁)
        ≤ max (Real.exp (ℓ x) - c₁) 0 - (Real.exp (ℓ x) - c₁) := by
      intro x
      rcases le_total x x₁ with hxx | hxx
      · have h1 := Real.exp_le_exp.2 (hB x hxx)
        have h2 := Real.exp_le_exp.2 (hℓm hxx)
        rw [hx1] at h2
        rw [max_eq_right (by linarith : Real.exp (ℓ x) - c₁ ≤ 0)]
        rcases max_cases (Real.exp (F x) - c₁) 0 with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [h3] <;> linarith
      · have h1 := Real.exp_le_exp.2 ((hB x₁ le_rfl).trans (hFmono hxx))
        rw [hx1] at h1
        rw [max_eq_left (by linarith : 0 ≤ Real.exp (F x) - c₁), sub_self]
        exact sub_nonneg.2 (le_max_left _ _)
    have hF1 : Integrable (fun x => Real.exp (F x) - c₁) γ := hintF.sub (integrable_const c₁)
    have hℓ1 : Integrable (fun x => Real.exp (ℓ x) - c₁) γ := hintℓ.sub (integrable_const c₁)
    have hI := integral_mono ((integrable_call hintF c₁).sub hF1)
      ((integrable_call hintℓ c₁).sub hℓ1) hle
    simp only [Pi.sub_apply] at hI
    rw [integral_sub (integrable_call hintF c₁) hF1, integral_sub (integrable_call hintℓ c₁) hℓ1,
      integral_sub hintF (integrable_const c₁), integral_sub hintℓ (integrable_const c₁),
      hnormF, hnormℓ] at hI
    linarith
  by_cases hC : ∀ z ≥ x₂, ℓ z ≤ F z
  · -- `F` is above `ℓ` on the right: this contradicts `h`
    refine absurd h (not_lt.2 (integral_mono (integrable_call hintℓ c₂)
      (integrable_call hintF c₂) fun x => ?_))
    rcases le_total x₂ x with hxx | hxx
    · have h1 := Real.exp_le_exp.2 (hC x hxx)
      simp only
      gcongr
    · have h2 := Real.exp_le_exp.2 (hℓm hxx)
      rw [hx2] at h2
      simp only
      rw [max_eq_right (by linarith : Real.exp (ℓ x) - c₂ ≤ 0)]
      exact le_max_right _ _
  · -- `F < ℓ` on an interval that contains `[x₁, x₂]`: compare the call spreads
    push Not at hB hC
    obtain ⟨y, hy, hFy⟩ := hB
    obtain ⟨z, hz, hFz⟩ := hC
    have hiff : ∀ x, F x < ℓ x ↔ 0 < ρ (ℓ x) - x := fun x => by
      rw [← hρm.lt_iff_lt, hF, sub_pos]
    have hconc : ConcaveOn ℝ univ fun x => ρ (ℓ x) - x := by
      refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
      have h1 := hρ.2 (mem_univ (ℓ u)) (mem_univ (ℓ v)) ha hb hab
      have h2 : ℓ (a • u + b • v) = a • ℓ u + b • ℓ v := by
        simp only [hℓ, smul_eq_mul]; linear_combination (μ ^ 2 / 2) * hab
      simp only [smul_eq_mul] at h1 h2 ⊢
      rw [h2]
      linarith
    have hconv := (hconc.convex_gt 0).ordConnected
    have hlt : ∀ x ∈ Icc y z, F x < ℓ x := fun x hx' =>
      (hiff x).2 (hconv.out ⟨mem_univ y, (hiff y).1 hFy⟩ ⟨mem_univ z, (hiff z).1 hFz⟩ hx').2
    have hx12 : x₁ ≤ x₂ := by
      by_contra hcon
      have := Real.exp_lt_exp.2 (show ℓ x₂ < ℓ x₁ by
        simp only [hℓ]; linarith [mul_lt_mul_of_pos_left (not_le.1 hcon) hμ])
      rw [hx1, hx2] at this
      linarith
    have hle : ∀ x, max (Real.exp (F x) - c₁) 0 - max (Real.exp (F x) - c₂) 0
        ≤ max (Real.exp (ℓ x) - c₁) 0 - max (Real.exp (ℓ x) - c₂) 0 := by
      intro x
      rcases le_total x x₁ with hxx | hxx
      · have h1 := Real.exp_le_exp.2 ((hFmono hxx).trans (hlt x₁ ⟨hy, hx12.trans hz⟩).le)
        rw [hx1] at h1
        rw [max_eq_right (by linarith : Real.exp (F x) - c₁ ≤ 0),
          max_eq_right (by linarith : Real.exp (F x) - c₂ ≤ 0), sub_self]
        exact sub_nonneg.2 (max_le_max (by linarith) le_rfl)
      rcases le_total x x₂ with hxx' | hxx'
      · have h1 := Real.exp_le_exp.2 (hlt x ⟨hy.trans hxx, hxx'.trans hz⟩).le
        have h2 := Real.exp_le_exp.2 (hℓm hxx')
        rw [hx2] at h2
        rw [max_eq_right (by linarith : Real.exp (F x) - c₂ ≤ 0),
          max_eq_right (by linarith : Real.exp (ℓ x) - c₂ ≤ 0)]
        gcongr
      · have h1 := Real.exp_le_exp.2 (hℓm hxx')
        rw [hx2] at h1
        rw [max_eq_left (by linarith : 0 ≤ Real.exp (ℓ x) - c₁),
          max_eq_left (by linarith : 0 ≤ Real.exp (ℓ x) - c₂)]
        rcases max_cases (Real.exp (F x) - c₁) 0 with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
          rcases max_cases (Real.exp (F x) - c₂) 0 with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
          rw [h3, h4] <;> linarith
    have hI := integral_mono ((integrable_call hintF c₁).sub (integrable_call hintF c₂))
      ((integrable_call hintℓ c₁).sub (integrable_call hintℓ c₂)) hle
    simp only [Pi.sub_apply] at hI
    rw [integral_sub (integrable_call hintF c₁) (integrable_call hintF c₂),
      integral_sub (integrable_call hintℓ c₁) (integrable_call hintℓ c₂)] at hI
    linarith

/-- One extra Gaussian step of size `δ` changes a call price by at most `3 δ / 2`. -/
lemma abs_smoothed_call_sub_le {ι : Type*} [Fintype ι] {ψ : (ι → ℝ) → ℝ}
    (hint : Integrable (fun x => Real.exp (ψ x)) (stdPi ι))
    (hnorm : ∫ x, Real.exp (ψ x) ∂(stdPi ι) = 1) (c : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    |∫ p : (ι → ℝ) × ℝ, max (Real.exp (ψ p.1) * gstep δ p.2 - c) 0
        ∂((stdPi ι).prod (gaussianReal 0 1))
      - ∫ x, max (Real.exp (ψ x) - c) 0 ∂(stdPi ι)| ≤ 3 / 2 * δ := by
  set P := (stdPi ι).prod (gaussianReal 0 1)
  have hE : Integrable (fun p : (ι → ℝ) × ℝ => Real.exp (ψ p.1) * gstep δ p.2) P :=
    hint.mul_prod (integrable_gstep δ)
  have hE0 : Integrable (fun p : (ι → ℝ) × ℝ => Real.exp (ψ p.1)) P := hint.comp_fst _
  have hU : Integrable (fun p : (ι → ℝ) × ℝ => max (Real.exp (ψ p.1) * gstep δ p.2 - c) 0) P :=
    (hE.sub (integrable_const c)).pos_part
  have hU0 : Integrable (fun p : (ι → ℝ) × ℝ => max (Real.exp (ψ p.1) - c) 0) P :=
    (hE0.sub (integrable_const c)).pos_part
  have hR : Integrable (fun p : (ι → ℝ) × ℝ => Real.exp (ψ p.1) * |gstep δ p.2 - 1|) P :=
    hint.mul_prod ((integrable_gstep δ).sub (integrable_const 1)).abs
  have hfst : ∫ p, max (Real.exp (ψ p.1) - c) 0 ∂P
      = ∫ x, max (Real.exp (ψ x) - c) 0 ∂(stdPi ι) := by
    rw [integral_fun_fst (fun x => max (Real.exp (ψ x) - c) 0)]; simp
  rw [← hfst, ← integral_sub hU hU0]
  refine (abs_integral_le_integral_abs).trans ?_
  calc _ ≤ ∫ p, Real.exp (ψ p.1) * |gstep δ p.2 - 1| ∂P := by
        refine integral_mono (hU.sub hU0).abs hR fun p => ?_
        refine (abs_max_sub_max_le_abs _ _ 0).trans (le_of_eq ?_)
        rw [show Real.exp (ψ p.1) * gstep δ p.2 - c - (Real.exp (ψ p.1) - c)
          = Real.exp (ψ p.1) * (gstep δ p.2 - 1) by ring, abs_mul, abs_of_pos (Real.exp_pos _)]
    _ = ∫ g, |gstep δ g - 1| ∂(gaussianReal 0 1) := by
        rw [integral_prod_mul (fun x => Real.exp (ψ x)) (fun g => |gstep δ g - 1|), hnorm, one_mul]
    _ ≤ 3 / 2 * δ := integral_abs_gstep_sub_one hδ hδ1

/-- Single crossing for the smoothed likelihood ratio, for each `δ > 0`. -/
lemma smoothed_single_crossing {ι : Type*} [Fintype ι] {ψ : (ι → ℝ) → ℝ} {Λ : ℝ≥0}
    (hconv : ConvexOn ℝ univ ψ) (hlip : LipschitzWith Λ ψ)
    (hint : Integrable (fun x => Real.exp (ψ x)) (stdPi ι))
    (hnorm : ∫ x, Real.exp (ψ x) ∂(stdPi ι) = 1) {μ : ℝ} (hμ : 0 < μ) {c₁ c₂ : ℝ}
    (h0 : 0 < c₁) (h12 : c₁ ≤ c₂) {δ : ℝ} (hδ : 0 < δ)
    (h : ∫ p : (ι → ℝ) × ℝ, max (Real.exp (ψ p.1) * gstep δ p.2 - c₂) 0
        ∂((stdPi ι).prod (gaussianReal 0 1)) < gaussCall μ c₂) :
    ∫ p : (ι → ℝ) × ℝ, max (Real.exp (ψ p.1) * gstep δ p.2 - c₁) 0
        ∂((stdPi ι).prod (gaussianReal 0 1)) ≤ gaussCall μ c₁ := by
  have hψ : Measurable ψ := hlip.continuous.measurable
  set S : (ι → ℝ) × ℝ → ℝ := fun p => ψ p.1 + (δ * p.2 - δ ^ 2 / 2) with hSdef
  have hS : Measurable S := by fun_prop
  have hexpS : ∀ p, Real.exp (S p) = Real.exp (ψ p.1) * gstep δ p.2 := fun p => by
    rw [hSdef, gstep, ← Real.exp_add]
  have hprod := hint.mul_prod (integrable_gstep δ)
  have hi : Integrable (fun s => Real.exp s) (((stdPi ι).prod (gaussianReal 0 1)).map S) := by
    rw [integrable_map_measure Real.measurable_exp.aestronglyMeasurable hS.aemeasurable]
    exact hprod.congr (ae_of_all _ fun p => (hexpS p).symm)
  have hn : ∫ s, Real.exp s ∂(((stdPi ι).prod (gaussianReal 0 1)).map S) = 1 := by
    rw [integral_map hS.aemeasurable Real.measurable_exp.aestronglyMeasurable]
    simp_rw [hexpS]
    rw [integral_prod_mul (fun x => Real.exp (ψ x)) (gstep δ), hnorm, integral_gstep, one_mul]
  have hcall : ∀ c, ∫ s, max (Real.exp s - c) 0 ∂(((stdPi ι).prod (gaussianReal 0 1)).map S)
      = ∫ p : (ι → ℝ) × ℝ, max (Real.exp (ψ p.1) * gstep δ p.2 - c) 0
        ∂((stdPi ι).prod (gaussianReal 0 1)) := by
    intro c
    rw [integral_map hS.aemeasurable (by fun_prop)]
    simp only [hexpS]
  rw [← hcall] at h ⊢
  exact single_crossing_of_concave_probit (concaveOn_probitMean_gap hconv hlip hδ (δ ^ 2 / 2))
    (smoothed_cdf hψ hδ) hi hn hμ h0 h12 h

/-- A bound by each Gaussian price with a larger parameter gives the bound with `μ`. -/
lemma le_gaussCall_of_forall_gt {μ c a : ℝ} (hμ : 0 < μ) (h : ∀ μ' > μ, a ≤ gaussCall μ' c) :
    a ≤ gaussCall μ c := by
  have hlim : Tendsto (fun μ' => gaussCall μ' c) (𝓝[>] μ) (𝓝 (gaussCall μ c)) :=
    ((continuousOn_gaussCall c).continuousAt (Ioi_mem_nhds hμ)).tendsto.mono_left
      nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with μ' hμ' using h μ' hμ'

/-- **Single crossing for a convex log-likelihood ratio.** -/
theorem single_crossing_of_convex_llr {ι : Type*} [Fintype ι] {ψ : (ι → ℝ) → ℝ} {Λ : ℝ≥0}
    (hconv : ConvexOn ℝ univ ψ) (hlip : LipschitzWith Λ ψ)
    (hint : Integrable (fun x => Real.exp (ψ x)) (stdPi ι))
    (hnorm : ∫ x, Real.exp (ψ x) ∂(stdPi ι) = 1) {μ : ℝ} (hμ : 0 < μ) {c₁ c₂ : ℝ}
    (h0 : 0 < c₁) (h12 : c₁ ≤ c₂)
    (h : ∫ x, max (Real.exp (ψ x) - c₂) 0 ∂(stdPi ι) ≤ gaussCall μ c₂) :
    ∫ x, max (Real.exp (ψ x) - c₁) 0 ∂(stdPi ι) ≤ gaussCall μ c₁ := by
  refine le_gaussCall_of_forall_gt hμ fun μ' hμ' => ?_
  have hgap := h.trans_lt (gaussCall_strictMono (h0.trans_le h12) hμ hμ')
  -- the strict bound at `c₂` holds for the smoothed ratio with a small step `δ`; let `δ → 0`
  have hlin : ∀ a : ℝ, Tendsto (fun δ : ℝ => a + 3 / 2 * δ) (𝓝[>] 0) (𝓝 a) := fun a => by
    have : Continuous fun δ : ℝ => a + 3 / 2 * δ := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto (hlin (gaussCall μ' c₁)) ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ), (hlin _).eventually (gt_mem_nhds hgap)]
    with δ hδ hδ2
  have e1 := abs_le.1 (abs_smoothed_call_sub_le hint hnorm c₁ hδ.1 hδ.2)
  have e2 := abs_le.1 (abs_smoothed_call_sub_le hint hnorm c₂ hδ.1 hδ.2)
  have := smoothed_single_crossing hconv hlip hint hnorm (hμ.trans hμ') h0 h12 hδ.1
    (by linarith [e2.2])
  linarith [e1.1]

variable {ι : Type*} [Fintype ι]

/-! ### The Gaussian profile -/

lemma deltaGauss_strictMono (ε : ℝ) {μ₁ μ₂ : ℝ} (h1 : 0 < μ₁) (h12 : μ₁ < μ₂) :
    deltaGauss ε μ₁ < deltaGauss ε μ₂ := by
  rw [← ofReal_gaussCall h1, ← ofReal_gaussCall (h1.trans h12)]
  have h := gaussCall_strictMono (Real.exp_pos ε) h1 h12
  exact (ENNReal.ofReal_lt_ofReal_iff ((gaussCall_nonneg _ _).trans_lt h)).2 h

lemma continuousAt_deltaGauss (ε : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ContinuousAt (deltaGauss ε) μ := by
  have h : ContinuousAt (fun μ => ENNReal.ofReal (gaussCall μ (Real.exp ε))) μ :=
    (ENNReal.continuous_ofReal.continuousAt).comp
      ((continuousOn_gaussCall _).continuousAt (Ioi_mem_nhds hμ))
  refine h.congr ?_
  filter_upwards [Ioi_mem_nhds hμ] with ν hν using ofReal_gaussCall hν ε

/-- The Gaussian pair is symmetric: `δ(ε) + e^ε = 1 + e^ε δ(-ε)`, as real numbers. -/
lemma gaussCall_neg {μ : ℝ} (hμ : 0 < μ) (ε : ℝ) :
    gaussCall μ (Real.exp ε) = 1 - Real.exp ε + Real.exp ε * gaussCall μ (Real.exp (-ε)) := by
  rw [gaussCall_eq hμ, gaussCall_eq hμ, neg_neg]
  have e1 : ε / μ + μ / 2 = -(-ε / μ - μ / 2) := by ring
  have e2 : ε / μ - μ / 2 = -(-ε / μ + μ / 2) := by ring
  have e3 : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
  rw [e1, e2, Phi_neg, Phi_neg]
  linear_combination (1 - Phi (-ε / μ + μ / 2)) * e3

/-- Removal side: the divergence of `e^ψ N` against `N` is at most `∫ (e^ψ - e^ε)₊ dN`. -/
lemma hockeyStick_withDensity_le {Ω : Type*} [MeasurableSpace Ω] {N : Measure Ω} [IsFiniteMeasure N]
    {ψ : Ω → ℝ} (hint : Integrable (fun x => Real.exp (ψ x)) N) (ε : ℝ) :
    hockeyStick ε (N.withDensity fun x => ENNReal.ofReal (Real.exp (ψ x))) N
      ≤ ENNReal.ofReal (∫ x, max (Real.exp (ψ x) - Real.exp ε) 0 ∂N) := by
  have hi : Integrable (fun x => max (Real.exp (ψ x) - Real.exp ε) 0) N :=
    (hint.sub (integrable_const _)).pos_part
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => le_max_right _ _),
    hockeyStick_le_iff, indist_approx_iff]
  intro S hS
  rw [withDensity_apply _ hS, ← setLIntegral_const]
  calc ∫⁻ x in S, ENNReal.ofReal (Real.exp (ψ x)) ∂N
      ≤ ∫⁻ x in S, (ENNReal.ofReal (Real.exp ε)
          + ENNReal.ofReal (max (Real.exp (ψ x) - Real.exp ε) 0)) ∂N := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_add (Real.exp_pos ε).le (le_max_right _ _)]
        refine ENNReal.ofReal_le_ofReal ?_
        linarith [le_max_left (Real.exp (ψ x) - Real.exp ε) 0]
    _ = _ + ∫⁻ x in S, ENNReal.ofReal (max (Real.exp (ψ x) - Real.exp ε) 0) ∂N :=
        lintegral_add_left measurable_const _
    _ ≤ _ := by gcongr; exact Measure.restrict_le_self

lemma isProbabilityMeasure_noisePi (s : ι → ℝ≥0) : IsProbabilityMeasure (noisePi s) := by
  unfold noisePi; infer_instance

lemma isProbabilityMeasure_shiftMix (π : Measure (ι → ℝ)) [IsProbabilityMeasure π]
    (s : ι → ℝ≥0) : IsProbabilityMeasure (shiftMix π s) := by
  constructor
  rw [shiftMix_apply _ _ MeasurableSet.univ]
  simp

/-- The certificate for unit noise and bounded shifts. -/
lemma one_point_unit {π : Measure (ι → ℝ)} [IsProbabilityMeasure π] {R : ℝ}
    (hR : ∀ᵐ v ∂π, ∀ i, |v i| ≤ R) {μ : ℝ} (hμ : 0 < μ) {ε₀ ε : ℝ} (hε : ε ≤ ε₀)
    (hcert : hockeyStick ε₀ (shiftMix π fun _ => 1) (stdPi ι) ≤ deltaGauss ε₀ μ) :
    hockeyStick ε (shiftMix π fun _ => 1) (stdPi ι) ≤ deltaGauss ε μ := by
  have hlip := lipschitz_log_lr hR
  have hψ : Measurable fun x => Real.log (lr π x) := hlip.continuous.measurable
  have hone : ∫⁻ x, ENNReal.ofReal (Real.exp (Real.log (lr π x))) ∂(stdPi ι) = 1 := by
    have h := (isProbabilityMeasure_shiftMix π fun _ => 1).measure_univ
    rwa [shiftMix_one_eq hR, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  have hint : Integrable (fun x => Real.exp (Real.log (lr π x))) (stdPi ι) := by
    refine ⟨(Real.measurable_exp.comp hψ).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (Real.exp_pos _).le), hone]
    exact ENNReal.one_lt_top
  have hnorm : ∫ x, Real.exp (Real.log (lr π x)) ∂(stdPi ι) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (Real.exp_pos _).le)
      hint.aestronglyMeasurable, hone, ENNReal.toReal_one]
  rw [shiftMix_one_eq hR] at hcert ⊢
  have h2 := (le_hockeyStick_remove hψ hint ε₀).trans hcert
  rw [← ofReal_gaussCall hμ, ENNReal.ofReal_le_ofReal_iff (gaussCall_nonneg _ _)] at h2
  refine (hockeyStick_withDensity_le hint ε).trans ?_
  rw [← ofReal_gaussCall hμ]
  exact ENNReal.ofReal_le_ofReal (single_crossing_of_convex_llr (convexOn_log_lr hR) hlip hint
    hnorm hμ (Real.exp_pos ε) (Real.exp_le_exp.2 hε) h2)

/-- The certificate for bounded shifts. -/
lemma one_point_of_bounded (π : Measure (ι → ℝ)) [IsProbabilityMeasure π]
    {R : ℝ} (hR : ∀ᵐ v ∂π, ∀ i, |v i| ≤ R) (s : ι → ℝ≥0) (hs : ∀ i, s i ≠ 0) {μ : ℝ}
    (hμ : 0 < μ) {ε₀ ε : ℝ} (hε : ε ≤ ε₀)
    (hcert : hockeyStick ε₀ (shiftMix π s) (noisePi s) ≤ deltaGauss ε₀ μ) :
    hockeyStick ε (shiftMix π s) (noisePi s) ≤ deltaGauss ε μ := by
  have hd : Measurable fun (v : ι → ℝ) i => v i / (s i : ℝ) := by fun_prop
  rw [noisePi_eq_map s hs, shiftMix_eq_map π s hs, hockeyStick_map_equiv] at hcert ⊢
  refine one_point_unit (R := ∑ i, |R| / s i) ?_ hμ hε hcert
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

/-- Each law of the shift is close to a law with bounded support. -/
lemma exists_bounded_truncation (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] {η : ℝ≥0∞}
    (hη : 0 < η) : ∃ (B : Set (ι → ℝ)) (R : ℝ), MeasurableSet B ∧ π B ≠ 0 ∧ π Bᶜ < η ∧
      ∀ v ∈ B, ∀ i, |v i| ≤ R := by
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
  obtain ⟨n, hn1, hn2⟩ :=
    ((h1.eventually_ne one_ne_zero).and (h0.eventually (gt_mem_nhds hη))).exists
  exact ⟨B n, n, hBm n, hn1, hn2, fun v hv => hv⟩

/-- Truncation of the shift changes the removal divergence by at most `π Bᶜ`. -/
lemma hockeyStick_cond_le (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] (s : ι → ℝ≥0)
    {B : Set (ι → ℝ)} (hB : MeasurableSet B) (hB0 : π B ≠ 0) (ε : ℝ) :
    hockeyStick ε (shiftMix (π[|B]) s) (noisePi s)
        ≤ hockeyStick ε (shiftMix π s) (noisePi s) + π Bᶜ ∧
      hockeyStick ε (shiftMix π s) (noisePi s)
        ≤ hockeyStick ε (shiftMix (π[|B]) s) (noisePi s) + π Bᶜ := by
  constructor
  · rw [hockeyStick_le_iff, indist_approx_iff]
    intro S hS
    refine (shiftMix_cond_le π s hB hB0 hS).2.trans ?_
    rw [← add_assoc]
    gcongr
    exact apply_le_hockeyStick ε _ _ hS
  · rw [hockeyStick_le_iff, indist_approx_iff]
    intro S hS
    refine (shiftMix_cond_le π s hB hB0 hS).1.trans ?_
    rw [← add_assoc]
    gcongr
    exact apply_le_hockeyStick ε _ _ hS

/-- **One point certifies the curve below it.** If removal is `(ε₀, δ₀)` with
`δ₀ = δ_Gauss(ε₀; μ)`, then removal is `(ε, δ_Gauss(ε; μ))` for each `ε ≤ ε₀`. -/
theorem one_point_certificate (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] (s : ι → ℝ≥0)
    (hs : ∀ i, s i ≠ 0) {μ : ℝ} (hμ : 0 < μ) {ε₀ ε : ℝ} (hε : ε ≤ ε₀)
    (hcert : hockeyStick ε₀ (shiftMix π s) (noisePi s) ≤ deltaGauss ε₀ μ) :
    hockeyStick ε (shiftMix π s) (noisePi s) ≤ deltaGauss ε μ := by
  -- it is enough to prove the bound for each `μ' > μ`
  have hlim : Tendsto (deltaGauss ε) (𝓝[>] μ) (𝓝 (deltaGauss ε μ)) :=
    (continuousAt_deltaGauss ε hμ).tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with μ' hμ'
  have hgap := hcert.trans_lt (deltaGauss_strictMono ε₀ hμ hμ')
  -- truncate the shift with an error `t` that is less than the gap at `ε₀`
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  have hpos : 0 < min (η : ℝ≥0∞)
      (deltaGauss ε₀ μ' - hockeyStick ε₀ (shiftMix π s) (noisePi s)) :=
    lt_min (by exact_mod_cast hη) (tsub_pos_of_lt hgap)
  obtain ⟨B, R, hB, hB0, hBη, hBR⟩ := exists_bounded_truncation π hpos
  have := cond_isProbabilityMeasure (μ := π) hB0
  have hae : ∀ᵐ v ∂(π[|B]), ∀ i, |v i| ≤ R := by
    filter_upwards [ae_cond_mem hB] with v hv using hBR v hv
  refine (hockeyStick_cond_le π s hB hB0 ε).2.trans (add_le_add ?_ (hBη.le.trans (min_le_left _ _)))
  refine one_point_of_bounded _ hae s hs (hμ.trans hμ') hε
    ((hockeyStick_cond_le π s hB hB0 ε₀).1.trans ?_)
  calc _ ≤ hockeyStick ε₀ (shiftMix π s) (noisePi s)
        + (deltaGauss ε₀ μ' - hockeyStick ε₀ (shiftMix π s) (noisePi s)) := by
        gcongr; exact hBη.le.trans (min_le_right _ _)
    _ = _ := add_tsub_cancel_of_le hgap.le

/-- For probability measures, a GDP profile bound for `(P, Q)` at `-ε` is a GDP profile bound for
`(Q, P)` at `ε`. -/
lemma hockeyStick_swap_le {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {μ : ℝ} (hμ : 0 < μ) {ε : ℝ}
    (h : hockeyStick (-ε) P Q ≤ deltaGauss (-ε) μ) : hockeyStick ε Q P ≤ deltaGauss ε μ := by
  rw [← ofReal_gaussCall hμ, hockeyStick_le_iff, indist_approx_iff] at h ⊢
  intro S hS
  -- use the bound for the complement of `S`
  have hc := h Sᶜ hS.compl
  rw [← ofReal_measureReal, ← ofReal_measureReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_add (by positivity) (gaussCall_nonneg _ _)] at hc ⊢
  rw [ENNReal.ofReal_le_ofReal_iff (add_nonneg (by positivity) (gaussCall_nonneg _ _)),
    probReal_compl_eq_one_sub hS, probReal_compl_eq_one_sub hS] at hc
  refine ENNReal.ofReal_le_ofReal ?_
  have hm := mul_le_mul_of_nonneg_left hc (Real.exp_pos ε).le
  have e : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
  rw [gaussCall_neg hμ ε]
  linear_combination hm + (1 - Q.real S) * e

/-- The same certificate covers the add direction for each `ε ≥ -ε₀`, without an upper limit
on `ε`. -/
theorem one_point_certificate_add (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] (s : ι → ℝ≥0)
    (hs : ∀ i, s i ≠ 0) {μ : ℝ} (hμ : 0 < μ) {ε₀ ε : ℝ} (hε : -ε₀ ≤ ε)
    (hcert : hockeyStick ε₀ (shiftMix π s) (noisePi s) ≤ deltaGauss ε₀ μ) :
    hockeyStick ε (noisePi s) (shiftMix π s) ≤ deltaGauss ε μ := by
  have := isProbabilityMeasure_noisePi s
  have := isProbabilityMeasure_shiftMix π s
  exact hockeyStick_swap_le hμ (one_point_certificate π s hs hμ (by linarith) hcert)

/-- **A GDP fit is optimistic above the fitted point.** If the GDP curve with parameter `μ` is
at most the true curve at `ε₀`, then it is at most the true curve for each `ε ≥ ε₀`. -/
theorem gdp_fit_is_optimistic (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] (s : ι → ℝ≥0)
    (hs : ∀ i, s i ≠ 0) {μ : ℝ} (hμ : 0 < μ) {ε₀ ε : ℝ} (hε : ε₀ ≤ ε)
    (hfit : deltaGauss ε₀ μ ≤ hockeyStick ε₀ (shiftMix π s) (noisePi s)) :
    deltaGauss ε μ ≤ hockeyStick ε (shiftMix π s) (noisePi s) := by
  by_contra hcon
  -- a smaller parameter `μ'` is still a certificate at `ε`, so it is a certificate at `ε₀`
  have hlim : Tendsto (deltaGauss ε) (𝓝[<] μ) (𝓝 (deltaGauss ε μ)) :=
    (continuousAt_deltaGauss ε hμ).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨μ', h1, h2⟩ :=
    ((hlim.eventually (lt_mem_nhds (not_le.1 hcon))).and (Ioo_mem_nhdsLT hμ)).exists
  have h3 := one_point_certificate π s hs h2.1 hε h1.le
  exact absurd (hfit.trans h3) (not_le.2 (deltaGauss_strictMono ε₀ h2.1 h2.2))

/-- A profile bound on `ε ≤ ε₀` gives the GDP power bound for each event with probability at
least `Φ(-ε₀/μ - μ/2)` under `Q`. -/
theorem roc_of_profile {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {μ : ℝ} (hμ : 0 < μ) {ε₀ : ℝ}
    (h : ∀ ε ≤ ε₀, hockeyStick ε P Q ≤ deltaGauss ε μ) {S : Set Ω} (hS : MeasurableSet S)
    (hfpr : Curve.stdNormalCDF (-ε₀ / μ - μ / 2) ≤ Q S) : P S ≤ Curve.gdp μ (Q S) := by
  rcases (prob_le_one (μ := Q) (s := S)).eq_or_lt with h1 | h1
  · rw [h1, Curve.gdp_apply_one]; exact prob_le_one
  obtain ⟨z, hz⟩ :=
    Curve.exists_stdNormalCDF_eq ((Curve.stdNormalCDF_pos _).trans_le hfpr) h1
  rw [← hz, Curve.stdNormalCDF_le_iff] at hfpr
  -- the profile at the slope `ε` that is tangent at `z`
  set ε := -μ * (z + μ / 2) with hεdef
  have e1 : -ε / μ - μ / 2 = z := by rw [hεdef]; field_simp; ring
  have e2 : -ε / μ + μ / 2 = z + μ := by linarith
  have hε : ε ≤ ε₀ := by
    have h2 := mul_le_mul_of_nonneg_left hfpr hμ.le
    have h3 : μ * (-ε₀ / μ - μ / 2) = -ε₀ - μ ^ 2 / 2 := by field_simp
    rw [h3] at h2
    rw [hεdef]; linarith
  have hle : ENNReal.ofReal (Real.exp ε) * Curve.stdNormalCDF z ≤ Curve.stdNormalCDF (z + μ) := by
    have h4 := gaussCall_nonneg μ (Real.exp ε)
    rw [gaussCall_eq hμ, e1, e2, sub_nonneg] at h4
    rw [← ofReal_Phi, ← ofReal_Phi, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal h4
  have hP := indist_approx_iff.1 (hockeyStick_le_iff.1 (h ε hε)) S hS
  rw [deltaGauss, e1, e2, ← hz, add_tsub_cancel_of_le hle] at hP
  rwa [← hz, Curve.gdp_stdNormalCDF]

/-- **The attack bound from one point.** For each event `S` (a membership test) with false
positive rate `N S ≥ Φ(-ε₀/μ - μ/2)`, the true positive rate is at most the GDP power. -/
theorem roc_of_one_point (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] (s : ι → ℝ≥0)
    (hs : ∀ i, s i ≠ 0) {μ : ℝ} (hμ : 0 < μ) {ε₀ : ℝ}
    (hcert : hockeyStick ε₀ (shiftMix π s) (noisePi s) ≤ deltaGauss ε₀ μ) {S : Set (ι → ℝ)}
    (hS : MeasurableSet S) (hfpr : Curve.stdNormalCDF (-ε₀ / μ - μ / 2) ≤ noisePi s S) :
    shiftMix π s S ≤ Curve.gdp μ (noisePi s S) := by
  have := isProbabilityMeasure_noisePi s
  have := isProbabilityMeasure_shiftMix π s
  exact roc_of_profile hμ (fun _ hε => one_point_certificate π s hs hμ hε hcert) hS hfpr


end DPLean
