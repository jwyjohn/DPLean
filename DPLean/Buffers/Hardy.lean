import Mathlib

/-!
# Rational approximation in mean square on a circle, and pointwise inside

Let `f` be analytic on a disc with radius larger than `ρ > 0`. A rational function is close to `f` in
mean square on the circle of radius `ρ`. Remove the poles inside the circle. The result is a rational function of at most the same
degree. It is close to `f` at each point `x` inside the circle, with the factor
`1 / √(1 - ‖x‖² / ρ²)`.
-/

open MeasureTheory Set Real
open scoped ENNReal Polynomial

namespace DPLean

/-- The normalised mean square of `F` on the circle of radius `ρ`. The value is in `[0, ∞]`, so a
pole on the circle gives `∞`. -/
noncomputable def circleSq (ρ : ℝ) (F : ℂ → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (2 * π)) * ∫⁻ θ in Ioc (-π) π, ‖F (circleMap 0 ρ θ)‖ₑ ^ 2

/-- Each point of norm `ρ` is a value of the parametrisation of the circle. -/
private lemma exists_circleMap_eq {ρ : ℝ} {w : ℂ} (hw : ‖w‖ = ρ) :
    ∃ θ ∈ Icc (-π) π, circleMap 0 ρ θ = w := by
  refine ⟨Complex.arg w, ⟨(Complex.neg_pi_lt_arg w).le, Complex.arg_le_pi w⟩, ?_⟩
  rw [circleMap_zero, ← hw, Complex.norm_mul_exp_arg_mul_I]

/-- Two functions that agree outside the zeros of a nonzero polynomial have the same mean square. -/
private lemma circleSq_congr {ρ : ℝ} (hρ : 0 < ρ) {F G : ℂ → ℂ} {q : ℂ[X]} (hq : q ≠ 0)
    (h : ∀ w, q.eval w ≠ 0 → F w = G w) : circleSq ρ F = circleSq ρ G := by
  unfold circleSq
  congr 1
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  have hc : ({w | q.eval w = 0} : Set ℂ).Countable :=
    (Polynomial.finite_setOfPred_isRoot hq).countable
  filter_upwards [(hc.preimage_circleMap 0 hρ.ne').ae_notMem volume] with θ hθ
  rw [h _ hθ]

/-- A coprime fraction with finite distance to a continuous function has no pole on the circle. -/
private lemma eval_ne_zero_of_circleSq_ne_top {ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.closedBall 0 ρ)) {P Q : ℂ[X]} (hQ : Q ≠ 0)
    (hPQ : IsCoprime P Q)
    (h : circleSq ρ (fun x => P.eval x / Q.eval x - f x) ≠ ∞) {w : ℂ} (hw : ‖w‖ = ρ) :
    Q.eval w ≠ 0 := by
  intro hQw
  have hPw : P.eval w ≠ 0 := by
    intro hPw
    obtain ⟨u, v, huv⟩ := hPQ
    have := congrArg (Polynomial.eval w) huv
    simp [hPw, hQw] at this
  obtain ⟨θ₀, hθ₀, rfl⟩ := exists_circleMap_eq hw
  have hπ : (-π) ≤ π := by linarith [pi_pos]
  have hfc : Continuous fun θ => f (circleMap 0 ρ θ) := by
    refine hf.comp_continuous (continuous_circleMap 0 ρ) fun θ => ?_
    simp [abs_of_pos hρ]
  -- the difference is square integrable, thus integrable
  have hF2 : MemLp (fun θ => P.eval (circleMap 0 ρ θ) / Q.eval (circleMap 0 ρ θ)
      - f (circleMap 0 ρ θ)) 2 (volume.restrict (Ioc (-π) π)) := by
    have h1 : Measurable fun θ => P.eval (circleMap 0 ρ θ) :=
      (P.continuous.comp (continuous_circleMap 0 ρ)).measurable
    have h2 : Measurable fun θ => Q.eval (circleMap 0 ρ θ) :=
      (Q.continuous.comp (continuous_circleMap 0 ρ)).measurable
    have hm : Measurable fun θ => P.eval (circleMap 0 ρ θ) / Q.eval (circleMap 0 ρ θ)
        - f (circleMap 0 ρ θ) := (h1.div h2).sub hfc.measurable
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
      hm.aestronglyMeasurable, lt_top_iff_ne_top]
    intro htop
    apply h
    unfold circleSq
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at htop
    rw [htop, ENNReal.mul_top]
    simp [pi_pos]
  have hF1 := hF2.integrable (by norm_num)
  have hint : IntervalIntegrable
      (fun θ => P.eval (circleMap 0 ρ θ) / Q.eval (circleMap 0 ρ θ)) volume (-π) π := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hπ]
    have := hF1.add (hfc.integrableOn_Ioc (a := -π) (b := π))
    refine this.congr (.of_forall fun θ => ?_)
    simp
  refine not_intervalIntegrable_of_sub_inv_isBigO_punctured (c := θ₀) ?_
    (by linarith [pi_pos] : (-π) ≠ π) (by rwa [uIcc_of_le hπ]) hint
  -- the fraction is at least of the order `1 / (θ - θ₀)`
  have hcd : DifferentiableAt ℝ (circleMap 0 ρ) θ₀ := (differentiable_circleMap 0 ρ) θ₀
  have hd : DifferentiableAt ℝ
      (fun θ => Q.eval (circleMap 0 ρ θ) / P.eval (circleMap 0 ρ θ)) θ₀ := by
    have h1 : DifferentiableAt ℝ (fun θ => Q.eval (circleMap 0 ρ θ)) θ₀ :=
      ((Q.differentiable _).restrictScalars ℝ).comp θ₀ hcd
    have h2 : DifferentiableAt ℝ (fun θ => P.eval (circleMap 0 ρ θ)) θ₀ :=
      ((P.differentiable _).restrictScalars ℝ).comp θ₀ hcd
    exact h1.fun_div h2 hPw
  have hO := (hd.isBigO_sub).mono (nhdsWithin_le_nhds (s := {θ₀}ᶜ))
  simp only [hQw, zero_div, sub_zero] at hO
  have hne : ∀ᶠ θ in nhdsWithin θ₀ {θ₀}ᶜ, Q.eval (circleMap 0 ρ θ) ≠ 0 := by
    have h1 : ∀ᶠ θ in nhdsWithin θ₀ {θ₀}ᶜ, circleMap 0 ρ θ ≠ circleMap 0 ρ θ₀ :=
      (hasDerivAt_circleMap 0 ρ θ₀).eventually_ne (by simp [hρ.ne'])
    have h2 : ({w | Q.eval w = 0} \ {circleMap 0 ρ θ₀} : Set ℂ).Finite :=
      (Polynomial.finite_setOfPred_isRoot hQ).sdiff
    have h3 : ∀ᶠ θ in nhds θ₀, circleMap 0 ρ θ ∈
        ({w | Q.eval w = 0} \ {circleMap 0 ρ θ₀} : Set ℂ)ᶜ :=
      (continuous_circleMap 0 ρ).continuousAt.eventually
        (h2.isClosed.isOpen_compl.mem_nhds (by simp))
    filter_upwards [h1, h3.filter_mono nhdsWithin_le_nhds] with θ h1 h3 h4
    exact h3 ⟨h4, h1⟩
  have hPne : ∀ᶠ θ in nhdsWithin θ₀ {θ₀}ᶜ, P.eval (circleMap 0 ρ θ) ≠ 0 :=
    ((P.continuous.comp (continuous_circleMap 0 ρ)).continuousAt.eventually_ne hPw).filter_mono
      nhdsWithin_le_nhds
  have := hO.inv_rev (by
    filter_upwards [hne, hPne] with θ h1 h2 h3
    exact absurd h3 (div_ne_zero h1 h2))
  simpa only [inv_div] using this

/-- Split a polynomial without zeros on the circle into the inside and the outside part. -/
private lemma exists_split {ρ : ℝ} {Q : ℂ[X]} (hQ : Q ≠ 0)
    (h : ∀ w : ℂ, ‖w‖ = ρ → Q.eval w ≠ 0) :
    ∃ Q₁ Q₂ : ℂ[X], Q = Q₁ * Q₂ ∧ Q₁.Monic ∧ (∀ w, Q₁.eval w = 0 → ‖w‖ < ρ) ∧
      (∀ w, ‖w‖ ≤ ρ → Q₂.eval w ≠ 0) := by
  classical
  have hroots : Q.roots = Q.roots.filter (fun a => ‖a‖ < ρ) + Q.roots.filter (fun a => ¬‖a‖ < ρ) :=
    (Multiset.filter_add_not _ _).symm
  refine ⟨((Q.roots.filter fun a => ‖a‖ < ρ).map fun a => Polynomial.X - Polynomial.C a).prod,
    Polynomial.C Q.leadingCoeff *
      ((Q.roots.filter fun a => ¬‖a‖ < ρ).map fun a => Polynomial.X - Polynomial.C a).prod,
    ?_, ?_, ?_, ?_⟩
  · have h1 := (IsAlgClosed.splits Q).eq_prod_roots
    rw [hroots, Multiset.map_add, Multiset.prod_add] at h1
    calc Q = _ := h1
      _ = _ := by ring
  · exact Polynomial.monic_multisetProd_X_sub_C _
  · intro w hw
    rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at hw
    simp only [Multiset.map_map, Multiset.mem_map, Multiset.mem_filter] at hw
    obtain ⟨a, ⟨-, ha⟩, h0⟩ := hw
    simp only [Function.comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at h0
    rwa [h0]
  · intro w hw h0
    rw [Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero, Polynomial.eval_multiset_prod,
      Multiset.prod_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · exact hQ (Polynomial.leadingCoeff_eq_zero.1 h0)
    simp only [Multiset.map_map, Multiset.mem_map, Multiset.mem_filter] at h0
    obtain ⟨a, ⟨ha, han⟩, h0⟩ := h0
    simp only [Function.comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at h0
    subst h0
    have h1 : ‖w‖ = ρ := le_antisymm hw (not_lt.1 han)
    exact h w h1 (Polynomial.isRoot_of_mem_roots ha)

/-- Partial fractions: separate the inside part. -/
private lemma exists_partial_fraction {P Q₁ Q₂ : ℂ[X]} {d : ℕ} (hQ₁ : Q₁.Monic)
    (hc : IsCoprime Q₁ Q₂) (hP : P.natDegree ≤ d) (hQ : (Q₁ * Q₂).natDegree ≤ d) :
    ∃ N N₁ : ℂ[X], N.natDegree ≤ d ∧ N₁.degree < Q₁.degree ∧ P = N * Q₁ + N₁ * Q₂ := by
  obtain ⟨u, v, huv⟩ := hc
  have hdeg : (P * v %ₘ Q₁).degree < Q₁.degree := Polynomial.degree_modByMonic_lt _ hQ₁
  have heq : P = (P * u + (P * v /ₘ Q₁) * Q₂) * Q₁ + (P * v %ₘ Q₁) * Q₂ := by
    have h1 := Polynomial.modByMonic_add_div (P * v) Q₁
    calc P = P * (u * Q₁ + v * Q₂) := by rw [huv, mul_one]
      _ = P * u * Q₁ + (P * v) * Q₂ := by ring
      _ = P * u * Q₁ + (P * v %ₘ Q₁ + Q₁ * (P * v /ₘ Q₁)) * Q₂ := by rw [h1]
      _ = _ := by ring
  refine ⟨P * u + (P * v /ₘ Q₁) * Q₂, P * v %ₘ Q₁, ?_, hdeg, heq⟩
  generalize P * u + (P * v /ₘ Q₁) * Q₂ = N at heq
  generalize P * v %ₘ Q₁ = N₁ at heq hdeg
  by_cases hN : N = 0
  · simp [hN]
  have h1 : N * Q₁ = P - N₁ * Q₂ := by rw [heq]; ring
  have h2 : (N₁ * Q₂).natDegree ≤ d := by
    refine le_trans (Polynomial.natDegree_le_natDegree ?_) hQ
    rw [Polynomial.degree_mul, Polynomial.degree_mul]
    gcongr
  have h3 : (N * Q₁).natDegree ≤ d := by
    rw [h1]; exact (Polynomial.natDegree_sub_le _ _).trans (max_le hP h2)
  rw [Polynomial.natDegree_mul hN hQ₁.ne_zero] at h3
  omega

/-- The proper fraction with all poles inside the circle has Cauchy transform zero inside. -/
private lemma circleIntegral_inside_eq_zero {ρ : ℝ} (hρ : 0 < ρ) {N₁ Q₁ : ℂ[X]}
    (hdeg : N₁.degree < Q₁.degree) (hQ₁ : ∀ w, Q₁.eval w = 0 → ‖w‖ < ρ) {x : ℂ} (hx : ‖x‖ < ρ) :
    (∮ w in C(0, ρ), (w - x)⁻¹ • (N₁.eval w / Q₁.eval w)) = 0 := by
  set A : ℂ[X] := Polynomial.X * N₁ with hA
  set B : ℂ[X] := (Polynomial.X - Polynomial.C x) * Q₁ with hB
  have hAB : A.degree < B.degree := by
    rw [hA, hB, Polynomial.degree_mul, Polynomial.degree_mul, Polynomial.degree_X,
      Polynomial.degree_X_sub_C]
    exact WithBot.add_lt_add_left (by simp) hdeg
  have hBne : ∀ w : ℂ, ρ ≤ ‖w‖ → B.eval w ≠ 0 := by
    intro w hw h0
    rw [hB, Polynomial.eval_mul, mul_eq_zero] at h0
    rcases h0 with h0 | h0
    · simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at h0
      rw [h0] at hw; linarith
    · linarith [hQ₁ w h0]
  -- the integral is the same on each larger circle
  have hrad : ∀ R, ρ ≤ R → (∮ w in C(0, R), (w - 0)⁻¹ • (A.eval w / B.eval w)) =
      ∮ w in C(0, ρ), (w - 0)⁻¹ • (A.eval w / B.eval w) := by
    intro R hR
    refine Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
      hρ hR countable_empty ?_ ?_
    · intro w hw
      have : ρ ≤ ‖w‖ := by simpa using hw.2
      exact (A.continuous.continuousAt.div B.continuous.continuousAt
        (hBne w this)).continuousWithinAt
    · intro w hw
      have : ρ < ‖w‖ := by simpa using hw.1.2
      exact (A.differentiable w).fun_div (B.differentiable w) (hBne w this.le)
  have h1 : (∮ w in C(0, ρ), (w - x)⁻¹ • (N₁.eval w / Q₁.eval w)) =
      ∮ w in C(0, ρ), (w - 0)⁻¹ • (A.eval w / B.eval w) := by
    refine circleIntegral.integral_congr hρ.le fun w hw => ?_
    have hw' : ‖w‖ = ρ := by simpa using hw
    have hw0 : w ≠ 0 := by rw [← norm_pos_iff, hw']; exact hρ
    simp only [hA, hB, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_zero, smul_eq_mul]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    field_simp
  rw [h1, ← norm_le_zero_iff]
  -- the integrand times the radius tends to zero
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  have hO := (Polynomial.isLittleO_cobounded_of_degree_lt hAB).def
    (show 0 < ε / (2 * π) by positivity)
  rw [← comap_norm_atTop, Filter.eventually_comap] at hO
  obtain ⟨R, hR, hRρ⟩ := (hO.and (Filter.eventually_ge_atTop ρ)).exists
  have hR0 : 0 < R := hρ.trans_le hRρ
  rw [← hrad R hRρ]
  have := circleIntegral.norm_integral_le_of_norm_le_const (c := (0 : ℂ))
    (f := fun w => (w - 0)⁻¹ • (A.eval w / B.eval w)) (C := R⁻¹ * (ε / (2 * π))) hR0.le ?_
  · refine this.trans (le_of_eq ?_)
    field_simp
  · intro w hw
    have hw' : ‖w‖ = R := by simpa using hw
    have h2 := hR w hw'
    have h3 : 0 < ‖B.eval w‖ := norm_pos_iff.2 (hBne w (by rw [hw']; exact hRρ))
    rw [norm_smul, norm_inv, sub_zero, hw', norm_div]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ h3).2 h2) (by positivity)

/-- The mean of the squared Cauchy kernel (Poisson kernel). -/
private lemma integral_kernel {ρ : ℝ} (hρ : 0 < ρ) {x : ℂ} (hx : ‖x‖ < ρ) :
    ∫ θ in 0..2 * π, (ρ / ‖circleMap 0 ρ θ - x‖) ^ 2 = 2 * π / (1 - ‖x‖ ^ 2 / ρ ^ 2) := by
  have h := DiffContOnCl.circleAverage_poissonKernel_smul' (f := fun _ => (1 : ℂ)) (c := 0)
    (R := ρ) (w := x) diffContOnCl_const (by simpa using hx)
  have hpos : 0 < ρ ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  rw [circleAverage_def] at h
  have h2 : ∀ θ : ℝ, ((‖circleMap 0 ρ θ - 0‖ ^ 2 - ‖x - 0‖ ^ 2) /
      ‖(circleMap 0 ρ θ - 0) - (x - 0)‖ ^ 2) • (1 : ℂ) =
      (((ρ ^ 2 - ‖x‖ ^ 2) / ρ ^ 2 * (ρ / ‖circleMap 0 ρ θ - x‖) ^ 2 : ℝ) : ℂ) := by
    intro θ
    simp only [sub_zero, norm_circleMap_zero, sq_abs, Complex.real_smul, mul_one]
    congr 1
    field_simp
  simp only [h2] at h
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_one, Complex.ofReal_inj] at h
  have h3 : 1 - ‖x‖ ^ 2 / ρ ^ 2 = (ρ ^ 2 - ‖x‖ ^ 2) / ρ ^ 2 := by field_simp
  rw [h3]
  field_simp at h ⊢
  linarith

/-- Cauchy–Schwarz for the Cauchy integral on the circle. -/
private lemma norm_circleIntegral_le {ρ : ℝ} (hρ : 0 < ρ) {F : ℂ → ℂ}
    (hF : ContinuousOn F (Metric.sphere 0 ρ)) {x : ℂ} (hx : ‖x‖ < ρ) {E : ℝ} (hE : 0 ≤ E)
    (h : ∫ θ in 0..2 * π, ‖F (circleMap 0 ρ θ)‖ ^ 2 ≤ 2 * π * E ^ 2) :
    ‖∮ w in C(0, ρ), (w - x)⁻¹ • F w‖ ≤ 2 * π * (E / √(1 - ‖x‖ ^ 2 / ρ ^ 2)) := by
  have hπ : (0 : ℝ) ≤ 2 * π := by positivity
  have hne : ∀ θ, ‖circleMap 0 ρ θ - x‖ ≠ 0 := by
    intro θ h0
    rw [norm_eq_zero, sub_eq_zero] at h0
    rw [← h0, norm_circleMap_zero, abs_of_pos hρ] at hx
    exact lt_irrefl _ hx
  have hFc : Continuous fun θ => ‖F (circleMap 0 ρ θ)‖ := by
    refine (hF.comp_continuous (continuous_circleMap 0 ρ) fun θ => ?_).norm
    simp [abs_of_pos hρ]
  have hKc : Continuous fun θ => ρ / ‖circleMap 0 ρ θ - x‖ :=
    continuous_const.div ((continuous_circleMap 0 ρ).sub continuous_const).norm hne
  have h1 : ‖∮ w in C(0, ρ), (w - x)⁻¹ • F w‖ ≤
      ∫ θ in 0..2 * π, ‖F (circleMap 0 ρ θ)‖ * (ρ / ‖circleMap 0 ρ θ - x‖) := by
    unfold circleIntegral
    refine (intervalIntegral.norm_integral_le_integral_norm hπ).trans (le_of_eq ?_)
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [deriv_circleMap, norm_smul, norm_inv, norm_mul, norm_circleMap_zero,
      Complex.norm_I, abs_of_pos hρ, mul_one]
    ring
  set μ := volume.restrict (Ioc (0 : ℝ) (2 * π)) with hμ
  have hmem : ∀ g : ℝ → ℝ, Continuous g → MemLp g (ENNReal.ofReal 2) μ := by
    intro g hg
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq hg.aestronglyMeasurable]
    exact (hg.pow 2).integrableOn_Ioc
  have h2 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (.of_forall fun θ => norm_nonneg (F (circleMap 0 ρ θ)))
    (.of_forall fun θ => (by positivity : 0 ≤ ρ / ‖circleMap 0 ρ θ - x‖))
    (hmem _ hFc) (hmem _ hKc)
  simp only [Real.rpow_ofNat, ← Real.sqrt_eq_rpow] at h2
  rw [hμ, ← intervalIntegral.integral_of_le hπ, ← intervalIntegral.integral_of_le hπ,
    ← intervalIntegral.integral_of_le hπ, integral_kernel hρ hx] at h2
  refine (h1.trans h2).trans ?_
  calc _ ≤ √(2 * π * E ^ 2) * √(2 * π / (1 - ‖x‖ ^ 2 / ρ ^ 2)) := by gcongr
    _ = _ := by
      rw [Real.sqrt_mul hπ, Real.sqrt_sq hE, Real.sqrt_div hπ]
      have := Real.mul_self_sqrt hπ
      linear_combination (E / √(1 - ‖x‖ ^ 2 / ρ ^ 2)) * this

/-- The projection for a fraction without poles on the circle. -/
private lemma exists_rational_close_inside_aux {ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 ρ)) {P Q : ℂ[X]} (hQ : Q ≠ 0) {d : ℕ}
    (hPd : P.natDegree ≤ d) (hQd : Q.natDegree ≤ d) {E : ℝ} (hE : 0 ≤ E)
    (hpole : ∀ w : ℂ, ‖w‖ = ρ → Q.eval w ≠ 0)
    (h : circleSq ρ (fun x => P.eval x / Q.eval x - f x) ≤ ENNReal.ofReal (E ^ 2)) :
    ∃ N D : ℂ[X], N.natDegree ≤ d ∧ D.natDegree ≤ d ∧ (∀ x : ℂ, ‖x‖ ≤ ρ → D.eval x ≠ 0) ∧
      ∀ x : ℂ, ‖x‖ < ρ → ‖N.eval x / D.eval x - f x‖ ≤ E / √(1 - ‖x‖ ^ 2 / ρ ^ 2) := by
  obtain ⟨Q₁, Q₂, rfl, hmon, hin, hout⟩ := exists_split hQ hpole
  have hQ₂ : Q₂ ≠ 0 := right_ne_zero_of_mul hQ
  have hcop : IsCoprime Q₁ Q₂ := by
    rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
    intro a
    by_cases ha : Q₁.eval a = 0
    · right; simpa using hout a (hin a ha).le
    · left; simpa using ha
  obtain ⟨N, N₁, hN, hN₁, hP⟩ := exists_partial_fraction hmon hcop hPd hQd
  refine ⟨N, Q₂, hN, ?_, hout, fun x hx => ?_⟩
  · rw [Polynomial.natDegree_mul hmon.ne_zero hQ₂] at hQd
    omega
  set F : ℂ → ℂ := fun x => P.eval x / (Q₁ * Q₂).eval x - f x with hFdef
  have hFc : ContinuousOn F (Metric.sphere 0 ρ) := by
    refine ContinuousOn.sub ?_ (hf.continuousOn.mono Metric.sphere_subset_closedBall)
    exact P.continuous.continuousOn.div (Q₁ * Q₂).continuous.continuousOn
      fun w hw => hpole w (by simpa using hw)
  -- the mean square as a real integral
  have hFcc : Continuous fun θ => ‖F (circleMap 0 ρ θ)‖ ^ 2 := by
    refine (hFc.comp_continuous (continuous_circleMap 0 ρ) fun θ => ?_).norm.pow 2
    simp [abs_of_pos hρ]
  have hint : ∫ θ in 0..2 * π, ‖F (circleMap 0 ρ θ)‖ ^ 2 ≤ 2 * π * E ^ 2 := by
    have hper : Function.Periodic (fun θ => ‖F (circleMap 0 ρ θ)‖ ^ 2) (2 * π) := fun θ => by
      simp only [periodic_circleMap 0 ρ θ]
    have h1 := hper.intervalIntegral_add_eq 0 (-π)
    rw [zero_add, show -π + 2 * π = π by ring] at h1
    rw [h1, intervalIntegral.integral_of_le (by linarith [pi_pos])]
    have h2 : circleSq ρ F =
        ENNReal.ofReal (1 / (2 * π) * ∫ θ in Ioc (-π) π, ‖F (circleMap 0 ρ θ)‖ ^ 2) := by
      unfold circleSq
      rw [ENNReal.ofReal_mul (by positivity),
        ofReal_integral_eq_lintegral_ofReal hFcc.integrableOn_Ioc
          (.of_forall fun θ => by positivity)]
      congr 1
      refine lintegral_congr fun θ => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [h2, ENNReal.ofReal_le_ofReal_iff (by positivity), one_div, inv_mul_le_iff₀
      (by positivity)] at h
    exact h
  have hbound := norm_circleIntegral_le hρ hFc hx hE hint
  -- Cauchy's formula
  have hxb : x ∈ Metric.ball (0 : ℂ) ρ := by simpa using hx
  have hd : DifferentiableOn ℂ (fun w => N.eval w / Q₂.eval w - f w) (Metric.closedBall 0 ρ) :=
    (N.differentiable.differentiableOn.fun_div Q₂.differentiable.differentiableOn
      fun w hw => hout w (by simpa using hw)).sub hf
  have hcauchy := hd.circleIntegral_sub_inv_smul hxb
  have hzero := circleIntegral_inside_eq_zero hρ hN₁ hin hx
  have hxne : ∀ w ∈ Metric.sphere (0 : ℂ) ρ, w - x ≠ 0 := by
    intro w hw h0
    rw [sub_eq_zero] at h0
    rw [h0, mem_sphere_zero_iff_norm] at hw
    exact hx.ne hw
  have hkc : ContinuousOn (fun w => (w - x)⁻¹) (Metric.sphere 0 ρ) :=
    ContinuousOn.inv₀ (by fun_prop) hxne
  have hsum : (∮ w in C(0, ρ), (w - x)⁻¹ • F w) =
      (2 * π * Complex.I : ℂ) • (N.eval x / Q₂.eval x - f x) := by
    have hadd := circleIntegral.integral_add (c := (0 : ℂ)) (R := ρ)
      (f := fun w => (w - x)⁻¹ • (N.eval w / Q₂.eval w - f w))
      (g := fun w => (w - x)⁻¹ • (N₁.eval w / Q₁.eval w)) ?_ ?_
    · rw [hzero, add_zero, hcauchy] at hadd
      rw [← hadd]
      refine circleIntegral.integral_congr hρ.le fun w hw => ?_
      have hw' : ‖w‖ = ρ := by simpa using hw
      have h1 : Q₁.eval w ≠ 0 := fun h0 => (hin w h0).ne hw'
      have h2 : Q₂.eval w ≠ 0 := hout w hw'.le
      have h3 : P.eval w / (Q₁ * Q₂).eval w = N.eval w / Q₂.eval w + N₁.eval w / Q₁.eval w := by
        rw [hP]
        simp only [Polynomial.eval_mul, Polynomial.eval_add]
        field_simp
      simp only [hFdef, h3, smul_eq_mul]
      ring
    · exact (hkc.smul (hd.continuousOn.mono Metric.sphere_subset_closedBall)).circleIntegrable
        hρ.le
    · refine (hkc.smul (N₁.continuous.continuousOn.div Q₁.continuous.continuousOn
        fun w hw h0 => ?_)).circleIntegrable hρ.le
      exact (hin w h0).ne (by simpa using hw)
  rw [hsum, norm_smul] at hbound
  have hn : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by simp [abs_of_pos pi_pos]
  rw [hn] at hbound
  exact le_of_mul_le_mul_left hbound (by positivity)

/-- **Projection.** `P / Q` has degree at most `d` and is close to `f` on the circle. Then there is
a rational function `N / D` of degree at most `d`, without poles in the closed disc, that is close
to `f` at each point of the open disc. -/
theorem exists_rational_close_inside {ρ r' : ℝ} (hρ : 0 < ρ) (hr : ρ < r') {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r')) {P Q : ℂ[X]} (hQ : Q ≠ 0) {d : ℕ}
    (hPd : P.natDegree ≤ d) (hQd : Q.natDegree ≤ d) {E : ℝ} (hE : 0 ≤ E)
    (h : circleSq ρ (fun x => P.eval x / Q.eval x - f x) ≤ ENNReal.ofReal (E ^ 2)) :
    ∃ N D : ℂ[X], N.natDegree ≤ d ∧ D.natDegree ≤ d ∧ (∀ x : ℂ, ‖x‖ ≤ ρ → D.eval x ≠ 0) ∧
      ∀ x : ℂ, ‖x‖ < ρ → ‖N.eval x / D.eval x - f x‖ ≤ E / √(1 - ‖x‖ ^ 2 / ρ ^ 2) := by
  classical
  have hsub : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.ball 0 r' :=
    Metric.closedBall_subset_ball hr
  -- divide both polynomials by their greatest common divisor
  set G := gcd P Q with hG
  have hG0 : G ≠ 0 := fun h0 => hQ ((gcd_eq_zero_iff _ _).1 h0).2
  obtain ⟨P', Q', hc, hP', hQ'⟩ : ∃ P' Q' : ℂ[X], IsCoprime P' Q' ∧ P = G * P' ∧ Q = G * Q' :=
    ⟨P / G, Q / G, isCoprime_div_gcd_div_gcd hQ,
      (EuclideanDomain.mul_div_cancel' hG0 (gcd_dvd_left P Q)).symm,
      (EuclideanDomain.mul_div_cancel' hG0 (gcd_dvd_right P Q)).symm⟩
  have hQ'0 : Q' ≠ 0 := by rintro rfl; exact hQ (by rw [hQ', mul_zero])
  have hP'd : P'.natDegree ≤ d := by
    by_cases h0 : P' = 0
    · simp [h0]
    rw [hP', Polynomial.natDegree_mul hG0 h0] at hPd
    omega
  have hQ'd : Q'.natDegree ≤ d := by
    rw [hQ', Polynomial.natDegree_mul hG0 hQ'0] at hQd
    omega
  have hsq : circleSq ρ (fun x => P.eval x / Q.eval x - f x) =
      circleSq ρ (fun x => P'.eval x / Q'.eval x - f x) := by
    refine circleSq_congr hρ hG0 fun w hw => ?_
    simp only [hP', hQ', Polynomial.eval_mul]
    rw [mul_div_mul_left _ _ hw]
  rw [hsq] at h
  exact exists_rational_close_inside_aux hρ (hf.mono hsub) hQ'0 hP'd hQ'd hE
    (fun w hw => eval_ne_zero_of_circleSq_ne_top hρ (hf.mono hsub).continuousOn hQ'0 hc
      (h.trans_lt ENNReal.ofReal_lt_top).ne hw) h

end DPLean
