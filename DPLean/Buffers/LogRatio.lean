import Mathlib

/-!
# A Newman-type inequality for polynomials

Let `0 < ℓ ≤ 1`, and let `H` have no zero on `[ℓ, 1]`. If `|H(-y)| ≤ e^(-κ) |H(y)|` on `[ℓ, 1]`, then
the degree of `H` is at least `2 κ log(1/ℓ) / π²`. Each root of `H` contributes at most `π² / 2` to the integral of
`log |H(y) / H(-y)|` with respect to `dy / y`.
-/

open MeasureTheory Set Real

namespace DPLean

/-! ### The integral of `log ((t + 1) / |t - 1|) / t` over `(0, ∞)` -/

/-- The worst-case integrand, for a root of modulus one. -/
private noncomputable def logKernel (t : ℝ) : ℝ := log ((t + 1) / |t - 1|) * t⁻¹

/-- `∑ 2 / (2 k + 1)² = π² / 4`. -/
private lemma hasSum_odd_sq :
    HasSum (fun k : ℕ => (2 : ℝ) / (2 * k + 1) ^ 2) (π ^ 2 / 4) := by
  have h := hasSum_zeta_two
  have he : HasSum (fun k : ℕ => (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2) (1 / 4 * (π ^ 2 / 6)) := by
    refine (h.mul_left (1 / 4)).congr_fun ?_
    intro k
    push_cast
    rw [mul_pow, one_div_mul_one_div]
    norm_num
  have hos : Summable (fun k : ℕ => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) :=
    h.summable.comp_injective (i := fun k : ℕ => 2 * k + 1) (fun a b hab => by simpa using hab)
  have hsum :=
    (HasSum.even_add_odd (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) he hos.hasSum).unique h
  have ho := hos.hasSum.mul_left 2
  have hv : 2 * ∑' k : ℕ, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 = π ^ 2 / 4 := by linarith
  rw [hv] at ho
  refine ho.congr_fun ?_
  intro k
  push_cast
  ring

/-- The part of the integral over `(0, 1)`, from the power series. -/
private lemma lintegral_logKernel_Ioo :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (logKernel t) = ENNReal.ofReal (π ^ 2 / 4) := by
  have h1 : ∀ t ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (logKernel t)
      = ∑' k : ℕ, ENNReal.ofReal (2 / (2 * k + 1) * t ^ (2 * k)) := by
    intro t ht
    have hs := (hasSum_log_sub_log_of_abs_lt_one
      (abs_lt.2 ⟨by linarith [ht.1], ht.2⟩ : |t| < 1)).mul_right t⁻¹
    have hG : (log (1 + t) - log (1 - t)) * t⁻¹ = logKernel t := by
      unfold logKernel
      rw [abs_sub_comm, abs_of_pos (by linarith [ht.2] : 0 < 1 - t),
        log_div (by linarith [ht.1]) (by linarith [ht.2]), add_comm t 1]
    rw [hG] at hs
    have hs' : HasSum (fun k : ℕ => (2 : ℝ) / (2 * k + 1) * t ^ (2 * k)) (logKernel t) := by
      refine hs.congr_fun ?_
      intro k
      have := ht.1.ne'
      field_simp
      ring
    rw [← hs'.tsum_eq]
    refine ENNReal.ofReal_tsum_of_nonneg (fun k => ?_) hs'.summable
    have := ht.1
    positivity
  rw [setLIntegral_congr_fun measurableSet_Ioo h1, lintegral_tsum (fun k => by fun_prop)]
  have h2 : ∀ k : ℕ, ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 / (2 * k + 1) * t ^ (2 * k))
      = ENNReal.ofReal (2 / (2 * k + 1) ^ 2) := by
    intro k
    rw [← ofReal_integral_eq_lintegral_ofReal, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      integral_pow]
    · congr 1
      push_cast
      rw [one_pow, zero_pow (by omega)]
      field_simp
      ring
    · have hc : Continuous fun t : ℝ => (2 : ℝ) / (2 * k + 1) * t ^ (2 * k) := by fun_prop
      exact (hc.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have := ht.1
      positivity
  simp_rw [h2]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hasSum_odd_sq.summable,
    hasSum_odd_sq.tsum_eq]

/-- The part of the integral over `(1, ∞)`, from `t ↦ 1 / t`. -/
private lemma lintegral_logKernel_Ioi_one :
    ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (logKernel t) = ENNReal.ofReal (π ^ 2 / 4) := by
  have himg : (fun t : ℝ => t⁻¹) '' Ioo 0 1 = Ioi 1 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (one_lt_inv₀ ht.1).2 ht.2
    · intro hx
      have hx' : (1 : ℝ) < x := hx
      exact ⟨x⁻¹, ⟨by positivity, inv_lt_one_of_one_lt₀ hx'⟩, inv_inv x⟩
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun t ht => (hasDerivAt_inv ht.1.ne').hasDerivWithinAt) (inv_injective.injOn),
    ← lintegral_logKernel_Ioo]
  refine setLIntegral_congr_fun measurableSet_Ioo ?_
  intro t ht
  have h0 := ht.1
  have h1 : 0 < 1 - t := by linarith [ht.2]
  have habs : |t⁻¹ - 1| = (1 - t) / t := by
    rw [show t⁻¹ - 1 = (1 - t) / t by field_simp]
    exact abs_of_pos (by positivity)
  have hq : (t⁻¹ + 1) / |t⁻¹ - 1| = (t + 1) / |t - 1| := by
    rw [habs, abs_sub_comm t 1, abs_of_pos h1]
    field_simp
    ring
  simp only
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  unfold logKernel
  rw [hq, abs_neg, abs_of_pos (by positivity : 0 < (t ^ 2)⁻¹), inv_inv]
  field_simp

private lemma lintegral_logKernel :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (logKernel t) = ENNReal.ofReal (π ^ 2 / 2) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), lintegral_union measurableSet_Ioi
    (Ioc_disjoint_Ioi le_rfl), setLIntegral_congr Ioo_ae_eq_Ioc.symm, lintegral_logKernel_Ioo,
    lintegral_logKernel_Ioi_one, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- The scaled integral, for a root of modulus `R`. -/
private lemma lintegral_logKernel_scaled {R : ℝ} (hR : 0 < R) :
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (log ((y + R) / |y - R|) * y⁻¹)
      = ENNReal.ofReal (π ^ 2 / 2) := by
  have himg : (fun t : ℝ => R * t) '' Ioi 0 = Ioi 0 := by
    rw [image_mul_left_Ioi hR, mul_zero]
  conv_lhs => rw [← himg]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun _ => R) measurableSet_Ioi
    (fun t _ => by simpa using ((hasDerivAt_id t).const_mul R).hasDerivWithinAt)
    ((mul_right_injective₀ hR.ne').injOn), ← lintegral_logKernel]
  refine setLIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  have h0 : 0 < t := ht
  have hq : (R * t + R) / |R * t - R| = (t + 1) / |t - 1| := by
    rw [show R * t + R = R * (t + 1) by ring, show R * t - R = R * (t - 1) by ring, abs_mul,
      abs_of_pos hR, mul_div_mul_left _ _ hR.ne']
  simp only
  rw [hq, abs_of_pos hR, ← ENNReal.ofReal_mul hR.le]
  congr 1
  unfold logKernel
  field_simp

/-! ### One root -/

/-- Triangle inequality: the worst root of modulus `R` is `-R`. -/
private lemma log_root_le (a : ℂ) {y : ℝ} (hy : 0 < y) (hya : y ≠ ‖a‖) :
    log (‖(y : ℂ) - a‖ / ‖(y : ℂ) + a‖) ≤ log ((y + ‖a‖) / |y - ‖a‖|) := by
  have hd : 0 < |y - ‖a‖| := abs_pos.2 (sub_ne_zero.2 hya)
  have hny : ‖(y : ℂ)‖ = y := by simp [abs_of_pos hy]
  have h1 : ‖(y : ℂ) - a‖ ≤ y + ‖a‖ := (norm_sub_le (y : ℂ) a).trans_eq (by rw [hny])
  have h2 : |y - ‖a‖| ≤ ‖(y : ℂ) + a‖ := by
    have := abs_norm_sub_norm_le (y : ℂ) (-a)
    rwa [hny, norm_neg, sub_neg_eq_add] at this
  rcases (norm_nonneg ((y : ℂ) - a)).eq_or_lt with h0 | h0
  · rw [← h0, zero_div, log_zero]
    refine log_nonneg ((one_le_div hd).2 ?_)
    rw [abs_le]
    constructor <;> linarith [norm_nonneg a]
  · exact log_le_log (div_pos h0 (hd.trans_le h2)) (div_le_div₀ (by positivity) h1 hd h2)

private lemma log_kernel_nonneg {R y : ℝ} (hR : 0 ≤ R) (hy : 0 < y) :
    0 ≤ log ((y + R) / |y - R|) * y⁻¹ := by
  refine mul_nonneg ?_ (by positivity)
  rcases eq_or_ne y R with h | h
  · simp [h]
  · refine log_nonneg ((one_le_div (abs_pos.2 (sub_ne_zero.2 h))).2 ?_)
    rw [abs_le]
    constructor <;> linarith

/-- One root contributes at most `π² / 2`. -/
theorem integral_log_root_le (a : ℂ) {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) :
    ∫ y in ℓ..1, log (‖(y : ℂ) - a‖ / ‖(y : ℂ) + a‖) * y⁻¹ ≤ π ^ 2 / 2 := by
  rcases eq_or_ne a 0 with rfl | ha
  · have : ∀ y : ℝ, log (‖(y : ℂ) - 0‖ / ‖(y : ℂ) + 0‖) * y⁻¹ = 0 := by
      intro y
      rcases eq_or_ne y 0 with rfl | hy
      · simp
      · rw [sub_zero, add_zero, div_self (by simpa using hy), log_one, zero_mul]
    simp only [this, intervalIntegral.integral_zero]
    positivity
  have hR : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hsub : Ioc ℓ 1 ⊆ Ioi (0 : ℝ) := fun y hy => hℓ.trans hy.1
  set g : ℝ → ℝ := fun y => log ((y + ‖a‖) / |y - ‖a‖|) * y⁻¹ with hg
  have hgm : Measurable g := by
    rw [hg]
    fun_prop
  have hg0 : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact log_kernel_nonneg hR.le hy
  have hgi : IntegrableOn g (Ioi 0) := by
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hg0, lintegral_logKernel_scaled hR]
    exact ENNReal.ofReal_lt_top
  have hgv : ∫ y in Ioi (0 : ℝ), g y = π ^ 2 / 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae hg0 hgm.aestronglyMeasurable,
      lintegral_logKernel_scaled hR, ENNReal.toReal_ofReal (by positivity)]
  rw [intervalIntegral.integral_of_le hℓ1]
  refine le_trans ?_ (hgv ▸ setIntegral_mono_set hgi hg0 hsub.eventuallyLE)
  by_cases hi : IntegrableOn (fun y : ℝ => log (‖(y : ℂ) - a‖ / ‖(y : ℂ) + a‖) * y⁻¹) (Ioc ℓ 1)
  · refine integral_mono_ae hi (hgi.mono_set hsub) ?_
    have hne : ∀ᵐ y : ℝ ∂volume.restrict (Ioc ℓ 1), y ≠ ‖a‖ :=
      ae_restrict_of_ae (Measure.ae_ne volume ‖a‖)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with y hy hya
    have hy0 : 0 < y := hsub hy
    exact mul_le_mul_of_nonneg_right (log_root_le a hy0 hya) (by positivity)
  · rw [integral_undef hi]
    exact setIntegral_nonneg measurableSet_Ioc fun y hy => log_kernel_nonneg hR.le (hsub hy)

/-! ### All roots -/

/-- The integrand of one root is integrable. -/
private lemma intervalIntegrable_log_root (a : ℂ) {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) :
    IntervalIntegrable (fun y : ℝ => log (‖(y : ℂ) - a‖ / ‖(y : ℂ) + a‖) * y⁻¹) volume ℓ 1 := by
  have hm : ∀ b : ℂ, IntervalIntegrable (fun y : ℝ => log ‖(y : ℂ) - b‖) volume ℓ 1 := by
    intro b
    refine MeromorphicOn.intervalIntegrable_log_norm (f := fun y : ℝ => (y : ℂ) - b) ?_
    intro y _
    have h1 : AnalyticAt ℝ (fun y : ℝ => (y : ℂ)) y := Complex.ofRealCLM.analyticAt y
    exact (h1.sub analyticAt_const).meromorphicAt
  have hinv : ContinuousOn (fun y : ℝ => y⁻¹) (uIcc ℓ 1) := by
    rw [uIcc_of_le hℓ1]
    exact continuousOn_inv₀.mono fun y hy => (hℓ.trans_le hy.1).ne'
  have hd := ((hm a).sub (hm (-a))).mul_continuousOn hinv
  refine hd.congr_ae ?_
  have h1 : ∀ᵐ y : ℝ ∂volume.restrict (uIoc ℓ 1), y ≠ ‖a‖ :=
    ae_restrict_of_ae (Measure.ae_ne volume ‖a‖)
  filter_upwards [h1, ae_restrict_mem measurableSet_uIoc] with y hy hyI
  rw [uIoc_of_le hℓ1] at hyI
  have hy0 : 0 < y := hℓ.trans hyI.1
  have hny : ‖(y : ℂ)‖ = y := by simp [abs_of_pos hy0]
  have e1 : (y : ℂ) - a ≠ 0 := by
    intro h
    exact hy (by rw [← sub_eq_zero.1 h, hny])
  have e2 : (y : ℂ) + a ≠ 0 := by
    intro h
    exact hy (by rw [← norm_neg a, ← eq_neg_of_add_eq_zero_left h, hny])
  simp only [sub_neg_eq_add]
  rw [log_div (norm_ne_zero_iff.2 e1) (norm_ne_zero_iff.2 e2)]

/-- The sum over a multiset of roots. -/
private lemma integral_sum_roots_le (s : Multiset ℂ) {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) :
    IntervalIntegrable
      (fun y : ℝ => (s.map fun a => log (‖(y : ℂ) - a‖ / ‖(y : ℂ) + a‖) * y⁻¹).sum) volume ℓ 1 ∧
    ∫ y in ℓ..1, (s.map fun a => log (‖(y : ℂ) - a‖ / ‖(y : ℂ) + a‖) * y⁻¹).sum
      ≤ s.card * (π ^ 2 / 2) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := intervalIntegrable_log_root a hℓ hℓ1
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    refine ⟨ha.add ih.1, ?_⟩
    rw [intervalIntegral.integral_add ha ih.1]
    push_cast
    linarith [ih.2, integral_log_root_le a hℓ hℓ1]

/-- If `H(y) ≠ 0` and `H(-y) ≠ 0`, then `log |H(y) / H(-y)|` is a sum over the roots. -/
private lemma log_ratio_eq_sum {H : Polynomial ℂ} (hH : H ≠ 0) (y : ℂ) (h1 : H.eval y ≠ 0)
    (h2 : H.eval (-y) ≠ 0) :
    log (‖H.eval y‖ / ‖H.eval (-y)‖)
      = (H.roots.map fun a => log (‖y - a‖ / ‖y + a‖)).sum := by
  have hs := IsAlgClosed.splits H
  have hlc : ‖H.leadingCoeff‖ ≠ 0 := by simpa using hH
  -- absolute values of the two products
  have key : ∀ s : Multiset ℂ, (∀ a ∈ s, y - a ≠ 0) → (∀ a ∈ s, y + a ≠ 0) →
      log (‖(s.map fun a => y - a).prod‖ / ‖(s.map fun a => -y - a).prod‖)
        = (s.map fun a => log (‖y - a‖ / ‖y + a‖)).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      intro p1 p2
      have q1 := p1 a (Multiset.mem_cons_self a s)
      have q2 := p2 a (Multiset.mem_cons_self a s)
      have r1 : ∀ b ∈ s, y - b ≠ 0 := fun b hb => p1 b (Multiset.mem_cons_of_mem hb)
      have r2 : ∀ b ∈ s, y + b ≠ 0 := fun b hb => p2 b (Multiset.mem_cons_of_mem hb)
      have n1 : ‖(s.map fun a => y - a).prod‖ ≠ 0 := by
        rw [norm_ne_zero_iff]
        refine Multiset.prod_ne_zero ?_
        simpa [Multiset.mem_map, sub_eq_zero] using fun h => r1 y h (sub_self y)
      have n2 : ‖(s.map fun a => -y - a).prod‖ ≠ 0 := by
        rw [norm_ne_zero_iff]
        refine Multiset.prod_ne_zero ?_
        intro h
        obtain ⟨b, hb, hb0⟩ := Multiset.mem_map.1 h
        exact r2 b hb (by linear_combination -hb0)
      have e : ‖-y - a‖ = ‖y + a‖ := by rw [← norm_neg]; congr 1; ring
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, norm_mul]
      rw [← ih r1 r2, e, mul_div_mul_comm, log_mul]
      · exact div_ne_zero (norm_ne_zero_iff.2 q1) (norm_ne_zero_iff.2 q2)
      · exact div_ne_zero n1 n2
  have hroot : ∀ a ∈ H.roots, H.eval a = 0 := fun a ha => (Polynomial.mem_roots hH).1 ha
  rw [← key H.roots, hs.eval_eq_prod_roots y, hs.eval_eq_prod_roots (-y), norm_mul, norm_mul,
    mul_div_mul_left _ _ hlc]
  · intro a ha h
    exact h1 (by rw [sub_eq_zero.1 h]; exact hroot a ha)
  · intro a ha h
    exact h2 (by rw [neg_eq_of_add_eq_zero_right h]; exact hroot a ha)

/-- **Degree bound.** -/
theorem natDegree_ge_of_ratio {H : Polynomial ℂ} (hH : H ≠ 0) {ℓ κ : ℝ} (hℓ : 0 < ℓ)
    (hℓ1 : ℓ ≤ 1)
    (h : ∀ y ∈ Icc ℓ 1, exp κ * ‖H.eval (-(y : ℂ))‖ ≤ ‖H.eval (y : ℂ)‖)
    (hne : ∀ y ∈ Icc ℓ 1, H.eval (y : ℂ) ≠ 0) :
    κ * log (1 / ℓ) ≤ H.natDegree * (π ^ 2 / 2) := by
  obtain ⟨hint, hle⟩ := integral_sum_roots_le H.roots hℓ hℓ1
  rw [Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits H)] at hle
  refine le_trans ?_ hle
  have h0 : (0 : ℝ) ∉ uIcc ℓ 1 := by
    rw [uIcc_of_le hℓ1]
    exact fun h => absurd h.1 (not_le.2 hℓ)
  have hκ : κ * log (1 / ℓ) = ∫ y in ℓ..1, κ * y⁻¹ := by
    rw [intervalIntegral.integral_const_mul, integral_inv h0]
  rw [hκ]
  -- `H(-y) = 0` only at finitely many points
  have hfin : {y : ℝ | H.eval (-(y : ℂ)) = 0}.Finite := by
    refine ((H.roots.toFinset.finite_toSet).preimage
      (f := fun y : ℝ => -(y : ℂ)) ?_).subset ?_
    · exact fun x _ y _ hxy => by simpa using hxy
    · intro y hy
      simpa [hH] using hy
  have hae : ∀ᵐ y : ℝ, H.eval (-(y : ℂ)) ≠ 0 := by
    have := hfin.measure_zero volume
    rw [ae_iff]
    simpa using this
  refine intervalIntegral.integral_mono_ae_restrict hℓ1 ?_ hint ?_
  · exact (intervalIntegral.intervalIntegrable_inv (fun y hy => ne_of_mem_of_not_mem hy h0)
      continuousOn_id).const_mul κ
  · filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hae] with y hy hy'
    have hy0 : 0 < y := hℓ.trans_le hy.1
    rw [Multiset.sum_map_mul_right, ← log_ratio_eq_sum hH (y : ℂ) (hne y hy) hy']
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hp : 0 < ‖H.eval (-(y : ℂ))‖ := norm_pos_iff.2 hy'
    rw [le_log_iff_exp_le (div_pos (norm_pos_iff.2 (hne y hy)) hp), le_div_iff₀ hp]
    exact h y hy

end DPLean
