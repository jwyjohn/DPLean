import Mathlib

/-!
# Scalar inequalities for the change of measure

These inequalities are used in `OrderLargeK.lean`. The variable `r` is the posterior probability of one label, `q` is its mean, and `ρ` is its
variance divided by `q (1 - q)`.
-/

open MeasureTheory

namespace DPLean

/-- A bounded measurable function is integrable for a probability measure. -/
private lemma integrable_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {f : Ω → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x ≤ 1) : Integrable f ν := by
  refine Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]
  exact h1 x

/-- `E r (1 - r) = q (1 - q) - Var r`. -/
private lemma integral_mul_one_sub {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {r : Ω → ℝ} (hm : Measurable r) (h0 : ∀ x, 0 ≤ r x)
    (h1 : ∀ x, r x < 1) {q : ℝ} (hq : ∫ x, r x ∂ν = q) :
    ∫ x, r x * (1 - r x) ∂ν = q * (1 - q) - ∫ x, (r x - q) ^ 2 ∂ν := by
  have hi : Integrable r ν := integrable_of_mem_Icc hm h0 fun x => (h1 x).le
  have hi2 : Integrable (fun x => r x * (1 - r x)) ν :=
    integrable_of_mem_Icc (by fun_prop) (fun x => mul_nonneg (h0 x) (by linarith [h1 x]))
      (fun x => by nlinarith [h0 x, h1 x])
  have e : ∀ x, (r x - q) ^ 2 = ((1 - 2 * q) * r x + q ^ 2) - r x * (1 - r x) := fun x => by ring
  have hc : Integrable (fun _ : Ω => q ^ 2) ν := integrable_const _
  have hl : Integrable (fun x => (1 - 2 * q) * r x) ν := hi.const_mul _
  have e1 : ∫ x, ((1 - 2 * q) * r x + q ^ 2) - r x * (1 - r x) ∂ν
      = ∫ x, (1 - 2 * q) * r x + q ^ 2 ∂ν - ∫ x, r x * (1 - r x) ∂ν :=
    integral_sub (hl.add hc) hi2
  simp_rw [e]
  rw [e1, integral_add hl hc, integral_const_mul, hq]
  simp
  ring

/-- `E r (1 - r) > 0` when `0 ≤ r < 1` and `E r > 0`. -/
private lemma integral_mul_one_sub_pos {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {r : Ω → ℝ} (hm : Measurable r) (h0 : ∀ x, 0 ≤ r x)
    (h1 : ∀ x, r x < 1) {q : ℝ} (hq0 : 0 < q) (hq : ∫ x, r x ∂ν = q) :
    0 < ∫ x, r x * (1 - r x) ∂ν := by
  have hnn : ∀ x, 0 ≤ r x * (1 - r x) := fun x => mul_nonneg (h0 x) (by linarith [h1 x])
  have hi2 : Integrable (fun x => r x * (1 - r x)) ν :=
    integrable_of_mem_Icc (by fun_prop) hnn (fun x => by nlinarith [h0 x, h1 x])
  refine lt_of_le_of_ne (integral_nonneg hnn) fun h => ?_
  have hz := (integral_eq_zero_iff_of_nonneg hnn hi2).1 h.symm
  have hr : r =ᵐ[ν] 0 := by
    filter_upwards [hz] with x hx
    rcases mul_eq_zero.1 hx with h | h
    · exact h
    · linarith [h1 x]
  rw [integral_congr_ae hr] at hq
  simp at hq
  linarith

/-- The normalized variance is in `[0, 1)`. -/
theorem label_variance_mem {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {r : Ω → ℝ} (hm : Measurable r)
    (h0 : ∀ x, 0 ≤ r x) (h1 : ∀ x, r x < 1) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hq : ∫ x, r x ∂ν = q) :
    (∫ x, (r x - q) ^ 2 ∂ν) / (q * (1 - q)) ∈ Set.Ico (0 : ℝ) 1 := by
  have hδ : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
  have h := integral_mul_one_sub hm h0 h1 hq
  have hpos := integral_mul_one_sub_pos hm h0 h1 hq0 hq
  refine ⟨div_nonneg (integral_nonneg fun x => sq_nonneg _) hδ.le, ?_⟩
  rw [div_lt_one hδ]
  linarith

/-- **The change of the odds.** -/
theorem label_odds {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {r : Ω → ℝ} (hm : Measurable r)
    (h0 : ∀ x, 0 ≤ r x) (h1 : ∀ x, r x < 1) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hq : ∫ x, r x ∂ν = q) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hs : s * ∫ x, (1 - r x) ^ (1 + α) ∂ν = (1 - s) * ∫ x, r x * (1 - r x) ^ α ∂ν) :
    (1 - (∫ x, (r x - q) ^ 2 ∂ν) / (q * (1 - q))) ^ (-α) ≤ q * (1 - s) / ((1 - q) * s) := by
  have hδ : 0 < 1 - q := by linarith
  have hqδ : 0 < q * (1 - q) := mul_pos hq0 hδ
  have hρ1 := (label_variance_mem hm h0 h1 hq0 hq1 hq).2
  have hE := integral_mul_one_sub hm h0 h1 hq
  set ρ := (∫ x, (r x - q) ^ 2 ∂ν) / (q * (1 - q)) with hρ
  have hV : ∫ x, (r x - q) ^ 2 ∂ν = ρ * (q * (1 - q)) := by rw [hρ]; field_simp
  have hρ' : 0 < 1 - ρ := by linarith
  -- `c` is the mean of `1 - r` under the measure `r dν / q`.
  set c := (1 - q) * (1 - ρ) with hc
  have hc0 : 0 < c := mul_pos hδ hρ'
  have hEc : ∫ x, r x * (1 - r x) ∂ν = q * c := by rw [hE, hV, hc]; ring
  have hi : Integrable r ν := integrable_of_mem_Icc hm h0 fun x => (h1 x).le
  have hi2 : Integrable (fun x => r x * (1 - r x)) ν :=
    integrable_of_mem_Icc (by fun_prop) (fun x => mul_nonneg (h0 x) (by linarith [h1 x]))
      (fun x => by nlinarith [h0 x, h1 x])
  have hr0 : ∀ x, 0 ≤ 1 - r x := fun x => by linarith [h1 x]
  have hr1 : ∀ x, 1 - r x ≤ 1 := fun x => by linarith [h0 x]
  -- The lower bound of the first integral (tangent line of a convex power).
  have hA : (1 - q) ^ (1 + α) ≤ ∫ x, (1 - r x) ^ (1 + α) ∂ν := by
    have hiA : Integrable (fun x => (1 - r x) ^ (1 + α)) ν :=
      integrable_of_mem_Icc (by fun_prop) (fun x => Real.rpow_nonneg (hr0 x) _)
        (fun x => Real.rpow_le_one (hr0 x) (hr1 x) (by linarith))
    set a := (1 - q) ^ (1 + α) with ha
    have ha0 : 0 < a := Real.rpow_pos_of_pos hδ _
    have hle : ∀ x, a * (1 + (1 + α) * (q / (1 - q))) - a * ((1 + α) / (1 - q)) * r x
        ≤ (1 - r x) ^ (1 + α) := fun x => by
      have hb := one_add_mul_self_le_rpow_one_add (s := (1 - r x) / (1 - q) - 1)
        (by linarith [div_nonneg (hr0 x) hδ.le]) (p := 1 + α) (by linarith)
      rw [add_sub_cancel, Real.div_rpow (hr0 x) hδ.le, ← ha, le_div_iff₀ ha0] at hb
      refine le_trans (le_of_eq ?_) hb
      field_simp
      ring
    have hl : Integrable (fun x => a * ((1 + α) / (1 - q)) * r x) ν := hi.const_mul _
    have hk : Integrable (fun _ : Ω => a * (1 + (1 + α) * (q / (1 - q)))) ν := integrable_const _
    have := integral_mono (hk.sub hl) hiA hle
    simp only [Pi.sub_apply] at this
    rw [integral_sub hk hl, integral_const, integral_const_mul, hq] at this
    refine le_trans (le_of_eq ?_) this
    simp
    field_simp
    ring
  -- The upper bound of the second integral (tangent line of a concave power).
  have hB : ∫ x, r x * (1 - r x) ^ α ∂ν ≤ q * c ^ α := by
    have hiB : Integrable (fun x => r x * (1 - r x) ^ α) ν :=
      integrable_of_mem_Icc (by fun_prop)
        (fun x => mul_nonneg (h0 x) (Real.rpow_nonneg (hr0 x) _))
        (fun x => (mul_le_of_le_one_right (h0 x)
          (Real.rpow_le_one (hr0 x) (hr1 x) hα0.le)).trans (h1 x).le)
    set a := c ^ α with ha
    have ha0 : 0 < a := Real.rpow_pos_of_pos hc0 _
    have hle : ∀ x, r x * (1 - r x) ^ α
        ≤ a * (1 - α) * r x + a * (α / c) * (r x * (1 - r x)) := fun x => by
      have hb := rpow_one_add_le_one_add_mul_self (s := (1 - r x) / c - 1)
        (by linarith [div_nonneg (hr0 x) hc0.le]) (p := α) hα0.le hα1
      rw [add_sub_cancel, Real.div_rpow (hr0 x) hc0.le, ← ha, div_le_iff₀ ha0] at hb
      refine le_trans (mul_le_mul_of_nonneg_left hb (h0 x)) (le_of_eq ?_)
      field_simp
      ring
    have hl : Integrable (fun x => a * (1 - α) * r x) ν := hi.const_mul _
    have hk : Integrable (fun x => a * (α / c) * (r x * (1 - r x))) ν := hi2.const_mul _
    have := integral_mono hiB (hl.add hk) hle
    simp only [Pi.add_apply] at this
    rw [integral_add hl hk, integral_const_mul, integral_const_mul, hq, hEc] at this
    refine le_trans this (le_of_eq ?_)
    field_simp
    ring
  -- Combine the two bounds with the equation for `s`.
  have hs1' : 0 < 1 - s := by linarith
  have hd0 : 0 < (1 - q) ^ α := Real.rpow_pos_of_pos hδ _
  have hp0 : 0 < (1 - ρ) ^ α := Real.rpow_pos_of_pos hρ' _
  have h3 : s * (1 - q) ^ (1 + α) ≤ (1 - s) * (q * c ^ α) :=
    (mul_le_mul_of_nonneg_left hA hs0.le).trans
      (hs.le.trans (mul_le_mul_of_nonneg_left hB hs1'.le))
  rw [hc, Real.mul_rpow hδ.le hρ'.le, Real.rpow_add hδ, Real.rpow_one] at h3
  have h4 : s * (1 - q) ≤ (1 - s) * q * (1 - ρ) ^ α := by
    refine le_of_mul_le_mul_right ?_ hd0
    linarith
  rw [Real.rpow_neg hρ'.le, inv_eq_one_div, div_le_div_iff₀ hp0 (mul_pos hδ hs0)]
  linarith

/-- `x ↦ exp (-x) - 1 + x` is increasing on `x ≥ 0`. -/
private lemma psi_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.exp (-x) - 1 + x ≤ Real.exp (-y) - 1 + y := by
  -- `exp (-x) - exp (-y) = exp (-x) (1 - exp (-(y - x))) ≤ y - x`
  have h1 : Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h3 := Real.add_one_le_exp (-(y - x))
  have h4 := Real.exp_pos (-x)
  rw [h1]
  nlinarith

/-- `exp (-x) - 1 + x ≥ 0`. -/
private lemma psi_nonneg (x : ℝ) : 0 ≤ Real.exp (-x) - 1 + x := by
  linarith [Real.add_one_le_exp (-x)]

/-- `ψ (α x) ≥ α² ψ x` for `ψ x = exp (-x) - 1 + x`, `0 ≤ α ≤ 1` and `x ≥ 0`. -/
private lemma psi_scale {α x : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hx : 0 ≤ x) :
    α ^ 2 * (Real.exp (-x) - 1 + x) ≤ Real.exp (-(α * x)) - 1 + α * x := by
  let F : ℝ → ℝ := fun y => Real.exp (-(α * y)) - 1 + α * y - α ^ 2 * (Real.exp (-y) - 1 + y)
  have hd : ∀ y, HasDerivAt F
      (α * ((1 - Real.exp (-(α * y))) - α * (1 - Real.exp (-y)))) y := fun y => by
    have h1 : HasDerivAt (fun y : ℝ => α * y) α y := by simpa using (hasDerivAt_id y).const_mul α
    have h2 : HasDerivAt F _ y := ((h1.neg.exp.sub_const 1).add h1).sub
      ((((hasDerivAt_id y).neg.exp.sub_const 1).add (hasDerivAt_id y)).const_mul (α ^ 2))
    refine h2.congr_deriv ?_
    simp
    ring
  have hmono : MonotoneOn F (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y _ => ?_
    rw [(hd y).deriv]
    refine mul_nonneg hα0 ?_
    -- convexity of `exp`: `exp (-α y) ≤ α exp (-y) + (1 - α)`
    have := convexOn_exp.2 (Set.mem_univ (-y)) (Set.mem_univ 0) hα0 (sub_nonneg.2 hα1)
      (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one, mul_neg] at this
    linarith
  have h := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp only [F, mul_zero, neg_zero, Real.exp_zero] at h
  linarith

/-- The lower bound of the exponent: `δ x + log (q + δ exp (-x)) ≥ q δ (exp (-x) - 1 + x)`. -/
private lemma exponent_lower {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x) :
    q * (1 - q) * (Real.exp (-x) - 1 + x)
      ≤ (1 - q) * x + Real.log (q + (1 - q) * Real.exp (-x)) := by
  have hδ : 0 < 1 - q := by linarith
  let F : ℝ → ℝ := fun y => (1 - q) * y + Real.log (q + (1 - q) * Real.exp (-y))
    - q * (1 - q) * (Real.exp (-y) - 1 + y)
  have hD : ∀ y, 0 < q + (1 - q) * Real.exp (-y) := fun y => by positivity
  have hd : ∀ y, HasDerivAt F ((1 - q) + (-((1 - q) * Real.exp (-y))) /
      (q + (1 - q) * Real.exp (-y)) - q * (1 - q) * (1 - Real.exp (-y))) y := fun y => by
    have h0 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-y)) y := by
      simpa using (hasDerivAt_id y).neg.exp
    have h1 : HasDerivAt (fun y : ℝ => (1 - q) * y) (1 - q) y := by
      simpa using (hasDerivAt_id y).const_mul (1 - q)
    have h2 := ((h0.const_mul (1 - q)).const_add q).log (hD y).ne'
    have h3 : HasDerivAt F _ y := (h1.add h2).sub
      (((h0.sub_const 1).add (hasDerivAt_id y)).const_mul (q * (1 - q)))
    refine h3.congr_deriv ?_
    ring
  have hmono : MonotoneOn F (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [(hd y).deriv]
    rw [interior_Ici] at hy
    have he : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [Set.mem_Ioi.1 hy])
    have hDy := hD y
    have hD1 : q + (1 - q) * Real.exp (-y) ≤ 1 := by nlinarith
    have e : (1 - q) + (-((1 - q) * Real.exp (-y))) / (q + (1 - q) * Real.exp (-y))
        = q * (1 - q) * (1 - Real.exp (-y)) / (q + (1 - q) * Real.exp (-y)) := by
      field_simp
      ring
    rw [e, sub_nonneg, le_div_iff₀ hDy]
    exact mul_le_of_le_one_right
      (mul_nonneg (mul_pos hq0 hδ).le (by linarith)) hD1
  have h := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp [F] at h
  linarith

/-- **The comparison of the two exponents.** -/
theorem label_exponent {q α ρ s T : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hs0 : 0 < s)
    (hs1 : s < 1) (hT : 0 < T) (hu : (1 - ρ) ^ (-α) ≤ q * (1 - s) / ((1 - q) * s)) (hv : 2 ≤ (1 + α) * α * (T * q * (1 - q))) :
    α * (2 * (-Real.log (1 - ρ) - ρ))
      ≤ (1 + α) * T * (Real.log (q * (q / s) + (1 - q) * ((1 - q) / (1 - s))) - q * Real.log (q / s)
          - (1 - q) * Real.log ((1 - q) / (1 - s))) := by
  have hδ : 0 < 1 - q := by linarith
  have hs1' : 0 < 1 - s := by linarith
  have hρ' : 0 < 1 - ρ := by linarith
  set u := Real.log (q * (1 - s) / ((1 - q) * s)) with hudef
  set l := -Real.log (1 - ρ) with hl
  have hl0 : 0 ≤ l := by
    have := Real.log_nonpos hρ'.le (by linarith)
    linarith
  have hul : α * l ≤ u := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hρ' _) hu
    rw [Real.log_rpow hρ'] at this
    rw [hl]
    linarith
  have hu0 : 0 ≤ u := (mul_nonneg hα0.le hl0).trans hul
  -- The bracket is `(1 - q) u + log (q + (1 - q) exp (-u))`.
  have hbr : Real.log (q * (q / s) + (1 - q) * ((1 - q) / (1 - s))) - q * Real.log (q / s)
      - (1 - q) * Real.log ((1 - q) / (1 - s))
      = (1 - q) * u + Real.log (q + (1 - q) * Real.exp (-u)) := by
    have he : Real.exp (-u) = (1 - q) * s / (q * (1 - s)) := by
      rw [hudef, ← Real.log_inv, Real.exp_log (by positivity), inv_div]
    have hX : 0 < q * (q / s) + (1 - q) * ((1 - q) / (1 - s)) := by positivity
    have e : q + (1 - q) * Real.exp (-u)
        = (s / q) * (q * (q / s) + (1 - q) * ((1 - q) / (1 - s))) := by
      rw [he]
      field_simp
    rw [e, Real.log_mul (div_pos hs0 hq0).ne' hX.ne', hudef,
      Real.log_div (mul_pos hq0 hs1').ne' (mul_pos hδ hs0).ne', Real.log_mul hq0.ne' hs1'.ne',
      Real.log_mul hδ.ne' hs0.ne', Real.log_div hs0.ne' hq0.ne', Real.log_div hq0.ne' hs0.ne',
      Real.log_div hδ.ne' hs1'.ne']
    ring
  have hψl : Real.exp (-l) - 1 + l = l - ρ := by
    rw [hl, neg_neg, Real.exp_log hρ']
    ring
  have hψ0 : 0 ≤ l - ρ := hψl ▸ psi_nonneg l
  have h1 := psi_scale hα0.le hα1 hl0
  have h2 := psi_mono (mul_nonneg hα0.le hl0) hul
  have h3 := exponent_lower hq0 hq1 hu0
  rw [hψl] at h1
  rw [hbr]
  have hqδ : 0 < q * (1 - q) := mul_pos hq0 hδ
  have hTα : 0 < (1 + α) * T := by positivity
  calc α * (2 * (l - ρ)) = 2 * (α * (l - ρ)) := by ring
    _ ≤ (1 + α) * α * (T * q * (1 - q)) * (α * (l - ρ)) :=
        mul_le_mul_of_nonneg_right hv (mul_nonneg hα0.le hψ0)
    _ = (1 + α) * T * (q * (1 - q) * (α ^ 2 * (l - ρ))) := by ring
    _ ≤ (1 + α) * T * (q * (1 - q) * (Real.exp (-u) - 1 + u)) := by
        have := h1.trans h2
        gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 hTα.le

end DPLean
