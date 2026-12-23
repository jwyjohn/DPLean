import DPLean.Allocation.Balanced.Defs

/-!
# A quadratic correction for a fractional moment

For `0 < α < 1` and `y ≥ 0`, the function `1 + α (y - 1) - y ^ α` is at least
`(α (1 − α) / 2) (y − 1)² / (1 + θ (y − 1))` with `θ = (2 − α) / 3`.
For bounded measurable `W ≥ 0` with `E[W] = 1`, any bounded measurable test function
`U` gives an upper bound for `E[W^(1 + α)]` in terms of mixed moments of `W` and `U`.
-/

open MeasureTheory ProbabilityTheory Finset

namespace DPLean

/-- For `y > 0`, the right side minus the left side is convex in `y`. Its value and
first derivative vanish at `y = 1`. -/
private lemma rpow_tangent_remainder_pos {α y : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hy : 0 < y) :
    α * (1 - α) / 2 * ((y - 1) ^ 2 / (1 + (2 - α) / 3 * (y - 1))) ≤ 1 + α * (y - 1) - y ^ α := by
  set θ := (2 - α) / 3 with hθ
  have hθ0 : 0 < θ := by rw [hθ]; linarith
  have hθ1 : θ < 1 := by rw [hθ]; linarith
  have hD : ∀ x : ℝ, 0 < x → 0 < 1 + θ * (x - 1) := fun x hx => by nlinarith [mul_pos hθ0 hx]
  set f : ℝ → ℝ := fun x => 1 + α * (x - 1) - x ^ α - α * (1 - α) / 2 * ((x - 1) ^ 2 / (1 + θ * (x - 1))) with hf
  set f' : ℝ → ℝ := fun x => α - α * x ^ (α - 1)
    - α * (1 - α) / 2 * ((1 - ((1 + θ * (x - 1)) ^ 2)⁻¹) / θ) with hf'
  set f'' : ℝ → ℝ := fun x => α * (1 - α) * (x ^ (α - 2) - ((1 + θ * (x - 1)) ^ 3)⁻¹) with hf''
  have hd1 : ∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x := fun x hx => by
    have hDx := hD x hx
    have e0 : HasDerivAt (fun x : ℝ => x - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have e1 : HasDerivAt (fun x : ℝ => 1 + θ * (x - 1)) (θ * 1) x := (e0.const_mul θ).const_add 1
    have e2 : HasDerivAt (fun x : ℝ => 1 + α * (x - 1)) (α * 1) x := (e0.const_mul α).const_add 1
    have e3 := Real.hasDerivAt_rpow_const (x := x) (p := α) (Or.inl hx.ne')
    have e4 := ((e0.pow 2).div e1 hDx.ne').const_mul (α * (1 - α) / 2)
    refine ((e2.sub e3).sub e4).congr_deriv ?_
    have e5 : (2 * (x - 1) * (1 + θ * (x - 1)) - (x - 1) ^ 2 * θ) / (1 + θ * (x - 1)) ^ 2
        = (1 - ((1 + θ * (x - 1)) ^ 2)⁻¹) / θ := by
      generalize hE : 1 + θ * (x - 1) = E at hDx
      have ht : x - 1 = (E - 1) / θ := by rw [← hE]; field_simp; ring
      rw [ht]
      field_simp
      ring
    rw [hf']; simp only
    rw [← e5]
    simp
  have hd2 : ∀ x : ℝ, 0 < x → HasDerivAt f' (f'' x) x := fun x hx => by
    have hDx := hD x hx
    have e0 : HasDerivAt (fun x : ℝ => x - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have e1 : HasDerivAt (fun x : ℝ => 1 + θ * (x - 1)) (θ * 1) x := (e0.const_mul θ).const_add 1
    have e3 := (Real.hasDerivAt_rpow_const (x := x) (p := α - 1) (Or.inl hx.ne')).const_mul α
    have e4 := ((((e1.pow 2).inv (pow_ne_zero 2 hDx.ne')).const_sub 1).div_const θ).const_mul (α * (1 - α) / 2)
    refine ((e3.const_sub α).sub e4).congr_deriv ?_
    rw [hf'']; simp only
    rw [show α - 1 - 1 = α - 2 by ring]
    simp only [Pi.pow_apply]
    generalize 1 + θ * (x - 1) = E at hDx
    simp
    field_simp
    ring
  -- the sign of the second derivative is the Bernoulli inequality
  have hd3 : ∀ x : ℝ, 0 < x → 0 ≤ f'' x := fun x hx => by
    have hDx := hD x hx
    have e1 : x ^ θ ≤ 1 + θ * (x - 1) := by
      have := rpow_one_add_le_one_add_mul_self (s := x - 1) (by linarith) hθ0.le hθ1.le
      simpa using this
    have e2 : x ^ (2 - α) ≤ (1 + θ * (x - 1)) ^ 3 := by
      have e3 : x ^ (2 - α) = (x ^ θ) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, hθ]; congr 1; push_cast; ring
      rw [e3]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hx.le _) e1 3
    have e4 : x ^ (α - 2) = (x ^ (2 - α))⁻¹ := by rw [← Real.rpow_neg hx.le]; congr 1; ring
    rw [hf'']; simp only
    rw [e4]
    exact mul_nonneg (mul_nonneg hα0.le (by linarith))
      (sub_nonneg.2 (inv_anti₀ (Real.rpow_pos_of_pos hx _) e2))
  have hmono : MonotoneOn f' (Set.Ioi 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0) (fun x hx => (hd2 x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd2 x (by simpa using hx)).hasDerivWithinAt) (fun x hx => hd3 x (by simpa using hx))
  have h1 : f' 1 = 0 := by rw [hf']; simp
  have h0 : f 1 = 0 := by rw [hf]; simp
  have key : 0 ≤ f y := by
    rcases le_total y 1 with h | h
    · have := antitoneOn_of_hasDerivWithinAt_nonpos (f := f) (f' := f') (convex_Icc y 1)
        (fun x hx => (hd1 x (hy.trans_le hx.1)).continuousAt.continuousWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          exact (hd1 x (hy.trans hx.1)).hasDerivWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          exact h1 ▸ hmono (hy.trans hx.1) (Set.mem_Ioi.2 one_pos) hx.2.le)
      exact h0 ▸ this (Set.left_mem_Icc.2 h) (Set.right_mem_Icc.2 h) h
    · have := monotoneOn_of_hasDerivWithinAt_nonneg (f := f) (f' := f') (convex_Icc 1 y)
        (fun x hx => (hd1 x (one_pos.trans_le hx.1)).continuousAt.continuousWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          exact (hd1 x (one_pos.trans hx.1)).hasDerivWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          exact h1 ▸ hmono (Set.mem_Ioi.2 one_pos) (one_pos.trans hx.1) hx.1.le)
      exact h0 ▸ this (Set.left_mem_Icc.2 h) (Set.right_mem_Icc.2 h) h
  rw [hf] at key
  exact sub_nonneg.1 key

/-- The remainder of the tangent line of `y ^ α` at `1`. -/
theorem rpow_tangent_remainder {α y : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hy : 0 ≤ y) :
    α * (1 - α) / 2 * (y - 1) ^ 2 ≤ (1 + (2 - α) / 3 * (y - 1)) * (1 + α * (y - 1) - y ^ α) := by
  rcases hy.eq_or_lt with rfl | hy
  · rw [Real.zero_rpow hα0.ne']
    nlinarith [mul_pos hα0 (sub_pos.2 hα1)]
  · have hD : 0 < 1 + (2 - α) / 3 * (y - 1) := by nlinarith [mul_pos (show 0 < 2 - α by linarith) hy]
    have h := mul_le_mul_of_nonneg_left (rpow_tangent_remainder_pos hα0 hα1 hy) hD.le
    refine le_trans (le_of_eq ?_) h
    generalize 1 + (2 - α) / 3 * (y - 1) = D at hD
    field_simp

/-- The pointwise form of the corrected bound. -/
private lemma rpow_le_corrected {α y : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hy : 0 ≤ y) (u : ℝ) :
    y ^ (1 + α) ≤ y + α * (y ^ 2 - y) - α * (1 - α) / 2 * (2 * (y * (y - 1) * u)
      - ((1 + α) / 3 * (y * u ^ 2) + (2 - α) / 3 * (y ^ 2 * u ^ 2))) := by
  have hD : 0 < 1 + (2 - α) / 3 * (y - 1) := by nlinarith [mul_nonneg (show 0 ≤ 2 - α by linarith) hy]
  have h := rpow_tangent_remainder hα0 hα1 hy
  set D := 1 + (2 - α) / 3 * (y - 1) with hDd
  have hκ : 0 ≤ α * (1 - α) / 2 := by have := mul_pos hα0 (sub_pos.2 hα1); linarith
  have h1 : α * (1 - α) / 2 * (2 * (y - 1) * u - D * u ^ 2) ≤ 1 + α * (y - 1) - y ^ α := by
    refine le_of_mul_le_mul_left ?_ hD
    refine le_trans ?_ h
    have : 0 ≤ α * (1 - α) / 2 * (y - 1 - D * u) ^ 2 := mul_nonneg hκ (sq_nonneg _)
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hy
  rw [Real.rpow_one_add' hy (by linarith)]
  rw [hDd] at h2
  linarith

/-- For `0 < α < 1`, bound `E[W^(1 + α)]` for bounded measurable `W ≥ 0` of mean one
and any bounded measurable test function `U`. -/
theorem fractional_moment_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {W U : Ω → ℝ}
    (hW : Measurable W) (hU : Measurable U) (hW0 : ∀ x, 0 ≤ W x) {B : ℝ} (hWB : ∀ x, W x ≤ B) (hUB : ∀ x, |U x| ≤ B)
    (h1 : ∫ x, W x ∂ν = 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ x, W x ^ (1 + α) ∂ν ≤ 1 + (1 + α) * α / 2 * (∫ x, W x ^ 2 ∂ν - 1 + (1 - α) / (1 + α)
      * (∫ x, W x ^ 2 ∂ν - 1 - 2 * ∫ x, W x * (W x - 1) * U x ∂ν + (1 + α) / 3 * ∫ x, W x * U x ^ 2 ∂ν
        + (2 - α) / 3 * ∫ x, W x ^ 2 * U x ^ 2 ∂ν)) := by
  have hWa : ∀ x, |W x| ≤ B := fun x => by rw [abs_of_nonneg (hW0 x)]; exact hWB x
  have hW1 : ∀ x, |W x - 1| ≤ B + 1 := fun x => (abs_sub _ _).trans (by simpa using hWa x)
  have hB : ∀ x : Ω, 0 ≤ B := fun x => (abs_nonneg _).trans (hWa x)
  have hU2 : ∀ x, |U x ^ 2| ≤ B ^ 2 := fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hUB x) 2
  have hW2 : ∀ x, |W x ^ 2| ≤ B ^ 2 := fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hWa x) 2
  have i1 : Integrable W ν := Integrable.of_bound hW.aestronglyMeasurable B (ae_of_all _ hWa)
  have i2 : Integrable (fun x => W x ^ 2) ν := Integrable.of_bound (by fun_prop) (B ^ 2) (ae_of_all _ hW2)
  have i3 : Integrable (fun x => W x * (W x - 1) * U x) ν :=
    Integrable.of_bound (by fun_prop) (B * (B + 1) * B) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have := hB x
      exact mul_le_mul (mul_le_mul (hWa x) (hW1 x) (abs_nonneg _) this) (hUB x) (abs_nonneg _) (by positivity))
  have i4 : Integrable (fun x => W x * U x ^ 2) ν :=
    Integrable.of_bound (by fun_prop) (B * B ^ 2) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hWa x) (hU2 x) (abs_nonneg _) (hB x))
  have i5 : Integrable (fun x => W x ^ 2 * U x ^ 2) ν :=
    Integrable.of_bound (by fun_prop) (B ^ 2 * B ^ 2) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hW2 x) (hU2 x) (abs_nonneg _) (by positivity))
  have i6 : Integrable (fun x => W x ^ (1 + α)) ν :=
    Integrable.of_bound (hW.pow_const _).aestronglyMeasurable (B ^ (1 + α)) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hW0 x) _)]
      exact Real.rpow_le_rpow (hW0 x) (hWB x) (by linarith))
  have j1 : Integrable (fun x => W x + α * (W x ^ 2 - W x)) ν := i1.add ((i2.sub i1).const_mul _)
  have j2 : Integrable (fun x => (1 + α) / 3 * (W x * U x ^ 2) + (2 - α) / 3 * (W x ^ 2 * U x ^ 2)) ν :=
    (i4.const_mul _).add (i5.const_mul _)
  have j3 : Integrable (fun x => 2 * (W x * (W x - 1) * U x)
      - ((1 + α) / 3 * (W x * U x ^ 2) + (2 - α) / 3 * (W x ^ 2 * U x ^ 2))) ν := (i3.const_mul _).sub j2
  have h := integral_mono i6 (j1.sub (j3.const_mul (α * (1 - α) / 2)))
    fun x => rpow_le_corrected hα0 hα1 (hW0 x) (U x)
  refine h.trans (le_of_eq ?_)
  have k1 : ∫ x, (W x + α * (W x ^ 2 - W x)) ∂ν = ∫ x, W x ∂ν + α * (∫ x, W x ^ 2 ∂ν - ∫ x, W x ∂ν) := by
    rw [integral_add i1 (g := fun x => α * (W x ^ 2 - W x)) ((i2.sub i1).const_mul α), integral_const_mul,
      integral_sub i2 i1]
  simp only [Pi.sub_apply]
  rw [integral_sub j1 (j3.const_mul _), integral_const_mul, integral_sub (i3.const_mul _) j2,
    integral_add (i4.const_mul _) (i5.const_mul _), k1, integral_const_mul, integral_const_mul, integral_const_mul, h1]
  field_simp
  ring

end DPLean
