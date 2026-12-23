import Mathlib

/-!
# A product inequality for moments of an order between `3/2` and `2`

Let `V` and `B` be independent, measurable and positive random variables with the mean `1`. All their real powers are integrable. Let `B ≥ q` for
a number `q` in `(0, 1)`. For each order `p` in `[3/2, 2)`,

`E (B + q (V - 1)) ^ p ≤ E B ^ p * E (1 + q (V - 1)) ^ p`,

if `V` and `B` have the property `E W ^ (-1/2) ≤ E W ^ (3/2)`. For a likelihood ratio `W` this property says that the Rényi divergence of the
order `3/2` in the add direction is at most the one in the remove direction. The inequality is strict if neither `V` nor `B` is constant almost
everywhere (`block_rpow_lt`).

Proof. Put `b = 2 - p`. For `x ≥ q` compare `E (x + q (V - 1)) ^ p - x ^ p` with a multiple of `x ^ (-b)`. The difference `J x` is zero at
`x = 1`. It is concave on `[q, 1]`. For `x > 1` its derivative is at most the derivative at `1`: where `J` is convex, the limit of the derivative
gives the bound. So `J` is below its tangent at `1`. Take the mean for `x = B`.
-/

open MeasureTheory ProbabilityTheory

namespace DPLean

section Helpers

open Set

/-! ### Powers and the kernel of the remainder -/

/-- The tangent of a negative power at `1`. -/
private lemma blk_tangent_one {w s : ℝ} (hw : 0 < w) (hs : s ≤ 0) : 1 + s * (w - 1) ≤ w ^ s := by
  rw [Real.rpow_def_of_pos hw]
  nlinarith [Real.add_one_le_exp (Real.log w * s), Real.log_le_sub_one_of_pos hw]

/-- The tangent of a negative power at `w`. -/
private lemma blk_tangent {u w s : ℝ} (hu : 0 < u) (hw : 0 < w) (hs : s ≤ 0) :
    w ^ s + s * w ^ (s - 1) * (u - w) ≤ u ^ s := by
  have h := mul_le_mul_of_nonneg_left (blk_tangent_one (div_pos hu hw) hs) (Real.rpow_pos_of_pos hw s).le
  rw [← Real.mul_rpow hw.le (div_pos hu hw).le, mul_div_cancel₀ _ hw.ne'] at h
  refine le_trans (le_of_eq ?_) h
  rw [Real.rpow_sub_one hw.ne']
  field_simp

/-- `w ^ (-b) * (w ^ 2 - 1)` is at least its value for `b = 1/2`. -/
private lemma blk_order {w s r : ℝ} (hw : 0 < w) (hsr : s ≤ r) :
    w ^ (s + 2) - w ^ s ≤ w ^ (r + 2) - w ^ r := by
  have e : ∀ a : ℝ, w ^ (a + 2) = w ^ a * w ^ 2 := fun a => by
    rw [Real.rpow_add hw]; norm_cast
  rw [e, e]
  rcases le_total 1 w with h | h
  · have := mul_nonneg (sub_nonneg.2 (Real.rpow_le_rpow_of_exponent_le h hsr)) (sub_nonneg.2 (one_le_pow₀ (n := 2) h))
    linarith
  · have := mul_nonneg (sub_nonneg.2 (Real.rpow_le_rpow_of_exponent_ge hw h hsr)) (sub_nonneg.2 (pow_le_one₀ (n := 2) hw.le h))
    linarith

private lemma blk_base_pos {l t d : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hd : -1 < d) :
    0 < 1 + l * t * d := by
  have h0 : 0 ≤ l * t := mul_nonneg hl0 ht0
  have h1 : l * t ≤ 1 := by nlinarith
  rcases h0.eq_or_lt with h | h
  · rw [← h]; norm_num
  · nlinarith [mul_pos h (by linarith : 0 < 1 + d)]

/-- The kernel of the remainder of the order two. -/
private noncomputable def blkKer (k l d : ℝ) : ℝ := d ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) * (1 + l * t * d) ^ (-k)

private lemma blk_cont (k : ℝ) {l d : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hd : -1 < d) :
    ContinuousOn (fun t : ℝ => (1 - t) * (1 + l * t * d) ^ (-k)) (Icc 0 1) := by
  refine ContinuousOn.mul (by fun_prop) (ContinuousOn.rpow_const (by fun_prop) fun t ht => ?_)
  exact Or.inl (blk_base_pos hl0 hl1 ht.1 ht.2 hd).ne'

private lemma blk_int (k : ℝ) {l d : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hd : -1 < d) :
    IntervalIntegrable (fun t : ℝ => (1 - t) * (1 + l * t * d) ^ (-k)) volume 0 1 :=
  (blk_cont k hl0 hl1 hd).intervalIntegrable_of_Icc zero_le_one

/-- The closed form of the kernel. -/
private lemma blkKer_eq (k : ℝ) {l d : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hd : -1 < d) :
    (1 + l * d) ^ (2 - k) = 1 + (2 - k) * l * d + (2 - k) * (1 - k) * l ^ 2 * blkKer k l d := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun t : ℝ => (1 - t) * ((2 - k) * (l * d) * (1 + l * t * d) ^ (1 - k)) + (1 + l * t * d) ^ (2 - k))
    (f' := fun t : ℝ => ((2 - k) * (1 - k) * (l * d) ^ 2) * ((1 - t) * (1 + l * t * d) ^ (-k))) ?_
    ((blk_int k hl0 hl1 hd).const_mul _)
  · rw [intervalIntegral.integral_const_mul] at h
    simp only [mul_one, mul_zero, zero_mul, add_zero, Real.one_rpow, sub_self, sub_zero, one_mul, zero_add] at h
    unfold blkKer
    linear_combination -h
  · intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hp := (blk_base_pos hl0 hl1 ht.1 ht.2 hd).ne'
    have h0 : HasDerivAt (fun t : ℝ => 1 + l * t * d) (l * d) t := by
      simpa using (((hasDerivAt_id t).const_mul l).mul_const d).const_add 1
    have h1 := (h0.rpow_const (p := 1 - k) (Or.inl hp)).const_mul ((2 - k) * (l * d))
    have h2 := h0.rpow_const (p := 2 - k) (Or.inl hp)
    have h3 := (((hasDerivAt_id t).const_sub 1).mul h1).add h2
    refine h3.congr_deriv ?_
    have e1 : 1 - k - 1 = -k := by ring
    have e2 : 2 - k - 1 = 1 - k := by ring
    simp only [id, e1, e2]
    ring

/-- A linear relation between powers gives the same relation between the kernels. -/
private lemma blkKer_comb {k₁ k₂ k₃ k₄ l₁ l₂ l₃ l₄ a₁ a₂ a₃ a₄ d : ℝ} (h1 : l₁ ∈ Icc (0 : ℝ) 1) (h2 : l₂ ∈ Icc (0 : ℝ) 1)
    (h3 : l₃ ∈ Icc (0 : ℝ) 1) (h4 : l₄ ∈ Icc (0 : ℝ) 1) (hd : -1 < d)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ a₁ * (1 + l₁ * t * d) ^ (-k₁) + a₂ * (1 + l₂ * t * d) ^ (-k₂) +
      a₃ * (1 + l₃ * t * d) ^ (-k₃) + a₄ * (1 + l₄ * t * d) ^ (-k₄)) :
    0 ≤ a₁ * blkKer k₁ l₁ d + a₂ * blkKer k₂ l₂ d + a₃ * blkKer k₃ l₃ d + a₄ * blkKer k₄ l₄ d ∧
    (d ≠ 0 → (0 < a₁ * (1 + l₁ * (1 / 2) * d) ^ (-k₁) + a₂ * (1 + l₂ * (1 / 2) * d) ^ (-k₂) +
      a₃ * (1 + l₃ * (1 / 2) * d) ^ (-k₃) + a₄ * (1 + l₄ * (1 / 2) * d) ^ (-k₄)) →
      0 < a₁ * blkKer k₁ l₁ d + a₂ * blkKer k₂ l₂ d + a₃ * blkKer k₃ l₃ d + a₄ * blkKer k₄ l₄ d) := by
  have i1 := (blk_int k₁ h1.1 h1.2 hd).const_mul a₁
  have i2 := (blk_int k₂ h2.1 h2.2 hd).const_mul a₂
  have i3 := (blk_int k₃ h3.1 h3.2 hd).const_mul a₃
  have i4 := (blk_int k₄ h4.1 h4.2 hd).const_mul a₄
  have c1 := (blk_cont k₁ h1.1 h1.2 hd).const_mul a₁
  have c2 := (blk_cont k₂ h2.1 h2.2 hd).const_mul a₂
  have c3 := (blk_cont k₃ h3.1 h3.2 hd).const_mul a₃
  have c4 := (blk_cont k₄ h4.1 h4.2 hd).const_mul a₄
  have key : a₁ * blkKer k₁ l₁ d + a₂ * blkKer k₂ l₂ d + a₃ * blkKer k₃ l₃ d + a₄ * blkKer k₄ l₄ d =
      d ^ 2 * ∫ t in (0 : ℝ)..1, (a₁ * ((1 - t) * (1 + l₁ * t * d) ^ (-k₁)) + a₂ * ((1 - t) * (1 + l₂ * t * d) ^ (-k₂)) +
        a₃ * ((1 - t) * (1 + l₃ * t * d) ^ (-k₃)) + a₄ * ((1 - t) * (1 + l₄ * t * d) ^ (-k₄))) := by
    rw [intervalIntegral.integral_add ((i1.add i2).add i3) i4, intervalIntegral.integral_add (i1.add i2) i3,
      intervalIntegral.integral_add i1 i2]
    simp only [intervalIntegral.integral_const_mul, blkKer]
    ring
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ a₁ * ((1 - t) * (1 + l₁ * t * d) ^ (-k₁)) + a₂ * ((1 - t) * (1 + l₂ * t * d) ^ (-k₂)) +
        a₃ * ((1 - t) * (1 + l₃ * t * d) ^ (-k₃)) + a₄ * ((1 - t) * (1 + l₄ * t * d) ^ (-k₄)) := by
    intro t ht
    have := mul_nonneg (sub_nonneg.2 ht.2) (h t ht)
    linarith
  rw [key]
  refine ⟨mul_nonneg (sq_nonneg d) (intervalIntegral.integral_nonneg zero_le_one hn), fun hd0 hs => ?_⟩
  refine mul_pos (by positivity) ?_
  have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (f := fun _ => (0 : ℝ))
    zero_lt_one continuousOn_const (((c1.add c2).add c3).add c4) (fun t ht => hn t ⟨ht.1.le, ht.2⟩)
    ⟨1 / 2, by norm_num, by simp only [Pi.add_apply]; linarith⟩
  simpa using this

/-! The relations between the powers. -/

private lemma blk_rel_mid {w s : ℝ} (hw : 0 < w) : 0 ≤ 1 * w ^ (-s) + 1 * w ^ (-(s + 2)) + (-2) * w ^ (-(s + 1)) := by
  have e1 : w ^ (-s) = w ^ (-(s + 2)) * w ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hw]; congr 1; push_cast; ring
  have e2 : w ^ (-(s + 1)) = w ^ (-(s + 2)) * w := by
    rw [← Real.rpow_add_one hw.ne']; congr 1; ring
  rw [e1, e2]
  have := mul_nonneg (Real.rpow_pos_of_pos hw (-(s + 2))).le (sq_nonneg (w - 1))
  linarith

private lemma blk_rel_scale {q v s : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hv : -1 < v) (hs : 0 < s) :
    0 ≤ 1 * (1 + q * v) ^ (-s) + (-1) * (1 + q * v) ^ (-(s + 2)) + (-q) * (1 + v) ^ (-s) + q * (1 + v) ^ (-(s + 2)) ∧
    (v ≠ 0 →
    0 < 1 * (1 + q * v) ^ (-s) + (-1) * (1 + q * v) ^ (-(s + 2)) + (-q) * (1 + v) ^ (-s) + q * (1 + v) ^ (-(s + 2))) := by
  have hw : 0 < 1 + v := by linarith
  have hu : 0 < 1 + q * v := by nlinarith
  have e : ∀ x : ℝ, 0 < x → x ^ (-s) - x ^ (-(s + 2)) = (x - 1) * (x ^ (-(s + 1)) + x ^ (-(s + 2))) := by
    intro x hx
    have e1 : x ^ (-s) = x ^ (-(s + 2)) * x ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx]; congr 1; push_cast; ring
    have e2 : x ^ (-(s + 1)) = x ^ (-(s + 2)) * x := by
      rw [← Real.rpow_add_one hx.ne']; congr 1; ring
    rw [e1, e2]; ring
  have e' : 1 * (1 + q * v) ^ (-s) + (-1) * (1 + q * v) ^ (-(s + 2)) + (-q) * (1 + v) ^ (-s) + q * (1 + v) ^ (-(s + 2)) =
      q * (v * (((1 + q * v) ^ (-(s + 1)) - (1 + v) ^ (-(s + 1))) + ((1 + q * v) ^ (-(s + 2)) - (1 + v) ^ (-(s + 2))))) := by
    linear_combination e _ hu - q * e _ hw
  rw [e']
  have hstrict : v ≠ 0 → 0 < q * (v * (((1 + q * v) ^ (-(s + 1)) - (1 + v) ^ (-(s + 1))) +
      ((1 + q * v) ^ (-(s + 2)) - (1 + v) ^ (-(s + 2))))) := by
    intro hv0
    refine mul_pos hq0 ?_
    rcases lt_or_gt_of_ne hv0 with h | h
    · have h' : 1 + v < 1 + q * v := by nlinarith
      have h1 := Real.rpow_lt_rpow_of_neg hw h' (z := -(s + 1)) (by linarith)
      have h2 := Real.rpow_lt_rpow_of_neg hw h' (z := -(s + 2)) (by linarith)
      exact mul_pos_of_neg_of_neg h (by linarith)
    · have h' : 1 + q * v < 1 + v := by nlinarith
      have h1 := Real.rpow_lt_rpow_of_neg hu h' (z := -(s + 1)) (by linarith)
      have h2 := Real.rpow_lt_rpow_of_neg hu h' (z := -(s + 2)) (by linarith)
      exact mul_pos h (by linarith)
  refine ⟨?_, hstrict⟩
  by_cases hv0 : v = 0
  · simp [hv0]
  · exact (hstrict hv0).le

private lemma blk_rel_tangent {q v s : ℝ} (hu : 0 < 1 + q * v) (hw : 0 < 1 + v) (hs : 0 < s) :
    0 ≤ 1 * (1 + q * v) ^ (-s) + (-1) * (1 + v) ^ (-s) + (s * (1 - q)) * (1 + v) ^ (-(s + 1)) +
      (-(s * (1 - q))) * (1 + v) ^ (-s) := by
  have h := blk_tangent hu hw (s := -s) (by linarith)
  have e1 : (1 + v) ^ (-s) = (1 + v) ^ (-(s + 1)) * (1 + v) := by
    rw [← Real.rpow_add_one hw.ne']; congr 1; ring
  have e2 : -s - 1 = -(s + 1) := by ring
  rw [e2] at h
  have : s * (1 - q) * (1 + v) ^ (-s) = s * (1 - q) * ((1 + v) ^ (-(s + 1)) * (1 + v)) := by rw [← e1]
  linarith

private lemma blk_rel_convex {u w θ s : ℝ} (hu : 0 < u) (hw : 0 < w) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hs : 0 < s) :
    (θ * u + (1 - θ) * w) ^ (-s) ≤ θ * u ^ (-s) + (1 - θ) * w ^ (-s) := by
  have hm : 0 < θ * u + (1 - θ) * w := by
    rcases hθ0.eq_or_lt with h | h
    · rw [← h]; linarith
    · have := mul_pos h hu
      have := mul_nonneg (sub_nonneg.2 hθ1) hw.le
      linarith
  have h1 := mul_le_mul_of_nonneg_left (blk_tangent hu hm (s := -s) (by linarith)) hθ0
  have h2 := mul_le_mul_of_nonneg_left (blk_tangent hw hm (s := -s) (by linarith)) (sub_nonneg.2 hθ1)
  linarith

/-! ### The means of the kernels -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma blk_interp_pos {l v : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hv : 0 < v) : 0 < 1 + l * (v - 1) := by
  have := blk_base_pos hl0 hl1 zero_le_one le_rfl (show -1 < v - 1 by linarith)
  simpa using this

private lemma blk_interp_rpow_le {l v : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hv : 0 < v) (s : ℝ) :
    (1 + l * (v - 1)) ^ s ≤ 1 + v ^ s := by
  have hp := blk_interp_pos hl0 hl1 hv
  have h0 := (Real.rpow_pos_of_pos hv s).le
  have mono : ∀ x : ℝ, 0 < x → (0 ≤ s → 1 + l * (v - 1) ≤ x) → (s ≤ 0 → x ≤ 1 + l * (v - 1)) →
      (1 + l * (v - 1)) ^ s ≤ x ^ s := by
    intro x hx h1 h2
    rcases le_total 0 s with hs | hs
    · exact Real.rpow_le_rpow hp.le (h1 hs) hs
    · exact Real.rpow_le_rpow_of_nonpos hx (h2 hs) hs
  have key : (1 + l * (v - 1)) ^ s ≤ 1 ^ s ∨ (1 + l * (v - 1)) ^ s ≤ v ^ s := by
    rcases le_total 0 s with hs | hs <;> rcases le_total 1 v with h | h
    · exact Or.inr (Real.rpow_le_rpow hp.le (by nlinarith) hs)
    · exact Or.inl (Real.rpow_le_rpow hp.le (by nlinarith) hs)
    · exact Or.inl (Real.rpow_le_rpow_of_nonpos one_pos (by nlinarith) hs)
    · exact Or.inr (Real.rpow_le_rpow_of_nonpos hv (by nlinarith) hs)
  rw [Real.one_rpow] at key
  rcases key with h | h <;> linarith

private lemma blk_interp_integrable {V : Ω → ℝ} (hVm : Measurable V) (hV0 : ∀ x, 0 < V x)
    (hVi : ∀ s : ℝ, Integrable (fun x => V x ^ s) μ) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (s : ℝ) :
    Integrable (fun x => (1 + l * (V x - 1)) ^ s) μ := by
  refine ((integrable_const (1 : ℝ)).add (hVi s)).mono'
    (((hVm.sub_const 1).const_mul l).const_add 1 |>.pow_const s).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos (blk_interp_pos hl0 hl1 (hV0 x)) s).le]
  exact blk_interp_rpow_le hl0 hl1 (hV0 x) s

/-- The mean of the kernel. -/
private noncomputable def blkK (μ : Measure Ω) (V : Ω → ℝ) (k l : ℝ) : ℝ := ∫ x, blkKer k l (V x - 1) ∂μ

private lemma blkKer_integrable {V : Ω → ℝ} (hVm : Measurable V) (hV0 : ∀ x, 0 < V x)
    (hVi : ∀ s : ℝ, Integrable (fun x => V x ^ s) μ) {k l : ℝ} (hk : (2 - k) * (1 - k) ≠ 0) (hl0 : 0 < l) (hl1 : l ≤ 1) :
    Integrable (fun x => blkKer k l (V x - 1)) μ := by
  have hV : Integrable V μ := by simpa using hVi 1
  have h : Integrable (fun x => ((2 - k) * (1 - k) * l ^ 2)⁻¹ *
      ((1 + l * (V x - 1)) ^ (2 - k) - (1 + (2 - k) * l * (V x - 1)))) μ :=
    ((blk_interp_integrable hVm hV0 hVi hl0.le hl1 _).sub ((integrable_const _).add
      ((hV.sub (integrable_const _)).const_mul _))).const_mul _
  refine h.congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [blkKer_eq k hl0.le hl1 (show -1 < V x - 1 by linarith [hV0 x]), add_sub_cancel_left, ← mul_assoc,
    inv_mul_cancel₀ (mul_ne_zero hk (pow_ne_zero 2 hl0.ne')), one_mul]

private lemma blkK_eq {V : Ω → ℝ} (hVm : Measurable V) (hV0 : ∀ x, 0 < V x)
    (hVi : ∀ s : ℝ, Integrable (fun x => V x ^ s) μ) (hV1 : ∫ x, V x ∂μ = 1) {k l : ℝ} (hk : (2 - k) * (1 - k) ≠ 0)
    (hl0 : 0 < l) (hl1 : l ≤ 1) :
    ∫ x, (1 + l * (V x - 1)) ^ (2 - k) ∂μ = 1 + (2 - k) * (1 - k) * l ^ 2 * blkK μ V k l := by
  have hV : Integrable V μ := by simpa using hVi 1
  have hD : Integrable (fun x => (2 - k) * l * (V x - 1)) μ := (hV.sub (integrable_const _)).const_mul _
  have hK := (blkKer_integrable hVm hV0 hVi hk hl0 hl1).const_mul ((2 - k) * (1 - k) * l ^ 2)
  rw [integral_congr_ae (ae_of_all _ fun x => blkKer_eq k hl0.le hl1 (show -1 < V x - 1 by linarith [hV0 x]))]
  have hD' : Integrable (fun x => 1 + (2 - k) * l * (V x - 1)) μ := (integrable_const _).add hD
  rw [integral_add hD' hK, integral_add (integrable_const _) hD, integral_const_mul,
    integral_const_mul, integral_sub hV (integrable_const _), hV1]
  simp [blkK]

omit [IsProbabilityMeasure μ] in
private lemma blkK_comb {V : Ω → ℝ} (hV0 : ∀ x, 0 < V x)
    {k₁ k₂ k₃ k₄ l₁ l₂ l₃ l₄ a₁ a₂ a₃ a₄ : ℝ} (h1 : l₁ ∈ Icc (0 : ℝ) 1) (h2 : l₂ ∈ Icc (0 : ℝ) 1)
    (h3 : l₃ ∈ Icc (0 : ℝ) 1) (h4 : l₄ ∈ Icc (0 : ℝ) 1) (i1 : Integrable (fun x => blkKer k₁ l₁ (V x - 1)) μ)
    (i2 : Integrable (fun x => blkKer k₂ l₂ (V x - 1)) μ) (i3 : Integrable (fun x => blkKer k₃ l₃ (V x - 1)) μ)
    (i4 : Integrable (fun x => blkKer k₄ l₄ (V x - 1)) μ)
    (h : ∀ d : ℝ, -1 < d → ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ a₁ * (1 + l₁ * t * d) ^ (-k₁) + a₂ * (1 + l₂ * t * d) ^ (-k₂) +
      a₃ * (1 + l₃ * t * d) ^ (-k₃) + a₄ * (1 + l₄ * t * d) ^ (-k₄)) :
    0 ≤ a₁ * blkK μ V k₁ l₁ + a₂ * blkK μ V k₂ l₂ + a₃ * blkK μ V k₃ l₃ + a₄ * blkK μ V k₄ l₄ ∧
    (¬ V =ᵐ[μ] (fun _ => 1) → (∀ d : ℝ, -1 < d → d ≠ 0 → 0 < a₁ * (1 + l₁ * (1 / 2) * d) ^ (-k₁) +
      a₂ * (1 + l₂ * (1 / 2) * d) ^ (-k₂) + a₃ * (1 + l₃ * (1 / 2) * d) ^ (-k₃) + a₄ * (1 + l₄ * (1 / 2) * d) ^ (-k₄)) →
      0 < a₁ * blkK μ V k₁ l₁ + a₂ * blkK μ V k₂ l₂ + a₃ * blkK μ V k₃ l₃ + a₄ * blkK μ V k₄ l₄) := by
  have hd : ∀ x, -1 < V x - 1 := fun x => by linarith [hV0 x]
  have j2 : Integrable (fun x => a₁ * blkKer k₁ l₁ (V x - 1) + a₂ * blkKer k₂ l₂ (V x - 1)) μ :=
    (i1.const_mul a₁).add (i2.const_mul a₂)
  have j3 : Integrable (fun x => a₁ * blkKer k₁ l₁ (V x - 1) + a₂ * blkKer k₂ l₂ (V x - 1) +
      a₃ * blkKer k₃ l₃ (V x - 1)) μ := j2.add (i3.const_mul a₃)
  have j : Integrable (fun x => a₁ * blkKer k₁ l₁ (V x - 1) + a₂ * blkKer k₂ l₂ (V x - 1) +
      a₃ * blkKer k₃ l₃ (V x - 1) + a₄ * blkKer k₄ l₄ (V x - 1)) μ := j3.add (i4.const_mul a₄)
  have key : a₁ * blkK μ V k₁ l₁ + a₂ * blkK μ V k₂ l₂ + a₃ * blkK μ V k₃ l₃ + a₄ * blkK μ V k₄ l₄ =
      ∫ x, (a₁ * blkKer k₁ l₁ (V x - 1) + a₂ * blkKer k₂ l₂ (V x - 1) + a₃ * blkKer k₃ l₃ (V x - 1) +
        a₄ * blkKer k₄ l₄ (V x - 1)) ∂μ := by
    rw [integral_add j3 (i4.const_mul a₄), integral_add j2 (i3.const_mul a₃),
      integral_add (i1.const_mul a₁) (i2.const_mul a₂)]
    simp only [integral_const_mul, blkK]
  have hn := fun x => (blkKer_comb h1 h2 h3 h4 (hd x) (h _ (hd x))).1
  rw [key]
  refine ⟨integral_nonneg hn, fun hVn hs => (integral_nonneg hn).lt_of_ne fun h0 => hVn ?_⟩
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn j).1 h0.symm] with x hx
  by_contra hne
  have hne' : V x - 1 ≠ 0 := sub_ne_zero.2 hne
  exact ((blkKer_comb h1 h2 h3 h4 (hd x) (h _ (hd x))).2 hne' (hs _ (hd x) hne')).ne' hx

omit [IsProbabilityMeasure μ] in
private lemma blkK_nonneg {V : Ω → ℝ} (hV0 : ∀ x, 0 < V x) (k : ℝ) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) : 0 ≤ blkK μ V k l := by
  refine integral_nonneg fun x => mul_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg zero_le_one fun t ht => ?_)
  exact mul_nonneg (sub_nonneg.2 ht.2) (Real.rpow_nonneg (blk_base_pos hl0 hl1 ht.1 ht.2 (by linarith [hV0 x])).le _)

/-- **The relations between the means of the kernels.** -/
private lemma blkK_rel {V : Ω → ℝ} (hVm : Measurable V) (hV0 : ∀ x, 0 < V x)
    (hVi : ∀ s : ℝ, Integrable (fun x => V x ^ s) μ) (hV1 : ∫ x, V x ∂μ = 1)
    (hV : ∫ x, V x ^ (-(1 / 2) : ℝ) ∂μ ≤ ∫ x, V x ^ (3 / 2 : ℝ) ∂μ) (hVn : ¬ V =ᵐ[μ] fun _ => 1)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 2) :
    blkK μ V (s + 1) q < blkK μ V s q ∧ blkK μ V (s + 2) q < blkK μ V s q ∧ blkK μ V (s + 2) 1 ≤ blkK μ V s q := by
  have n0 : (2 - s) * (1 - s) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  have n1 : (2 - (s + 1)) * (1 - (s + 1)) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  have n2 : (2 - (s + 2)) * (1 - (s + 2)) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  have mq : q ∈ Icc (0 : ℝ) 1 := ⟨hq0.le, hq1.le⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have I := fun {k l : ℝ} (hk : (2 - k) * (1 - k) ≠ 0) (hl0 : 0 < l) (hl1 : l ≤ 1) =>
    blkKer_integrable hVm hV0 hVi hk hl0 hl1
  -- at `1`
  have f1 : blkK μ V (s + 2) 1 ≤ blkK μ V s 1 := by
    have h := (blkK_comb (μ := μ) hV0 (a₁ := 1) (a₂ := -1) (a₃ := -1) (a₄ := 1) m1 m1 m1 m1 (I n0 one_pos le_rfl)
      (I n2 one_pos le_rfl) (I (k := 1 / 2) (by norm_num) one_pos le_rfl) (I (k := 5 / 2) (by norm_num) one_pos le_rfl)
      fun d hd t ht => by
        have h := blk_order (blk_base_pos zero_le_one le_rfl ht.1 ht.2 hd) (s := -(5 / 2)) (r := -(s + 2)) (by linarith)
        have e1 : -(5 / 2) + 2 = (-(1 / 2) : ℝ) := by norm_num
        have e2 : -(s + 2) + 2 = -s := by ring
        rw [e1, e2] at h
        linarith).1
    have g1 := blkK_eq hVm hV0 hVi hV1 (k := 1 / 2) (by norm_num) one_pos le_rfl
    have g2 := blkK_eq hVm hV0 hVi hV1 (k := 5 / 2) (by norm_num) one_pos le_rfl
    have e1 : (2 - 1 / 2 : ℝ) = 3 / 2 := by norm_num
    have e2 : (2 - 5 / 2 : ℝ) = -(1 / 2) := by norm_num
    simp only [e1, e2, one_mul, add_sub_cancel] at g1 g2
    rw [g1, g2] at hV
    linarith
  -- the middle order
  have f2 : ∀ {l : ℝ}, 0 < l → l ≤ 1 → 2 * blkK μ V (s + 1) l ≤ blkK μ V s l + blkK μ V (s + 2) l := by
    intro l hl0 hl1
    have ml : l ∈ Icc (0 : ℝ) 1 := ⟨hl0.le, hl1⟩
    have h := (blkK_comb (μ := μ) hV0 (a₁ := 1) (a₂ := 1) (a₃ := -2) (a₄ := 0) ml ml ml ml (I n0 hl0 hl1)
      (I n2 hl0 hl1) (I n1 hl0 hl1) (I n1 hl0 hl1) fun d hd t ht => by
        have h := blk_rel_mid (blk_base_pos hl0.le hl1 ht.1 ht.2 hd) (s := s)
        linarith).1
    linarith
  -- the change of the scale
  have f3 := (blkK_comb (μ := μ) hV0 (a₁ := 1) (a₂ := -1) (a₃ := -q) (a₄ := q) mq mq m1 m1 (I n0 hq0 hq1.le)
    (I n2 hq0 hq1.le) (I n0 one_pos le_rfl) (I n2 one_pos le_rfl) fun d hd t ht => by
      have hp := blk_base_pos zero_le_one le_rfl ht.1 ht.2 hd
      have h := (blk_rel_scale hq0 hq1 (v := t * d) (by linarith) hs0).1
      simpa only [one_mul, mul_assoc] using h).2 hVn fun d hd hd0 => by
      have h := (blk_rel_scale hq0 hq1 (v := 1 / 2 * d) (by linarith) hs0).2 (by simpa using hd0)
      simpa only [one_mul, mul_assoc] using h
  -- the tangent in the scale
  have f4 := (blkK_comb (μ := μ) hV0 (a₁ := 1) (a₂ := -1) (a₃ := s * (1 - q)) (a₄ := -(s * (1 - q))) mq m1 m1 m1
    (I n0 hq0 hq1.le) (I n0 one_pos le_rfl) (I n1 one_pos le_rfl) (I n0 one_pos le_rfl) fun d hd t ht => by
      have hp := blk_base_pos zero_le_one le_rfl ht.1 ht.2 hd
      have hp' := blk_base_pos hq0.le hq1.le ht.1 ht.2 hd
      have h := blk_rel_tangent (q := q) (v := t * d) (s := s) (by linarith) (by linarith) hs0
      simpa only [one_mul, mul_assoc] using h).1
  have g1 := f2 one_pos le_rfl
  have g2 := f2 hq0 hq1.le
  have g3 := mul_nonneg hq0.le (sub_nonneg.2 f1)
  have g4 := mul_nonneg (mul_pos hs0 (sub_pos.2 hq1)).le (show 0 ≤ blkK μ V s 1 - blkK μ V (s + 1) 1 by linarith)
  have g5 : blkK μ V (s + 2) q < blkK μ V s q := by linarith
  exact ⟨by linarith, g5, by linarith⟩

/-- Convexity in the scale. -/
private lemma blkK_convex {V : Ω → ℝ} (hVm : Measurable V) (hV0 : ∀ x, 0 < V x)
    (hVi : ∀ s : ℝ, Integrable (fun x => V x ^ s) μ) {k : ℝ} (hk0 : 0 < k) (hk : (2 - k) * (1 - k) ≠ 0) {l₁ l₂ θ : ℝ}
    (h1 : 0 < l₁) (h1' : l₁ ≤ 1) (h2 : 0 < l₂) (h2' : l₂ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    blkK μ V k (θ * l₁ + (1 - θ) * l₂) ≤ θ * blkK μ V k l₁ + (1 - θ) * blkK μ V k l₂ := by
  have hm : 0 < θ * l₁ + (1 - θ) * l₂ := by
    rcases hθ0.eq_or_lt with h | h
    · rw [← h]; linarith
    · have := mul_pos h h1
      have := mul_nonneg (sub_nonneg.2 hθ1) h2.le
      linarith
  have hm' : θ * l₁ + (1 - θ) * l₂ ≤ 1 := by nlinarith
  have I := fun {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) => blkKer_integrable (μ := μ) hVm hV0 hVi hk hl0 hl1
  have h := (blkK_comb (μ := μ) hV0 (a₁ := θ) (a₂ := 1 - θ) (a₃ := -1) (a₄ := 0) ⟨h1.le, h1'⟩ ⟨h2.le, h2'⟩ ⟨hm.le, hm'⟩
    ⟨hm.le, hm'⟩ (I h1 h1') (I h2 h2') (I hm hm') (I hm hm') fun d hd t ht => by
      have h := blk_rel_convex (blk_base_pos h1.le h1' ht.1 ht.2 hd) (blk_base_pos h2.le h2' ht.1 ht.2 hd) hθ0 hθ1 hk0
      have e : θ * (1 + l₁ * t * d) + (1 - θ) * (1 + l₂ * t * d) = 1 + (θ * l₁ + (1 - θ) * l₂) * t * d := by ring
      rw [e] at h
      linarith).1
  linarith

/-- The sublevel sets are intervals. -/
private lemma blkK_lt_of_between {V : Ω → ℝ} (hVm : Measurable V) (hV0 : ∀ x, 0 < V x)
    (hVi : ∀ s : ℝ, Integrable (fun x => V x ^ s) μ) {k : ℝ} (hk0 : 0 < k) (hk : (2 - k) * (1 - k) ≠ 0) {l₁ l l₂ c : ℝ}
    (h1 : 0 < l₁) (h2' : l₂ ≤ 1) (hl1 : l₁ ≤ l) (hl2 : l ≤ l₂) (hc1 : blkK μ V k l₁ < c) (hc2 : blkK μ V k l₂ ≤ c) :
    blkK μ V k l ≤ c ∧ (blkK μ V k l₂ < c → blkK μ V k l < c) := by
  rcases (hl1.trans hl2).eq_or_lt with h | h
  · have : l = l₁ := le_antisymm (h ▸ hl2) hl1
    rw [this]
    exact ⟨hc1.le, fun _ => hc1⟩
  have hθ0 : 0 ≤ (l₂ - l) / (l₂ - l₁) := div_nonneg (by linarith) (by linarith)
  have hθ1 : (l₂ - l) / (l₂ - l₁) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hc := blkK_convex (μ := μ) hVm hV0 hVi hk0 hk h1 (hl1.trans (hl2.trans h2')) (h1.trans h) h2' hθ0 hθ1
  have e : (l₂ - l) / (l₂ - l₁) * l₁ + (1 - (l₂ - l) / (l₂ - l₁)) * l₂ = l := by
    have : l₂ - l₁ ≠ 0 := by linarith
    field_simp
    ring
  rw [e] at hc
  have hm : blkK μ V k l ≤ max (blkK μ V k l₁) (blkK μ V k l₂) := by
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (blkK μ V k l₁) (blkK μ V k l₂)) hθ0
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (blkK μ V k l₁) (blkK μ V k l₂)) (sub_nonneg.2 hθ1)
    linarith
  exact ⟨hm.trans (max_le hc1.le hc2), fun hc2' => hm.trans_lt (max_lt hc1 hc2')⟩

/-! ### The derivatives of the moments of a shift -/

/-- The moment of the order `r` of `x + q (V - 1)`. -/
private noncomputable def blkM (μ : Measure Ω) (V : Ω → ℝ) (q r x : ℝ) : ℝ := ∫ w, (x + q * (V w - 1)) ^ r ∂μ

private lemma blk_shift_eq {q x v : ℝ} (hq0 : 0 < q) (hx : q ≤ x) (hv : 0 < v) (r : ℝ) :
    (x + q * (v - 1)) ^ r = x ^ r * (1 + q / x * (v - 1)) ^ r := by
  have hx0 : 0 < x := hq0.trans_le hx
  rw [← Real.mul_rpow hx0.le (blk_interp_pos (div_pos hq0 hx0).le ((div_le_one hx0).2 hx) hv).le]
  congr 1
  field_simp

private lemma blk_shift_integrable {V : Ω → ℝ} (hVm : Measurable V) (hV0 : ∀ x, 0 < V x)
    (hVi : ∀ s : ℝ, Integrable (fun x => V x ^ s) μ) {q x : ℝ} (hq0 : 0 < q) (hx : q ≤ x) (r : ℝ) :
    Integrable (fun w => (x + q * (V w - 1)) ^ r) μ := by
  have hx0 : 0 < x := hq0.trans_le hx
  simp only [fun w => blk_shift_eq hq0 hx (hV0 w) r]
  exact (blk_interp_integrable hVm hV0 hVi (div_pos hq0 hx0).le ((div_le_one hx0).2 hx) r).const_mul _

private lemma blkM_eq {V : Ω → ℝ} (hVm : Measurable V) (hV0 : ∀ x, 0 < V x)
    (hVi : ∀ s : ℝ, Integrable (fun x => V x ^ s) μ) (hV1 : ∫ x, V x ∂μ = 1) {q x : ℝ} (hq0 : 0 < q) (hx : q ≤ x)
    {k : ℝ} (hk : (2 - k) * (1 - k) ≠ 0) :
    blkM μ V q (2 - k) x = x ^ (2 - k) + (2 - k) * (1 - k) * q ^ 2 * x ^ (-k) * blkK μ V k (q / x) := by
  have hx0 : 0 < x := hq0.trans_le hx
  have e : x ^ (2 - k) = x ^ (-k) * x ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]; congr 1; push_cast; ring
  unfold blkM
  simp only [fun w => blk_shift_eq hq0 hx (hV0 w) (2 - k)]
  rw [integral_const_mul, blkK_eq hVm hV0 hVi hV1 hk (div_pos hq0 hx0) ((div_le_one hx0).2 hx), e]
  field_simp

private lemma blkM_deriv_one {V : Ω → ℝ} (hVm : Measurable V) (hV0 : ∀ x, 0 < V x)
    (hVi : ∀ s : ℝ, Integrable (fun x => V x ^ s) μ) {q x p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : q ≤ x) (hp1 : 1 ≤ p)
    (hp2 : p ≤ 2) : HasDerivAt (blkM μ V q p) (p * blkM μ V q (p - 1) x) x := by
  have hx0 : 0 < x := hq0.trans_le hx
  have hV : Integrable V μ := by simpa using hVi 1
  have hm : ∀ (y r : ℝ), AEStronglyMeasurable (fun w => (y + q * (V w - 1)) ^ r) μ := fun y r =>
    (((hVm.sub_const 1).const_mul q).const_add y |>.pow_const r).aestronglyMeasurable
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := x) (s := Ioo 0 (x + 1))
    (F := fun y w => (y + q * (V w - 1)) ^ p) (F' := fun y w => p * (y + q * (V w - 1)) ^ (p - 1))
    (bound := fun w => 2 * (x + 3 + V w)) (Ioo_mem_nhds hx0 (by linarith)) (Filter.Eventually.of_forall fun y => hm y p)
    (blk_shift_integrable hVm hV0 hVi hq0 hx p) ((hm x _).const_mul p) (ae_of_all _ fun w y hy => ?_)
    (((integrable_const _).add hV).const_mul 2) (ae_of_all _ fun w y _ => ?_)).2
  · rw [integral_const_mul] at h
    exact h
  · have hv := hV0 w
    have h1 : |y + q * (V w - 1)| ≤ x + 2 + V w := by
      rw [abs_le]; constructor <;> nlinarith [hy.1, hy.2, mul_pos hq0 hv]
    have h2 : |(y + q * (V w - 1)) ^ (p - 1)| ≤ 1 + |y + q * (V w - 1)| := by
      refine (Real.abs_rpow_le_abs_rpow _ _).trans ?_
      have h0 := abs_nonneg (y + q * (V w - 1))
      rcases le_total |y + q * (V w - 1)| 1 with h | h
      · have := Real.rpow_le_one h0 h (show 0 ≤ p - 1 by linarith)
        linarith
      · have := Real.rpow_le_rpow_of_exponent_le h (show p - 1 ≤ 1 by linarith)
        rw [Real.rpow_one] at this
        linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ p)]
    exact mul_le_mul hp2 (by linarith) (abs_nonneg _) (by norm_num)
  · have h0 : HasDerivAt (fun y : ℝ => y + q * (V w - 1)) 1 y := (hasDerivAt_id y).add_const _
    simpa using h0.rpow_const (p := p) (Or.inr hp1)

private lemma blkM_deriv_two {V : Ω → ℝ} (hVm : Measurable V) (hV0 : ∀ x, 0 < V x)
    (hVi : ∀ s : ℝ, Integrable (fun x => V x ^ s) μ) {q x r : ℝ} (hq0 : 0 < q) (hx : q < x) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) : HasDerivAt (blkM μ V q r) (r * blkM μ V q (r - 1) x) x := by
  have hm : ∀ (y r : ℝ), AEStronglyMeasurable (fun w => (y + q * (V w - 1)) ^ r) μ := fun y r =>
    (((hVm.sub_const 1).const_mul q).const_add y |>.pow_const r).aestronglyMeasurable
  have hb : ∀ (w : Ω) (y : ℝ), y ∈ Ioi q → q * V w ≤ y + q * (V w - 1) := fun w y hy => by
    have : q < y := hy
    linarith
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := x) (s := Ioi q)
    (F := fun y w => (y + q * (V w - 1)) ^ r) (F' := fun y w => r * (y + q * (V w - 1)) ^ (r - 1))
    (bound := fun w => r * (q ^ (r - 1) * V w ^ (r - 1))) (Ioi_mem_nhds hx) (Filter.Eventually.of_forall fun y => hm y r)
    (blk_shift_integrable hVm hV0 hVi hq0 hx.le r) ((hm x _).const_mul r) (ae_of_all _ fun w y hy => ?_)
    (((hVi _).const_mul _).const_mul r) (ae_of_all _ fun w y hy => ?_)).2
  · rw [integral_const_mul] at h
    exact h
  · have hv := mul_pos hq0 (hV0 w)
    rw [Real.norm_of_nonneg (mul_nonneg hr0 (Real.rpow_nonneg (hv.le.trans (hb w y hy)) _)),
      ← Real.mul_rpow hq0.le (hV0 w).le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hv (hb w y hy) (by linarith)) hr0
  · have h0 : HasDerivAt (fun y : ℝ => y + q * (V w - 1)) 1 y := (hasDerivAt_id y).add_const _
    simpa using h0.rpow_const (p := r) (Or.inl ((mul_pos hq0 (hV0 w)).trans_le (hb w y hy)).ne')

/-- **The tangent bound.** The difference of the two sides, as a function of the shift, is below its tangent at `1`. -/
private lemma blk_core {V : Ω → ℝ} (hVm : Measurable V) (hV0 : ∀ x, 0 < V x)
    (hVi : ∀ s : ℝ, Integrable (fun x => V x ^ s) μ) (hV1 : ∫ x, V x ∂μ = 1)
    (hV : ∫ x, V x ^ (-(1 / 2) : ℝ) ∂μ ≤ ∫ x, V x ^ (3 / 2 : ℝ) ∂μ) (hVn : ¬ V =ᵐ[μ] fun _ => 1)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {p : ℝ} (hp : 3 / 2 ≤ p) (hp2 : p < 2) :
    ∃ C α : ℝ, 0 ≤ C ∧ blkM μ V q p 1 = 1 + C ∧
      (∀ x, q ≤ x → blkM μ V q p x ≤ x ^ p + C * x ^ (p - 2) + α * (x - 1)) ∧
      ∀ x, 1 < x → blkM μ V q p x < x ^ p + C * x ^ (p - 2) + α * (x - 1) := by
  obtain ⟨r1, r2, r3⟩ := blkK_rel hVm hV0 hVi hV1 hV hVn hq0 hq1 (s := 2 - p) (by linarith) (by linarith)
  set c := blkK μ V (2 - p) q with hc
  have hc0 : 0 ≤ c := blkK_nonneg hV0 _ hq0.le hq1.le
  have hA : 0 < p * (p - 1) * (2 - p) * q ^ 2 :=
    mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by positivity)
  set A := p * (p - 1) * (2 - p) * q ^ 2 with hAdef
  have n0 : (2 - (2 - p)) * (1 - (2 - p)) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  have n1 : (2 - (2 - p + 1)) * (1 - (2 - p + 1)) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  have n2 : (2 - (2 - p + 2)) * (1 - (2 - p + 2)) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  -- the closed forms of the three moments
  have m0 : ∀ x, q ≤ x → blkM μ V q p x = x ^ p + p * (p - 1) * q ^ 2 * x ^ (p - 2) * blkK μ V (2 - p) (q / x) := by
    intro x hx
    have h := blkM_eq hVm hV0 hVi hV1 hq0 hx n0
    have e1 : 2 - (2 - p) = p := by ring
    have e2 : 1 - (2 - p) = p - 1 := by ring
    have e3 : -(2 - p) = p - 2 := by ring
    rwa [e1, e2, e3] at h
  have m1 : ∀ x, q ≤ x → blkM μ V q (p - 1) x =
      x ^ (p - 1) + (p - 1) * (p - 2) * q ^ 2 * x ^ (p - 3) * blkK μ V (2 - p + 1) (q / x) := by
    intro x hx
    have h := blkM_eq hVm hV0 hVi hV1 hq0 hx n1
    have e1 : 2 - (2 - p + 1) = p - 1 := by ring
    have e2 : 1 - (2 - p + 1) = p - 2 := by ring
    have e3 : -(2 - p + 1) = p - 3 := by ring
    rwa [e1, e2, e3] at h
  have m2 : ∀ x, q ≤ x → blkM μ V q (p - 1 - 1) x =
      x ^ (p - 2) + (p - 2) * (p - 3) * q ^ 2 * x ^ (p - 4) * blkK μ V (2 - p + 2) (q / x) := by
    intro x hx
    have h := blkM_eq hVm hV0 hVi hV1 hq0 hx n2
    have e1 : 2 - (2 - p + 2) = p - 2 := by ring
    have e2 : 1 - (2 - p + 2) = p - 3 := by ring
    have e3 : -(2 - p + 2) = p - 4 := by ring
    have e4 : p - 1 - 1 = p - 2 := by ring
    rw [e4]
    rwa [e1, e2, e3] at h
  set C := p * (p - 1) * q ^ 2 * c with hC
  have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)) hc0
  -- the difference and its derivatives
  let J : ℝ → ℝ := fun x => blkM μ V q p x - x ^ p - C * x ^ (p - 2)
  let J₁ : ℝ → ℝ := fun x => p * blkM μ V q (p - 1) x - p * x ^ (p - 1) - C * ((p - 2) * x ^ (p - 3))
  let J₂ : ℝ → ℝ := fun x => A * (3 - p) * x ^ (p - 4) * (blkK μ V (2 - p + 2) (q / x) - c)
  have hJ : ∀ x, q ≤ x → HasDerivAt J (J₁ x) x := by
    intro x hx
    have hx0 : x ≠ 0 := (hq0.trans_le hx).ne'
    have h2 := (Real.hasDerivAt_rpow_const (p := p - 2) (Or.inl hx0)).const_mul C
    rw [show p - 2 - 1 = p - 3 by ring] at h2
    exact ((blkM_deriv_one hVm hV0 hVi hq0 hq1 hx (by linarith) hp2.le).sub
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx0))).sub h2
  have hJ₁ : ∀ x, q < x → HasDerivAt J₁ (J₂ x) x := by
    intro x hx
    have hx0 : x ≠ 0 := (hq0.trans hx).ne'
    have h1 := (blkM_deriv_two hVm hV0 hVi (r := p - 1) hq0 hx (by linarith) (by linarith)).const_mul p
    have h2 := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hx0)).const_mul p
    have h3 := ((Real.hasDerivAt_rpow_const (p := p - 3) (Or.inl hx0)).const_mul (p - 2)).const_mul C
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    rw [m2 x hx.le, show p - 1 - 1 = p - 2 by ring, show p - 3 - 1 = p - 4 by ring]
    simp only [J₂, hC, hAdef]
    ring
  have hJ₁eq : ∀ x, q ≤ x → J₁ x = A * x ^ (p - 3) * (c - blkK μ V (2 - p + 1) (q / x)) := by
    intro x hx
    simp only [J₁, m1 x hx, hC, hAdef]
    ring
  have hJ₁1 : 0 < J₁ 1 := by
    rw [hJ₁eq 1 hq1.le, Real.one_rpow, div_one]
    exact mul_pos (by linarith) (by linarith)
  have hJ0 : J 1 = 0 := by
    simp only [J, m0 1 hq1.le, Real.one_rpow, div_one, hC, hc]
    ring
  have hfac : ∀ x, q ≤ x → 0 < A * (3 - p) * x ^ (p - 4) := fun x hx =>
    mul_pos (mul_pos hA (by linarith)) (Real.rpow_pos_of_pos (hq0.trans_le hx) _)
  -- the sublevel set is an interval
  have hbet : ∀ {x y : ℝ}, 1 ≤ x → x ≤ y → blkK μ V (2 - p + 2) (q / y) < c → blkK μ V (2 - p + 2) (q / x) < c := by
    intro x y hx hxy hy
    have hx0 : 0 < x := by linarith
    exact (blkK_lt_of_between hVm hV0 hVi (by linarith) n2 (div_pos hq0 (hx0.trans_le hxy)) hq1.le
      (div_le_div_of_nonneg_left hq0.le hx0 hxy) (div_le_self hq0.le hx) hy r2.le).2 r2
  -- the first derivative after `1`
  have after : ∀ y, 1 < y → J₁ y < J₁ 1 := by
    intro y hy
    by_cases hKy : blkK μ V (2 - p + 2) (q / y) < c
    · have hanti : StrictAntiOn J₁ (Icc 1 y) := by
        refine strictAntiOn_of_hasDerivWithinAt_neg (f' := J₂) (convex_Icc _ _)
          (fun z hz => (hJ₁ z (hq1.trans_le hz.1)).continuousAt.continuousWithinAt) (fun z hz => ?_) fun z hz => ?_
        · rw [interior_Icc] at hz
          exact (hJ₁ z (hq1.trans hz.1)).hasDerivWithinAt
        · rw [interior_Icc] at hz
          exact mul_neg_of_pos_of_neg (hfac z (hq1.trans hz.1).le) (sub_neg.2 (hbet hz.1.le hz.2.le hKy))
      exact hanti ⟨le_rfl, hy.le⟩ ⟨hy.le, le_rfl⟩ hy
    · have hmono : MonotoneOn J₁ (Ici y) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := J₂) (convex_Ici _)
          (fun z hz => (hJ₁ z (hq1.trans (hy.trans_le hz))).continuousAt.continuousWithinAt) (fun z hz => ?_) fun z hz => ?_
        · rw [interior_Ici] at hz
          exact (hJ₁ z (hq1.trans (hy.trans hz))).hasDerivWithinAt
        · rw [interior_Ici] at hz
          have hz' : y < z := hz
          refine mul_nonneg (hfac z (hq1.trans (hy.trans hz')).le).le (sub_nonneg.2 ?_)
          by_contra hcon
          exact hKy (hbet hy.le hz'.le (not_le.1 hcon))
      have hlim : Filter.Tendsto (fun z : ℝ => A * c * z ^ (-(3 - p))) Filter.atTop (nhds 0) := by
        simpa using (tendsto_rpow_neg_atTop (show 0 < 3 - p by linarith)).const_mul (A * c)
      have hle : J₁ y ≤ 0 := by
        refine ge_of_tendsto hlim ?_
        filter_upwards [Filter.eventually_ge_atTop y] with z hz
        have hqz : q ≤ z := (hq1.trans (hy.trans_le hz)).le
        have hz0 : 0 < z := hq0.trans_le hqz
        refine (hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hz) hz).trans ?_
        rw [hJ₁eq z hqz, show -(3 - p) = p - 3 by ring]
        have h1 : 0 ≤ blkK μ V (2 - p + 1) (q / z) :=
          blkK_nonneg hV0 _ (div_pos hq0 hz0).le ((div_le_one hz0).2 hqz)
        have h2 := mul_nonneg (mul_pos hA (Real.rpow_pos_of_pos hz0 (p - 3))).le h1
        linarith
      linarith
  -- the first derivative before `1`
  have before : ∀ y, q < y → y < 1 → J₁ 1 ≤ J₁ y := by
    intro y hqy hy
    have hanti : AntitoneOn J₁ (Icc y 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := J₂) (convex_Icc _ _)
        (fun z hz => (hJ₁ z (hqy.trans_le hz.1)).continuousAt.continuousWithinAt) (fun z hz => ?_) fun z hz => ?_
      · rw [interior_Icc] at hz
        exact (hJ₁ z (hqy.trans hz.1)).hasDerivWithinAt
      · rw [interior_Icc] at hz
        have hqz : q < z := hqy.trans hz.1
        have hz0 : 0 < z := hq0.trans hqz
        refine mul_nonpos_of_nonneg_of_nonpos (hfac z hqz.le).le (sub_nonpos.2 ?_)
        exact (blkK_lt_of_between hVm hV0 hVi (by linarith) n2 hq0 le_rfl ((le_div_iff₀ hz0).2 (by nlinarith [hz.2]))
          ((div_le_one hz0).2 hqz.le) r2 r3).1
    exact hanti ⟨le_rfl, hy.le⟩ ⟨hy.le, le_rfl⟩ hy.le
  have strict : ∀ x, 1 < x → J x < J₁ 1 * (x - 1) := by
    intro x hx
    obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope J J₁ hx
      (fun z hz => (hJ z (hq1.le.trans hz.1)).continuousAt.continuousWithinAt) fun z hz => hJ z (hq1.trans hz.1).le
    rw [hJ0, sub_zero, eq_div_iff (by linarith)] at he
    rw [← he]
    exact mul_lt_mul_of_pos_right (after y hy.1) (by linarith)
  refine ⟨C, J₁ 1, hC0, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have : J 1 = blkM μ V q p 1 - 1 - C := by simp [J]
    linarith
  · have key : J x ≤ J₁ 1 * (x - 1) := by
      rcases lt_trichotomy x 1 with h | h | h
      · obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope J J₁ h
          (fun z hz => (hJ z (hx.trans hz.1)).continuousAt.continuousWithinAt) fun z hz => hJ z (hx.trans hz.1.le)
        rw [hJ0, eq_div_iff (by linarith)] at he
        have := mul_le_mul_of_nonneg_right (before y (hx.trans_lt hy.1) hy.2) (show 0 ≤ 1 - x by linarith)
        linarith
      · rw [h, hJ0]; simp
      · exact (strict x h).le
    simp only [J] at key
    linarith
  · have key := strict x hx
    simp only [J] at key
    linarith

/-! ### The mean over `B` -/

variable {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
private lemma blk_prod_integrable {V : Ω → ℝ} {B : Ω' → ℝ} (hVm : Measurable V) (hBm : Measurable B) (hV0 : ∀ x, 0 < V x)
    (hVi : ∀ s : ℝ, Integrable (fun x => V x ^ s) μ) {q : ℝ} (hq0 : 0 < q) (hBq : ∀ x, q ≤ B x)
    (hBi : ∀ s : ℝ, Integrable (fun x => B x ^ s) ν) (p : ℝ) :
    Integrable (fun z : Ω' × Ω => (B z.1 + q * (V z.2 - 1)) ^ p) (ν.prod μ) := by
  refine ((hBi p).mul_prod ((integrable_const (1 : ℝ)).add (hVi p))).mono' ?_ (ae_of_all _ fun z => ?_)
  · exact (((hBm.comp measurable_fst).add (((hVm.comp measurable_snd).sub_const 1).const_mul q)).pow_const p).aestronglyMeasurable
  · have hx0 : 0 < B z.1 := hq0.trans_le (hBq _)
    have hl0 := (div_pos hq0 hx0).le
    have hl1 := (div_le_one hx0).2 (hBq z.1)
    have hBp := Real.rpow_nonneg hx0.le p
    rw [blk_shift_eq hq0 (hBq z.1) (hV0 z.2) p, Real.norm_of_nonneg (mul_nonneg hBp
      (Real.rpow_nonneg (blk_interp_pos hl0 hl1 (hV0 _)).le _))]
    exact mul_le_mul_of_nonneg_left (blk_interp_rpow_le hl0 hl1 (hV0 _) p) hBp

/-- The two forms of the step, if `V` is not constant. -/
private lemma blk_step {V : Ω → ℝ} {B : Ω' → ℝ} (hVm : Measurable V) (hBm : Measurable B) (hV0 : ∀ x, 0 < V x)
    (hVi : ∀ s : ℝ, Integrable (fun x => V x ^ s) μ) (hV1 : ∫ x, V x ∂μ = 1)
    (hV : ∫ x, V x ^ (-(1 / 2) : ℝ) ∂μ ≤ ∫ x, V x ^ (3 / 2 : ℝ) ∂μ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hBq : ∀ x, q ≤ B x)
    (hBi : ∀ s : ℝ, Integrable (fun x => B x ^ s) ν) (hB1 : ∫ x, B x ∂ν = 1)
    (hB : ∫ x, B x ^ (-(1 / 2) : ℝ) ∂ν ≤ ∫ x, B x ^ (3 / 2 : ℝ) ∂ν) (hVn : ¬ V =ᵐ[μ] fun _ => 1)
    {p : ℝ} (hp : 3 / 2 ≤ p) (hp2 : p < 2) :
    ∫ z : Ω' × Ω, (B z.1 + q * (V z.2 - 1)) ^ p ∂(ν.prod μ) ≤ (∫ x, B x ^ p ∂ν) * ∫ x, (1 + q * (V x - 1)) ^ p ∂μ ∧
    (¬ B =ᵐ[ν] (fun _ => 1) →
    ∫ z : Ω' × Ω, (B z.1 + q * (V z.2 - 1)) ^ p ∂(ν.prod μ) < (∫ x, B x ^ p ∂ν) * ∫ x, (1 + q * (V x - 1)) ^ p ∂μ) := by
  obtain ⟨C, α, hC0, hC1, hw, hs⟩ := blk_core hVm hV0 hVi hV1 hV hVn hq0 hq1 hp hp2
  have hB0 : ∀ x, 0 < B x := fun x => hq0.trans_le (hBq x)
  have hBint : Integrable B ν := by simpa using hBi 1
  have hI := blk_prod_integrable (p := p) hVm hBm hV0 hVi hq0 hBq hBi
  have hM : Integrable (fun x => blkM μ V q p (B x)) ν := hI.integral_prod_left
  have hα : Integrable (fun x => α * (B x - 1)) ν := (hBint.sub (integrable_const _)).const_mul α
  have hS : Integrable (fun x => B x ^ p + C * B x ^ (p - 2)) ν := (hBi p).add ((hBi _).const_mul C)
  have hR : Integrable (fun x => B x ^ p + C * B x ^ (p - 2) + α * (B x - 1)) ν := hS.add hα
  have hRv : ∫ x, (B x ^ p + C * B x ^ (p - 2) + α * (B x - 1)) ∂ν = ∫ x, B x ^ p ∂ν + C * ∫ x, B x ^ (p - 2) ∂ν := by
    rw [integral_add hS hα, integral_add (hBi p) ((hBi _).const_mul C), integral_const_mul, integral_const_mul,
      integral_sub hBint (integrable_const _), hB1]
    simp
  -- the moments of `B`
  have hord : ∫ x, B x ^ (p - 2) ∂ν ≤ ∫ x, B x ^ p ∂ν := by
    have h : ∫ x, (B x ^ (3 / 2 : ℝ) - B x ^ (-(1 / 2) : ℝ)) ∂ν ≤ ∫ x, (B x ^ p - B x ^ (p - 2)) ∂ν := by
      refine integral_mono ((hBi _).sub (hBi _)) ((hBi _).sub (hBi _)) fun x => ?_
      have h := blk_order (hB0 x) (s := -(1 / 2)) (r := p - 2) (by linarith)
      have e1 : -(1 / 2) + 2 = (3 / 2 : ℝ) := by norm_num
      rwa [e1, sub_add_cancel] at h
    rw [integral_sub (hBi _) (hBi _), integral_sub (hBi _) (hBi _)] at h
    linarith
  have hprod : ∫ z : Ω' × Ω, (B z.1 + q * (V z.2 - 1)) ^ p ∂(ν.prod μ) = ∫ x, blkM μ V q p (B x) ∂ν := integral_prod _ hI
  have hone : ∫ x, (1 + q * (V x - 1)) ^ p ∂μ = 1 + C := hC1
  have hfin : ∫ x, B x ^ p ∂ν + C * ∫ x, B x ^ (p - 2) ∂ν ≤ (∫ x, B x ^ p ∂ν) * (1 + C) := by
    have := mul_le_mul_of_nonneg_left hord hC0
    linarith
  have hwB : ∀ x, blkM μ V q p (B x) ≤ B x ^ p + C * B x ^ (p - 2) + α * (B x - 1) := fun x => hw _ (hBq x)
  rw [hprod, hone]
  refine ⟨((integral_mono hM hR hwB).trans_eq hRv).trans hfin, fun hBn => lt_of_lt_of_le (lt_of_lt_of_eq ?_ hRv) hfin⟩
  refine (integral_mono hM hR hwB).lt_of_ne fun heq => hBn ?_
  -- equality gives `B ≤ 1`, so `B = 1`
  have h0 : ∫ x, ((B x ^ p + C * B x ^ (p - 2) + α * (B x - 1)) - blkM μ V q p (B x)) ∂ν = 0 := by
    rw [integral_sub hR hM, heq, sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.2 (hwB x)) (hR.sub hM)).1 h0
  have hle : ∀ᵐ x ∂ν, B x ≤ 1 := by
    filter_upwards [hae] with x hx
    by_contra hcon
    exact (sub_pos.2 (hs _ (not_le.1 hcon))).ne' hx
  have h1 : ∫ x, (1 - B x) ∂ν = 0 := by
    rw [integral_sub (integrable_const _) hBint, hB1]; simp
  have hae' := (integral_eq_zero_iff_of_nonneg_ae (hle.mono fun x hx => sub_nonneg.2 hx)
    ((integrable_const _).sub hBint)).1 h1
  filter_upwards [hae'] with x hx
  exact (sub_eq_zero.1 hx).symm

end Helpers

/-! ### The two theorems -/

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ω'}
  [IsProbabilityMeasure ν]

/-- **The step with one new block.** -/
theorem block_rpow_le {V : Ω → ℝ} {B : Ω' → ℝ} (hVm : Measurable V) (hBm : Measurable B) (hV0 : ∀ x, 0 < V x)
    (hVi : ∀ s : ℝ, Integrable (fun x => V x ^ s) μ) (hV1 : ∫ x, V x ∂μ = 1)
    (hV : ∫ x, V x ^ (-(1 / 2) : ℝ) ∂μ ≤ ∫ x, V x ^ (3 / 2 : ℝ) ∂μ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hBq : ∀ x, q ≤ B x)
    (hBi : ∀ s : ℝ, Integrable (fun x => B x ^ s) ν) (hB1 : ∫ x, B x ∂ν = 1)
    (hB : ∫ x, B x ^ (-(1 / 2) : ℝ) ∂ν ≤ ∫ x, B x ^ (3 / 2 : ℝ) ∂ν) {p : ℝ} (hp : 3 / 2 ≤ p) (hp2 : p < 2) :
    ∫ z : Ω' × Ω, (B z.1 + q * (V z.2 - 1)) ^ p ∂(ν.prod μ) ≤ (∫ x, B x ^ p ∂ν) * ∫ x, (1 + q * (V x - 1)) ^ p ∂μ := by
  by_cases hVn : V =ᵐ[μ] fun _ => 1
  · -- `V` is constant, and the two sides are equal
    have h1 : ∀ x : ℝ, ∫ w, (x + q * (V w - 1)) ^ p ∂μ = x ^ p := fun x => by
      have h : (fun w => (x + q * (V w - 1)) ^ p) =ᵐ[μ] fun _ => x ^ p := by
        filter_upwards [hVn] with w hw
        rw [hw, sub_self, mul_zero, add_zero]
      rw [integral_congr_ae h]
      simp
    rw [integral_prod _ (blk_prod_integrable hVm hBm hV0 hVi hq0 hBq hBi p), h1 1, Real.one_rpow, mul_one]
    simp only [h1, le_refl]
  · exact (blk_step hVm hBm hV0 hVi hV1 hV hq0 hq1 hBq hBi hB1 hB hVn hp hp2).1

/-- The strict form, if `V` and `B` are not constant. -/
theorem block_rpow_lt {V : Ω → ℝ} {B : Ω' → ℝ} (hVm : Measurable V) (hBm : Measurable B) (hV0 : ∀ x, 0 < V x)
    (hVi : ∀ s : ℝ, Integrable (fun x => V x ^ s) μ) (hV1 : ∫ x, V x ∂μ = 1)
    (hV : ∫ x, V x ^ (-(1 / 2) : ℝ) ∂μ ≤ ∫ x, V x ^ (3 / 2 : ℝ) ∂μ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hBq : ∀ x, q ≤ B x)
    (hBi : ∀ s : ℝ, Integrable (fun x => B x ^ s) ν) (hB1 : ∫ x, B x ∂ν = 1)
    (hB : ∫ x, B x ^ (-(1 / 2) : ℝ) ∂ν ≤ ∫ x, B x ^ (3 / 2 : ℝ) ∂ν) (hVn : ¬ V =ᵐ[μ] fun _ => 1) (hBn : ¬ B =ᵐ[ν] fun _ => 1)
    {p : ℝ} (hp : 3 / 2 ≤ p) (hp2 : p < 2) :
    ∫ z : Ω' × Ω, (B z.1 + q * (V z.2 - 1)) ^ p ∂(ν.prod μ) < (∫ x, B x ^ p ∂ν) * ∫ x, (1 + q * (V x - 1)) ^ p ∂μ := by
  exact (blk_step hVm hBm hV0 hVi hV1 hV hq0 hq1 hBq hBi hB1 hB hVn hp hp2).2 hBn

end DPLean
