import DPLean.Allocation.Balanced.Defs

/-!
# The label score of one balanced step

Let `b > 0` be the Gaussian variance. Let `X` have density proportional to
`cosh(x)^p` with respect to `N(0,b)`, and set `z = tanh X`. We bound the second
and fourth moments of `z`. For `p = 1 + α` with `0 < α ≤ 1/2`, we also bound
`−log(1 − E[z²])` by an explicit multiple of `b`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace DPLean

/-- The normalized integral of `f` with weight `cosh(x)^p` under `N(0,b)`.
For `f` integrable under the tilted law, this is its expectation. -/
noncomputable def coshMean (b : ℝ≥0) (p : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ x, f x * Real.cosh x ^ p ∂(gaussianReal 0 b)) / ∫ x, Real.cosh x ^ p ∂(gaussianReal 0 b)

/-! ### Elementary facts on `tanh` -/

private lemma tilt_hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hc := (Real.cosh_pos x).ne'
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have e : Real.tanh = Real.sinh / Real.cosh := by
    ext y; rw [Real.tanh_eq_sinh_div_cosh, Pi.div_apply]
  rw [e]
  refine h.congr_deriv ?_
  rw [Pi.div_apply]
  field_simp

private lemma tilt_continuous_tanh : Continuous Real.tanh :=
  continuous_iff_continuousAt.2 fun x => (tilt_hasDerivAt_tanh x).continuousAt

private lemma tilt_hasDerivAt_cosh_rpow (q x : ℝ) :
    HasDerivAt (fun x => Real.cosh x ^ q) (q * Real.tanh x * Real.cosh x ^ q) x := by
  have hc := Real.cosh_pos x
  refine ((Real.hasDerivAt_cosh x).rpow_const (p := q) (Or.inl hc.ne')).congr_deriv ?_
  rw [Real.rpow_sub_one hc.ne', Real.tanh_eq_sinh_div_cosh]
  field_simp

private lemma tilt_cosh_rpow_pos (q x : ℝ) : 0 < Real.cosh x ^ q := Real.rpow_pos_of_pos (Real.cosh_pos x) q

private lemma tilt_continuous_rpow (q : ℝ) : Continuous fun x => Real.cosh x ^ q :=
  continuous_iff_continuousAt.2 fun x => (tilt_hasDerivAt_cosh_rpow q x).continuousAt

private lemma tilt_rpow_le (q x : ℝ) : Real.cosh x ^ q ≤ Real.exp (|q| * |x|) := by
  have h1 : 1 ≤ Real.cosh x := Real.one_le_cosh x
  have h2 : Real.cosh x ≤ Real.exp |x| := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    have := Real.exp_le_exp.2 (neg_le_self (abs_nonneg x))
    linarith
  calc Real.cosh x ^ q ≤ Real.cosh x ^ |q| := Real.rpow_le_rpow_of_exponent_le h1 (le_abs_self q)
    _ ≤ Real.exp |x| ^ |q| := Real.rpow_le_rpow (by positivity) h2 (abs_nonneg _)
    _ = _ := by rw [← Real.exp_mul, mul_comm]

/-- `tanh x / x` decreases for `x > 0`. -/
private lemma tilt_tanh_ratio {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) : y * Real.tanh x ≤ x * Real.tanh y := by
  have hm : MonotoneOn (fun u => u * Real.tanh y - y * Real.tanh u) (Set.Ici y) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici y)
      (f' := fun u => 1 * Real.tanh y - y * (1 - Real.tanh u ^ 2)) ?_ (fun u _ => ?_) (fun u hu => ?_)
    · have := tilt_continuous_tanh
      fun_prop
    · exact (((hasDerivAt_id u).mul_const _).sub ((tilt_hasDerivAt_tanh u).const_mul y)).hasDerivWithinAt
    · rw [interior_Ici] at hu
      have hu' : y < u := hu
      have hc : ∀ v, 1 - Real.tanh v ^ 2 = 1 / Real.cosh v ^ 2 := fun v => by
        have := (Real.cosh_pos v).ne'
        rw [Real.tanh_eq_sinh_div_cosh]
        field_simp
        linarith [Real.cosh_sq v]
      have h1 : Real.cosh y ≤ Real.cosh u := Real.cosh_le_cosh.2 (by
        rw [abs_of_nonneg hy, abs_of_nonneg (hy.trans hu'.le)]; exact hu'.le)
      have h0 := Real.cosh_pos y
      have h2 : 1 / Real.cosh u ^ 2 ≤ 1 / Real.cosh y ^ 2 := by gcongr
      have h3 : y * (1 / Real.cosh y ^ 2) ≤ Real.tanh y := by
        rw [Real.tanh_eq_sinh_div_cosh, mul_one_div, div_le_div_iff₀ (by positivity) h0]
        have := Real.self_le_sinh_iff.2 hy
        have h4 := Real.one_le_cosh y
        have h5 : y * 1 ≤ Real.sinh y * Real.cosh y := mul_le_mul this h4 zero_le_one (hy.trans this)
        nlinarith
      rw [hc u]
      have := mul_le_mul_of_nonneg_left h2 hy
      linarith
  have := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hxy) hxy
  simp only at this
  linarith

private lemma tilt_abs_tanh_le (x : ℝ) : |Real.tanh x| ≤ 1 := (Real.abs_tanh_lt_one x).le

private lemma tilt_tanh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.2 hx) (Real.cosh_pos x).le

private lemma tilt_tanh_le {x : ℝ} (hx : 0 ≤ x) : Real.tanh x ≤ x := by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos x)]
  have hm : MonotoneOn (fun u => u * Real.cosh u - Real.sinh u) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (f' := fun u => 1 * Real.cosh u + u * Real.sinh u - Real.cosh u) ?_ (fun u _ => ?_) (fun u hu => ?_)
    · fun_prop
    · exact (((hasDerivAt_id u).mul (Real.hasDerivAt_cosh u)).sub (Real.hasDerivAt_sinh u)).hasDerivWithinAt
    · rw [interior_Ici] at hu
      have hu' : 0 < u := hu
      have := mul_nonneg hu'.le (Real.sinh_nonneg_iff.2 hu'.le)
      linarith
  have := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp at this
  linarith

private lemma tilt_sq_le_mul (x : ℝ) : Real.tanh x ^ 2 ≤ x * Real.tanh x := by
  rcases le_total 0 x with h | h
  · nlinarith [tilt_tanh_nonneg h, tilt_tanh_le h]
  · have h' := neg_nonneg.2 h
    have h1 := tilt_tanh_nonneg h'
    have h2 := tilt_tanh_le h'
    rw [Real.tanh_neg] at h1 h2
    nlinarith

/-- The two factors change their sign at the same points `x = ± y`. -/
private lemma tilt_crossing {y : ℝ} (hy : 0 < y) (x : ℝ) :
    0 ≤ (Real.tanh x ^ 2 - Real.tanh y ^ 2) * (x * Real.tanh x * Real.tanh y - y * Real.tanh x ^ 2) := by
  have hmono : ∀ u v : ℝ, 0 ≤ u → u ≤ v → Real.tanh u ≤ Real.tanh v := fun u v _ huv => by
    have : Monotone Real.tanh := monotone_of_hasDerivAt_nonneg tilt_hasDerivAt_tanh fun x => by
      have := Real.tanh_sq_lt_one x
      simp only [Pi.zero_apply]
      linarith
    exact this huv
  have key : ∀ x : ℝ, 0 ≤ x →
      0 ≤ (Real.tanh x ^ 2 - Real.tanh y ^ 2) * (x * Real.tanh x * Real.tanh y - y * Real.tanh x ^ 2) := by
    intro x hx
    have h1 := tilt_tanh_nonneg hx
    have h2 := tilt_tanh_nonneg hy.le
    have e : x * Real.tanh x * Real.tanh y - y * Real.tanh x ^ 2
        = Real.tanh x * (x * Real.tanh y - y * Real.tanh x) := by ring
    rw [e]
    rcases le_total y x with h | h
    · have h3 := hmono y x hy.le h
      exact mul_nonneg (by nlinarith) (mul_nonneg h1 (by linarith [tilt_tanh_ratio hy.le h]))
    · have h3 := hmono x y hx h
      exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith)
        (mul_nonpos_of_nonneg_of_nonpos h1 (by linarith [tilt_tanh_ratio hx h]))
  rcases le_total 0 x with h | h
  · exact key x h
  · have := key (-x) (neg_nonneg.2 h)
    rw [Real.tanh_neg] at this
    refine this.trans_eq ?_
    ring

/-! ### The weighted integrals -/

/-- The integral of `f` with the weight `cosh x ^ q`. -/
private noncomputable def tiltW (b : ℝ≥0) (q : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x, f x * Real.cosh x ^ q ∂(gaussianReal 0 b)

private lemma tilt_integrable_exp_abs (b : ℝ≥0) (c : ℝ) :
    Integrable (fun x : ℝ => Real.exp (c * |x|)) (gaussianReal 0 b) :=
  integrable_exp_mul_abs (X := id) (integrable_exp_mul_gaussianReal c) (integrable_exp_mul_gaussianReal (-c))

private lemma tilt_one_add_sq_le (x : ℝ) : 1 + x ^ 2 ≤ 2 * Real.exp |x| := by
  have := Real.quadratic_le_exp_of_nonneg (abs_nonneg x)
  rw [sq_abs] at this
  linarith [abs_nonneg x]

private lemma tilt_integrable (b : ℝ≥0) (q : ℝ) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C * (1 + x ^ 2)) :
    Integrable (fun x => f x * Real.cosh x ^ q) (gaussianReal 0 b) := by
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 0)
    simpa using this
  refine ((tilt_integrable_exp_abs b (1 + |q|)).const_mul (C * 2)).mono'
    (hf.mul (tilt_continuous_rpow q)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (tilt_cosh_rpow_pos q x)]
  calc |f x| * Real.cosh x ^ q ≤ (C * (2 * Real.exp |x|)) * Real.exp (|q| * |x|) :=
        mul_le_mul ((hC x).trans (mul_le_mul_of_nonneg_left (tilt_one_add_sq_le x) hC0))
          (tilt_rpow_le q x) (tilt_cosh_rpow_pos q x).le (by positivity)
    _ = _ := by rw [add_mul, one_mul, Real.exp_add]; ring

/-- Gaussian integration by parts. -/
private lemma tilt_stein {b : ℝ≥0} (hb : b ≠ 0) {h h' : ℝ → ℝ} (hd : ∀ y, HasDerivAt h (h' y) y)
    (h1 : Integrable h (gaussianReal 0 b)) (h2 : Integrable (fun y => y * h y) (gaussianReal 0 b))
    (h3 : Integrable h' (gaussianReal 0 b)) :
    ∫ y, y * h y ∂(gaussianReal 0 b) = b * ∫ y, h' y ∂(gaussianReal 0 b) := by
  have hb' : (b : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hb
  have hint : ∀ {f : ℝ → ℝ}, Integrable f (gaussianReal 0 b) →
      Integrable (fun y => f y * gaussianPDFReal 0 b y) := fun {f} hf => by
    rw [gaussianReal_of_var_ne_zero _ hb,
      integrable_withDensity_iff (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hf
    simpa only [toReal_gaussianPDF] using hf
  have hpdf : ∀ y, HasDerivAt (gaussianPDFReal 0 b) (-(y * gaussianPDFReal 0 b y) / b) y := fun y => by
    have h : HasDerivAt (fun y : ℝ => -(y - 0) ^ 2 / (2 * (b : ℝ))) (-y / b) y := by
      have := (((hasDerivAt_id y).sub_const 0).pow 2).neg.div_const (2 * (b : ℝ))
      refine this.congr_deriv ?_
      simp only [id]
      field_simp
      norm_num
      ring
    have h2 := h.exp.const_mul (√(2 * Real.pi * (b : ℝ)))⁻¹
    unfold gaussianPDFReal
    refine h2.congr_deriv ?_
    ring
  have h4 := integral_mul_deriv_eq_deriv_mul_of_integrable (u := h) (u' := h') (v := gaussianPDFReal 0 b)
    (v' := fun y => -(y * gaussianPDFReal 0 b y) / b) (fun y _ => hd y) (fun y _ => hpdf y)
    (((hint h2).neg.div_const (b : ℝ)).congr (ae_of_all _ fun y => by
      simp only [Pi.neg_apply, Pi.mul_apply]; ring))
    (hint h3) (hint h1)
  rw [integral_gaussianReal_eq_integral_smul hb, integral_gaussianReal_eq_integral_smul hb]
  simp only [smul_eq_mul]
  calc ∫ y, gaussianPDFReal 0 b y * (y * h y) = -(b * ∫ y, h y * (-(y * gaussianPDFReal 0 b y) / b)) := by
        rw [← integral_const_mul, ← integral_neg]; congr 1; ext y; field_simp
    _ = b * ∫ y, gaussianPDFReal 0 b y * h' y := by
        rw [h4, mul_neg, neg_neg]; congr 2; ext y; ring

/-- Integration by parts with the weight `cosh x ^ q`. -/
private lemma tilt_parts {b : ℝ≥0} (hb : b ≠ 0) (q : ℝ) {g g' : ℝ → ℝ} (hd : ∀ y, HasDerivAt g (g' y) y)
    (hg' : Continuous g') {C : ℝ} (h1 : ∀ x, |g x| ≤ C * (1 + x ^ 2)) (h2 : ∀ x, |x * g x| ≤ C * (1 + x ^ 2))
    (h3 : ∀ x, |g' x + q * (Real.tanh x * g x)| ≤ C * (1 + x ^ 2)) :
    tiltW b q (fun x => x * g x) = b * tiltW b q (fun x => g' x + q * (Real.tanh x * g x)) := by
  have hg : Continuous g := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have ht := tilt_continuous_tanh
  have h := tilt_stein hb (h := fun x => g x * Real.cosh x ^ q)
    (h' := fun x => (g' x + q * (Real.tanh x * g x)) * Real.cosh x ^ q)
    (fun y => ((hd y).mul (tilt_hasDerivAt_cosh_rpow q y)).congr_deriv (by ring))
    (tilt_integrable b q hg h1)
    ((tilt_integrable b q (continuous_id.mul hg) h2).congr (ae_of_all _ fun x => by simp [mul_assoc]))
    (tilt_integrable b q (by fun_prop) h3)
  unfold tiltW
  rw [← h]
  congr 1; ext x; ring

private lemma tiltW_comb (b : ℝ≥0) (q : ℝ) {f g : ℝ → ℝ} (u v : ℝ)
    (hf : Integrable (fun x => f x * Real.cosh x ^ q) (gaussianReal 0 b))
    (hg : Integrable (fun x => g x * Real.cosh x ^ q) (gaussianReal 0 b)) :
    tiltW b q (fun x => u * f x + v * g x) = u * tiltW b q f + v * tiltW b q g := by
  unfold tiltW
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hf.const_mul u) (hg.const_mul v)]
  congr 1; ext x; ring

private lemma tiltW_nonneg (b : ℝ≥0) (q : ℝ) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ tiltW b q f :=
  integral_nonneg fun x => mul_nonneg (hf x) (tilt_cosh_rpow_pos q x).le

private lemma tiltW_pos {b : ℝ≥0} (hb : b ≠ 0) (q : ℝ) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (hf0 : ∀ x, x ≠ 0 → 0 < f x)
    (hi : Integrable (fun x => f x * Real.cosh x ^ q) (gaussianReal 0 b)) : 0 < tiltW b q f := by
  unfold tiltW
  rw [integral_pos_iff_support_of_nonneg (fun x => mul_nonneg (hf x) (tilt_cosh_rpow_pos q x).le) hi]
  have : NullSingletonClass (gaussianReal 0 b) := nullSingletonClass_gaussianReal hb
  have h1 : gaussianReal 0 b ({0}ᶜ : Set ℝ) = 1 := by
    rw [prob_compl_eq_one_iff (measurableSet_singleton 0)]; exact measure_singleton 0
  refine (zero_lt_one.trans_eq h1.symm).trans_le (measure_mono fun x hx => ?_)
  exact (mul_pos (hf0 x hx) (tilt_cosh_rpow_pos q x)).ne'

private lemma tilt_abs_pow_le (n : ℕ) (x : ℝ) : |Real.tanh x ^ n| ≤ 1 * (1 + x ^ 2) := by
  rw [abs_pow]
  have := pow_le_one₀ (n := n) (abs_nonneg _) (tilt_abs_tanh_le x)
  nlinarith [sq_nonneg x]

private lemma tilt_abs_mul_pow_le (n : ℕ) (x : ℝ) : |x * Real.tanh x ^ n| ≤ 1 * (1 + x ^ 2) := by
  rw [abs_mul, abs_pow]
  have h := pow_le_one₀ (n := n) (abs_nonneg _) (tilt_abs_tanh_le x)
  have h1 := mul_le_mul_of_nonneg_left h (abs_nonneg x)
  nlinarith [sq_nonneg (|x| - 1), sq_abs x, abs_nonneg x]

private lemma tilt_int_pow (b : ℝ≥0) (q : ℝ) (n : ℕ) :
    Integrable (fun x => Real.tanh x ^ n * Real.cosh x ^ q) (gaussianReal 0 b) :=
  tilt_integrable b q (tilt_continuous_tanh.pow n) (tilt_abs_pow_le n)

private lemma tilt_int_mul_pow (b : ℝ≥0) (q : ℝ) (n : ℕ) :
    Integrable (fun x => (x * Real.tanh x ^ n) * Real.cosh x ^ q) (gaussianReal 0 b) :=
  tilt_integrable b q (continuous_id.mul (tilt_continuous_tanh.pow n)) (tilt_abs_mul_pow_le n)

/-- The unnormalized moment of the order `n` of `tanh x`. -/
private noncomputable def tiltR (b : ℝ≥0) (q : ℝ) (n : ℕ) : ℝ := tiltW b q (fun x => Real.tanh x ^ n)

private lemma coshMean_eq (b : ℝ≥0) (q : ℝ) (n : ℕ) :
    coshMean b q (fun x => Real.tanh x ^ n) = tiltR b q n / tiltR b q 0 := by
  simp [coshMean, tiltR, tiltW]

private lemma tiltR_zero_pos {b : ℝ≥0} (hb : b ≠ 0) (q : ℝ) : 0 < tiltR b q 0 :=
  tiltW_pos hb q (fun _ => by simp) (fun _ _ => by simp) (tilt_int_pow b q 0)

private lemma tilt_tanh_sq_pos {x : ℝ} (hx : x ≠ 0) : 0 < Real.tanh x ^ 2 := by
  have h : Real.tanh x ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_ne_zero (Real.sinh_ne_zero.2 hx) (Real.cosh_pos x).ne'
  positivity

private lemma tiltR_two_pos {b : ℝ≥0} (hb : b ≠ 0) (q : ℝ) : 0 < tiltR b q 2 :=
  tiltW_pos hb q (fun _ => sq_nonneg _) (fun _ hx => tilt_tanh_sq_pos hx) (tilt_int_pow b q 2)

private lemma tiltR_two_lt {b : ℝ≥0} (hb : b ≠ 0) (q : ℝ) : tiltR b q 2 < tiltR b q 0 := by
  have hpos : ∀ x, 0 < 1 * Real.tanh x ^ 0 + (-1) * Real.tanh x ^ 2 := fun x => by
    have := Real.tanh_sq_lt_one x
    rw [pow_zero]; linarith
  have h := tiltW_pos hb q (f := fun x => 1 * Real.tanh x ^ 0 + (-1) * Real.tanh x ^ 2)
    (fun x => (hpos x).le) (fun x _ => hpos x)
    ((((tilt_int_pow b q 0).const_mul 1).add ((tilt_int_pow b q 2).const_mul (-1))).congr
      (ae_of_all _ fun x => by simp only [Pi.add_apply]; ring))
  rw [tiltW_comb b q _ _ (tilt_int_pow b q 0) (tilt_int_pow b q 2)] at h
  unfold tiltR
  linarith

private lemma tiltR_four_lt {b : ℝ≥0} (hb : b ≠ 0) (q : ℝ) : tiltR b q 4 < tiltR b q 2 := by
  have e : ∀ x, 1 * Real.tanh x ^ 2 + (-1) * Real.tanh x ^ 4 = Real.tanh x ^ 2 * (1 - Real.tanh x ^ 2) := fun x => by
    ring
  have hpos : ∀ x, 0 < 1 - Real.tanh x ^ 2 := fun x => by linarith [Real.tanh_sq_lt_one x]
  have h := tiltW_pos hb q (f := fun x => 1 * Real.tanh x ^ 2 + (-1) * Real.tanh x ^ 4)
    (fun x => by rw [e]; exact mul_nonneg (sq_nonneg _) (hpos x).le)
    (fun x hx => by rw [e]; exact mul_pos (tilt_tanh_sq_pos hx) (hpos x))
    ((((tilt_int_pow b q 2).const_mul 1).add ((tilt_int_pow b q 4).const_mul (-1))).congr
      (ae_of_all _ fun x => by simp only [Pi.add_apply]; ring))
  rw [tiltW_comb b q _ _ (tilt_int_pow b q 2) (tilt_int_pow b q 4)] at h
  unfold tiltR
  linarith

/-- The Cauchy-Schwarz inequality for `1` and `tanh x ^ 2`. -/
private lemma tiltR_sq_le {b : ℝ≥0} (hb : b ≠ 0) (q : ℝ) : tiltR b q 2 ^ 2 ≤ tiltR b q 4 * tiltR b q 0 := by
  have hN := tiltR_zero_pos hb q
  set N := tiltR b q 0 with hNd
  set R := tiltR b q 2 with hRd
  have h := tiltW_nonneg b q (f := fun x => (N * Real.tanh x ^ 2 - R) ^ 2) fun x => sq_nonneg _
  have e : (fun x => (N * Real.tanh x ^ 2 - R) ^ 2) = fun x => N ^ 2 * Real.tanh x ^ 4
      + 1 * (-2 * N * R * Real.tanh x ^ 2 + R ^ 2 * Real.tanh x ^ 0) := by ext x; ring
  have h2 := tilt_int_pow b q 2
  have h0 := tilt_int_pow b q 0
  rw [e, tiltW_comb b q _ _ (tilt_int_pow b q 4) (((h2.const_mul (-2 * N * R)).add (h0.const_mul (R ^ 2))).congr
    (ae_of_all _ fun x => by simp only [Pi.add_apply]; ring)), tiltW_comb b q _ _ h2 h0] at h
  change 0 ≤ N ^ 2 * tiltR b q 4 + 1 * (-2 * N * R * R + R ^ 2 * N) at h
  have h3 : 0 ≤ N * (tiltR b q 4 * N - R ^ 2) := by linarith
  linarith [nonneg_of_mul_nonneg_right h3 hN]

/-! ### The three integrations by parts -/

private lemma tilt_parts_one {b : ℝ≥0} (hb : b ≠ 0) (q : ℝ) :
    tiltW b q (fun x => x * Real.tanh x ^ 1) = b * (tiltR b q 0 + (q - 1) * tiltR b q 2) := by
  have ht := tilt_continuous_tanh
  have h := tilt_parts hb q (g := fun x => Real.tanh x ^ 1) (g' := fun x => 1 - Real.tanh x ^ 2)
    (fun y => by simpa using tilt_hasDerivAt_tanh y) (by fun_prop) (C := 2 + |q|)
    (fun x => (tilt_abs_pow_le 1 x).trans (by gcongr; linarith [abs_nonneg q]))
    (fun x => (tilt_abs_mul_pow_le 1 x).trans (by gcongr; linarith [abs_nonneg q])) (fun x => ?_)
  · rw [h]
    have e : (fun x => 1 - Real.tanh x ^ 2 + q * (Real.tanh x * Real.tanh x ^ 1))
        = fun x => 1 * Real.tanh x ^ 0 + (q - 1) * Real.tanh x ^ 2 := by ext x; ring
    rw [e, tiltW_comb b q _ _ (tilt_int_pow b q 0) (tilt_int_pow b q 2), one_mul]
    rfl
  · have h1 := Real.tanh_sq_lt_one x
    have h2 := sq_nonneg (Real.tanh x)
    have h3 : |1 - Real.tanh x ^ 2 + q * (Real.tanh x * Real.tanh x ^ 1)| ≤ 2 + |q| := by
      refine (abs_add_le _ _).trans ?_
      rw [show Real.tanh x * Real.tanh x ^ 1 = Real.tanh x ^ 2 by ring, abs_mul, abs_of_nonneg h2,
        abs_of_nonneg (by linarith : 0 ≤ 1 - Real.tanh x ^ 2)]
      nlinarith [mul_le_mul_of_nonneg_left h1.le (abs_nonneg q)]
    nlinarith [sq_nonneg x, abs_nonneg q, mul_nonneg (abs_nonneg q) (sq_nonneg x)]

private lemma tilt_parts_three {b : ℝ≥0} (hb : b ≠ 0) (q : ℝ) :
    tiltW b q (fun x => x * Real.tanh x ^ 3) = b * (3 * tiltR b q 2 + (q - 3) * tiltR b q 4) := by
  have ht := tilt_continuous_tanh
  have h := tilt_parts hb q (g := fun x => Real.tanh x ^ 3)
    (g' := fun x => 3 * Real.tanh x ^ 2 * (1 - Real.tanh x ^ 2))
    (fun y => ((tilt_hasDerivAt_tanh y).pow 3).congr_deriv (by norm_num)) (by fun_prop) (C := 3 + |q|)
    (fun x => (tilt_abs_pow_le 3 x).trans (by gcongr; linarith [abs_nonneg q]))
    (fun x => (tilt_abs_mul_pow_le 3 x).trans (by gcongr; linarith [abs_nonneg q])) (fun x => ?_)
  · rw [h]
    have e : (fun x => 3 * Real.tanh x ^ 2 * (1 - Real.tanh x ^ 2) + q * (Real.tanh x * Real.tanh x ^ 3))
        = fun x => 3 * Real.tanh x ^ 2 + (q - 3) * Real.tanh x ^ 4 := by ext x; ring
    rw [e, tiltW_comb b q _ _ (tilt_int_pow b q 2) (tilt_int_pow b q 4)]
    rfl
  · have h1 := Real.tanh_sq_lt_one x
    have h2 := sq_nonneg (Real.tanh x)
    have h4 : Real.tanh x ^ 4 ≤ 1 := by nlinarith
    have h5 : 0 ≤ Real.tanh x ^ 4 := by positivity
    have h3 : |3 * Real.tanh x ^ 2 * (1 - Real.tanh x ^ 2) + q * (Real.tanh x * Real.tanh x ^ 3)| ≤ 3 + |q| := by
      refine (abs_add_le _ _).trans ?_
      rw [show Real.tanh x * Real.tanh x ^ 3 = Real.tanh x ^ 4 by ring, abs_mul q, abs_of_nonneg h5,
        abs_of_nonneg (mul_nonneg (by positivity) (by linarith) : 0 ≤ 3 * Real.tanh x ^ 2 * (1 - Real.tanh x ^ 2))]
      nlinarith [mul_le_mul_of_nonneg_left h4 (abs_nonneg q)]
    nlinarith [sq_nonneg x, abs_nonneg q, mul_nonneg (abs_nonneg q) (sq_nonneg x)]

private lemma tilt_int_sq (b : ℝ≥0) (q : ℝ) :
    Integrable (fun x => (x * x) * Real.cosh x ^ q) (gaussianReal 0 b) :=
  tilt_integrable b q (f := fun x => x * x) (by fun_prop) (C := 1) fun x => by
    rw [abs_mul, abs_mul_abs_self]; nlinarith

private lemma tilt_parts_id {b : ℝ≥0} (hb : b ≠ 0) (q : ℝ) :
    tiltW b q (fun x => x * x) = b * (tiltR b q 0 + q * tiltW b q (fun x => x * Real.tanh x ^ 1)) := by
  have h := tilt_parts hb q (g := fun x => x) (g' := fun _ => 1) (fun y => hasDerivAt_id y) (by fun_prop)
    (C := 1 + |q|) (fun x => ?_) (fun x => ?_) (fun x => ?_)
  · rw [h]
    have e : (fun x => 1 + q * (Real.tanh x * x))
        = fun x => 1 * Real.tanh x ^ 0 + q * (x * Real.tanh x ^ 1) := by ext x; ring
    rw [e, tiltW_comb b q _ _ (tilt_int_pow b q 0) (tilt_int_mul_pow b q 1), one_mul]
    rfl
  · have := tilt_abs_mul_pow_le 0 x
    rw [pow_zero, mul_one] at this
    exact this.trans (by gcongr; linarith [abs_nonneg q])
  · rw [abs_mul, abs_mul_abs_self]
    nlinarith [sq_nonneg x, abs_nonneg q, mul_nonneg (abs_nonneg q) (sq_nonneg x)]
  · have h1 := tilt_abs_mul_pow_le 1 x
    rw [pow_one, mul_comm x] at h1
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_one]
    nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg q), sq_nonneg x]

/-! ### The fourth moment -/

private lemma tiltR_four_le {b : ℝ≥0} (hb : b ≠ 0) (q : ℝ) : tiltR b q 4 * tiltR b q 0 ≤ 3 * tiltR b q 2 ^ 2 := by
  have h2 := tiltR_two_pos hb q
  have h4 := tiltR_four_lt hb q
  have hN := tiltR_zero_pos hb q
  have h4p : 0 < tiltR b q 4 := by
    by_contra hcon
    have := tiltR_sq_le hb q
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hcon)) hN.le, pow_pos h2 2]
  have hb' : (0 : ℝ) < b := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hb)
  -- the crossing point
  set κ := tiltR b q 4 / tiltR b q 2 with hκ
  have hκ0 : 0 < κ := div_pos h4p h2
  have hκ1 : κ < 1 := (div_lt_one h2).2 h4
  have hs1 : √κ < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hκ1
  have hs0 : 0 < √κ := Real.sqrt_pos.2 hκ0
  obtain ⟨y, hy, hty⟩ : ∃ y, 0 < y ∧ Real.tanh y = √κ :=
    ⟨Real.artanh √κ, Real.artanh_pos ⟨hs0, hs1⟩, Real.tanh_artanh ⟨by linarith, hs1⟩⟩
  have hty2 : Real.tanh y ^ 2 = κ := by rw [hty, Real.sq_sqrt hκ0.le]
  have h := tiltW_nonneg b q (tilt_crossing hy)
  have e : (fun x => (Real.tanh x ^ 2 - Real.tanh y ^ 2) * (x * Real.tanh x * Real.tanh y - y * Real.tanh x ^ 2))
      = fun x => Real.tanh y * (1 * (x * Real.tanh x ^ 3) + (-κ) * (x * Real.tanh x ^ 1))
        + (-y) * (1 * Real.tanh x ^ 4 + (-κ) * Real.tanh x ^ 2) := by
    ext x; rw [hty2]; ring
  have i1 := tilt_int_mul_pow b q 1
  have i3 := tilt_int_mul_pow b q 3
  have j2 := tilt_int_pow b q 2
  have j4 := tilt_int_pow b q 4
  rw [e, tiltW_comb b q _ _ (((i3.const_mul 1).add (i1.const_mul (-κ))).congr
      (ae_of_all _ fun x => by simp only [Pi.add_apply]; ring))
    (((j4.const_mul 1).add (j2.const_mul (-κ))).congr (ae_of_all _ fun x => by simp only [Pi.add_apply]; ring)),
    tiltW_comb b q _ _ i3 i1, tiltW_comb b q _ _ j4 j2, tilt_parts_three hb, tilt_parts_one hb, hty] at h
  change 0 ≤ √κ * _ + (-y) * (1 * tiltR b q 4 + (-κ) * tiltR b q 2) at h
  have hκR : κ * tiltR b q 2 = tiltR b q 4 := div_mul_cancel₀ _ h2.ne'
  rw [show (1 * tiltR b q 4 + (-κ) * tiltR b q 2) = 0 by linarith, mul_zero, add_zero] at h
  have h5 := nonneg_of_mul_nonneg_right h hs0
  have h6 : 0 ≤ b * ((3 * tiltR b q 2 + (q - 3) * tiltR b q 4) * tiltR b q 2
      - tiltR b q 4 * (tiltR b q 0 + (q - 1) * tiltR b q 2)) := by
    have := mul_nonneg h5 h2.le
    refine this.trans_eq ?_
    rw [← hκR]; ring
  have h7 := nonneg_of_mul_nonneg_right h6 hb'
  nlinarith [mul_pos h4p h2]

/-- The second moment is strictly between zero and one, and the fourth moment is at most the second one. -/
theorem coshMean_basic {b : ℝ≥0} (hb : b ≠ 0) (p : ℝ) :
    0 < coshMean b p (fun x => Real.tanh x ^ 2) ∧ coshMean b p (fun x => Real.tanh x ^ 2) < 1 ∧
      coshMean b p (fun x => Real.tanh x ^ 2) ^ 2 ≤ coshMean b p (fun x => Real.tanh x ^ 4) ∧
      coshMean b p (fun x => Real.tanh x ^ 4) ≤ coshMean b p (fun x => Real.tanh x ^ 2) := by
  have hN := tiltR_zero_pos hb p
  simp only [coshMean_eq]
  refine ⟨div_pos (tiltR_two_pos hb p) hN, (div_lt_one hN).2 (tiltR_two_lt hb p), ?_,
    div_le_div_of_nonneg_right (tiltR_four_lt hb p).le hN.le⟩
  rw [div_pow, div_le_div_iff₀ (by positivity) hN]
  nlinarith [mul_le_mul_of_nonneg_right (tiltR_sq_le hb p) hN.le]

/-- The fourth moment of the score is at most three times the square of the second moment. -/
theorem coshMean_fourth {b : ℝ≥0} (hb : b ≠ 0) {p : ℝ} (hp : 0 ≤ p) :
    coshMean b p (fun x => Real.tanh x ^ 4) ≤ 3 * coshMean b p (fun x => Real.tanh x ^ 2) ^ 2 := by
  have _ := hp
  have hN := tiltR_zero_pos hb p
  simp only [coshMean_eq]
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ hN (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (tiltR_four_le hb p) hN.le]

/-! ### The time bound -/

/-- The mean of the weight as a function of the standard deviation. -/
private noncomputable def tiltZ (q s : ℝ) : ℝ := ∫ x, Real.cosh (s * x) ^ q ∂(gaussianReal 0 1)

/-- The variance with the standard deviation `s`. -/
private noncomputable def tiltV (s : ℝ) : ℝ≥0 := .mk (s ^ 2) (sq_nonneg s)

private lemma tiltV_coe (s : ℝ) : (tiltV s : ℝ) = s ^ 2 := rfl

private lemma tilt_integral_scale (s : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂(gaussianReal 0 (tiltV s)) = ∫ x, f (s * x) ∂(gaussianReal 0 1) := by
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) s
  rw [mul_zero, mul_one] at h
  rw [tiltV, ← h, integral_map (by fun_prop) hf.aestronglyMeasurable]

private lemma tiltZ_eq (q s : ℝ) : tiltZ q s = tiltR (tiltV s) q 0 := by
  simp only [tiltR, tiltW, pow_zero, one_mul]
  exact (tilt_integral_scale s (tilt_continuous_rpow q)).symm

private lemma tiltZ_hasDerivAt (q s : ℝ) :
    HasDerivAt (tiltZ q) (∫ x, q * (x * Real.tanh (s * x)) * Real.cosh (s * x) ^ q ∂(gaussianReal 0 1)) s := by
  have hc := tilt_continuous_rpow q
  have ht := tilt_continuous_tanh
  have hm : ∀ u : ℝ, Continuous fun x : ℝ => Real.cosh (u * x) ^ q := fun u =>
    hc.comp (continuous_const.mul continuous_id)
  have hle : ∀ u x : ℝ, Real.cosh (u * x) ^ q ≤ Real.exp (|q| * |u| * |x|) := fun u x => by
    have := tilt_rpow_le q (u * x)
    rwa [abs_mul, ← mul_assoc] at this
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s one_pos)
    (F := fun u x => Real.cosh (u * x) ^ q)
    (F' := fun u x => q * (x * Real.tanh (u * x)) * Real.cosh (u * x) ^ q)
    (bound := fun x => |q| * Real.exp ((1 + |q| * (|s| + 1)) * |x|))
    (Filter.Eventually.of_forall fun u => (hm u).aestronglyMeasurable)
    ((tilt_integrable_exp_abs 1 (|q| * |s|)).mono' (hm s).aestronglyMeasurable (ae_of_all _ fun x => ?_))
    (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun x u hu => ?_)
    ((tilt_integrable_exp_abs 1 _).const_mul _) (ae_of_all _ fun x u _ => ?_)).2
  · rw [Real.norm_of_nonneg (tilt_cosh_rpow_pos q _).le]
    exact hle s x
  · have := hm s
    fun_prop
  · have hu' : |u| ≤ |s| + 1 := by
      have := abs_sub_abs_le_abs_sub u s
      rw [Metric.mem_ball, Real.dist_eq] at hu
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (tilt_cosh_rpow_pos q _), add_mul, one_mul,
      Real.exp_add, mul_assoc]
    have h1 : |x| * |Real.tanh (u * x)| ≤ Real.exp |x| := by
      have := mul_le_mul_of_nonneg_left (tilt_abs_tanh_le (u * x)) (abs_nonneg x)
      linarith [Real.add_one_le_exp |x|]
    have h2 : Real.cosh (u * x) ^ q ≤ Real.exp (|q| * (|s| + 1) * |x|) := (hle u x).trans (by gcongr)
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (tilt_cosh_rpow_pos q _).le (Real.exp_pos _).le) (abs_nonneg q)
  · have h1 : HasDerivAt (fun u : ℝ => u * x) x u := by simpa using (hasDerivAt_id u).mul_const x
    refine ((tilt_hasDerivAt_cosh_rpow q (u * x)).comp u h1).congr_deriv ?_
    ring

/-- The derivative of `tiltZ q` with respect to the positive scale `s`, expressed using
the zeroth and second unnormalized moments. -/
private lemma tiltZ_hasDerivAt' (q : ℝ) {s : ℝ} (hs : 0 < s) (hb : tiltV s ≠ 0) :
    HasDerivAt (tiltZ q)
      (q * s * (tiltR (tiltV s) q 0 + (q - 1) * tiltR (tiltV s) q 2)) s := by
  refine (tiltZ_hasDerivAt q s).congr_deriv ?_
  have h := tilt_parts_one hb q
  have hc : Continuous fun x : ℝ => (x * Real.tanh x ^ 1) * Real.cosh x ^ q :=
    (continuous_id.mul (tilt_continuous_tanh.pow 1)).mul (tilt_continuous_rpow q)
  rw [tiltW, tilt_integral_scale s hc] at h
  have h1 : s * ∫ x, q * (x * Real.tanh (s * x)) * Real.cosh (s * x) ^ q ∂(gaussianReal 0 1)
      = q * (s ^ 2 * (tiltR (tiltV s) q 0 + (q - 1) * tiltR (tiltV s) q 2)) := by
    rw [← tiltV_coe, ← h, ← integral_const_mul, ← integral_const_mul]
    congr 1; ext x; ring
  refine mul_left_cancel₀ hs.ne' (h1.trans ?_)
  ring

/-- The two second moments, with the exponents `1 + α` and `α - 1`. -/
private lemma tilt_compare {b : ℝ≥0} (hb : b ≠ 0) {α r r' : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    (hr : r = tiltR b (1 + α) 2 / tiltR b (1 + α) 0) (hr' : r' = tiltR b (α - 1) 2 / tiltR b (α - 1) 0) :
    r / 4 ≤ r' := by
  have hb' : (0 : ℝ) < b := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hb)
  -- the upper bound for `r`
  have h1 : r ≤ b * (1 + α * r) := by
    have hN := tiltR_zero_pos hb (1 + α)
    have h := tilt_parts_one hb (1 + α)
    have h2 : tiltR b (1 + α) 2 ≤ tiltW b (1 + α) (fun x => x * Real.tanh x ^ 1) :=
      integral_mono (tilt_int_pow b _ 2) (tilt_int_mul_pow b _ 1) fun x =>
        mul_le_mul_of_nonneg_right (by simpa using tilt_sq_le_mul x) (tilt_cosh_rpow_pos _ x).le
    rw [h] at h2
    rw [hr, div_le_iff₀ hN]
    refine h2.trans_eq ?_
    field_simp
    ring
  have hr0 : 0 < r := hr ▸ div_pos (tiltR_two_pos hb _) (tiltR_zero_pos hb _)
  have hr1 : r < 1 := hr ▸ (div_lt_one (tiltR_zero_pos hb _)).2 (tiltR_two_lt hb _)
  have hr0' : 0 < r' := hr' ▸ div_pos (tiltR_two_pos hb _) (tiltR_zero_pos hb _)
  have hr1' : r' < 1 := hr' ▸ (div_lt_one (tiltR_zero_pos hb _)).2 (tiltR_two_lt hb _)
  -- the lower bound for `r'`
  have h2 : b * (1 + (α - 2) * r') ^ 2 ≤ r' * (1 + (α - 1) * (b * (1 + (α - 2) * r'))) := by
    set q := α - 1 with hq
    have hN := tiltR_zero_pos hb q
    have hA := tilt_parts_one hb q
    have hB := tilt_parts_id hb q
    have hR := tiltR_two_pos hb q
    set A := tiltW b q (fun x => x * Real.tanh x ^ 1) with hAd
    set B := tiltW b q (fun x => x * x) with hBd
    set N := tiltR b q 0 with hNd
    set R := tiltR b q 2 with hRd
    have h := tiltW_nonneg b q (f := fun x => (R * x - A * Real.tanh x) ^ 2) fun x => sq_nonneg _
    have e : (fun x => (R * x - A * Real.tanh x) ^ 2) = fun x => R ^ 2 * (x * x)
        + 1 * (-2 * R * A * (x * Real.tanh x ^ 1) + A ^ 2 * Real.tanh x ^ 2) := by ext x; ring
    have i1 := tilt_int_mul_pow b q 1
    have i2 := tilt_int_pow b q 2
    rw [e, tiltW_comb b q _ _ (tilt_int_sq b q) (((i1.const_mul (-2 * R * A)).add (i2.const_mul (A ^ 2))).congr
      (ae_of_all _ fun x => by simp only [Pi.add_apply]; ring)), tiltW_comb b q _ _ i1 i2] at h
    change 0 ≤ R ^ 2 * B + 1 * (-2 * R * A * A + A ^ 2 * R) at h
    have h3 : 0 ≤ R * (R * B - A ^ 2) := by linarith
    have h4 := nonneg_of_mul_nonneg_right h3 hR
    have hRN : R = r' * N := by rw [hr', div_mul_cancel₀ _ hN.ne']
    have hA' : A = b * (1 + (α - 2) * r') * N := by rw [hA, hRN, hq]; ring
    rw [hB, hA', hRN] at h4
    have h5 : 0 ≤ (b * N ^ 2) * (r' * (1 + q * (b * (1 + (α - 2) * r'))) - b * (1 + (α - 2) * r') ^ 2) := by
      refine h4.trans_eq ?_; ring
    linarith [nonneg_of_mul_nonneg_right h5 (by positivity)]
  have h3 : b * (1 - (3 - α) * r') ≤ r' := by
    have : 0 ≤ (2 - α) * (b * r' ^ 2) := mul_nonneg (by linarith) (by positivity)
    nlinarith
  by_contra hcon
  have hcon' := not_le.1 hcon
  have h4 : 0 < 1 - (3 - α) * r' := by nlinarith
  have h5 : r * (1 - (3 - α) * r') ≤ (1 + α * r) * r' :=
    calc r * (1 - (3 - α) * r') ≤ b * (1 + α * r) * (1 - (3 - α) * r') := mul_le_mul_of_nonneg_right h1 h4.le
      _ = (1 + α * r) * (b * (1 - (3 - α) * r')) := by ring
      _ ≤ (1 + α * r) * r' := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h6 : r ≤ r' * (1 + 3 * r) := by linarith
  nlinarith

/-- For `b > 0` and `0 < α ≤ 1/2`, bound `−log(1 − E[tanh² X])` under the
`cosh(x)^(1 + α)` tilt of `N(0,b)` by an explicit multiple of `b`. -/
theorem coshMean_log {b : ℝ≥0} (hb : b ≠ 0) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    -Real.log (1 - coshMean b (1 + α) (fun x => Real.tanh x ^ 2))
      ≤ (1 + max 0 ((1 + α) * α / 2 - (1 - α) * (2 - α) / 8)) * b := by
  set M := 1 + max 0 ((1 + α) * α / 2 - (1 - α) * (2 - α) / 8) with hM
  have hV0 : ∀ s : ℝ, 0 < s → tiltV s ≠ 0 := fun s hs h => by
    have := tiltV_coe s
    rw [h, NNReal.coe_zero] at this
    exact (pow_pos hs 2).ne this
  have hZpos : ∀ q s, 0 < tiltZ q s := fun q s => by
    have hi : Integrable (fun x : ℝ => Real.cosh (s * x) ^ q) (gaussianReal 0 1) := by
      refine (tilt_integrable_exp_abs 1 (|q| * |s|)).mono'
        ((tilt_continuous_rpow q).comp (continuous_const.mul continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (tilt_cosh_rpow_pos q _).le]
      have := tilt_rpow_le q (s * x)
      rwa [abs_mul, ← mul_assoc] at this
    refine (integral_pos_iff_support_of_nonneg (fun x => (tilt_cosh_rpow_pos q _).le) hi).2 ?_
    have : Function.support (fun x : ℝ => Real.cosh (s * x) ^ q) = Set.univ :=
      Set.eq_univ_of_forall fun x => (tilt_cosh_rpow_pos q _).ne'
    rw [this, measure_univ]
    exact zero_lt_one
  -- the bound as a function of the standard deviation
  set G : ℝ → ℝ := fun s => M * s ^ 2 - (Real.log (tiltZ (1 + α) s) - Real.log (tiltZ (α - 1) s)) with hG
  have hGc : Continuous G := by
    have h : ∀ q, Continuous (tiltZ q) := fun q =>
      continuous_iff_continuousAt.2 fun s => (tiltZ_hasDerivAt q s).continuousAt
    exact (by fun_prop : Continuous fun s : ℝ => M * s ^ 2).sub
      (((h _).log fun s => (hZpos _ s).ne').sub ((h _).log fun s => (hZpos _ s).ne'))
  have hm : MonotoneOn G (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hGc.continuousOn
      (f' := fun s => M * (2 * s) -
        ((1 + α) * s * (tiltR (tiltV s) (1 + α) 0 + (1 + α - 1) * tiltR (tiltV s) (1 + α) 2) / tiltZ (1 + α) s
        - (α - 1) * s * (tiltR (tiltV s) (α - 1) 0 + (α - 1 - 1) * tiltR (tiltV s) (α - 1) 2) / tiltZ (α - 1) s))
      (fun s hs => ?_) (fun s hs => ?_)
    all_goals
      rw [interior_Ici] at hs
      have hs' : 0 < s := hs
      have hbs := hV0 s hs'
    · have h1 := (tiltZ_hasDerivAt' (1 + α) hs' hbs).log (hZpos _ s).ne'
      have h2 := (tiltZ_hasDerivAt' (α - 1) hs' hbs).log (hZpos _ s).ne'
      have h3 : HasDerivAt (fun s : ℝ => M * s ^ 2) (M * (2 * s)) s := by
        simpa using (hasDerivAt_pow 2 s).const_mul M
      exact (h3.sub (h1.sub h2)).hasDerivWithinAt
    · rw [tiltZ_eq, tiltZ_eq]
      have hN := tiltR_zero_pos hbs (1 + α)
      have hN' := tiltR_zero_pos hbs (α - 1)
      have hc := tilt_compare hbs hα0 hα1 rfl rfl
      have hr0 := div_pos (tiltR_two_pos hbs (1 + α)) hN
      have hr1 := (div_lt_one hN).2 (tiltR_two_lt hbs (1 + α))
      set r := tiltR (tiltV s) (1 + α) 2 / tiltR (tiltV s) (1 + α) 0 with hr
      set r' := tiltR (tiltV s) (α - 1) 2 / tiltR (tiltV s) (α - 1) 0 with hr'
      have e1 : tiltR (tiltV s) (1 + α) 2 = r * tiltR (tiltV s) (1 + α) 0 := (div_mul_cancel₀ _ hN.ne').symm
      have e2 : tiltR (tiltV s) (α - 1) 2 = r' * tiltR (tiltV s) (α - 1) 0 := (div_mul_cancel₀ _ hN'.ne').symm
      have e : M * (2 * s) -
          ((1 + α) * s * (tiltR (tiltV s) (1 + α) 0 + (1 + α - 1) * tiltR (tiltV s) (1 + α) 2)
              / tiltR (tiltV s) (1 + α) 0
          - (α - 1) * s * (tiltR (tiltV s) (α - 1) 0 + (α - 1 - 1) * tiltR (tiltV s) (α - 1) 2)
              / tiltR (tiltV s) (α - 1) 0)
          = s * (2 * M - 2 - (1 + α) * α * r + (1 - α) * (2 - α) * r') := by
        rw [e1, e2]
        field_simp
        ring
      rw [e]
      refine mul_nonneg hs'.le ?_
      set K := (1 + α) * α / 2 - (1 - α) * (2 - α) / 8 with hK
      have k1 : (1 - α) * (2 - α) * (r / 4) ≤ (1 - α) * (2 - α) * r' :=
        mul_le_mul_of_nonneg_left hc (mul_nonneg (by linarith) (by linarith))
      have k2 : r * K ≤ max 0 K := by
        have := mul_le_mul_of_nonneg_left (le_max_right 0 K) hr0.le
        have := mul_le_mul_of_nonneg_right hr1.le (le_max_left 0 K)
        linarith
      have k3 : (1 + α) * α * r - (1 - α) * (2 - α) * (r / 4) = 2 * (r * K) := by rw [hK]; ring
      rw [hM]
      linarith
  -- the values at zero and at the standard deviation `√b`
  have hG0 : G 0 = 0 := by simp [hG, tiltZ]
  have hVb : tiltV √b = b := NNReal.eq (by rw [tiltV_coe, Real.sq_sqrt b.coe_nonneg])
  have hfin := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (Real.sqrt_nonneg b)) (Real.sqrt_nonneg b)
  rw [hG0] at hfin
  simp only [hG] at hfin
  rw [Real.sq_sqrt b.coe_nonneg, tiltZ_eq, tiltZ_eq, hVb] at hfin
  have hN := tiltR_zero_pos hb (1 + α)
  have hN' := tiltR_zero_pos hb (α - 1)
  have hD : tiltR b (α - 1) 0 = tiltR b (1 + α) 0 - tiltR b (1 + α) 2 := by
    have h := tiltW_comb b (1 + α) 1 (-1) (tilt_int_pow b (1 + α) 0) (tilt_int_pow b (1 + α) 2)
    have h1 : tiltR b (α - 1) 0
        = tiltW b (1 + α) (fun x => 1 * Real.tanh x ^ 0 + (-1) * Real.tanh x ^ 2) := by
      unfold tiltR tiltW
      congr 1; ext x
      have hc := Real.cosh_pos x
      dsimp only
      rw [show α - 1 = 1 + α - (2 : ℕ) by push_cast; ring, Real.rpow_sub_natCast hc.ne',
        Real.tanh_eq_sinh_div_cosh]
      field_simp
      linarith [Real.cosh_sq x]
    rw [h1, h]
    unfold tiltR
    ring
  have hrat : 1 - coshMean b (1 + α) (fun x => Real.tanh x ^ 2) = tiltR b (α - 1) 0 / tiltR b (1 + α) 0 := by
    rw [coshMean_eq, hD]
    field_simp
  rw [hrat, Real.log_div hN'.ne' hN.ne']
  linarith

end DPLean
