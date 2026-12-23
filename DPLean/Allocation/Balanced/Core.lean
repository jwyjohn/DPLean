import DPLean.Allocation.Balanced.Fractional
import DPLean.Allocation.Balanced.Moments
import DPLean.Allocation.Balanced.Polynomial

/-!
# The fractional moment of the conditional likelihood ratio

For `0 < r ≤ 4/5`, combine the corrected moment bound, the mixed moment identities
and the polynomial inequalities. For `4/5 ≤ r < 1`, interpolate between the mean
and the second moment of `balW`.
-/

open MeasureTheory ProbabilityTheory Finset

namespace DPLean

/-! ### The function `log cosh` -/

private lemma nonneg_of_hasDerivAt {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0)
    (h1 : ∀ x, 0 ≤ x → 0 ≤ f' x) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ f y := by
  have := monotoneOn_of_hasDerivWithinAt_nonneg (f := f) (f' := f') (convex_Icc 0 y)
    (fun x _ => (h x).continuousAt.continuousWithinAt) (fun x _ => (h x).hasDerivWithinAt)
    (fun x hx => h1 x (interior_subset hx).1)
  exact h0 ▸ this (Set.left_mem_Icc.2 hy) (Set.right_mem_Icc.2 hy) hy

private lemma sinh_le_mul_cosh {y : ℝ} (hy : 0 ≤ y) : Real.sinh y ≤ y * Real.cosh y := by
  have h := nonneg_of_hasDerivAt (f := fun y => y * Real.cosh y - Real.sinh y) (f' := fun y => y * Real.sinh y)
    (fun x => (((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)).congr_deriv (by simp))
    (by simp) (fun x hx => mul_nonneg hx (Real.sinh_nonneg_iff.2 hx)) hy
  exact sub_nonneg.1 h

private lemma sinh_ge_mul_cosh {y : ℝ} (hy : 0 ≤ y) : (y - y ^ 3 / 3) * Real.cosh y ≤ Real.sinh y := by
  have h := nonneg_of_hasDerivAt (f := fun y => Real.sinh y - (y - y ^ 3 / 3) * Real.cosh y)
    (f' := fun y => y * (y * Real.cosh y - Real.sinh y) + y ^ 3 / 3 * Real.sinh y)
    (fun x => ((Real.hasDerivAt_sinh x).sub (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 3)).mul
      (Real.hasDerivAt_cosh x))).congr_deriv (by simp; ring))
    (by simp) (fun x hx => by
      have h1 := sinh_le_mul_cosh hx
      have h2 := Real.sinh_nonneg_iff.2 hx
      have h3 := sub_nonneg.2 h1
      positivity) hy
  exact sub_nonneg.1 h

/-- The lower bound of the fourth degree for `log cosh`. -/
private lemma log_cosh_ge {y : ℝ} (hy : 0 ≤ y) : y ^ 2 / 2 - y ^ 4 / 12 ≤ Real.log (Real.cosh y) := by
  have h := nonneg_of_hasDerivAt (f := fun y => Real.log (Real.cosh y) - (y ^ 2 / 2 - y ^ 4 / 12))
    (f' := fun y => Real.sinh y / Real.cosh y - (y - y ^ 3 / 3))
    (fun x => (((Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne').sub
      (((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 4 x).div_const 12))).congr_deriv (by simp; ring))
    (by simp) (fun x hx => by
      rw [sub_nonneg, le_div_iff₀ (Real.cosh_pos x)]; exact sinh_ge_mul_cosh hx) hy
  exact sub_nonneg.1 h

/-- The function `log cosh y / y` increases. -/
private lemma log_cosh_ratio {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    y * Real.log (Real.cosh x) ≤ x * Real.log (Real.cosh y) := by
  have hp : 1 ≤ y / x := (one_le_div hx).2 hxy
  have h := (convexOn_rpow hp).2 (Set.mem_Ici.2 (Real.exp_pos x).le) (Set.mem_Ici.2 (Real.exp_pos (-x)).le)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [← Real.exp_mul, ← Real.exp_mul, neg_mul, mul_div_cancel₀ _ hx.ne',
    show 1 / 2 * Real.exp x + 1 / 2 * Real.exp (-x) = Real.cosh x by rw [Real.cosh_eq]; ring,
    show 1 / 2 * Real.exp y + 1 / 2 * Real.exp (-y) = Real.cosh y by rw [Real.cosh_eq]; ring] at h
  have h2 := Real.log_le_log (Real.rpow_pos_of_pos (Real.cosh_pos x) _) h
  rw [Real.log_rpow (Real.cosh_pos x), div_mul_eq_mul_div, div_le_iff₀ hx] at h2
  linarith

private lemma log_cosh_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.log (Real.cosh x) ≤ Real.log (Real.cosh y) :=
  Real.log_le_log (Real.cosh_pos x) (Real.cosh_le_cosh.2 (by rwa [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]))

/-! ### The factor `M` -/

private lemma max_factor {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    (max 0 ((1 + α) * α / 2 - (1 - α) * (2 - α) / 8) = 0) ∨
      (1 / 4 ≤ α ∧ max 0 ((1 + α) * α / 2 - (1 - α) * (2 - α) / 8) ≤ 9 / 8 * (α - 1 / 4)) := by
  rcases le_total α (1 / 4) with h | h
  · left
    exact max_eq_left (by nlinarith)
  · right
    exact ⟨h, max_le (by linarith) (by nlinarith)⟩

private lemma factor_bounds {c α : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 6) (hcα : c ≤ α) (hα1 : α ≤ 1 / 2) :
    1 ≤ 1 + max 0 ((1 + α) * α / 2 - (1 - α) * (2 - α) / 8) ∧
    c * (1 + max 0 ((1 + α) * α / 2 - (1 - α) * (2 - α) / 8)) ^ 4 ≤ α ∧
    (1 + c) * (1 + max 0 ((1 + α) * α / 2 - (1 - α) * (2 - α) / 8)) ≤ 1 + α := by
  refine ⟨by linarith [le_max_left (0 : ℝ) ((1 + α) * α / 2 - (1 - α) * (2 - α) / 8)], ?_⟩
  have h0 := le_max_left (0 : ℝ) ((1 + α) * α / 2 - (1 - α) * (2 - α) / 8)
  rcases max_factor (hc0.le.trans hcα) hα1 with h | ⟨h1, h2⟩
  · rw [h]; constructor <;> linarith
  · generalize max 0 ((1 + α) * α / 2 - (1 - α) * (2 - α) / 8) = q at h0 h2
    obtain ⟨t, rfl⟩ : ∃ t, α = 1 / 4 + t := ⟨α - 1 / 4, by ring⟩
    have ht0 : 0 ≤ t := by linarith
    have ht1 : t ≤ 1 / 4 := by linarith
    have h3 : 1 + q ≤ 1 + 9 / 8 * t := by linarith
    have h4 : (1 + q) ^ 2 ≤ 1 + 21 / 8 * t := by nlinarith
    have h5 : ((1 + q) ^ 2) ^ 2 ≤ 3 / 2 + 6 * t := by nlinarith [sq_nonneg (1 + q)]
    refine ⟨?_, by nlinarith⟩
    have h6 : 0 ≤ (1 + q) ^ 4 := by positivity
    nlinarith

/-! ### The logarithm -/

private lemma balLog_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : r * balLog r ≤ -Real.log (1 - r) := by
  have h := sum_le_hasSum (range 12) (fun i _ => by positivity)
    (Real.hasSum_pow_div_log_of_abs_lt_one (x := r) (by rwa [abs_of_nonneg hr0]))
  refine le_trans (le_of_eq ?_) h
  rw [balLog, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma one_le_balLog {r : ℝ} (hr0 : 0 ≤ r) : 1 ≤ balLog r := by
  have := Finset.single_le_sum (f := fun j : ℕ => r ^ j / ((j : ℝ) + 1)) (s := range 12)
    (fun i _ => by positivity) (mem_range.2 (show 0 < 12 by norm_num))
  simpa [balLog] using this

private lemma log_small {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 4 / 5) :
    -Real.log (1 - r) ≤ 21 / 10 * r ∧ (-Real.log (1 - r)) ^ 2 ≤ 3 := by
  have h5 := Real.log_five_lt_d9
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 (show (0 : ℝ) < 1 by norm_num))
    (Set.mem_Ioi.2 (show (0 : ℝ) < 1 / 5 by norm_num))
    (show 0 ≤ 1 - 5 / 4 * r by linarith) (show 0 ≤ 5 / 4 * r by linarith) (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at h
  rw [show (1 - 5 / 4 * r) * 1 + 5 / 4 * r * (1 / 5) = 1 - r by ring, one_div, Real.log_inv] at h
  have h0 : 0 ≤ -Real.log (1 - r) := neg_nonneg.2 (Real.log_nonpos (by linarith) (by linarith))
  have h1 : -Real.log (1 - r) ≤ 1.61 * (5 / 4 * r) := by nlinarith
  exact ⟨by linarith, by nlinarith⟩

/-- For `4/5 ≤ r < 1`, twice the logarithm of the majorant at `A = 1/2` is at most
`(−log(1 − r))² / 2`. -/
private lemma log_large {r : ℝ} (hr0 : 4 / 5 ≤ r) (hr1 : r < 1) :
    2 * Real.log (1 + r ^ 2 / (1 - r ^ 2) / 2) ≤ (-Real.log (1 - r)) ^ 2 / 2 := by
  have h5 := Real.log_five_gt_d9
  have hr2 : ∀ x ∈ Set.Ico (4 / 5 : ℝ) 1, 0 < 1 - x ^ 2 := fun x hx => by nlinarith [hx.1, hx.2]
  have hd1 : ∀ x ∈ Set.Ico (4 / 5 : ℝ) 1, HasDerivAt (fun x => -Real.log (1 - x) - 2 * x) ((1 - x)⁻¹ - 2) x := fun x hx => by
    have h1 : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
    have e1 := (((hasDerivAt_id x).const_sub 1).log h1).neg
    refine (e1.sub ((hasDerivAt_id x).const_mul 2)).congr_deriv ?_
    simp
    field_simp
  have hl : ∀ x ∈ Set.Ico (4 / 5 : ℝ) 1, 2 * x ≤ -Real.log (1 - x) := fun x hx => by
    have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico (4 / 5 : ℝ) 1)
      (fun x hx => (hd1 x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd1 x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => by
        have hx := interior_subset hx
        have : 0 < 1 - x := by linarith [hx.2]
        rw [sub_nonneg, le_inv_comm₀ (by norm_num) this]; norm_num; linarith [hx.1])
    have := hm (Set.left_mem_Ico.2 (by norm_num)) hx hx.1
    simp only at this
    rw [show (1 : ℝ) - 4 / 5 = 5⁻¹ by norm_num, Real.log_inv] at this
    linarith
  have hd2 : ∀ x ∈ Set.Ico (4 / 5 : ℝ) 1,
      HasDerivAt (fun x => (-Real.log (1 - x)) ^ 2 / 2 - 2 * (Real.log (1 - x ^ 2 / 2) - Real.log (1 - x ^ 2)))
        (-Real.log (1 - x) * (1 - x)⁻¹ - 2 * (-x / (1 - x ^ 2 / 2) - -(2 * x) / (1 - x ^ 2))) x := fun x hx => by
    have h1 : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
    have h2 := hr2 x hx
    have h3 : 1 - x ^ 2 / 2 ≠ 0 := by nlinarith
    have e1 := (((hasDerivAt_id x).const_sub 1).log h1).neg
    have e2 := (((hasDerivAt_pow 2 x).div_const 2).const_sub 1).log h3
    have e3 := ((hasDerivAt_pow 2 x).const_sub 1).log h2.ne'
    refine (((e1.pow 2).div_const 2).sub ((e2.sub e3).const_mul 2)).congr_deriv ?_
    simp
    field_simp
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico (4 / 5 : ℝ) 1)
      (fun x hx => (hd2 x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd2 x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => by
        have hx := interior_subset hx
        have h1 : 0 < 1 - x := by linarith [hx.2]
        have h2 := hr2 x hx
        have h3 : 0 < 1 - x ^ 2 / 2 := by nlinarith
        have hx0 : 0 < x := by linarith [hx.1]
        have e1 : 2 * x * (1 - x)⁻¹ ≤ -Real.log (1 - x) * (1 - x)⁻¹ :=
          mul_le_mul_of_nonneg_right (hl x hx) (inv_nonneg.2 h1.le)
        have e2 : 2 * x * (1 - x)⁻¹ - 2 * (-x / (1 - x ^ 2 / 2) - -(2 * x) / (1 - x ^ 2))
            = x ^ 2 * (1 - x) * (2 + x) / ((1 - x ^ 2 / 2) * (1 - x ^ 2)) := by
          have h4 : (1 : ℝ) + x ≠ 0 := by linarith
          have h5 : (2 : ℝ) - x ^ 2 ≠ 0 := by linarith
          rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring, show 1 - x ^ 2 / 2 = (2 - x ^ 2) / 2 by ring]
          have h1' := h1.ne'
          field_simp
          ring
        have e3 : 0 ≤ x ^ 2 * (1 - x) * (2 + x) / ((1 - x ^ 2 / 2) * (1 - x ^ 2)) := by positivity
        linarith)
  have h := hm (Set.left_mem_Ico.2 (by norm_num)) (show r ∈ Set.Ico (4 / 5 : ℝ) 1 from ⟨hr0, hr1⟩) hr0
  simp only at h
  have hr := hr2 r ⟨hr0, hr1⟩
  have e1 : Real.log (1 + r ^ 2 / (1 - r ^ 2) / 2) = Real.log (1 - r ^ 2 / 2) - Real.log (1 - r ^ 2) := by
    rw [← Real.log_div (by nlinarith) hr.ne']
    congr 1; field_simp; ring
  have e2 : Real.log (1 - (4 / 5) ^ 2 / 2) - Real.log (1 - (4 / 5) ^ 2) ≤ 0.64 := by
    rw [← Real.log_div (by norm_num) (by norm_num), show ((1 : ℝ) - (4 / 5) ^ 2 / 2) / (1 - (4 / 5) ^ 2) = 2 * (17 / 18) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 17 / 18 by norm_num)
    have := Real.log_two_lt_d9
    linarith
  rw [show (1 : ℝ) - 4 / 5 = 5⁻¹ by norm_num, Real.log_inv, neg_neg] at h
  rw [e1]
  nlinarith

/-! ### The weights of the second moment -/

private lemma centralBinom_step {a b : ℕ} (h : a ≤ b) :
    (a + 1).centralBinom * b.centralBinom ≤ a.centralBinom * (b + 1).centralBinom := by
  have h1 := Nat.succ_mul_centralBinom_succ a
  have h2 := Nat.succ_mul_centralBinom_succ b
  refine le_of_mul_le_mul_left ?_ (show 0 < (a + 1) * (b + 1) by positivity)
  calc (a + 1) * (b + 1) * ((a + 1).centralBinom * b.centralBinom)
      = (a + 1) * (a + 1).centralBinom * ((b + 1) * b.centralBinom) := by ring
    _ = (2 * (2 * a + 1) * (b + 1)) * (a.centralBinom * b.centralBinom) := by rw [h1]; ring
    _ ≤ (2 * (2 * b + 1) * (a + 1)) * (a.centralBinom * b.centralBinom) :=
        Nat.mul_le_mul_right _ (by nlinarith)
    _ = (a + 1) * a.centralBinom * ((b + 1) * (b + 1).centralBinom) := by rw [h2]; ring
    _ = _ := by ring

/-- The product of two central binomial coefficients is largest at the ends. -/
private lemma centralBinom_mul_le (a : ℕ) : ∀ b, a ≤ b →
    (a + 1).centralBinom * (b + 1).centralBinom ≤ 2 * (a + b + 1).centralBinom := by
  induction a with
  | zero => intro b _; simp [Nat.centralBinom]
  | succ a ih =>
    intro b hb
    refine (centralBinom_step (show a + 1 ≤ b + 1 by omega)).trans ?_
    have := ih (b + 1) (by omega)
    rwa [show a + (b + 1) + 1 = a + 1 + b + 1 by ring] at this

private lemma balA_odd {k l : ℕ} (h : ¬ Even l) : balA k l = 0 := by
  rw [balA, balCoef, ite_eq_right h]; simp

private lemma balA_even {k j : ℕ} (hj : j ≤ k) :
    balA k (2 * j) = (j.centralBinom : ℝ) * (k - j).centralBinom / k.centralBinom := by
  have h1 : ((2 * k).choose (2 * j) : ℝ) ≠ 0 := by
    have := Nat.choose_pos (show 2 * j ≤ 2 * k by omega); positivity
  rw [balA, balCoef, ite_eq_left (even_two_mul j), Nat.mul_div_cancel_left j two_pos]
  have e1 : ((-1 : ℝ) ^ j * (k.choose j : ℝ) / ((2 * k).choose (2 * j) : ℝ)) ^ 2
      = (k.choose j : ℝ) ^ 2 / ((2 * k).choose (2 * j) : ℝ) ^ 2 := by
    rw [div_pow, mul_pow, ← pow_mul, mul_comm j 2, pow_mul]; simp
  rw [e1]
  have e2 : ((2 * k).choose (2 * j) : ℝ) * ((k.choose j : ℝ) ^ 2 / ((2 * k).choose (2 * j) : ℝ) ^ 2)
      = (k.choose j : ℝ) ^ 2 / ((2 * k).choose (2 * j) : ℝ) := by field_simp
  rw [e2, Nat.centralBinom, Nat.centralBinom, Nat.centralBinom, Nat.cast_choose ℝ hj, Nat.cast_choose ℝ (show 2 * j ≤ 2 * k by omega),
    Nat.cast_choose ℝ (show j ≤ 2 * j by omega), Nat.cast_choose ℝ (show k - j ≤ 2 * (k - j) by omega),
    Nat.cast_choose ℝ (show k ≤ 2 * k by omega), show 2 * j - j = j by omega, show 2 * (k - j) - (k - j) = k - j by omega,
    show 2 * k - k = k by omega, show 2 * k - 2 * j = 2 * (k - j) by omega]
  have f : ∀ n : ℕ, (n.factorial : ℝ) ≠ 0 := fun n => by positivity
  have := f k; have := f j; have := f (k - j); have := f (2 * k); have := f (2 * j); have := f (2 * (k - j))
  field_simp

private lemma balA_two {k : ℕ} (hk : 2 ≤ k) : balA k 2 = k / (2 * k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h := balA_even (k := m + 1) (j := 1) (by omega)
  rw [mul_one] at h
  rw [h, Nat.add_sub_cancel]
  have h1 := Nat.succ_mul_centralBinom_succ m
  have h2 : ((m : ℝ) + 1) * ((m + 1).centralBinom : ℝ) = 2 * (2 * m + 1) * (m.centralBinom : ℝ) := by exact_mod_cast h1
  have h3 : ((m + 1).centralBinom : ℝ) ≠ 0 := by have := Nat.centralBinom_pos (m + 1); positivity
  have h4 : (2 * ((m : ℝ) + 1) - 1) ≠ 0 := by have : (0 : ℝ) ≤ m := by positivity
                                              linarith
  rw [show ((1 : ℕ).centralBinom : ℝ) = 2 by simp [Nat.centralBinom], div_eq_div_iff h3 (by push_cast; exact h4)]
  push_cast
  linarith

private lemma balA_le {k j : ℕ} (hj0 : 1 ≤ j) (hj1 : j < k) : balA k (2 * j) ≤ balA k 2 := by
  have h2 := balA_even (k := k) (j := 1) (by omega)
  rw [mul_one] at h2
  rw [balA_even hj1.le, h2]
  have h3 : (0 : ℝ) < k.centralBinom := by exact_mod_cast Nat.centralBinom_pos k
  refine div_le_div_of_nonneg_right ?_ h3.le
  have e1 : (1 : ℕ).centralBinom = 2 := by simp [Nat.centralBinom]
  rw [e1]
  obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, k = a + 1 + (b + 1) := ⟨k - (a + 2), by omega⟩
  rw [Nat.add_sub_cancel_left, show a + 1 + (b + 1) - 1 = a + b + 1 by omega]
  rcases le_total a b with h | h
  · exact_mod_cast centralBinom_mul_le a b h
  · have := centralBinom_mul_le b a h
    rw [mul_comm, add_comm b a] at this
    exact_mod_cast this

private lemma sum_range_even_odd (f : ℕ → ℝ) (k : ℕ) :
    ∑ l ∈ range (2 * k + 1), f l = ∑ j ∈ range (k + 1), f (2 * j) + ∑ j ∈ range k, f (2 * j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ _ (k + 1), Finset.sum_range_succ (fun j => f (2 * j + 1)) k, show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    ring

/-- The bound for the second moment near `r = 1`. -/
private lemma balK_le_large {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr0 : 4 / 5 ≤ r) (hr1 : r < 1) :
    1 ≤ balK k r ∧ balK k r ≤ 1 + balA k 2 * (r ^ 2 / (1 - r ^ 2)) := by
  have hA := balA_two hk
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hA2 : 1 / 2 ≤ balA k 2 := by rw [hA, le_div_iff₀ (by linarith)]; linarith
  have h0 : balA k (2 * 0) = 1 := by
    have h3 : ((k : ℕ).centralBinom : ℝ) ≠ 0 := by have := Nat.centralBinom_pos k; positivity
    rw [balA_even (Nat.zero_le k)]; simp [h3]
  have hkk : balA k (2 * k) = 1 := by
    have h3 : ((k : ℕ).centralBinom : ℝ) ≠ 0 := by have := Nat.centralBinom_pos k; positivity
    rw [balA_even le_rfl]; simp [h3]
  have hle : ∀ j, 1 ≤ j → j < k → balA k (2 * j) ≤ balA k 2 := fun j => balA_le
  have hn : ∀ l, 0 ≤ balA k l := fun l => by rw [balA]; positivity
  have e : balK k r = ∑ j ∈ range (k + 1), balA k (2 * j) * (r ^ 2) ^ j := by
    rw [balK, sum_range_even_odd]
    rw [Finset.sum_eq_zero (s := range k) fun j _ => by
      rw [balA_odd (by simp), zero_mul], add_zero]
    exact Finset.sum_congr rfl fun j _ => by rw [pow_mul]
  rw [e]
  have hx0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hx1 : 0 < 1 - r ^ 2 := by nlinarith
  have hx2 : 1 - r ^ 2 ≤ 1 / 2 := by nlinarith
  generalize r ^ 2 = x at hx0 hx1 hx2
  generalize balA k 2 = A at hA2 hle
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ', hkk, h0]
  have hxm : 0 ≤ x ^ (m + 1) := pow_nonneg hx0 _
  constructor
  · have : 0 ≤ ∑ j ∈ range m, balA (m + 1) (2 * (j + 1)) * x ^ (j + 1) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hn _) (pow_nonneg hx0 _)
    simp only [pow_zero]
    linarith
  · have h1 : ∑ j ∈ range m, balA (m + 1) (2 * (j + 1)) * x ^ (j + 1) ≤ A * ((x - x ^ (m + 1)) / (1 - x)) := by
      calc _ ≤ ∑ j ∈ range m, A * x ^ (j + 1) := Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_right (hle _ (by omega) (by have := mem_range.1 hj; omega)) (pow_nonneg hx0 _)
        _ = A * ((x - x ^ (m + 1)) / (1 - x)) := by
            rw [← Finset.mul_sum]; congr 1
            rw [eq_div_iff hx1.ne']
            clear hkk h0 hle hn e hk hk' hA hxm
            induction m with
            | zero => simp
            | succ m ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
    have h2 : x ^ (m + 1) ≤ A * (x ^ (m + 1) / (1 - x)) := by
      rw [← mul_div_assoc, le_div_iff₀ hx1, mul_comm A]
      exact mul_le_mul_of_nonneg_left (by linarith) hxm
    have h3 : A * (x / (1 - x)) = A * ((x - x ^ (m + 1)) / (1 - x)) + A * (x ^ (m + 1) / (1 - x)) := by ring
    rw [h3]
    simp only [pow_zero]
    linarith

/-! ### The comparison with the independent side -/

/-- The comparison for `r ≥ 4/5`. Here `l = -log (1 - r)` and `K` is the logarithm of the second moment. -/
private lemma compare_large {c α M l b K : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 6) (hcα : c ≤ α) {N : ℝ} (hN : 0 < N)
    (hNc : 1 / 2 ≤ N * c) (hM : 1 ≤ M) (hM1 : c * M ≤ α) (hM2 : (1 + c) * M ≤ 1 + α) (hl : 0 < l) (hb : l ≤ M * b)
    (hK1 : K ≤ l) (hK2 : K ≤ N * c * (l ^ 2 / 2)) :
    α * K ≤ (1 + α) * N * Real.log (Real.cosh (α * b)) := by
  have hα : 0 < α := hc0.trans_le hcα
  have hM0 : 0 < M := by linarith
  have hx : 0 < c * l := mul_pos hc0 hl
  have hb0 : 0 < b := pos_of_mul_pos_right (hl.trans_le hb) hM0.le
  have hxy : c * l ≤ α * b :=
    calc c * l ≤ c * (M * b) := mul_le_mul_of_nonneg_left hb hc0.le
      _ = c * M * b := by ring
      _ ≤ α * b := mul_le_mul_of_nonneg_right hM1 hb0.le
  have h1 := log_cosh_ratio hx hxy
  -- the bound at the point `c l`
  have h2 : c ^ 2 * K ≤ (1 + c) * (N * c) * Real.log (Real.cosh (c * l)) := by
    have hNc0 : 0 < N * c := mul_pos hN hc0
    have h8 : 1 ≤ (1 + c) * (1 - 8 / 3 * c ^ 2) := by nlinarith [mul_pos hc0 hc0]
    rcases le_total l 4 with h4 | h4
    · have h3 := log_cosh_ge hx.le
      have h5 : c ^ 2 * (l ^ 2 / 2) * (1 - 8 / 3 * c ^ 2) ≤ Real.log (Real.cosh (c * l)) := by
        refine le_trans ?_ h3
        have : l ^ 2 ≤ 16 := by nlinarith
        have h6 : 0 ≤ c ^ 4 * l ^ 2 * (16 - l ^ 2) := mul_nonneg (by positivity) (by linarith)
        nlinarith
      have h7 : c ^ 2 * (l ^ 2 / 2) ≤ (1 + c) * Real.log (Real.cosh (c * l)) :=
        calc c ^ 2 * (l ^ 2 / 2) = c ^ 2 * (l ^ 2 / 2) * 1 := by ring
          _ ≤ c ^ 2 * (l ^ 2 / 2) * ((1 + c) * (1 - 8 / 3 * c ^ 2)) := mul_le_mul_of_nonneg_left h8 (by positivity)
          _ = (1 + c) * (c ^ 2 * (l ^ 2 / 2) * (1 - 8 / 3 * c ^ 2)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by linarith)
      calc c ^ 2 * K ≤ c ^ 2 * (N * c * (l ^ 2 / 2)) := mul_le_mul_of_nonneg_left hK2 (by positivity)
        _ = N * c * (c ^ 2 * (l ^ 2 / 2)) := by ring
        _ ≤ N * c * ((1 + c) * Real.log (Real.cosh (c * l))) := mul_le_mul_of_nonneg_left h7 hNc0.le
        _ = _ := by ring
    · have h3 := log_cosh_ge (show 0 ≤ c * 4 by positivity)
      have h5 := log_cosh_ratio (show 0 < c * 4 by positivity) (mul_le_mul_of_nonneg_left h4 hc0.le)
      have h5' : l * Real.log (Real.cosh (c * 4)) ≤ 4 * Real.log (Real.cosh (c * l)) := by
        refine le_of_mul_le_mul_left ?_ hc0
        linarith
      have h6 : 8 * c ^ 2 ≤ (1 + c) * Real.log (Real.cosh (c * 4)) :=
        calc 8 * c ^ 2 = 8 * c ^ 2 * 1 := by ring
          _ ≤ 8 * c ^ 2 * ((1 + c) * (1 - 8 / 3 * c ^ 2)) := mul_le_mul_of_nonneg_left h8 (by positivity)
          _ = (1 + c) * ((c * 4) ^ 2 / 2 - (c * 4) ^ 4 / 12) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by linarith)
      have h7 : 2 * c ^ 2 * l ≤ (1 + c) * Real.log (Real.cosh (c * l)) := by
        have := mul_le_mul_of_nonneg_left h6 hl.le
        have := mul_le_mul_of_nonneg_left h5' (show 0 ≤ 1 + c by linarith)
        linarith
      calc c ^ 2 * K ≤ c ^ 2 * l := mul_le_mul_of_nonneg_left hK1 (by positivity)
        _ = 1 / 2 * (2 * c ^ 2 * l) := by ring
        _ ≤ N * c * (2 * c ^ 2 * l) := mul_le_mul_of_nonneg_right hNc (by positivity)
        _ ≤ N * c * ((1 + c) * Real.log (Real.cosh (c * l))) := mul_le_mul_of_nonneg_left h7 hNc0.le
        _ = _ := by ring
  have hL : 0 ≤ Real.log (Real.cosh (c * l)) := Real.log_nonneg (Real.one_le_cosh _)
  refine le_of_mul_le_mul_left ?_ (show 0 < c ^ 2 * l by positivity)
  calc c ^ 2 * l * (α * K) = α * l * (c ^ 2 * K) := by ring
    _ ≤ α * l * ((1 + c) * (N * c) * Real.log (Real.cosh (c * l))) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ α * (M * b) * ((1 + c) * (N * c) * Real.log (Real.cosh (c * l))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hα.le) (by positivity)
    _ = (1 + c) * M * (N * c * (α * b * Real.log (Real.cosh (c * l)))) := by ring
    _ ≤ (1 + α) * (N * c * (α * b * Real.log (Real.cosh (c * l)))) := mul_le_mul_of_nonneg_right hM2 (by positivity)
    _ ≤ (1 + α) * (N * c * (c * l * Real.log (Real.cosh (α * b)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by linarith)
    _ = _ := by ring

private lemma compare_factor {c α l r h : ℝ} (hc0 : 0 < c) (hcα : c ≤ α) (hα1 : α ≤ 1 / 2) (hc1 : c ≤ 1 / 6)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 21 / 10 * r) (hl2 : l ^ 2 ≤ 3) (hQ : α ^ 2 * l ^ 2 ≤ 3 / 4) (hh : 1 + 2 * (α - c) ≤ h) :
    1 - 3 / 4 * c ^ 2 * r ^ 2 + (α - c) / 3 ≤ h * (1 - α ^ 2 * l ^ 2 / 6) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (by linarith))
  have h3 : l ^ 2 ≤ 9 / 2 * r ^ 2 := by
    have := pow_le_pow_left₀ hl0 hl1 2
    have := sq_nonneg r
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg c)
  have h5 : (α - c) * ((α + c) * l ^ 2) ≤ (α - c) * (2 / 3 * 3) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) hl2 (sq_nonneg _) (by norm_num)) (by linarith)
  have h6 : 0 ≤ (α - c) * (3 / 4 - α ^ 2 * l ^ 2) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- The comparison for `r ≤ 4/5`. Here `X` is the corrected sum and `P` is the start of the series of `l / r`. -/
private lemma compare_small {c α M l b r P X : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 6) (hcα : c ≤ α) (hα1 : α ≤ 1 / 2) {N : ℝ}
    (hN : 0 < N) (hM : 1 ≤ M) (hM1 : c * M ^ 4 ≤ α) (hr : 0 ≤ r) (hr1 : r ≤ 4 / 5) (hl : 0 < l) (hb : l ≤ M * b) (hP : 1 ≤ P)
    (hPl : r * P ≤ l) (hl1 : l ≤ 21 / 10 * r) (hl2 : l ^ 2 ≤ 3)
    (hX : X ≤ N * c * r ^ 2 * P ^ 2 * (1 - 3 / 4 * c ^ 2 * r ^ 2) + (α - c) / 3 * (N * c * r ^ 2)) :
    (1 + α) * α / 2 * X ≤ (1 + α) * N * Real.log (Real.cosh (α * b)) := by
  have hα : 0 < α := hc0.trans_le hcα
  have hM0 : 0 < M := by linarith
  have hb0 : 0 < b := pos_of_mul_pos_right (hl.trans_le hb) hM0.le
  have hNc0 : 0 < N * c := mul_pos hN hc0
  -- the square root of `α / c`
  obtain ⟨h, hh0, hh⟩ : ∃ h, 0 < h ∧ c * h ^ 2 = α :=
    ⟨Real.sqrt (α / c), Real.sqrt_pos.2 (by positivity), by rw [Real.sq_sqrt (by positivity)]; field_simp⟩
  have hMh : M ^ 2 ≤ h := by
    refine le_of_sq_le_sq ?_ hh0.le
    refine le_of_mul_le_mul_left ?_ hc0
    rw [hh]; linarith [show (M ^ 2) ^ 2 = M ^ 4 by ring]
  have hh1 : 1 ≤ h := by nlinarith
  have hch : c * h + c ≤ 1 / 2 := by
    have : (c * h) ^ 2 ≤ (1 / 3) ^ 2 := by nlinarith
    have := le_of_sq_le_sq this (by norm_num)
    linarith
  have hh2 : 1 + 2 * (α - c) ≤ h := by nlinarith
  -- the bound for the sum
  have hrl : r ^ 2 ≤ l ^ 2 := by
    have : r ≤ l := le_trans (by nlinarith) hPl
    exact pow_le_pow_left₀ hr this 2
  have hrP : r ^ 2 * P ^ 2 ≤ l ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hPl 2
  have hcr : c ^ 2 * r ^ 2 ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by positivity) (by nlinarith)
  have hX1 : X ≤ N * c * l ^ 2 * (1 - 3 / 4 * c ^ 2 * r ^ 2 + (α - c) / 3) := by
    have h1 : N * c * (r ^ 2 * P ^ 2) * (1 - 3 / 4 * c ^ 2 * r ^ 2) ≤ N * c * l ^ 2 * (1 - 3 / 4 * c ^ 2 * r ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrP hNc0.le) (by linarith)
    have h2 : (α - c) / 3 * (N * c * r ^ 2) ≤ (α - c) / 3 * (N * c * l ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrl hNc0.le) (by linarith)
    linarith
  have hQ : α ^ 2 * l ^ 2 ≤ 3 / 4 := by
    have : α ^ 2 ≤ 1 / 4 := by nlinarith
    calc α ^ 2 * l ^ 2 ≤ 1 / 4 * 3 := mul_le_mul this hl2 (sq_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hF := compare_factor hc0 hcα hα1 hc1 hl.le hl1 hl2 hQ hh2
  -- the bound for `log cosh`
  set y := α * (l / M) with hy
  have hy0 : 0 ≤ y := by positivity
  have hyb : y ≤ α * b := mul_le_mul_of_nonneg_left ((div_le_iff₀' hM0).2 hb) hα.le
  have hG := (log_cosh_ge hy0).trans (log_cosh_mono hy0 hyb)
  have hG1 : c * α * l ^ 2 * h * (1 - α ^ 2 * l ^ 2 / 6) / 2 ≤ Real.log (Real.cosh (α * b)) := by
    refine le_trans ?_ hG
    have e1 : y ^ 2 * M ^ 2 = α ^ 2 * l ^ 2 := by rw [hy]; field_simp
    have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
    have h2 : y ^ 2 ≤ α ^ 2 * l ^ 2 := by rw [← e1]; exact le_mul_of_one_le_right (sq_nonneg _) hM2
    have h3 : c * α * l ^ 2 * h ≤ y ^ 2 := by
      refine le_of_mul_le_mul_right ?_ (show 0 < M ^ 2 by positivity)
      rw [e1]
      calc c * α * l ^ 2 * h * M ^ 2 ≤ c * α * l ^ 2 * h * h := mul_le_mul_of_nonneg_left hMh (by positivity)
        _ = c * h ^ 2 * α * l ^ 2 := by ring
        _ = _ := by rw [hh]; ring
    calc c * α * l ^ 2 * h * (1 - α ^ 2 * l ^ 2 / 6) / 2 ≤ y ^ 2 * (1 - α ^ 2 * l ^ 2 / 6) / 2 := by
          have := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 1 - α ^ 2 * l ^ 2 / 6 by linarith)
          linarith
      _ ≤ y ^ 2 * (1 - y ^ 2 / 6) / 2 := by
          have := mul_le_mul_of_nonneg_left (show 1 - α ^ 2 * l ^ 2 / 6 ≤ 1 - y ^ 2 / 6 by linarith) (sq_nonneg y)
          linarith
      _ = _ := by ring
  calc (1 + α) * α / 2 * X ≤ (1 + α) * α / 2 * (N * c * l ^ 2 * (h * (1 - α ^ 2 * l ^ 2 / 6))) :=
        mul_le_mul_of_nonneg_left (hX1.trans (mul_le_mul_of_nonneg_left hF (by positivity))) (by positivity)
    _ = (1 + α) * N * (c * α * l ^ 2 * h * (1 - α ^ 2 * l ^ 2 / 6) / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hG1 (by positivity)

/-! ### The moments -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A tangent bound for the power `x ^ (1 + α)`. -/
private lemma rpow_one_add_le_tangent {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {x w : ℝ} (hx : 0 ≤ x) (hw : 0 < w) :
    x ^ (1 + α) ≤ w ^ α * ((1 - α) * x + α / w * x ^ 2) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 hα1) hα0.le zero_le_one (div_nonneg hx hw.le) (by ring)
  rw [Real.one_rpow, one_mul, Real.div_rpow hx hw.le, div_le_iff₀ (Real.rpow_pos_of_pos hw _)] at h
  rw [Real.rpow_one_add' hx (by linarith)]
  calc x * x ^ α ≤ x * (((1 - α) * 1 + α * (x / w)) * w ^ α) := mul_le_mul_of_nonneg_left h hx
    _ = _ := by ring

/-- The interpolation between the first and the second moment. -/
private lemma integral_rpow_le_second {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {W : Ω → ℝ}
    (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x) {B : ℝ} (hWB : ∀ x, W x ≤ B) (h1 : ∫ x, W x ∂ν = 1) {K α : ℝ}
    (h2 : ∫ x, W x ^ 2 ∂ν = K) (hK : 0 < K) (hα0 : 0 < α) (hα1 : α ≤ 1) : ∫ x, W x ^ (1 + α) ∂ν ≤ K ^ α := by
  have i1 : Integrable W ν := Integrable.of_bound hW.aestronglyMeasurable B
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hW0 x)]; exact hWB x)
  have i2 : Integrable (fun x => W x ^ 2) ν := Integrable.of_bound (by fun_prop) (B ^ 2) (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hW0 x) (hWB x) 2)
  have i3 : Integrable (fun x => W x ^ (1 + α)) ν :=
    Integrable.of_bound (hW.pow_const _).aestronglyMeasurable (B ^ (1 + α)) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hW0 x) _)]
      exact Real.rpow_le_rpow (hW0 x) (hWB x) (by linarith))
  refine (integral_mono i3 (((i1.const_mul (1 - α)).add (i2.const_mul (α / K))).const_mul (K ^ α))
    fun x => rpow_one_add_le_tangent hα0 hα1 (hW0 x) hK).trans (le_of_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, h1, h2]
  field_simp
  ring

omit [Fintype ι] [DecidableEq ι] in
private lemma abs_prod_le_one {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) (S : Finset ι) : |∏ i ∈ S, z i| ≤ 1 := by
  rw [Finset.abs_prod]; exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => hz i

omit [DecidableEq ι] in
private lemma abs_balW_le (k : ℕ) {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) : |balW k z| ≤ ∑ S : Finset ι, |balCoef k #S| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_prod_le_one hz S)

omit [DecidableEq ι] in
private lemma abs_balU_le (k : ℕ) {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    |balU k z| ≤ |-(1 / (2 * (k : ℝ) - 1))| * ∑ _S ∈ powersetCard 2 (univ : Finset ι), (1 : ℝ) := by
  rw [balU, abs_mul]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun S _ => abs_prod_le_one hz S)) (abs_nonneg _)

private lemma balW_nonneg {k : ℕ} (hk : 1 ≤ k) (hι : Fintype.card ι = 2 * k) {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) : 0 ≤ balW k z := by
  rw [balW_eq_average hk hι]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun S _ => Finset.prod_nonneg fun i _ => ?_)
  have := abs_le.1 (hz i)
  split_ifs <;> linarith

private lemma balD_two_le {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 4 / 5) : balD k 2 r ≤ 1 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rw [balD, div_le_one (by linarith)]
  push_cast
  have : 0 ≤ ((k : ℝ) - 1) * (r * (4 - 3 * r)) := mul_nonneg (by linarith) (mul_nonneg hr0 (by linarith))
  linarith

/-- The change of the exponent from `c` to `α` in the corrected sum. -/
private lemma balL_le_of_le {k : ℕ} {c α r τ R S : ℝ} (hc0 : 0 < c) (hcα : c ≤ α) (hα1 : α ≤ 1) (hZ : 0 ≤ balZ k r τ)
    (hN : balN k r ≤ S) (hS : 0 ≤ S) (h1 : balK k r - 1 ≤ R) (h2 : balL k c r τ ≤ R) : balL k α r τ ≤ R + (α - c) / 3 * S := by
  rw [balL] at h2 ⊢
  set J := balK k r - 1 - 2 * balM k r + (1 + c) / 3 * balN k r + (2 - c) / 3 * balZ k r τ with hJ
  have hd : 0 ≤ (α - c) / 3 := by linarith
  have e1 : balK k r - 1 - 2 * balM k r + (1 + α) / 3 * balN k r + (2 - α) / 3 * balZ k r τ ≤ J + (α - c) / 3 * S := by
    have := mul_le_mul_of_nonneg_left hN hd
    have := mul_nonneg hd hZ
    rw [hJ]; linarith
  have hα0 : 0 < 1 + α := by linarith
  have g0 : 0 ≤ (1 - α) / (1 + α) := div_nonneg (by linarith) hα0.le
  have g1 : (1 - α) / (1 + α) ≤ 1 := (div_le_one hα0).2 (by linarith)
  have g2 : (1 - α) / (1 + α) ≤ (1 - c) / (1 + c) := by
    rw [div_le_div_iff₀ hα0 (by linarith)]; linarith
  have e2 := mul_le_mul_of_nonneg_left e1 g0
  have e3 := mul_le_of_le_one_left (mul_nonneg hd hS) g1
  rcases le_total 0 J with h | h
  · have := mul_le_mul_of_nonneg_right g2 h
    linarith
  · have := mul_nonpos_of_nonneg_of_nonpos g0 h
    linarith

/-- **The main bound of the balanced case**, for the orders between `1 + 1 / (2 (2k - 1))` and `3/2`. -/
theorem balanced_core {k : ℕ} (hk : 2 ≤ k) (hι : Fintype.card ι = 2 * k) {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {z : Ω → ℝ} (hz : Measurable z) (hz1 : ∀ x, |z x| ≤ 1) {r m b α : ℝ} (m1 : ∫ x, z x ∂ν = 0)
    (m2 : ∫ x, z x ^ 2 ∂ν = r) (m3 : ∫ x, z x ^ 3 ∂ν = 0) (m4 : ∫ x, z x ^ 4 ∂ν = m) (hr0 : 0 < r) (hr1 : r < 1)
    (hm0 : r ^ 2 ≤ m) (hm1 : m ≤ r) (hm2 : m ≤ 3 * r ^ 2) (hα0 : 1 / (2 * (2 * k - 1)) ≤ α) (hα1 : α ≤ 1 / 2)
    (hb : -Real.log (1 - r) ≤ (1 + max 0 ((1 + α) * α / 2 - (1 - α) * (2 - α) / 8)) * b) :
    ∫ x, balW k (fun i => z (x i)) ^ (1 + α) ∂(Measure.pi fun _ : ι => ν) ≤ (Real.cosh (α * b) ^ (1 + α)) ^ (2 * k) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < 2 * k - 1 := by linarith
  -- the critical exponent
  set c : ℝ := 1 / (2 * (2 * k - 1)) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 / 6 := by
    rw [hc]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hα : 0 < α := hc0.trans_le hα0
  have hA : balA k 2 = 2 * k * c := by rw [balA_two hk, hc]; field_simp
  have hA2 : 1 / 2 ≤ 2 * k * c := by
    rw [hc, mul_one_div, le_div_iff₀ (by linarith)]; linarith
  have hA1 : 2 * k * c ≤ 1 := by
    rw [hc, mul_one_div, div_le_one (by linarith)]; linarith
  have hN : (0 : ℝ) < 2 * k := by linarith
  obtain ⟨M1, M2, M3⟩ := factor_bounds hc0 hc1 hα0 hα1
  generalize 1 + max 0 ((1 + α) * α / 2 - (1 - α) * (2 - α) / 8) = M at hb M1 M2 M3
  have hl : 0 < -Real.log (1 - r) := neg_pos.2 (Real.log_neg (by linarith) (by linarith))
  -- the independent side
  have hR : (Real.cosh (α * b) ^ (1 + α)) ^ (2 * k) = Real.exp ((1 + α) * (2 * k) * Real.log (Real.cosh (α * b))) := by
    rw [Real.rpow_def_of_pos (Real.cosh_pos _), ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hR]
  -- the moments
  obtain ⟨E1, E2, E3, E4, E5⟩ := balanced_moments (by omega) hι hz hz1 (τ := m - r ^ 2) m1 m2 m3 (by rw [m4]; ring)
  set W : (ι → Ω) → ℝ := fun x => balW k fun i => z (x i) with hW
  set U : (ι → Ω) → ℝ := fun x => balU k fun i => z (x i) with hU
  have hWm : Measurable W := by
    simp only [hW, balW]
    exact Finset.measurable_sum _ fun S _ => (Finset.measurable_prod _ fun i _ => hz.comp (measurable_pi_apply i)).const_mul _
  have hUm : Measurable U := by
    simp only [hU, balU]
    exact (Finset.measurable_sum _ fun S _ => Finset.measurable_prod _ fun i _ => hz.comp (measurable_pi_apply i)).const_mul _
  have hW0 : ∀ x, 0 ≤ W x := fun x => balW_nonneg (by omega) hι fun i => hz1 (x i)
  set B1 := ∑ S : Finset ι, |balCoef k #S|
  have hWB : ∀ x, W x ≤ B1 := fun x => (le_abs_self _).trans (abs_balW_le k fun i => hz1 (x i))
  set B2 := |-(1 / (2 * (k : ℝ) - 1))| * ∑ _S ∈ powersetCard 2 (univ : Finset ι), (1 : ℝ)
  have hUB : ∀ x, |U x| ≤ B2 := fun x => abs_balU_le k fun i => hz1 (x i)
  rcases le_total r (4 / 5) with hr | hr
  · -- the corrected bound
    have h1 := fractional_moment_le hWm hUm hW0 (fun x => (hWB x).trans (le_max_left B1 B2))
      (fun x => (hUB x).trans (le_max_right B1 B2)) E1 hα (by linarith)
    rw [E2, E3, E4, E5] at h1
    have hZ : 0 ≤ balZ k r (m - r ^ 2) := by
      rw [← E5]; exact integral_nonneg fun x => by positivity
    have hS : 0 ≤ balA k 2 * r ^ 2 := by rw [hA]; positivity
    have hX := balL_le_of_le hc0 hα0 (by linarith) hZ
      (show balN k r ≤ balA k 2 * r ^ 2 from mul_le_of_le_one_right hS (balD_two_le hk hr0.le hr)) hS
      (balK_le hk hr0.le hr) (balL_le hk hr0.le hr (sub_nonneg.2 hm0) (by linarith) (by linarith))
    rw [← hc, hA] at hX
    obtain ⟨l1, l2⟩ := log_small hr0.le hr
    have h2 := compare_small hc0 hc1 hα0 hα1 hN M1 M2 hr0.le hr hl hb (one_le_balLog hr0.le) (balLog_le hr0.le hr1) l1 l2 hX
    have h3 := Real.add_one_le_exp ((1 + α) * (2 * k) * Real.log (Real.cosh (α * b)))
    rw [balL] at h2
    linarith
  · -- the second moment
    obtain ⟨K1, K2⟩ := balK_le_large hk hr hr1
    have hK0 : 0 < balK k r := by linarith
    refine (integral_rpow_le_second hWm hW0 hWB E1 E2 hK0 hα (by linarith)).trans ?_
    rw [Real.rpow_def_of_pos hK0, mul_comm]
    refine Real.exp_le_exp.2 ?_
    have hx1 : 0 < 1 - r ^ 2 := by nlinarith
    have hx0 : 0 ≤ r ^ 2 / (1 - r ^ 2) := by positivity
    have hLL := log_large hr hr1
    rw [hA] at K2
    refine compare_large hc0 hc1 hα0 hN hA2 M1 ?_ M3 hl hb ?_ ?_
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ hc0.le) M2
      exact le_self_pow₀ M1 (by norm_num)
    · rw [← Real.log_inv]
      refine Real.log_le_log hK0 (K2.trans ?_)
      have h1 : 2 * k * c * (r ^ 2 / (1 - r ^ 2)) ≤ r ^ 2 / (1 - r ^ 2) := mul_le_of_le_one_left hx0 hA1
      have h2 : 1 + r ^ 2 / (1 - r ^ 2) = (1 - r ^ 2)⁻¹ := by field_simp; ring
      have h3 : (1 - r ^ 2)⁻¹ ≤ (1 - r)⁻¹ := inv_anti₀ (by linarith) (by nlinarith)
      linarith
    · generalize r ^ 2 / (1 - r ^ 2) = x at hx0 hLL K2
      have h1 := one_add_mul_self_le_rpow_one_add (s := x / 2) (by linarith) (p := 2 * (2 * k * c)) (by linarith)
      have h2 : balK k r ≤ (1 + x / 2) ^ (2 * (2 * k * c)) := by linarith
      have h3 := Real.log_le_log hK0 h2
      rw [Real.log_rpow (by linarith)] at h3
      have h4 := mul_le_mul_of_nonneg_left hLL (show 0 ≤ 2 * k * c by linarith)
      linarith

end DPLean
