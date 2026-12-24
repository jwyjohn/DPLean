import DPLean.Selection.BoxSoftmax

/-!
# Permute-and-flip on clipped scores: the exact privacy parameter

The setting is that of `DPLean.Selection.BoxSoftmax`: scaled scores in `[0, a]`, and two neighbouring inputs change each score by at
most `b ≤ a`. Permute-and-flip (McKenna and Sheldon, arXiv 2010.12603) takes the items in a random order and accepts the item `i`
with the probability `exp (s i - max s)`. `pfLaw s i` is the probability that it returns `i`. Its usual privacy bound is `2 b`, the
same as for softmax sampling.

* `permuteFlip_eq_integral`, `pfLaw_eq_integral`: the law as an integral. The formula is the one that comes from the known
  representation of permute-and-flip as report-noisy-max with exponential noise (Ding et al., arXiv 2105.07260, Theorem 5).
* `pfLaw_box_iff`: for `V ≥ 2`, the smallest pure differential privacy parameter that is correct for all neighbouring pairs in the
  box is
  `pfEps V a b`: it is `2 b` if `2 b ≤ a`, and `2 b + log (1 - (1 - e^(a - 2 b))^V)` if `2 b > a`.
* `boxEps_lt_pfEps`: for `V ≥ 2` and `0 < b ≤ a` this value is strictly larger than the exact parameter of softmax sampling. So, on clipped
  scores and at the same temperature, softmax sampling is strictly more private than permute-and-flip.

Earlier work. For `2 b ≤ a` the value `2 b` is tight; this is known in substance (McKenna and Sheldon, arXiv 2010.12603,
Proposition 2 and the text after Theorem 1). For `b = a` the value follows easily from the two opposite corners of the box. In a
search on 23 December 2026 we did not find the value for `a / 2 < b < a`, or the strict comparison with softmax sampling.
-/

open Finset

namespace DPLean

/-- The integral identity behind the recursion of `permuteFlip`. The function `(t - 1) * ∏ j ∈ T, (1 - t * p j)` has the derivative
`(#T + 1) * ∏ j ∈ T, (1 - t * p j) - ∑ j ∈ T, (1 - p j) * ∏ k ∈ T.erase j, (1 - t * p k)`. -/
private theorem integral_prod_recursion {ι : Type*} [DecidableEq ι] (p : ι → ℝ) (T : Finset ι) :
    (#T + 1 : ℝ) * ∫ t in (0 : ℝ)..1, ∏ j ∈ T, (1 - t * p j) =
      1 + ∑ j ∈ T, (1 - p j) * ∫ t in (0 : ℝ)..1, ∏ k ∈ T.erase j, (1 - t * p k) := by
  have hcont : ∀ U : Finset ι, Continuous fun t : ℝ => ∏ j ∈ U, (1 - t * p j) := fun U => by fun_prop
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t - 1) * ∏ j ∈ T, (1 - t * p j))
      ((#T + 1 : ℝ) * ∏ j ∈ T, (1 - t * p j) - ∑ j ∈ T, (1 - p j) * ∏ k ∈ T.erase j, (1 - t * p k)) t := by
    intro t
    have hf : ∀ j ∈ T, HasDerivAt (fun t : ℝ => 1 - t * p j) (-p j) t := fun j _ => by
      simpa using ((hasDerivAt_id t).mul_const (p j)).const_sub 1
    have h := ((hasDerivAt_id t).sub_const 1).mul (HasDerivAt.fun_finsetProd hf)
    refine h.congr_deriv ?_
    have hterm : ∀ j ∈ T, (t - 1) * ((∏ k ∈ T.erase j, (1 - t * p k)) • -p j) =
        ∏ k ∈ T, (1 - t * p k) - (1 - p j) * ∏ k ∈ T.erase j, (1 - t * p k) := by
      intro j hj
      rw [← mul_prod_erase T _ hj, smul_eq_mul]
      ring
    simp only [id]
    rw [mul_sum, sum_congr rfl hterm, sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => hderiv t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _] at hint
  simp only [intervalIntegral.integral_const_mul] at hint
  simp at hint
  linarith

/-- **Permute-and-flip as an integral.** The identity holds for all real weights `p`. -/
theorem permuteFlip_eq_integral {ι : Type*} [DecidableEq ι] (p : ι → ℝ) {S : Finset ι} {i : ι} (hi : i ∈ S) :
    permuteFlip p S i = p i * ∫ t in (0 : ℝ)..1, ∏ j ∈ S.erase i, (1 - t * p j) := by
  induction hm : #S using Nat.strong_induction_on generalizing S with
  | _ m ih =>
  subst hm
  have hcard : (#(S.erase i) : ℝ) + 1 = #S := by exact_mod_cast card_erase_add_one hi
  have hm0 : (#S : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 ⟨i, hi⟩).ne'
  have hterm : ∀ j ∈ S.erase i, (1 - p j) * permuteFlip p (S.erase j) i =
      p i * ((1 - p j) * ∫ t in (0 : ℝ)..1, ∏ k ∈ (S.erase i).erase j, (1 - t * p k)) := by
    intro j hj
    rw [ih _ (card_erase_lt_of_mem (mem_of_mem_erase hj)) (mem_erase.2 ⟨(ne_of_mem_erase hj).symm, hi⟩) rfl,
      erase_right_comm]
    ring
  rw [permuteFlip_of_mem p hi, sum_congr rfl hterm, ← mul_sum, div_eq_iff hm0, ← hcard]
  linear_combination (-p i) * integral_prod_recursion p (S.erase i)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The acceptance probability of the item `i`: `exp (s i - max s)`. -/
noncomputable def pfAccept (s : ι → ℝ) (i : ι) : ℝ := Real.exp (s i - ⨆ j, s j)

/-- The law of permute-and-flip for the scaled scores `s`. -/
noncomputable def pfLaw (s : ι → ℝ) (i : ι) : ℝ := permuteFlip (pfAccept s) univ i

omit [Fintype ι] [DecidableEq ι] in
theorem pfAccept_pos (s : ι → ℝ) (i : ι) : 0 < pfAccept s i := by
  exact Real.exp_pos _

omit [DecidableEq ι] in
theorem pfAccept_le_one (s : ι → ℝ) (i : ι) : pfAccept s i ≤ 1 := by
  rw [pfAccept, Real.exp_le_one_iff, sub_nonpos]
  exact le_ciSup (Set.finite_range s).bddAbove i

omit [DecidableEq ι] in
theorem exists_pfAccept_eq_one [Nonempty ι] (s : ι → ℝ) : ∃ i, pfAccept s i = 1 := by
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := s)
  exact ⟨i, by rw [pfAccept, hi, sub_self, Real.exp_zero]⟩

theorem pfLaw_pos (s : ι → ℝ) (i : ι) : 0 < pfLaw s i := by
  refine lt_of_lt_of_le (div_pos (pfAccept_pos s i) ?_)
    (le_permuteFlip (fun j _ => ⟨pfAccept_pos s j, pfAccept_le_one s j⟩) (mem_univ i))
  have : 0 ≤ ∑ j ∈ univ.erase i, pfAccept s j := sum_nonneg fun j _ => (pfAccept_pos s j).le
  linarith

theorem sum_pfLaw [Nonempty ι] (s : ι → ℝ) : ∑ i, pfLaw s i = 1 := by
  obtain ⟨i, hi⟩ := exists_pfAccept_eq_one s
  exact sum_permuteFlip ⟨i, mem_univ i, hi⟩

/-- The law in terms of the score differences `s j - s i`. The positive part cuts the integral at the acceptance probability of `i`. -/
theorem pfLaw_eq_integral (s : ι → ℝ) (i : ι) :
    pfLaw s i = ∫ u in (0 : ℝ)..1, ∏ j ∈ univ.erase i, max (1 - u * Real.exp (s j - s i)) 0 := by
  have : Nonempty ι := ⟨i⟩
  have hp0 := pfAccept_pos s i
  have hp1 := pfAccept_le_one s i
  have hmul : ∀ j, pfAccept s i * Real.exp (s j - s i) = pfAccept s j := fun j => by
    rw [pfAccept, pfAccept, ← Real.exp_add]
    congr 1
    ring
  have hcont : Continuous fun u : ℝ => ∏ j ∈ univ.erase i, max (1 - u * Real.exp (s j - s i)) 0 := by fun_prop
  -- the substitution `u = t * p i`
  have h1 : pfLaw s i = ∫ u in (0 : ℝ)..pfAccept s i, ∏ j ∈ univ.erase i, (1 - u * Real.exp (s j - s i)) := by
    have h := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
      (f := fun u : ℝ => ∏ j ∈ univ.erase i, (1 - u * Real.exp (s j - s i))) (pfAccept s i)
    rw [mul_zero, mul_one] at h
    rw [← h, pfLaw, permuteFlip_eq_integral _ (mem_univ i)]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => prod_congr rfl fun j _ => ?_
    rw [← hmul j]
    ring
  -- on `[0, p i]` all factors are nonnegative
  have h2 : pfLaw s i = ∫ u in (0 : ℝ)..pfAccept s i, ∏ j ∈ univ.erase i, max (1 - u * Real.exp (s j - s i)) 0 := by
    rw [h1]
    refine intervalIntegral.integral_congr fun u hu => prod_congr rfl fun j _ => ?_
    rw [Set.uIcc_of_le hp0.le] at hu
    have h3 : u * Real.exp (s j - s i) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hu.2 (Real.exp_pos _).le).trans ((hmul j).le.trans (pfAccept_le_one s j))
    exact (max_eq_left (by linarith)).symm
  -- on `[p i, 1]` the factor of a best item is zero
  have h3 : ∫ u in pfAccept s i..1, ∏ j ∈ univ.erase i, max (1 - u * Real.exp (s j - s i)) 0 = 0 := by
    rcases hp1.eq_or_lt with h | hlt
    · rw [h, intervalIntegral.integral_same]
    obtain ⟨k, hk⟩ := exists_pfAccept_eq_one s
    have hki : k ≠ i := fun h => hlt.ne (h ▸ hk)
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_).trans (by simp)
    rw [Set.uIcc_of_le hp1] at hu
    refine prod_eq_zero (mem_erase.2 ⟨hki, mem_univ k⟩) (max_eq_right ?_)
    have h4 := mul_le_mul_of_nonneg_right hu.1 (Real.exp_pos (s k - s i)).le
    rw [hmul k, hk] at h4
    linarith
  rw [h2, ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (pfAccept s i))
    (hcont.intervalIntegrable _ 1), h3, add_zero]

/-- The exact pure differential privacy parameter of permute-and-flip in the box. -/
noncomputable def pfEps (V : ℕ) (a b : ℝ) : ℝ :=
  2 * b + if 2 * b ≤ a then 0 else Real.log (1 - (1 - Real.exp (a - 2 * b)) ^ V)

theorem pfEps_le_two_mul (V : ℕ) (a b : ℝ) : pfEps V a b ≤ 2 * b := by
  rw [pfEps]
  split_ifs with h
  · simp
  · have hr : Real.exp (a - 2 * b) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have hr0 := Real.exp_pos (a - 2 * b)
    have h1 : (1 - Real.exp (a - 2 * b)) ^ V ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h2 : 0 ≤ (1 - Real.exp (a - 2 * b)) ^ V := pow_nonneg (by linarith) _
    have := Real.log_nonpos (x := 1 - (1 - Real.exp (a - 2 * b)) ^ V) (by linarith) (by linarith)
    linarith

/-- The value `exp (pfEps V a b)` for `2 b > a`. -/
private theorem exp_pfEps_of_lt {V : ℕ} (hV : 1 ≤ V) {a b : ℝ} (h : a < 2 * b) :
    Real.exp (pfEps V a b) = Real.exp (2 * b) * (1 - (1 - Real.exp (a - 2 * b)) ^ V) := by
  have hr : Real.exp (a - 2 * b) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hr0 := Real.exp_pos (a - 2 * b)
  have h1 : (1 - Real.exp (a - 2 * b)) ^ V < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  rw [pfEps, ite_eq_right (not_le.2 h), Real.exp_add, Real.exp_log (by linarith)]

private theorem exp_pfEps_of_le {V : ℕ} {a b : ℝ} (h : 2 * b ≤ a) :
    Real.exp (pfEps V a b) = Real.exp (2 * b) := by
  rw [pfEps, ite_eq_left h, add_zero]

/-- The integral for equal scores of the other items, before the positive part cuts it. -/
private theorem integral_max_pow (n : ℕ) {c L : ℝ} (hc : 0 < c) (hL : 0 ≤ L) (hcL : L * c ≤ 1) :
    ∫ u in (0 : ℝ)..L, max (1 - u * c) 0 ^ n = (1 - (1 - L * c) ^ (n + 1)) / ((n + 1) * c) := by
  have h1 : ∫ u in (0 : ℝ)..L, max (1 - u * c) 0 ^ n = ∫ u in (0 : ℝ)..L, (1 - u * c) ^ n := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hL] at hu
    have := mul_le_mul_of_nonneg_right hu.2 hc.le
    rw [max_eq_left (by linarith)]
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u : ℝ => -(1 - u * c) ^ (n + 1) / ((n + 1) * c)) ((1 - u * c) ^ n) u := by
    intro u
    have h : HasDerivAt (fun u : ℝ => 1 - u * c) (-c) u := by
      simpa using ((hasDerivAt_id u).mul_const c).const_sub 1
    refine ((h.fun_pow (n + 1)).neg.div_const ((n + 1) * c)).congr_deriv ?_
    push_cast
    field_simp
  rw [h1, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp
  ring

/-- The same integral over `[0, 1]`, if the positive part cuts it. -/
private theorem integral_max_pow_of_one_le {n : ℕ} (hn : n ≠ 0) {c : ℝ} (hc : 1 ≤ c) :
    ∫ u in (0 : ℝ)..1, max (1 - u * c) 0 ^ n = 1 / ((n + 1) * c) := by
  have hc0 : 0 < c := by linarith
  have hcont : Continuous fun u : ℝ => max (1 - u * c) 0 ^ n := by fun_prop
  have h1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
  have h2 : ∫ u in c⁻¹..1, max (1 - u * c) 0 ^ n = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_).trans (by simp)
    rw [Set.uIcc_of_le h1] at hu
    have h3 := mul_le_mul_of_nonneg_right hu.1 hc0.le
    rw [inv_mul_cancel₀ hc0.ne'] at h3
    rw [max_eq_right (by linarith), zero_pow hn]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 c⁻¹)
    (hcont.intervalIntegrable _ 1), h2, add_zero,
    integral_max_pow n hc0 (inv_nonneg.2 hc0.le) (inv_mul_cancel₀ hc0.ne').le, inv_mul_cancel₀ hc0.ne']
  simp

/-- One factor of the monotone likelihood ratio. -/
private theorem max_mul_max_le {x c u v : ℝ} (hx : 0 ≤ x) (hxc : x ≤ c) (hu : 0 ≤ u) (huv : u ≤ v) :
    max (1 - u * x) 0 * max (1 - v * c) 0 ≤ max (1 - u * c) 0 * max (1 - v * x) 0 := by
  rcases le_total (1 - v * c) 0 with h | h
  · rw [max_eq_right h, mul_zero]
    positivity
  · have h1 : u * c ≤ v * c := mul_le_mul_of_nonneg_right huv (hx.trans hxc)
    have h2 : u * x ≤ u * c := mul_le_mul_of_nonneg_left hxc hu
    have h3 : v * x ≤ v * c := mul_le_mul_of_nonneg_left hxc (hu.trans huv)
    rw [max_eq_left h, max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 huv) (sub_nonneg.2 hxc)]

/-- **Comparison of two integral ratios.** If `f / g` is nondecreasing (in the product form), then the share of `[0, 1]` in the
integral over `[0, L]` is not larger for `f` than for `g`. -/
private theorem integral_ratio_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {L : ℝ} (hL : 1 ≤ L)
    (h : ∀ u v, 0 ≤ u → u ≤ v → f u * g v ≤ g u * f v) :
    (∫ u in (0 : ℝ)..1, f u) * ∫ u in (0 : ℝ)..L, g u ≤ (∫ u in (0 : ℝ)..1, g u) * ∫ u in (0 : ℝ)..L, f u := by
  have h1 : (∫ u in (0 : ℝ)..1, f u) * ∫ v in (1 : ℝ)..L, g v ≤ (∫ u in (0 : ℝ)..1, g u) * ∫ v in (1 : ℝ)..L, f v := by
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu => ?_
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hL (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun v hv => h u v hu.1 (hu.2.trans hv.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 1) (hf.intervalIntegrable 1 L),
    ← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 1) (hg.intervalIntegrable 1 L)]
  linarith

/-- The bound for score ratios `x j ≤ exp (a - 2 b)`, in the scaled form. -/
private theorem integral_prod_le {κ : Type*} (T : Finset κ) {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) {x : κ → ℝ}
    (hx0 : ∀ j, 0 ≤ x j) (hx : ∀ j, x j ≤ Real.exp (a - 2 * b)) :
    Real.exp (2 * b) * ∫ u in (0 : ℝ)..1, ∏ j ∈ T, max (1 - u * x j) 0 ≤
      Real.exp (pfEps (#T + 1) a b) * ∫ u in (0 : ℝ)..Real.exp (2 * b), ∏ j ∈ T, max (1 - u * x j) 0 := by
  have hf : Continuous fun u : ℝ => ∏ j ∈ T, max (1 - u * x j) 0 := by fun_prop
  have hf0 : ∀ u : ℝ, 0 ≤ ∏ j ∈ T, max (1 - u * x j) 0 := fun u => prod_nonneg fun j _ => le_max_right _ _
  have hL : 1 ≤ Real.exp (2 * b) := Real.one_le_exp (by linarith)
  rcases le_or_gt (2 * b) a with h | h
  · -- the integral over the longer interval is larger
    rw [exp_pfEps_of_le h]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact intervalIntegral.integral_mono_interval le_rfl zero_le_one hL
      (Filter.Eventually.of_forall hf0) (hf.intervalIntegrable _ _)
  · -- comparison with the constant vector
    rw [exp_pfEps_of_lt (by omega) h, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    set c := Real.exp (a - 2 * b) with hc
    have hc0 : 0 < c := Real.exp_pos _
    have hc1 : c < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have hg : Continuous fun u : ℝ => max (1 - u * c) 0 ^ #T := by fun_prop
    have hratio := integral_ratio_le hf hg hL fun u v hu huv => by
      rw [← prod_const, ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
      exact prod_le_prod₀ (fun j _ => by positivity) fun j _ => max_mul_max_le (hx0 j) (hx j) hu huv
    have hcL : c⁻¹ ≤ Real.exp (2 * b) := by
      rw [hc, ← Real.exp_neg]
      exact Real.exp_le_exp.2 (by linarith)
    have hbig : 1 / ((#T + 1) * c) ≤ ∫ u in (0 : ℝ)..Real.exp (2 * b), max (1 - u * c) 0 ^ #T := by
      have h1 := integral_max_pow #T hc0 (inv_nonneg.2 hc0.le) (inv_mul_cancel₀ hc0.ne').le
      rw [inv_mul_cancel₀ hc0.ne', sub_self, zero_pow (Nat.succ_ne_zero _), sub_zero] at h1
      rw [← h1]
      exact intervalIntegral.integral_mono_interval le_rfl (inv_nonneg.2 hc0.le) hcL
        (Filter.Eventually.of_forall fun u => by positivity) (hg.intervalIntegrable _ _)
    have hone := integral_max_pow #T hc0 zero_le_one (by linarith)
    rw [one_mul] at hone
    have hq : 0 ≤ 1 - (1 - c) ^ (#T + 1) := by
      have : (1 - c) ^ (#T + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      linarith
    have hF : 0 ≤ ∫ u in (0 : ℝ)..Real.exp (2 * b), ∏ j ∈ T, max (1 - u * x j) 0 :=
      intervalIntegral.integral_nonneg (by linarith) fun u _ => hf0 u
    have hpos : 0 < ∫ u in (0 : ℝ)..Real.exp (2 * b), max (1 - u * c) 0 ^ #T :=
      lt_of_lt_of_le (by positivity) hbig
    refine le_of_mul_le_mul_right (hratio.trans ?_) hpos
    have h2 : ∫ u in (0 : ℝ)..1, max (1 - u * c) 0 ^ #T ≤
        (1 - (1 - c) ^ (#T + 1)) * ∫ u in (0 : ℝ)..Real.exp (2 * b), max (1 - u * c) 0 ^ #T := by
      rw [hone, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hbig hq
    exact (mul_le_mul_of_nonneg_right h2 hF).trans (le_of_eq (by ring))

/-- **The upper bound.** -/
theorem pfLaw_le_of_boxAdj {a b : ℝ} (hba : b ≤ a) {s s' : ι → ℝ} (h : BoxAdj a b s s') (i : ι) :
    pfLaw s i ≤ Real.exp (pfEps (Fintype.card ι) a b) * pfLaw s' i := by
  obtain ⟨hs, hs', hd⟩ := h
  have hb : 0 ≤ b := (abs_nonneg _).trans (hd i)
  have hcard : #(univ.erase i) + 1 = Fintype.card ι := card_erase_add_one (mem_univ i)
  set L := Real.exp (2 * b) with hLdef
  have hL0 : 0 < L := Real.exp_pos _
  -- the ratios of the first vector, cut at `exp (a - 2 b)`
  set x : ι → ℝ := fun j => min (Real.exp (s j - s i)) (Real.exp (a - 2 * b)) with hxdef
  have hx0 : ∀ j, 0 ≤ x j := fun j => le_min (Real.exp_pos _).le (Real.exp_pos _).le
  have hkey := integral_prod_le (univ.erase i) hb hba hx0 fun j => min_le_right _ _
  rw [hcard] at hkey
  have h1 : pfLaw s i ≤ ∫ u in (0 : ℝ)..1, ∏ j ∈ univ.erase i, max (1 - u * x j) 0 := by
    rw [pfLaw_eq_integral]
    refine intervalIntegral.integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu => ?_
    refine prod_le_prod₀ (fun j _ => le_max_right _ _) fun j _ => max_le_max_right 0 ?_
    have := mul_le_mul_of_nonneg_left (min_le_left (Real.exp (s j - s i)) (Real.exp (a - 2 * b))) hu.1
    linarith
  have h2 : ∫ u in (0 : ℝ)..L, ∏ j ∈ univ.erase i, max (1 - u * x j) 0 ≤ L * pfLaw s' i := by
    have hsub := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
      (f := fun u : ℝ => ∏ j ∈ univ.erase i, max (1 - u * x j) 0) L
    rw [mul_zero, mul_one] at hsub
    rw [← hsub, pfLaw_eq_integral]
    refine mul_le_mul_of_nonneg_left ?_ hL0.le
    refine intervalIntegral.integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu => ?_
    refine prod_le_prod₀ (fun j _ => le_max_right _ _) fun j _ => max_le_max_right 0 ?_
    have hj : Real.exp (s' j - s' i) ≤ L * x j := by
      rw [hxdef, hLdef]
      simp only
      rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
      have hdj := abs_le.1 (hd j)
      have hdi := abs_le.1 (hd i)
      exact le_min (Real.exp_le_exp.2 (by linarith)) (Real.exp_le_exp.2 (by linarith [(hs' j).2, (hs' i).1]))
    have := mul_le_mul_of_nonneg_left hj hu.1
    linarith
  have h3 := (mul_le_mul_of_nonneg_left h1 hL0.le).trans
    (hkey.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le))
  refine le_of_mul_le_mul_left (h3.trans (le_of_eq (by ring))) hL0

/-- The law at `i₀` if all other items have the score difference `d` to `i₀`. -/
private theorem pfLaw_eq_of_const (s : ι → ℝ) (i₀ : ι) {d : ℝ} (hd : ∀ j ≠ i₀, s j - s i₀ = d) :
    pfLaw s i₀ = ∫ u in (0 : ℝ)..1, max (1 - u * Real.exp d) 0 ^ (Fintype.card ι - 1) := by
  rw [pfLaw_eq_integral]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [prod_congr rfl fun j hj => by rw [hd j (ne_of_mem_erase hj)], prod_const,
    card_erase_of_mem (mem_univ i₀), card_univ]

/-- **The bound is attained**, by the same pair of score vectors as for softmax sampling. -/
theorem pfLaw_attains {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hV : 2 ≤ Fintype.card ι) (i₀ : ι) :
    ∃ s s' : ι → ℝ, BoxAdj a b s s' ∧ pfLaw s i₀ = Real.exp (pfEps (Fintype.card ι) a b) * pfLaw s' i₀ := by
  have ha : 0 ≤ a := hb.trans hba
  set s : ι → ℝ := fun j => if j = i₀ then b else a - b with hs
  set s' : ι → ℝ := fun j => if j = i₀ then 0 else a with hs'
  refine ⟨s, s', ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩, ?_⟩
  · simp only [hs]; split_ifs <;> constructor <;> linarith
  · simp only [hs']; split_ifs <;> constructor <;> linarith
  · simp only [hs, hs']
    split_ifs
    · rw [sub_zero, abs_of_nonneg hb]
    · rw [abs_le]; constructor <;> linarith
  have h1 := pfLaw_eq_of_const s i₀ (d := a - 2 * b) fun j hj => by
    simp only [hs, ite_eq_right hj, ite_eq_left rfl]; ring
  have h2 := pfLaw_eq_of_const s' i₀ (d := a) fun j hj => by
    simp only [hs', ite_eq_right hj, ite_eq_left rfl]; ring
  have hn : Fintype.card ι - 1 ≠ 0 := by omega
  have hnV : Fintype.card ι - 1 + 1 = Fintype.card ι := by omega
  have hVr : ((Fintype.card ι - 1 : ℕ) : ℝ) + 1 = Fintype.card ι := by exact_mod_cast hnV
  have hV0 : (Fintype.card ι : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hV
    linarith
  have hr0 := (Real.exp_pos (a - 2 * b)).ne'
  have ha0 := (Real.exp_pos a).ne'
  have hexp : Real.exp a = Real.exp (2 * b) * Real.exp (a - 2 * b) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [integral_max_pow_of_one_le hn (Real.one_le_exp ha), hVr] at h2
  rcases le_or_gt (2 * b) a with h | h
  · rw [integral_max_pow_of_one_le hn (Real.one_le_exp (by linarith)), hVr] at h1
    rw [h1, h2, exp_pfEps_of_le h, hexp]
    field_simp
  · have hr1 : Real.exp (a - 2 * b) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    rw [integral_max_pow _ (Real.exp_pos _) zero_le_one (by linarith), hVr, hnV, one_mul] at h1
    rw [h1, h2, exp_pfEps_of_lt (by omega) h, hexp]
    field_simp

/-- **The exact pure differential privacy parameter of permute-and-flip on clipped scores.** -/
theorem pfLaw_box_iff {a b ε : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hV : 2 ≤ Fintype.card ι) :
    (∀ s s' : ι → ℝ, BoxAdj a b s s' → ∀ i, pfLaw s i ≤ Real.exp ε * pfLaw s' i) ↔ pfEps (Fintype.card ι) a b ≤ ε := by
  constructor
  · intro h
    obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨s, s', hadj, heq⟩ := pfLaw_attains hb hba hV i₀
    have h1 := h s s' hadj i₀
    rw [heq] at h1
    exact Real.exp_le_exp.1 (le_of_mul_le_mul_right h1 (pfLaw_pos s' i₀))
  · intro h s s' hadj i
    exact (pfLaw_le_of_boxAdj hba hadj i).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h) (pfLaw_pos s' i).le)

/-- The elementary inequality behind `boxEps_lt_pfEps`. -/
private theorem one_add_mul_pow_lt {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) :
    (1 + (n + 1 : ℝ) * r) * (1 - r) ^ (n + 1) < 1 + r := by
  induction n with
  | zero => norm_num; nlinarith
  | succ n ih =>
    refine lt_of_le_of_lt ?_ ih
    have h1 : 0 ≤ (1 - r) ^ (n + 1) := pow_nonneg (by linarith) _
    have h2 : (1 + ((n : ℝ) + 1 + 1) * r) * (1 - r) ≤ 1 + (n + 1 : ℝ) * r := by
      have : 0 ≤ ((n : ℝ) + 2) * r ^ 2 := by positivity
      nlinarith
    calc (1 + (((n + 1 : ℕ) : ℝ) + 1) * r) * (1 - r) ^ (n + 1 + 1)
        = ((1 + ((n : ℝ) + 1 + 1) * r) * (1 - r)) * (1 - r) ^ (n + 1) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 h1

/-- **On clipped scores, softmax sampling is strictly more private than permute-and-flip at the same temperature.** -/
theorem boxEps_lt_pfEps {V : ℕ} (hV : 2 ≤ V) {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) : boxEps V a b < pfEps V a b := by
  rcases le_or_gt (2 * b) a with h | h
  · rw [pfEps, ite_eq_left h, add_zero]
    exact boxEps_lt_two_mul (by omega) a hb
  obtain ⟨n, rfl⟩ : ∃ n, V = n + 2 := ⟨V - 2, by omega⟩
  have hVn : ((n + 2 : ℕ) : ℝ) - 1 = n + 1 := by push_cast; ring
  rw [← Real.exp_lt_exp, exp_pfEps_of_lt (by omega) h, boxEps, hVn]
  have hA0 := Real.exp_pos a
  have hr0 := Real.exp_pos (a - 2 * b)
  have hr1 : Real.exp (a - 2 * b) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hAr : 1 ≤ Real.exp a * Real.exp (a - 2 * b) := by
    rw [← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  have hL : Real.exp (2 * b) = Real.exp a / Real.exp (a - 2 * b) := by
    rw [← Real.exp_sub]; congr 1; ring
  have hkey := one_add_mul_pow_lt hr0 hr1 n
  rw [Real.exp_log (by positivity), hL]
  set A := Real.exp a
  set r := Real.exp (a - 2 * b)
  have hu : 0 < 1 - r := by linarith
  -- `r ^ 2 + (n + 1) r < (1 + (n + 1) r) (1 - (1 - r) ^ (n + 2))`
  have h1 : r ^ 2 + (n + 1) * r < (1 + (n + 1) * r) * (1 - (1 - r) ^ (n + 2)) := by
    have := mul_lt_mul_of_pos_left hkey hu
    have e : (1 - r) * ((1 + (n + 1) * r) * (1 - r) ^ (n + 1)) = (1 + (n + 1) * r) * (1 - r) ^ (n + 2) := by ring
    rw [e] at this
    linarith
  have h2 : r ≤ A * r ^ 2 := by
    have := mul_le_mul_of_nonneg_right hAr hr0.le
    linarith
  rw [div_lt_iff₀ (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div, lt_div_iff₀ hr0]
  have h3 := mul_lt_mul_of_pos_left h1 hA0
  linarith

end DPLean
