import DPLean.Sampling.UserSamplingConjecture

/-!
# Example-level sampling at `ε = 0`: the total variation distance divided by the rate

A user has `K` records. Example-level sampling takes each record with the probability `p`, so the number of the user's records in
a batch has the law `Binomial(K, p)`. With the total shift `a` (the clip norm of the whole user divided by the noise), the output
law of one step is the mixture `∑ j, binomWeight K p j • N(a j / K, 1)`. `elsTV K a p` is its total variation distance from `N(0, 1)`.

* `elsTV_div_antitoneOn`: the quotient `elsTV K a p / p` does not increase in the rate `p` on `(0, 1]`, for each `K ≥ 1` and each
  `a > 0`.

At `p = 1` the mixture is `N(a, 1)`, so the quotient is at least `2 Φ(a / 2) - 1`, the distance for one full shift. This is the main
step for the comparison with user-level sampling at all rates (`DPLean.Sampling.UserSamplingAllRates`).

Idea of the proof. For a threshold `τ` let `G τ p` be the gain of the test "the output is larger than `τ`". Then
`elsTV K a p = max_τ G τ p`. The derivative of `G τ p / p` in `p` is `-E_p[D(J)] / p²`, where `D(J) = J h(J - 1) - (J - 1) h(J)`
for the gain `h(j)` of a shift by `j` records. `D` can be negative, but `D(J) ≥ λ (1 - y_J)` for a multiplier `λ ≥ 0`, where `y_J`
is the likelihood ratio at the threshold, and `E_p[1 - y_J] = 0` at the best threshold. The best threshold is in
`[a / (2 K), a / 2]`, and one formula for the multiplier works for each threshold in this range (`exists_gain_multiplier`); the
check of the inequality splits cases in `J`.
-/

open MeasureTheory ProbabilityTheory Finset

namespace DPLean

/-- The total variation distance between `N(0, 1)` and the output law of one step of example-level sampling. -/
noncomputable def elsTV (K : ℕ) (a p : ℝ) : ℝ := mixTV (binomWeight K p) (fun j : Fin (K + 1) => a / K * (j : ℕ))

/-! ### The binomial mean and its derivative in the rate -/

/-- The mean of `f J` for `J ~ Binomial(K, p)`. -/
private noncomputable def binE (K : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (K + 1), (K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j) * f j

private lemma binE_eq (K : ℕ) (p : ℝ) (f : ℕ → ℝ) : ∑ j, binomWeight K p j * f (j : ℕ) = binE K p f := by
  unfold binomWeight binE
  rw [Fin.sum_univ_eq_sum_range (fun j => (K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j) * f j)]

private lemma binE_one (K : ℕ) (p : ℝ) : binE K p (fun _ => 1) = 1 := by
  have h := add_pow p (1 - p) K
  rw [add_sub_cancel, one_pow] at h
  rw [binE]
  refine Eq.trans ?_ h.symm
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma binE_sub (K : ℕ) (p : ℝ) (f g : ℕ → ℝ) : binE K p (fun j => f j - g j) = binE K p f - binE K p g := by
  simp only [binE, mul_sub, Finset.sum_sub_distrib]

private lemma binE_const_mul (K : ℕ) (p c : ℝ) (f : ℕ → ℝ) : binE K p (fun j => c * f j) = c * binE K p f := by
  rw [binE, binE, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma binE_mono {K : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f g : ℕ → ℝ} (h : ∀ j ≤ K, f j ≤ g j) :
    binE K p f ≤ binE K p g := by
  refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h j (by simpa [Nat.lt_succ_iff] using hj)) ?_
  have : 0 ≤ 1 - p := by linarith
  positivity

private lemma hasDerivAt_weight (K j : ℕ) {p : ℝ} (hp : p ≠ 0) :
    HasDerivAt (fun p : ℝ => (K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j))
      ((j * ((K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j))
        - ((j + 1 : ℕ) : ℝ) * ((K.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (K - (j + 1)))) / p) p := by
  have h := ((hasDerivAt_pow j p).const_mul (K.choose j : ℝ)).mul (((hasDerivAt_id p).const_sub 1).pow (K - j))
  refine h.congr_deriv ?_
  have h1 : (j : ℝ) * p ^ (j - 1) * p = j * p ^ j := by
    rcases j with _ | j
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring
  have h2 : (K.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) = K.choose j * ((K - j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq K j
  rw [eq_div_iff hp, Nat.sub_add_eq]
  simp only [id, Pi.pow_apply]
  linear_combination (K.choose j : ℝ) * (1 - p) ^ (K - j) * h1 + p ^ (j + 1) * (1 - p) ^ (K - j - 1) * h2

/-- `p ∂_p E_p[f J] = E_p[J (f J - f (J - 1))]`. -/
private lemma hasDerivAt_binE (K : ℕ) (f : ℕ → ℝ) {p : ℝ} (hp : p ≠ 0) :
    HasDerivAt (fun p => binE K p f) (binE K p (fun j => j * (f j - f (j - 1))) / p) p := by
  have h := HasDerivAt.fun_sum (u := range (K + 1)) fun j _ => (hasDerivAt_weight K j hp).mul_const (f j)
  refine h.congr_deriv ?_
  set w : ℕ → ℝ := fun j => (K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j) with hw
  have hshift : ∑ j ∈ range (K + 1), ((j + 1 : ℕ) : ℝ) * w (j + 1) * f j = ∑ j ∈ range (K + 1), (j : ℝ) * w j * f (j - 1) := by
    have h1 := Finset.sum_range_succ' (fun j : ℕ => (j : ℝ) * w j * f (j - 1)) (K + 1)
    rw [Finset.sum_range_succ] at h1
    have h0 : w (K + 1) = 0 := by simp [hw]
    simp only [h0, Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel] at h1
    exact h1.symm
  have e : ∀ j : ℕ, (j * w j - ((j + 1 : ℕ) : ℝ) * w (j + 1)) / p * f j
      = (j * w j * f j - ((j + 1 : ℕ) : ℝ) * w (j + 1) * f j) / p := fun j => by ring
  change ∑ j ∈ range (K + 1), (j * w j - ((j + 1 : ℕ) : ℝ) * w (j + 1)) / p * f j = _
  simp only [e]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, hshift, ← Finset.sum_sub_distrib, binE]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by simp only [hw]; ring

/-! ### The multiplier lemma -/

/-- The likelihood ratio at the threshold `d T / 2` of a shift by `x` records, with `s = d ^ 2`. -/
private noncomputable def lrT (s T x : ℝ) : ℝ := Real.exp (s * (T * x - x ^ 2) / 2)

private lemma continuous_lrT (s T : ℝ) : Continuous (lrT s T) := by unfold lrT; fun_prop

/-- The integral over the cell that ends at `x`. -/
private noncomputable def cell (s T x : ℝ) : ℝ := ∫ v in (0 : ℝ)..1, lrT s T (x - 1 + v)

private lemma cell_reflect (s T x : ℝ) : cell s T x = ∫ v in (0 : ℝ)..1, lrT s T (T - x + v) := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (fun v => lrT s T (x - 1 + v)) 1
  rw [sub_self, sub_zero] at h
  rw [cell, ← h]
  congr 1
  funext v
  unfold lrT
  congr 1
  ring

private lemma lrT_shift (s T x v : ℝ) : lrT s T (T - x + v) = lrT s T v * Real.exp (s * (T - x) * (x / 2 - v)) := by
  unfold lrT
  rw [← Real.exp_add]
  congr 1
  ring

private lemma integrable_lrT (s T c : ℝ) : IntervalIntegrable (fun v => lrT s T (c + v)) volume 0 1 :=
  ((continuous_lrT s T).comp (by fun_prop)).intervalIntegrable _ _

/-- The main estimate: a chord bound for the exponential function. It holds on both sides of `x = T`. -/
private lemma cell_sub_le (s T : ℝ) {x : ℝ} (hx : 2 ≤ x) :
    cell s T x - cell s T 1 ≤
      (cell s T 1 - 2 / x * ∫ v in (0 : ℝ)..1, v * lrT s T v) * (lrT s T x - 1) := by
  have hx0 : 0 < x := by linarith
  have hc := continuous_lrT s T
  have h1 : cell s T 1 = ∫ v in (0 : ℝ)..1, lrT s T v := by simp [cell]
  have hi : IntervalIntegrable (fun v => lrT s T v) volume 0 1 := hc.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun v => v * lrT s T v) volume 0 1 := (continuous_id.mul hc).intervalIntegrable _ _
  have h : cell s T x ≤ ∫ v in (0 : ℝ)..1, (lrT s T x * lrT s T v - 2 / x * (lrT s T x - 1) * (v * lrT s T v)) := by
    rw [cell_reflect]
    refine intervalIntegral.integral_mono_on zero_le_one (integrable_lrT s T _)
      ((hi.const_mul _).sub (hi2.const_mul _)) fun v hv => ?_
    have hv2 : 2 * v / x ≤ 1 := by rw [div_le_one hx0]; linarith [hv.2]
    have hv0 : 0 ≤ 2 * v / x := div_nonneg (by linarith [hv.1]) hx0.le
    have hch := convexOn_exp.2 (Set.mem_univ (s * (T * x - x ^ 2) / 2)) (Set.mem_univ 0)
      (sub_nonneg.2 hv2) hv0 (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hch
    have e : (1 - 2 * v / x) * (s * (T * x - x ^ 2) / 2) = s * (T - x) * (x / 2 - v) := by field_simp
    rw [e] at hch
    rw [lrT_shift]
    have h3 := mul_le_mul_of_nonneg_left hch (Real.exp_pos (s * (T * v - v ^ 2) / 2)).le
    refine h3.trans (le_of_eq ?_)
    change lrT s T v * ((1 - 2 * v / x) * lrT s T x + 2 * v / x) = _
    ring
  rw [intervalIntegral.integral_sub (hi.const_mul _) (hi2.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← h1] at h
  linarith

private lemma cell_one_le {s T x : ℝ} (hs : 0 ≤ s) (hx : 2 ≤ x) (hxT : x ≤ T) : cell s T 1 ≤ cell s T x := by
  have h1 : cell s T 1 = ∫ v in (0 : ℝ)..1, lrT s T v := by simp [cell]
  rw [h1, cell_reflect]
  refine intervalIntegral.integral_mono_on zero_le_one ((continuous_lrT s T).intervalIntegrable _ _)
    (integrable_lrT s T _) fun v hv => ?_
  rw [lrT_shift]
  refine le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp ?_)
  exact mul_nonneg (mul_nonneg hs (by linarith)) (by linarith [hv.2])

private lemma cell_anti {s T x x' : ℝ} (hs : 0 ≤ s) (h : x ≤ x') (hT : T ≤ x + x' - 2) : cell s T x' ≤ cell s T x := by
  refine intervalIntegral.integral_mono_on zero_le_one (integrable_lrT s T _) (integrable_lrT s T _) fun v hv => ?_
  refine Real.exp_le_exp.2 ?_
  have : 0 ≤ (x' - x) * (x + x' - 2 + 2 * v - T) := mul_nonneg (by linarith) (by linarith [hv.1])
  nlinarith [mul_nonneg hs this]

/-- **The multiplier lemma.** For `T ≥ 1` there is `l ≥ 0` with `D(J) ≥ l (1 - y_J)` for each natural number `J`. -/
private lemma exists_multiplier {s T : ℝ} (hs : 0 ≤ s) (hT : 1 ≤ T) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ T * cell s T 1 ∧ ∀ J : ℕ,
      l * (1 - lrT s T J) ≤ ∑ i ∈ range J, (cell s T ((i : ℝ) + 1) - cell s T J) := by
  set I0 := cell s T 1 with hI0
  set I1 := ∫ v in (0 : ℝ)..1, v * lrT s T v with hI1
  have hc := continuous_lrT s T
  have hI1n : 0 ≤ I1 := intervalIntegral.integral_nonneg zero_le_one fun v hv => mul_nonneg hv.1 (Real.exp_pos _).le
  have hI10 : I1 ≤ I0 := by
    have h1 : I0 = ∫ v in (0 : ℝ)..1, lrT s T v := by simp [hI0, cell]
    rw [h1]
    exact intervalIntegral.integral_mono_on zero_le_one ((continuous_id.mul hc).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _) fun v hv => mul_le_of_le_one_left (Real.exp_pos _).le hv.2
  set m := ⌊T⌋₊ with hm
  have hm1 : 1 ≤ m := Nat.one_le_floor_iff _ |>.2 hT
  have hmT : (m : ℝ) ≤ T := Nat.floor_le (by linarith)
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hfrac : 2 / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hfrac0 : 0 ≤ 2 / ((m : ℝ) + 1) := by positivity
  have hcell : ∀ i : ℕ, (i : ℝ) + 1 ≤ T → I0 ≤ cell s T ((i : ℝ) + 1) := fun i hi => by
    rcases i with _ | i
    · simp [hI0]
    · refine cell_one_le hs ?_ hi
      push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  refine ⟨m * (I0 - 2 / (m + 1) * I1), mul_nonneg (by linarith) (by nlinarith), ?_, fun J => ?_⟩
  · have : I0 - 2 / (m + 1) * I1 ≤ I0 := by nlinarith
    nlinarith
  have hl0 : 0 ≤ m * (I0 - 2 / ((m : ℝ) + 1) * I1) := mul_nonneg (by linarith) (by nlinarith)
  rcases J with _ | n
  · simp [lrT]
  rw [Finset.sum_range_succ]
  push_cast
  rw [sub_self, add_zero]
  set x : ℝ := (n : ℝ) + 1 with hx
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · -- one record
    subst h0
    have : 1 ≤ lrT s T x := Real.one_le_exp (by
      simp only [hx, Nat.cast_zero, zero_add]
      nlinarith [mul_nonneg hs (sub_nonneg.2 hT)])
    simp only [Finset.range_zero, Finset.sum_empty]
    exact mul_nonpos_of_nonneg_of_nonpos hl0 (by linarith)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx2 : 2 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hmain := cell_sub_le s T hx2
  rw [← hI0, ← hI1] at hmain
  rcases le_or_gt x T with hxT | hxT
  · -- `J ≤ T`: the right side is a loss, and the multiplier is large enough
    have hnm : n + 1 ≤ m := Nat.le_floor (by push_cast; exact hxT)
    have hnm' : x ≤ m := by simp only [hx]; exact_mod_cast hnm
    have hy : 1 ≤ lrT s T x := Real.one_le_exp (by nlinarith [mul_nonneg hs (mul_nonneg hx0.le (sub_nonneg.2 hxT))])
    have hsum : (n : ℝ) * (I0 - cell s T x) ≤ ∑ i ∈ range n, (cell s T ((i : ℝ) + 1) - cell s T x) := by
      have h := Finset.card_nsmul_le_sum (range n) (fun i : ℕ => cell s T ((i : ℝ) + 1) - cell s T x) (I0 - cell s T x)
        fun i hi => by
          have hi' : ((i : ℝ) + 1) ≤ n := by exact_mod_cast Finset.mem_range.1 hi
          linarith [hcell i (by linarith)]
      simpa using h
    have hcoef : (n : ℝ) * (I0 - 2 / x * I1) ≤ m * (I0 - 2 / (m + 1) * I1) := by
      have e : m * (I0 - 2 / ((m : ℝ) + 1) * I1) - (n : ℝ) * (I0 - 2 / x * I1)
          = (m - n) * (I0 - 2 / (x * (m + 1)) * I1) := by
        simp only [hx]; field_simp; ring
      have h2 : 2 / (x * ((m : ℝ) + 1)) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      have h3 : 0 ≤ I0 - 2 / (x * ((m : ℝ) + 1)) * I1 := by nlinarith
      have h4 : 0 ≤ ((m : ℝ) - n) * (I0 - 2 / (x * (m + 1)) * I1) := mul_nonneg (by linarith) h3
      linarith
    have h5 := mul_le_mul_of_nonneg_left hmain hn0
    have h6 := mul_le_mul_of_nonneg_right hcoef (sub_nonneg.2 hy)
    linarith
  · -- `J > T`
    have hnm : m ≤ n := by
      have : m < n + 1 := (Nat.floor_lt (by linarith)).2 (by push_cast; exact hxT)
      omega
    have hnm' : (m : ℝ) ≤ n := by exact_mod_cast hnm
    have hy : lrT s T x ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hs (mul_nonneg hx0.le (sub_nonneg.2 hxT.le))])
    have hsum : (m : ℝ) * (I0 - cell s T x) ≤ ∑ i ∈ range n, (cell s T ((i : ℝ) + 1) - cell s T x) := by
      have h := Finset.card_nsmul_le_sum (range m) (fun i : ℕ => cell s T ((i : ℝ) + 1) - cell s T x) (I0 - cell s T x)
        fun i hi => by
          have hi' : ((i : ℝ) + 1) ≤ m := by exact_mod_cast Finset.mem_range.1 hi
          linarith [hcell i (by linarith)]
      rw [Finset.card_range, nsmul_eq_mul] at h
      refine h.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm) fun i hi hi2 => ?_)
      have h1 : i < n := Finset.mem_range.1 hi
      have h2 : m ≤ i := by simpa using hi2
      have h1' : (i : ℝ) + 1 ≤ n := by exact_mod_cast h1
      have h2' : (m : ℝ) ≤ i := by exact_mod_cast h2
      have h3 : T < (i : ℝ) + 1 := (Nat.lt_floor_add_one T).trans_le (by rw [← hm]; linarith)
      exact sub_nonneg.2 (cell_anti hs (by linarith) (by linarith))
    have hcoef : I0 - 2 / ((m : ℝ) + 1) * I1 ≤ I0 - 2 / x * I1 := by
      have : 2 / x ≤ 2 / ((m : ℝ) + 1) := div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
      nlinarith
    have hm0 : (0 : ℝ) ≤ m := by linarith
    have h5 := mul_le_mul_of_nonneg_left hmain hm0
    have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef hm0) (sub_nonneg.2 hy)
    linarith

/-! ### A criterion for antitone functions -/

private lemma le_of_quadratic_defect {f : ℝ → ℝ} {u v c : ℝ} (huv : u ≤ v)
    (h : ∀ x y, u ≤ x → x < y → y ≤ v → -c * (y - x) ^ 2 ≤ f x - f y) : f v ≤ f u := by
  rcases huv.eq_or_lt with rfl | huv
  · exact le_rfl
  -- a partition into `n + 1` equal parts
  have key : ∀ n : ℕ, -(c * (v - u) ^ 2) * (1 / ((n : ℝ) + 1)) ≤ f u - f v := fun n => by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set δ := (v - u) / ((n : ℝ) + 1) with hδ
    have hδ0 : 0 < δ := div_pos (by linarith) hn
    have hδn : ((n : ℝ) + 1) * δ = v - u := by rw [hδ]; field_simp
    have hs := Finset.sum_range_sub' (fun i : ℕ => f (u + i * δ)) (n + 1)
    have hle := Finset.card_nsmul_le_sum (range (n + 1)) (fun i : ℕ => f (u + i * δ) - f (u + (i + 1 : ℕ) * δ)) (-c * δ ^ 2)
      fun i hi => by
        have hi' : (i : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Finset.mem_range.1 hi
        have h1 := h (u + i * δ) (u + (i + 1 : ℕ) * δ) (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hδ0.le])
          (by push_cast; linarith) (by push_cast; nlinarith [mul_le_mul_of_nonneg_right hi' hδ0.le])
        have e : u + ((i + 1 : ℕ) : ℝ) * δ - (u + i * δ) = δ := by push_cast; ring
        rwa [e] at h1
    rw [hs, Finset.card_range, nsmul_eq_mul] at hle
    push_cast at hle
    rw [zero_mul, add_zero, hδn, add_sub_cancel] at hle
    refine le_trans (le_of_eq ?_) hle
    rw [hδ]; field_simp
  have ht : Filter.Tendsto (fun n : ℕ => -(c * (v - u) ^ 2) * (1 / ((n : ℝ) + 1))) Filter.atTop (nhds 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (-(c * (v - u) ^ 2))
  linarith [le_of_tendsto' ht key]

/-! ### The weights and the easy cases -/

theorem binomWeight_nonneg_of_mem {K : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : Fin (K + 1)) : 0 ≤ binomWeight K p j := by
  have : 0 ≤ 1 - p := by linarith
  unfold binomWeight
  positivity

theorem sum_binomWeight (K : ℕ) (p : ℝ) : ∑ j, binomWeight K p j = 1 := by
  have h := binE_eq K p (fun _ => 1)
  simpa [binE_one] using h

theorem elsTV_nonneg (K : ℕ) (a p : ℝ) : 0 ≤ elsTV K a p := by
  exact div_nonneg (integral_nonneg fun z => abs_nonneg _) zero_le_two

/-- At the rate `1` the mixture is `N(a, 1)`. -/
theorem elsTV_one {K : ℕ} (hK : 1 ≤ K) {a : ℝ} (ha : 0 ≤ a) : elsTV K a 1 = 2 * Phi (a / 2) - 1 := by
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  have h : ∀ z, mixRatio (binomWeight K 1) (fun j : Fin (K + 1) => a / K * (j : ℕ)) z = 1 - 1 + 1 * stepRatio a z := fun z => by
    rw [mixRatio, Finset.sum_eq_single (Fin.last K)]
    · simp [binomWeight, div_mul_cancel₀ _ hK0]
    · intro j _ hj
      have : (j : ℕ) < K := Fin.val_lt_last hj
      simp [binomWeight, show K - (j : ℕ) ≠ 0 by omega]
    · simp
  have h2 := stepTV_eq ha zero_le_one
  rw [one_mul] at h2
  rw [← h2]
  simp only [elsTV, mixTV, stepTV, h]

set_option linter.unusedVariables false in
/-- With one record for each user, example-level sampling is user-level sampling. -/
theorem elsTV_one_record {a p : ℝ} (ha : 0 ≤ a) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : elsTV 1 a p = stepTV a p := by
  have h : ∀ z, mixRatio (binomWeight 1 p) (fun j : Fin (1 + 1) => a / (1 : ℕ) * (j : ℕ)) z = 1 - p + p * stepRatio a z := fun z => by
    simp [mixRatio, binomWeight, Fin.sum_univ_two, stepRatio]
  simp only [elsTV, mixTV, stepTV, h]

/-! ### The best test is a half-line -/

/-- The gain of the test "the output is larger than `τ`" for a shift by `j` records. -/
private noncomputable def gain (d τ : ℝ) (j : ℕ) : ℝ := Phi (d * j - τ) - Phi (-τ)

private lemma lrT_eq_stepRatio {d : ℝ} (hd : d ≠ 0) (τ x : ℝ) : lrT (d ^ 2) (2 * τ / d) x = stepRatio (d * x) τ := by
  unfold lrT stepRatio
  congr 1
  field_simp

/-- The gain of the threshold test is at most the distance. -/
private lemma binE_gain_le {K : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a τ : ℝ) :
    binE K p (gain (a / K) τ) ≤ elsTV K a p := by
  have hw := binomWeight_nonneg_of_mem (K := K) hp0 hp1
  refine le_trans (le_of_eq ?_)
    (mixGauss_sub_le_mixTV (v := fun j : Fin (K + 1) => a / K * (j : ℕ)) hw (sum_binomWeight K p) (measurableSet_Ioi (a := τ)))
  rw [mixGauss_real hw]
  simp only [gaussianReal_real_Ioi, zero_sub]
  rw [← binE_eq]
  simp only [gain, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, sum_binomWeight, one_mul]

/-- A best threshold: it lies between `a / (2 K)` and `a / 2`, the mean likelihood ratio there is `1`, and its gain is the
distance. -/
private lemma exists_threshold {K : ℕ} (hK : 1 ≤ K) {a p : ℝ} (ha : 0 < a) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ τ : ℝ, a / K / 2 ≤ τ ∧ τ ≤ a / 2 ∧ binE K p (fun j => stepRatio (a / K * j) τ) = 1 ∧
      elsTV K a p = binE K p (gain (a / K) τ) := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  set d := a / K with hd
  have hd0 : 0 < d := div_pos ha hK0
  have hdK : d * K = a := div_mul_cancel₀ _ hK0.ne'
  have hw := binomWeight_nonneg_of_mem (K := K) hp0.le hp1
  have hw1 := sum_binomWeight K p
  set v : Fin (K + 1) → ℝ := fun j => d * (j : ℕ) with hv
  have hr : ∀ z, mixRatio (binomWeight K p) v z = binE K p (fun j => stepRatio (d * j) z) := fun z =>
    binE_eq K p (fun j => stepRatio (d * j) z)
  have hmono : StrictMono (mixRatio (binomWeight K p) v) := fun x y hxy => by
    refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hw j))
      ⟨Fin.last K, Finset.mem_univ _, mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) ?_⟩
    · have : 0 ≤ v j := by simp only [hv]; positivity
      nlinarith
    · have : 0 < v (Fin.last K) := by simp only [hv, Fin.val_last]; positivity
      nlinarith
    · simp only [binomWeight, Fin.val_last, Nat.choose_self, Nat.sub_self]; positivity
  have hlow : mixRatio (binomWeight K p) v (d / 2) ≤ 1 := by
    rw [hr, ← binE_one K p]
    refine binE_mono hp0.le hp1 fun j _ => Real.exp_le_one_iff.2 ?_
    have : (j : ℝ) ≤ (j : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero j
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg d)]
  have hhigh : 1 ≤ mixRatio (binomWeight K p) v (a / 2) := by
    rw [hr, ← binE_one K p]
    refine binE_mono hp0.le hp1 fun j hj => Real.one_le_exp ?_
    have h1 : (j : ℝ) ≤ K := by exact_mod_cast hj
    have h2 : 0 ≤ d * j * (d * (K - j)) := mul_nonneg (by positivity) (mul_nonneg hd0.le (by linarith))
    rw [← hdK]; nlinarith
  have hda : d / 2 ≤ a / 2 := by rw [← hdK]; nlinarith
  obtain ⟨τ, hτ, hτ1⟩ := intermediate_value_Icc hda (continuous_mixRatio (binomWeight K p) v).continuousOn ⟨hlow, hhigh⟩
  refine ⟨τ, hτ.1, hτ.2, by rw [← hr]; exact hτ1, le_antisymm ?_ (binE_gain_le hp0.le hp1 a τ)⟩
  obtain ⟨A, hA, hA2⟩ := exists_mixGauss_sub_eq_mixTV (v := v) hw hw1
  have hset : {z | 0 ≤ mixRatio (binomWeight K p) v z - 1} = Set.Ici τ := by
    ext z
    rw [Set.mem_ofPred_eq, Set.mem_Ici, sub_nonneg, ← hτ1, hmono.le_iff_le]
  have hle := setIntegral_le_nonneg hA ((continuous_mixRatio (binomWeight K p) v).sub continuous_const).stronglyMeasurable
    ((integrable_mixRatio (binomWeight K p) v).sub (integrable_const (1 : ℝ)))
  simp only [Pi.sub_apply] at hle
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [hset, integral_Ici_eq_integral_Ioi, setIntegral_mixRatio_sub_one hw v hA, hA2,
    setIntegral_mixRatio_sub_one hw v measurableSet_Ioi, mixGauss_real hw] at hle
  refine hle.trans (le_of_eq ?_)
  simp only [gaussianReal_real_Ioi, zero_sub]
  rw [← binE_eq]
  simp only [gain, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, hw1, one_mul]

/-! ### The sign of the derivative -/

/-- The gain of one more record is a cell integral. -/
private lemma Phi_sub_eq_cell {d : ℝ} (hd : 0 < d) (τ x : ℝ) :
    Phi (d * x - τ) - Phi (d * (x - 1) - τ) = d * phi τ * cell (d ^ 2) (2 * τ / d) x := by
  have hder : ∀ v ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun v => Phi (d * (x - 1 + v) - τ)) (phi (d * (x - 1 + v) - τ) * d) v :=
    fun v _ => by
      have h : HasDerivAt (fun v : ℝ => d * (x - 1 + v) - τ) d v := by
        simpa using (((hasDerivAt_id v).const_add (x - 1)).const_mul d).sub_const τ
      exact (hasDerivAt_Phi _).comp v h
  have hc : Continuous fun v => phi (d * (x - 1 + v) - τ) * d := (continuous_phi.comp (by fun_prop)).mul continuous_const
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hc.intervalIntegrable _ _)
  rw [show x - 1 + 1 = x by ring, add_zero] at h
  rw [← h, cell, ← intervalIntegral.integral_const_mul]
  congr 1
  funext v
  rw [lrT_eq_stepRatio hd.ne', phi_eq, phi_eq, stepRatio]
  rw [show -(d * (x - 1 + v) - τ) ^ 2 / 2 = -τ ^ 2 / 2 + (d * (x - 1 + v) * τ - (d * (x - 1 + v)) ^ 2 / 2) by ring, Real.exp_add]
  ring

/-- The multiplier lemma for the gains. The multiplier is at most `K`. -/
private lemma exists_gain_multiplier {K : ℕ} {d τ : ℝ} (hd : 0 < d) (h1 : d / 2 ≤ τ) (h2 : τ ≤ d * K / 2) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ K ∧ ∀ J : ℕ,
      l * (1 - stepRatio (d * J) τ) ≤ gain d τ J - J * (gain d τ J - gain d τ (J - 1)) := by
  have hT : 1 ≤ 2 * τ / d := by rw [le_div_iff₀ hd]; linarith
  have hTK : 2 * τ / d ≤ K := by rw [div_le_iff₀ hd]; linarith
  obtain ⟨l, hl0, hl1, hl⟩ := exists_multiplier (sq_nonneg d) hT
  have hκ : 0 < d * phi τ := mul_pos hd (phi_pos τ)
  have hstep : ∀ i : ℕ, gain d τ (i + 1) - gain d τ i = d * phi τ * cell (d ^ 2) (2 * τ / d) ((i : ℝ) + 1) := fun i => by
    rw [← Phi_sub_eq_cell hd, gain, gain]
    push_cast
    rw [add_sub_cancel_right]
    ring
  refine ⟨d * phi τ * l, by positivity, ?_, fun J => ?_⟩
  · have e := hstep 0
    simp only [Nat.cast_zero, zero_add, gain, mul_zero, zero_sub, sub_self, sub_zero] at e
    have hc : d * phi τ * cell (d ^ 2) (2 * τ / d) 1 ≤ 1 := by
      rw [← e]; linarith [Phi_lt_one (d * (1 : ℕ) - τ), Phi_pos (-τ)]
    have hc0 : 0 ≤ cell (d ^ 2) (2 * τ / d) 1 :=
      intervalIntegral.integral_nonneg zero_le_one fun v _ => (Real.exp_pos _).le
    calc d * phi τ * l ≤ d * phi τ * (2 * τ / d * cell (d ^ 2) (2 * τ / d) 1) := mul_le_mul_of_nonneg_left hl1 hκ.le
      _ = 2 * τ / d * (d * phi τ * cell (d ^ 2) (2 * τ / d) 1) := by ring
      _ ≤ 2 * τ / d * 1 := mul_le_mul_of_nonneg_left hc (by linarith)
      _ ≤ K := by linarith
  · have h := mul_le_mul_of_nonneg_left (hl J) hκ.le
    rw [lrT_eq_stepRatio hd.ne'] at h
    rcases J with _ | n
    · simp [gain, stepRatio]
    have hsum := Finset.sum_range_sub (gain d τ) (n + 1)
    have h0 : gain d τ 0 = 0 := by simp [gain]
    simp only [hstep] at hsum
    rw [← Finset.mul_sum, h0, sub_zero] at hsum
    rw [Nat.add_sub_cancel, hstep n]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    rw [← hsum]
    push_cast at h ⊢
    linarith

/-- **The total variation distance of example-level sampling, divided by the rate, does not increase in the rate.** -/
theorem elsTV_div_antitoneOn {K : ℕ} (hK : 1 ≤ K) {a : ℝ} (ha : 0 < a) :
    AntitoneOn (fun p => elsTV K a p / p) (Set.Ioc 0 1) := by
  intro p₁ hp₁ p₂ hp₂ h12
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  set d := a / K with hd
  have hd0 : 0 < d := div_pos ha hK0
  have hdK : d * K = a := div_mul_cancel₀ _ hK0.ne'
  have hp₁0 : 0 < p₁ := hp₁.1
  set Y := Real.exp (a * (a / 2)) with hY
  have hY0 : 0 < Y := Real.exp_pos _
  -- it is sufficient to bound the increase from `q` to `r` by a multiple of `(r - q) ^ 2`
  refine le_of_quadratic_defect (f := fun p => elsTV K a p / p) (c := K * (K * Y / p₁) / p₁ ^ 2) h12 fun q r hq hqr hr => ?_
  have hq0 : 0 < q := hp₁0.trans_le hq
  have hr0 : 0 < r := hq0.trans hqr
  have hr1 : r ≤ 1 := hr.trans hp₂.2
  -- the best threshold for the rate `r`, used for both rates
  obtain ⟨τ, hτ1, hτ2, hτ, hF⟩ := exists_threshold hK ha hr0 hr1
  rw [← hd] at hτ1 hτ hF
  have hFq : binE K q (gain d τ) ≤ elsTV K a q := binE_gain_le hq0.le (hqr.le.trans hr1) a τ
  obtain ⟨l, hl0, hlK, hl⟩ := exists_gain_multiplier (K := K) hd0 hτ1 (by rw [hdK]; exact hτ2)
  -- the derivative of the gain divided by the rate
  have hder : ∀ p : ℝ, 0 < p → HasDerivAt (fun p => binE K p (gain d τ) / p)
      (-binE K p (fun J => gain d τ J - J * (gain d τ J - gain d τ (J - 1))) / p ^ 2) p := fun p hp => by
    refine ((hasDerivAt_binE K (gain d τ) hp.ne').div (hasDerivAt_id p) hp.ne').congr_deriv ?_
    rw [binE_sub]
    simp only [id]
    field_simp
    ring
  obtain ⟨ξ, hξ, hξ2⟩ := exists_hasDerivAt_eq_slope (fun p => binE K p (gain d τ) / p) _ hqr
    (fun p hp => (hder p (hq0.trans_le hp.1)).continuousAt.continuousWithinAt) (fun p hp => hder p (hq0.trans hp.1))
  have hξ0 : 0 < ξ := hq0.trans hξ.1
  have hξ1 : ξ ≤ 1 := hξ.2.le.trans hr1
  -- the mean likelihood ratio is `1` at `r`, and it is a Lipschitz function of the rate
  set y : ℕ → ℝ := fun j => stepRatio (d * j) τ with hy
  have hy0 : ∀ j, 0 ≤ y j := fun j => (Real.exp_pos _).le
  have hyY : ∀ j ≤ K, y j ≤ Y := fun j hj => by
    refine Real.exp_le_exp.2 ?_
    have h1 : d * j ≤ a := by rw [← hdK]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj) hd0.le
    have h2 : d * j * τ ≤ a * (a / 2) := mul_le_mul h1 hτ2 (by linarith) ha.le
    linarith [sq_nonneg (d * j)]
  have hlip : binE K ξ y - 1 ≤ K * Y / p₁ * (r - ξ) := by
    obtain ⟨η, hη, hη2⟩ := exists_hasDerivAt_eq_slope (fun p => binE K p y) _ hξ.2
      (fun p hp => (hasDerivAt_binE K y (hξ0.trans_le hp.1).ne').continuousAt.continuousWithinAt)
      (fun p hp => hasDerivAt_binE K y (hξ0.trans hp.1).ne')
    have hη0 : 0 < η := hξ0.trans hη.1
    have hη1 : η ≤ 1 := hη.2.le.trans hr1
    have hb : -(K * Y) ≤ binE K η (fun j => j * (y j - y (j - 1))) := by
      have h := binE_mono (K := K) hη0.le hη1 (f := fun _ => -(K * Y) * 1) (g := fun j => j * (y j - y (j - 1))) fun j hj => by
        have h1 : (j : ℝ) ≤ K := by exact_mod_cast hj
        have h2 := hyY (j - 1) (by omega)
        have h3 : (j : ℝ) * Y ≤ K * Y := mul_le_mul_of_nonneg_right h1 hY0.le
        have h4 : (j : ℝ) * (-Y) ≤ j * (y j - y (j - 1)) :=
          mul_le_mul_of_nonneg_left (by linarith [hy0 j]) (Nat.cast_nonneg j)
        linarith
      rwa [binE_const_mul, binE_one, mul_one] at h
    have hb2 : -(K * Y / p₁) ≤ binE K η (fun j => j * (y j - y (j - 1))) / η := by
      have h1 : K * Y / η ≤ K * Y / p₁ := div_le_div_of_nonneg_left (by positivity) hp₁0 (by linarith [hξ.1, hη.1])
      have h2 := div_le_div_of_nonneg_right hb hη0.le
      rw [neg_div] at h2
      linarith
    rw [hη2, le_div_iff₀ (by linarith [hξ.2]), hτ] at hb2
    linarith
  -- the mean of `D` at `ξ`
  have hD : -(K * (K * Y / p₁) * (r - q)) ≤ binE K ξ (fun J => gain d τ J - J * (gain d τ J - gain d τ (J - 1))) := by
    have h := binE_mono (K := K) hξ0.le hξ1 fun j _ => hl j
    rw [binE_const_mul, binE_sub, binE_one] at h
    have hM : 0 ≤ K * Y / p₁ := by positivity
    have h1 : l * (binE K ξ y - 1) ≤ K * (K * Y / p₁ * (r - q)) := by
      have h2 : binE K ξ y - 1 ≤ K * Y / p₁ * (r - q) :=
        hlip.trans (mul_le_mul_of_nonneg_left (by linarith [hξ.1]) hM)
      exact (mul_le_mul_of_nonneg_left h2 hl0).trans
        (mul_le_mul_of_nonneg_right hlK (mul_nonneg hM (by linarith)))
    linarith
  have hD2 : -(K * (K * Y / p₁) / p₁ ^ 2 * (r - q)) ≤
      binE K ξ (fun J => gain d τ J - J * (gain d τ J - gain d τ (J - 1))) / ξ ^ 2 := by
    have hN : 0 ≤ K * (K * Y / p₁) * (r - q) := mul_nonneg (by positivity) (by linarith)
    have h1 : K * (K * Y / p₁) * (r - q) / ξ ^ 2 ≤ K * (K * Y / p₁) * (r - q) / p₁ ^ 2 :=
      div_le_div_of_nonneg_left hN (by positivity) (pow_le_pow_left₀ hp₁0.le (by linarith [hξ.1]) 2)
    have h2 := div_le_div_of_nonneg_right hD (sq_nonneg ξ)
    rw [neg_div] at h2
    have e : K * (K * Y / p₁) / p₁ ^ 2 * (r - q) = K * (K * Y / p₁) * (r - q) / p₁ ^ 2 := by ring
    linarith
  have hrq : 0 < r - q := by linarith
  rw [neg_div, eq_div_iff hrq.ne'] at hξ2
  have h3 := mul_le_mul_of_nonneg_right hD2 hrq.le
  have h4 := div_le_div_of_nonneg_right hFq hq0.le
  rw [hF]
  nlinarith

/-- A lower bound at each rate: the distance is at least the rate times the distance for one full shift. -/
theorem mul_le_elsTV {K : ℕ} (hK : 1 ≤ K) {a p : ℝ} (ha : 0 < a) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    p * (2 * Phi (a / 2) - 1) ≤ elsTV K a p := by
  have h := elsTV_div_antitoneOn hK ha ⟨hp0, hp1⟩ ⟨zero_lt_one, le_rfl⟩ hp1
  simp only [div_one] at h
  rw [elsTV_one hK ha.le, le_div_iff₀ hp0] at h
  linarith

end DPLean
