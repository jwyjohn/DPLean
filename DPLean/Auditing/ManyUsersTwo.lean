import DPLean.Auditing.TwoUsersExact

/-!
# User-level auditing: the exact tail for many users with two canaries

The setting is the one of `DPLean.Auditing.UserLevel`. There are `U` users (the type `Fin U`). Each user has two canaries, each
with a uniform independent secret bit. The mechanism is `ε`-DP (pure DP) for the replacement of both bits of one user
(`UserSecretDP`). The auditor guesses all bits. Write `E = e^ε`, and let `W` be the total number of correct guesses.

`prodTwoTail E U v` is the **product value**: the probability of `v ≤ C₁ + … + C_U` for independent numbers `C_u` with the law
`(1, 2, E) / (3 + E)` on `{0, 1, 2}` (`pairLaw`). `prodTwoTail_eq` is a closed form with binomial coefficients.

## The results

* `manyUsersTwo_tail_le`: for `U + 2 ≤ v` and each `ε`-DP mechanism, the probability of `v ≤ W` is at most the product value.
* `pairMech_tail`: the mechanism `pairMech ε U` has exactly the product value, for all `U` and `v`. It treats the users
  independently (`pairMech_real_singleton`), and it is `ε`-DP (`userSecretDP_pairMech`).
* `manyUsersTwo_tail_isGreatest`: for `U + 2 ≤ v` the product value is the greatest probability.
* `manyUsersTwo_tail_succ_le`, `manyUsersTwo_tail_succ_isGreatest`: the same for `v = U + 1`, if `3 ≤ E` and `3 ≤ U`.
* `twoUserMax_two_four`: for two users and `v = 4` the value agrees with `twoUserMax` of `DPLean.Auditing.TwoUsersExact`.
* `prodTwoTail_lt_twoUserMax_two_three`: for two users and `v = 3` the condition `U + 2 ≤ v` is false, and for `ε > 0` the
  mechanism `pairMech` gives a strictly smaller probability than the maximum over all mechanisms. (The theorem compares this one
  product law with the maximum; it is not a statement about every product of user channels.) For `ε = 0` the two values are equal
  (`prodTwoTail_two_three_zero`).

## The proof

Fix one vector of guesses. Then the likelihood is a weight on the patterns of correct guesses. Divide it by `E` for each user with
two correct guesses. The result `z` does not decrease when a user with two correct guesses gets another pattern (`HighLow`).

*Step 1: domination* (`sum_le_prof`), by induction on the number of users. For a new user there are three "low" patterns: two with
one correct guess and one with no correct guess. A rearrangement gives the two largest values of `z` to the patterns with one
correct guess. Then Chebyshev's inequality for two points replaces the smallest low value and the value for two correct guesses by
their average with the weights `1` and `E`. At the end `z` is replaced by a nonincreasing function (`prof`) of the number `n` of users that do not have exactly
one correct guess. This step replaces the block argument for down-sets of the paper proof.

*Step 2: prefix averages* (`ext_prefix_le`). Given `n`, the event is a tail of a sum of `n` signs. The averages over the pairs
`{n - 1, n}` with `n = d, d + 2, …` and `d = v - U` are nondecreasing (`pair_step`). So each average over `{0, …, m}` is at most
the full average. Abel summation completes the proof.

## Limits

Two canaries for each user only, pure DP only, uniform bits only. The upper bound is only for `U + 2 ≤ v`, and for `v = U + 1` if
`3 ≤ E` and `3 ≤ U`. For smaller `v` the file makes no claim about the exact value, with the exception of `U = 2`, `v = 3`.

## Earlier work

Steinke, Nasr, Jagielski (arXiv 2305.08846): the audit with one training run, and the product optimum for one bit for each user.
Xu and Zhao (arXiv 2511.10226, Lemma 3 and Theorem 1): the structure of the likelihood levels of pure DP. We did not find an
earlier source for this product law with two bits for each user or for its range of exactness.
-/

open MeasureTheory Finset

namespace DPLean

/-! ### Signed counts -/

/-- The sum of `E ^ (number of plus signs) * φ (sum of the signs)` over all vectors of `n` signs. -/
private noncomputable def signSum (E : ℝ) : ℕ → (ℤ → ℝ) → ℝ
  | 0, φ => φ 0
  | n + 1, φ => E * signSum E n (fun x => φ (x + 1)) + signSum E n (fun x => φ (x - 1))

private lemma signSum_mono {E : ℝ} (hE : 0 ≤ E) (n : ℕ) {φ ψ : ℤ → ℝ} (h : ∀ x, φ x ≤ ψ x) :
    signSum E n φ ≤ signSum E n ψ := by
  induction n generalizing φ ψ with
  | zero => exact h 0
  | succ n ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (ih fun x => h _) hE) (ih fun x => h _)

private lemma signSum_add (E : ℝ) (n : ℕ) (φ ψ : ℤ → ℝ) :
    signSum E n (fun x => φ x + ψ x) = signSum E n φ + signSum E n ψ := by
  induction n generalizing φ ψ with
  | zero => rfl
  | succ n ih => simp only [signSum, ih]; ring

private lemma signSum_const (E : ℝ) (n : ℕ) (c : ℝ) : signSum E n (fun _ => c) = (1 + E) ^ n * c := by
  induction n with
  | zero => simp [signSum]
  | succ n ih => simp only [signSum, ih]; ring

/-- Pascal's rule in the form of a sum: one more user, `a` for "exactly one correct", `b` for the two other cases. -/
private lemma sum_pascal (U : ℕ) (a b : ℕ → ℝ) :
    ∑ n ∈ range (U + 2), ((U + 1).choose n : ℝ) * ((((U : ℝ) + 1 - n) * a n + n * b (n - 1)) / (U + 1)) =
      ∑ n ∈ range (U + 1), (U.choose n : ℝ) * (a n + b n) := by
  have hU : (U : ℝ) + 1 ≠ 0 := by positivity
  have h1 : ∑ n ∈ range (U + 2), ((U + 1).choose n : ℝ) * (((U : ℝ) + 1 - n) * a n / (U + 1)) =
      ∑ n ∈ range (U + 1), (U.choose n : ℝ) * a n := by
    rw [sum_range_succ]
    push_cast
    rw [sub_self, zero_mul, zero_div, mul_zero, add_zero]
    refine sum_congr rfl fun n hn => ?_
    have hn : n ≤ U := by have := mem_range.1 hn; omega
    have h := Nat.choose_mul_succ_eq U n
    have h' : (U.choose n : ℝ) * (U + 1) = (U + 1).choose n * ((U : ℝ) + 1 - n) := by
      have := congrArg (Nat.cast (R := ℝ)) h
      push_cast [Nat.cast_sub (show n ≤ U + 1 by omega)] at this
      exact this
    field_simp
    linear_combination (-a n) * h'
  have h2 : ∑ n ∈ range (U + 2), ((U + 1).choose n : ℝ) * ((n : ℝ) * b (n - 1) / (U + 1)) =
      ∑ n ∈ range (U + 1), (U.choose n : ℝ) * b n := by
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_div, mul_zero, add_zero, Nat.add_sub_cancel]
    refine sum_congr rfl fun n _ => ?_
    have h' : ((U : ℝ) + 1) * U.choose n = (U + 1).choose (n + 1) * (n + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq U n
    push_cast
    field_simp
    linear_combination (-b n) * h'
  simp only [add_div, mul_add, sum_add_distrib, h1, h2]

private lemma signSum_eq (E : ℝ) (n : ℕ) (φ : ℤ → ℝ) :
    signSum E n φ = ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (E ^ i * φ (2 * i - n)) := by
  induction n generalizing φ with
  | zero => simp [signSum]
  | succ n ih =>
    have h := sum_pascal n (fun i => E ^ i * φ (2 * i - (n + 1))) fun i => E ^ (i + 1) * φ (2 * (i + 1) - (n + 1))
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [signSum, ih, ih, mul_sum, ← sum_add_distrib]
    symm
    convert h using 1
    · refine sum_congr rfl fun i _ => ?_
      rcases i with _ | i
      · simp only [Nat.cast_zero, sub_zero, zero_mul, add_zero]
        push_cast
        field_simp
      · simp only [Nat.add_sub_cancel]
        push_cast
        field_simp
        ring
    · refine sum_congr rfl fun i _ => ?_
      rw [show (2 * (i : ℤ) - n + 1) = 2 * (i + 1) - (n + 1) by ring,
        show (2 * (i : ℤ) - n - 1) = 2 * i - (n + 1) by ring]
      ring

/-- The weight of the vectors with the sum of signs equal to `j`. -/
private noncomputable def signPt (E : ℝ) (n : ℕ) (j : ℤ) : ℝ := signSum E n fun x => if x = j then 1 else 0

/-- The weight of the vectors with the sum of signs at least `d`. -/
private noncomputable def signTail (E : ℝ) (n : ℕ) (d : ℤ) : ℝ := signSum E n fun x => if d ≤ x then 1 else 0

private lemma signPt_eq (E : ℝ) (n i : ℕ) : signPt E n (2 * i - n) = n.choose i * E ^ i := by
  rw [signPt, signSum_eq, sum_eq_single i]
  · simp
  · intro b _ hb
    rw [ite_eq_right (by omega)]
    simp
  · intro h
    rw [Nat.choose_eq_zero_of_lt (by have := mt mem_range.2 h; omega)]
    simp

private lemma signPt_odd (E : ℝ) (n : ℕ) (i : ℤ) : signPt E n (2 * i - n - 1) = 0 := by
  rw [signPt, signSum_eq]
  refine sum_eq_zero fun b _ => ?_
  rw [ite_eq_right (by omega)]
  simp

private lemma signTail_of_lt (E : ℝ) {n : ℕ} {d : ℤ} (h : (n : ℤ) < d) : signTail E n d = 0 := by
  rw [signTail, signSum_eq]
  refine sum_eq_zero fun b hb => ?_
  have := mem_range.1 hb
  rw [ite_eq_right (by omega)]
  simp

private lemma signTail_nonneg {E : ℝ} (hE : 0 ≤ E) (n : ℕ) (d : ℤ) : 0 ≤ signTail E n d := by
  have h := signSum_mono hE n (φ := fun _ => 0) (ψ := fun x => if d ≤ x then 1 else 0)
    fun x => by split_ifs <;> norm_num
  rwa [signSum_const, mul_zero] at h

private lemma signTail_step (E : ℝ) (n : ℕ) (d : ℤ) :
    signTail E n d = signTail E n (d + 1) + signPt E n d := by
  rw [signTail, signTail, signPt, ← signSum_add]
  congr 1
  funext x
  rcases lt_trichotomy x d with h | h | h
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; norm_num
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; norm_num

/-- One more sign. -/
private lemma signTail_succ (E : ℝ) (n : ℕ) (d : ℤ) :
    signTail E (n + 1) d = (1 + E) * signTail E n d + E * signPt E n (d - 1) - signPt E n d := by
  have h1 := signTail_step E n (d - 1)
  have h2 := signTail_step E n d
  rw [sub_add_cancel] at h1
  have h3 : signTail E (n + 1) d = E * signTail E n (d - 1) + signTail E n (d + 1) := by
    simp only [signTail, signSum, sub_le_iff_le_add, le_sub_iff_add_le]
  rw [h3, h1]
  linear_combination (-1 : ℝ) * h2

/-! ### Averages over the number of users that do not have exactly one correct guess -/

private noncomputable def extW (E : ℝ) (U n : ℕ) : ℝ := U.choose n * 2 ^ (U - n) * (1 + E) ^ n

private noncomputable def extV (E : ℝ) (U : ℕ) (d : ℤ) (n : ℕ) : ℝ :=
  U.choose n * 2 ^ (U - n) * signTail E n d

/-- The polynomial inequality behind the paired averages, `2 ≤ d`. Here `k = U - n - 1` and `m = n + 1 - h`. -/
private lemma bracket_two {n k s h m : ℝ} (hn : 2 ≤ n) (hk : 0 ≤ k) (hs : 2 ≤ s) (hh : n + 2 ≤ 2 * h)
    (hm : 0 < m) (hm2 : 2 * m ≤ n) :
    (2 * n + (k + 2) * s) * (2 * (n + 2) + k * s) * m ≤
      2 * h * s * (2 * (n + 2) + k * s) * m + k * (s - 1) * (n + 1) * (2 * n + (k + 2) * s) := by
  have hks : 0 ≤ k * s := by positivity
  have hQ : 0 ≤ 2 * (n + 2) + k * s := by positivity
  have hP : 0 ≤ 2 * n + (k + 2) * s := by positivity
  have h1 : (n + 2) * s * (2 * (n + 2) + k * s) * m ≤ 2 * h * s * (2 * (n + 2) + k * s) * m := by gcongr
  -- the worst case for `m` is `n / 2`
  have h2 : (2 * n + k * s - n * s) * (2 * (n + 2) + k * s) * m ≤ k * s * (2 * (n + 2) + k * s) * (n / 2) := by
    have e : 2 * n + k * s - n * s ≤ k * s := by nlinarith
    calc _ ≤ k * s * (2 * (n + 2) + k * s) * m := by gcongr
      _ ≤ _ := by gcongr; linarith
  have h3 : k * s * (2 * (n + 2) + k * s) * (n / 2) ≤ k * (s - 1) * (n + 1) * (2 * n + (k + 2) * s) := by
    have e1 : k * (s / 2) * (n + 1) * (2 * n + (k + 2) * s) ≤ k * (s - 1) * (n + 1) * (2 * n + (k + 2) * s) := by
      gcongr; linarith
    have e2 : 0 ≤ k * s * (-2 * n + 2 * (n + 1) * s + k * s) :=
      mul_nonneg hks (by nlinarith)
    nlinarith
  nlinarith

/-- The same for `d = 1`: `2 h = n + 1` and `2 m = n + 1`. -/
private lemma bracket_one {n k s : ℝ} (hn : 1 ≤ n) (hk : 0 ≤ k) (hs : 4 ≤ s) (hnk : 1 ≤ k ∨ 2 ≤ n) :
    (2 * n + (k + 2) * s) * (2 * (n + 2) + k * s) ≤
      (n + 1) * s * (2 * (n + 2) + k * s) + 2 * k * (s - 1) * (2 * n + (k + 2) * s) := by
  have hks : 0 ≤ k * s := by positivity
  have e1 : k * (3 / 2 * s) * (2 * n + (k + 2) * s) ≤ 2 * k * (s - 1) * (2 * n + (k + 2) * s) := by
    have : k * (3 / 2 * s) ≤ 2 * k * (s - 1) := by nlinarith
    gcongr
  have key : 0 ≤ (2 * (n + 2) + k * s) * ((n - 1) * s - 2 * n) + k * s * (n - 4 + 3 * s + k * s / 2) := by
    by_cases h2 : 2 ≤ n
    · have a1 : 0 ≤ (n - 1) * s - 2 * n := by nlinarith
      have a2 : 0 ≤ n - 4 + 3 * s + k * s / 2 := by linarith
      positivity
    · have hk1 : 1 ≤ k := hnk.resolve_right h2
      have a1 : -2 ≤ (n - 1) * s - 2 * n := by nlinarith
      have a2 : 4 ≤ k * s := by nlinarith
      have a3 : 11 ≤ n - 4 + 3 * s + k * s / 2 := by linarith
      have a4 : (2 * (n + 2) + k * s) * (-2) ≤ (2 * (n + 2) + k * s) * ((n - 1) * s - 2 * n) := by gcongr
      nlinarith
  nlinarith

/-- The comparison of two paired averages, after the common factors `x` and `y` of the weights are taken out. -/
private lemma pair_alg {x y b u n k s h m : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) (hn : 0 < n) (hs : 0 < s)
    (hm : 0 < m)
    (H : (2 * n + (k + 2) * s) * (2 * (n + 2) + k * s) * m ≤
      2 * h * s * (2 * (n + 2) + k * s) * m + k * (s - 1) * (n + 1) * (2 * n + (k + 2) * s)) :
    (2 * n * x * (u - h / n * b) + (k + 2) * s * x * u) * (2 * (n + 2) * y + k * s * y) ≤
      (2 * (n + 2) * y * (u - b / s) + k * s * y * (u - b / s + (s - 1) * (n + 1) / (s ^ 2 * m) * b)) *
        (2 * n * x + (k + 2) * s * x) := by
  rw [← sub_nonneg]
  have e : (2 * (n + 2) * y * (u - b / s) + k * s * y * (u - b / s + (s - 1) * (n + 1) / (s ^ 2 * m) * b)) *
        (2 * n * x + (k + 2) * s * x) -
      (2 * n * x * (u - h / n * b) + (k + 2) * s * x * u) * (2 * (n + 2) * y + k * s * y) =
      x * y * b / (s * m) * (2 * h * s * (2 * (n + 2) + k * s) * m + k * (s - 1) * (n + 1) * (2 * n + (k + 2) * s) -
        (2 * n + (k + 2) * s) * (2 * (n + 2) + k * s) * m) := by
    field_simp
    ring
  rw [e]
  exact mul_nonneg (by positivity) (sub_nonneg.2 H)

/-- **The paired averages are nondecreasing** (cross-multiplied form). `n = 2 h - d`. -/
private lemma pair_step {E : ℝ} (hE : 1 ≤ E) {U d n h : ℕ} (hd : 1 ≤ d) (hnh : n + d = 2 * h) (hhn : h ≤ n)
    (hnU : n + 1 ≤ U) (hcase : 2 ≤ d ∨ 3 ≤ E ∧ 3 ≤ U) :
    (extV E U d (n - 1) + extV E U d n) * (extW E U (n + 1) + extW E U (n + 2)) ≤
      (extV E U d (n + 1) + extV E U d (n + 2)) * (extW E U (n - 1) + extW E U n) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g, h = g + 1 := ⟨h - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, U = r + 2 + k := ⟨U - (r + 2), by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, r + 1 = g + m := ⟨r + 1 - g, by omega⟩
  have hm1 : 1 ≤ m := by omega
  set s := 1 + E with hs
  have hs0 : 0 < s := by linarith
  have hE' : E = s - 1 := by rw [hs]; ring
  -- the tails
  have t1 : signTail E (r + 1) d = s * signTail E r d + E * (r.choose g * E ^ g) := by
    have e1 : (d : ℤ) - 1 = 2 * g - r := by omega
    have e2 : (d : ℤ) = 2 * ((g : ℤ) + 1) - r - 1 := by omega
    have z : signPt E r d = 0 := by rw [e2, signPt_odd]
    rw [signTail_succ, e1, signPt_eq, z, sub_zero]
  have t2 : signTail E (r + 2) d = s * signTail E (r + 1) d - (r + 1).choose (g + 1) * E ^ (g + 1) := by
    have e1 : (d : ℤ) = 2 * ((g + 1 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ) := by push_cast; omega
    have e2 : (d : ℤ) - 1 = 2 * ((g : ℤ) + 1) - ((r + 1 : ℕ) : ℤ) - 1 := by push_cast; omega
    rw [show r + 2 = r + 1 + 1 from rfl, signTail_succ, e2, signPt_odd, mul_zero, add_zero]
    nth_rewrite 2 [e1]
    rw [signPt_eq]
  have t3 : signTail E (r + 3) d = s * signTail E (r + 2) d + E * ((r + 2).choose (g + 1) * E ^ (g + 1)) := by
    have e1 : (d : ℤ) - 1 = 2 * ((g + 1 : ℕ) : ℤ) - ((r + 2 : ℕ) : ℤ) := by push_cast; omega
    have e2 : (d : ℤ) = 2 * ((g : ℤ) + 2) - ((r + 2 : ℕ) : ℤ) - 1 := by push_cast; omega
    have z : signPt E (r + 2) d = 0 := by rw [e2, signPt_odd]
    rw [show r + 3 = r + 2 + 1 from rfl, signTail_succ, e1, signPt_eq, z, sub_zero]
  -- the binomial coefficients
  have b1 : ((r : ℝ) + 1) * r.choose g = (r + 1).choose (g + 1) * (g + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq r g
  have b2 : ((r + 1).choose (g + 1) : ℝ) * (r + 2) = (r + 2).choose (g + 1) * m := by
    have h := Nat.choose_mul_succ_eq (r + 1) (g + 1)
    rw [show r + 1 + 1 - (g + 1) = m by omega] at h
    exact_mod_cast h
  have c1 : ((r + 2 + k).choose (r + 1) : ℝ) * (r + 1) = (r + 2 + k).choose r * (k + 2) := by
    have h := Nat.choose_succ_right_eq (r + 2 + k) r
    rw [show r + 2 + k - r = k + 2 by omega] at h
    exact_mod_cast h
  have c2 : ((r + 2 + k).choose (r + 3) : ℝ) * (r + 3) = (r + 2 + k).choose (r + 2) * k := by
    have h := Nat.choose_succ_right_eq (r + 2 + k) (r + 2)
    rw [show r + 2 + k - (r + 2) = k by omega] at h
    exact_mod_cast h
  -- the common factors of the weights
  set n : ℝ := (r : ℝ) + 1 with hn
  have hn0 : 0 < n := by positivity
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  set β : ℝ := (r + 1).choose (g + 1) * E ^ (g + 1) with hβ
  set x : ℝ := (r + 2 + k).choose r * 2 ^ (k + 1) * s ^ r / n with hx
  set y : ℝ := (r + 2 + k).choose (r + 2) * 2 ^ k * s ^ (r + 2) / (2 * (n + 2)) with hy
  set b : ℝ := β / s ^ (r + 1) with hb
  set u : ℝ := signTail E (r + 1) d / s ^ (r + 1) with hu
  have k1 : r + 2 + k - r = k + 2 := by omega
  have k2 : r + 2 + k - (r + 1) = k + 1 := by omega
  have k3 : r + 2 + k - (r + 2) = k := by omega
  have q1 : ((r + 2 + k).choose (r + 1) : ℝ) = (r + 2 + k).choose r * (k + 2) / n := by
    rw [eq_div_iff hn0.ne']; exact c1
  have q2 : ((r + 2 + k).choose (r + 3) : ℝ) * 2 ^ (r + 2 + k - (r + 3)) =
      (r + 2 + k).choose (r + 2) * k * 2 ^ k / (2 * (n + 2)) := by
    rw [eq_div_iff (by positivity)]
    rcases k with _ | k
    · simp
    · rw [show r + 2 + (k + 1) - (r + 3) = k by omega, pow_succ]
      rw [hn]
      linear_combination (2 * 2 ^ k : ℝ) * c2
  have q3 : E * (r.choose g * E ^ g : ℝ) = (g + 1) / n * β := by
    rw [hβ, div_mul_eq_mul_div, eq_div_iff hn0.ne', pow_succ]
    linear_combination (E * E ^ g) * b1
  have q4 : E * ((r + 2).choose (g + 1) * E ^ (g + 1) : ℝ) = (s - 1) * (n + 1) / m * β := by
    rw [hβ, div_mul_eq_mul_div, eq_div_iff hmR.ne', ← hE', hn]
    linear_combination (-(E * E ^ (g + 1))) * b2
  rw [q3] at t1
  rw [q4] at t3
  have w0 : extW E (r + 2 + k) r = 2 * n * x := by
    rw [extW, k1, ← hs, hx]; field_simp; ring
  have w1 : extW E (r + 2 + k) (r + 1) = (k + 2) * s * x := by
    rw [extW, k2, ← hs, hx, q1]; field_simp; ring
  have w2 : extW E (r + 2 + k) (r + 2) = 2 * (n + 2) * y := by
    rw [extW, k3, ← hs, hy]; field_simp
  have w3 : extW E (r + 2 + k) (r + 3) = k * s * y := by
    rw [extW, q2, ← hs, hy]; field_simp; ring
  have hc1 : signTail E (r + 1) d = u * s ^ (r + 1) := by rw [hu]; field_simp
  have hβb : β = b * s ^ (r + 1) := by rw [hb]; field_simp
  have hc0 : signTail E r d = (u - (g + 1) / n * b) * s ^ r := by
    have : s * signTail E r d = s * ((u - (g + 1) / n * b) * s ^ r) := by
      rw [hc1, hβb] at t1
      linear_combination -t1
    exact mul_left_cancel₀ hs0.ne' this
  have hc2 : signTail E (r + 2) d = (u - b / s) * s ^ (r + 2) := by
    rw [t2, hc1, hβb]; field_simp; ring
  have hc3 : signTail E (r + 3) d = (u - b / s + (s - 1) * (n + 1) / (s ^ 2 * m) * b) * s ^ (r + 3) := by
    rw [t3, hc2, hβb]; field_simp; ring
  have v0 : extV E (r + 2 + k) d r = 2 * n * x * (u - (g + 1) / n * b) := by
    rw [← w0, extV, extW, hc0]; ring
  have v1 : extV E (r + 2 + k) d (r + 1) = (k + 2) * s * x * u := by
    rw [← w1, extV, extW, hc1]; ring
  have v2 : extV E (r + 2 + k) d (r + 2) = 2 * (n + 2) * y * (u - b / s) := by
    rw [← w2, extV, extW, hc2]; ring
  have v3 : extV E (r + 2 + k) d (r + 3) =
      k * s * y * (u - b / s + (s - 1) * (n + 1) / (s ^ 2 * m) * b) := by
    rw [← w3, extV, extW, hc3]; ring
  rw [Nat.add_sub_cancel, show r + 1 + 1 = r + 2 from rfl, show r + 1 + 2 = r + 3 from rfl,
    v0, v1, v2, v3, w0, w1, w2, w3]
  have hE0 : 0 ≤ E := by linarith
  refine pair_alg (by positivity) (by positivity) (by positivity) hn0 hs0 hmR ?_
  have hmn : n = g + m := by rw [hn]; exact_mod_cast hm
  have hnd : n + d = 2 * ((g : ℝ) + 1) := by rw [hn]; exact_mod_cast hnh
  rcases Nat.lt_or_ge d 2 with h1 | h1
  · obtain ⟨hE3, hU3⟩ := hcase.resolve_left (by omega)
    have hd1 : (d : ℝ) = 1 := by exact_mod_cast (show d = 1 by omega)
    have hm2 : (n + 1) = 2 * m := by linarith
    have hnk : (1 : ℝ) ≤ k ∨ 2 ≤ n := by
      rcases k with _ | k
      · right; rw [hn]; exact_mod_cast (show 2 ≤ r + 1 by omega)
      · left; push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have key := bracket_one (n := n) (k := k) (s := s) (by rw [hn]; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
      (Nat.cast_nonneg k) (by linarith) hnk
    have h2 := mul_le_mul_of_nonneg_right key hmR.le
    rw [show 2 * ((g : ℝ) + 1) = n + 1 by linarith]
    refine h2.trans_eq ?_
    rw [hm2]
    ring
  · have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast h1
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    exact bracket_two (by linarith) (Nat.cast_nonneg k) (by linarith) (by linarith) hmR (by linarith)

/-- An abstract form: if the paired averages at `d, d + 2, …` are nondecreasing and the second member of each pair is the larger
one, then each prefix average is at most the full average. -/
private lemma prefix_le {W V : ℕ → ℝ} {U d : ℕ} (hd : 1 ≤ d) (hW : ∀ n ≤ U, 0 < W n) (hW0 : ∀ n, U < n → W n = 0)
    (hV0 : ∀ n, U < n → V n = 0) (hVd : ∀ n < d, V n = 0) (hV : ∀ n, 0 ≤ V n)
    (hin : ∀ j, V (d + 2 * j - 1) * W (d + 2 * j) ≤ V (d + 2 * j) * W (d + 2 * j - 1))
    (hstep : ∀ j, d + 2 * j + 1 ≤ U →
      (V (d + 2 * j - 1) + V (d + 2 * j)) * (W (d + 2 * j + 1) + W (d + 2 * j + 2)) ≤
        (V (d + 2 * j + 1) + V (d + 2 * j + 2)) * (W (d + 2 * j - 1) + W (d + 2 * j))) {m : ℕ} (hm : m ≤ U) :
    (∑ i ∈ range (m + 1), V i) * ∑ i ∈ range (U + 1), W i ≤
      (∑ i ∈ range (U + 1), V i) * ∑ i ∈ range (m + 1), W i := by
  have hW' : ∀ n, 0 ≤ W n := fun n => by
    rcases le_or_gt n U with h | h
    · exact (hW n h).le
    · exact (hW0 n h).ge
  let P : ℕ → ℝ := fun n => ∑ i ∈ range (n + 1), V i
  let Q : ℕ → ℝ := fun n => ∑ i ∈ range (n + 1), W i
  have hP : ∀ n, P (n + 1) = P n + V (n + 1) := fun n => sum_range_succ _ _
  have hQ : ∀ n, Q (n + 1) = Q n + W (n + 1) := fun n => sum_range_succ _ _
  have hP0 : ∀ n, 0 ≤ P n := fun n => sum_nonneg fun i _ => hV i
  have hQ0 : ∀ n, 0 < Q n := fun n =>
    sum_pos' (fun i _ => hW' i) ⟨0, mem_range.2 (by omega), hW 0 (Nat.zero_le _)⟩
  have hPU : ∀ n, P (U + n) = P U ∧ Q (U + n) = Q U := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      rw [← add_assoc, hP, hQ, hV0 _ (by omega), hW0 _ (by omega), add_zero, add_zero]
      exact ih
  have key : ∀ j, (∀ m ≤ d + 2 * j, P m * Q (d + 2 * j) ≤ P (d + 2 * j) * Q m) ∧
      (d + 2 * j ≤ U → P (d + 2 * j) * (W (d + 2 * j - 1) + W (d + 2 * j)) ≤
        (V (d + 2 * j - 1) + V (d + 2 * j)) * Q (d + 2 * j)) := by
    intro j
    induction j with
    | zero =>
      have h0 : ∀ m < d, P m = 0 := fun m hm => sum_eq_zero fun i hi => hVd i (by have := mem_range.1 hi; omega)
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      simp only [mul_zero, add_zero, Nat.add_sub_cancel]
      have hPe : P (e + 1) = V (e + 1) := by rw [hP, h0 e (by omega), zero_add]
      refine ⟨fun m hm => ?_, fun _ => ?_⟩
      · rcases Nat.lt_or_ge m (e + 1) with h | h
        · rw [h0 m h, zero_mul]; exact mul_nonneg (hP0 _) (hQ0 _).le
        · rw [show m = e + 1 by omega]
      · rw [hPe, hVd e (by omega), zero_add]
        refine mul_le_mul_of_nonneg_left ?_ (hV _)
        rw [hQ]
        have : W e ≤ Q e := single_le_sum (f := W) (fun i _ => hW' i) (mem_range.2 (by omega))
        linarith
    | succ j ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hin' := hin (j + 1)
      have hst := hstep j
      rw [show d + 2 * (j + 1) = d + 2 * j + 2 by ring] at *
      rw [show d + 2 * j + 2 - 1 = d + 2 * j + 1 by omega] at *
      set n := d + 2 * j with hn
      rcases Nat.lt_or_ge n U with h | h
      · have hw1 := hW (n + 1) h
        have hw2 := hW' (n + 2)
        have hw0 : 0 < W (n - 1) + W n := add_pos (hW _ (by omega)) (hW _ (by omega))
        have hq := hQ0 n
        have ih2 := ih2 (by omega)
        have hst := hst h
        have e1 : P (n + 2) = P n + (V (n + 1) + V (n + 2)) := by rw [hP (n + 1), hP n]; ring
        have e2 : Q (n + 2) = Q n + (W (n + 1) + W (n + 2)) := by rw [hQ (n + 1), hQ n]; ring
        have a1 : P n * (W (n + 1) + W (n + 2)) ≤ (V (n + 1) + V (n + 2)) * Q n := by
          refine le_of_mul_le_mul_right ?_ hw0
          calc _ = P n * (W (n - 1) + W n) * (W (n + 1) + W (n + 2)) := by ring
            _ ≤ (V (n - 1) + V n) * Q n * (W (n + 1) + W (n + 2)) := by gcongr
            _ = (V (n - 1) + V n) * (W (n + 1) + W (n + 2)) * Q n := by ring
            _ ≤ (V (n + 1) + V (n + 2)) * (W (n - 1) + W n) * Q n := by gcongr
            _ = _ := by ring
        have a2 : P n * W (n + 2) ≤ V (n + 2) * Q n := by
          refine le_of_mul_le_mul_right ?_ (show 0 < W (n + 1) + W (n + 2) by linarith)
          calc _ = P n * (W (n + 1) + W (n + 2)) * W (n + 2) := by ring
            _ ≤ (V (n + 1) + V (n + 2)) * Q n * W (n + 2) := by gcongr
            _ = (V (n + 1) * W (n + 2) + V (n + 2) * W (n + 2)) * Q n := by ring
            _ ≤ (V (n + 2) * W (n + 1) + V (n + 2) * W (n + 2)) * Q n := by gcongr
            _ = _ := by ring
        refine ⟨fun m hm => ?_, fun _ => ?_⟩
        · rcases Nat.lt_or_ge n m with hm1 | hm1
          · rcases Nat.lt_or_ge (n + 1) m with hm2 | hm2
            · rw [show m = n + 2 by omega]
            · rw [show m = n + 1 by omega, hP (n + 1), hQ (n + 1), hP n, hQ n]
              linarith
          · refine le_of_mul_le_mul_right ?_ hq
            have h3 := ih1 m hm1
            have h4 : P n * Q (n + 2) ≤ P (n + 2) * Q n := by rw [e1, e2]; linarith
            calc _ = P m * Q n * Q (n + 2) := by ring
              _ ≤ P n * Q m * Q (n + 2) := mul_le_mul_of_nonneg_right h3 (hQ0 _).le
              _ = P n * Q (n + 2) * Q m := by ring
              _ ≤ P (n + 2) * Q n * Q m := mul_le_mul_of_nonneg_right h4 (hQ0 _).le
              _ = _ := by ring
        · rw [e1, e2]
          linarith
      · refine ⟨fun m hm => ?_, fun h' => by omega⟩
        have hc : ∀ i, U ≤ i → P i = P U ∧ Q i = Q U := fun i hi => by
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
          exact hPU t
        rcases Nat.lt_or_ge n m with hm1 | hm1
        · rw [(hc m (by omega)).1, (hc m (by omega)).2, (hc (n + 2) (by omega)).1, (hc (n + 2) (by omega)).2]
        · have := ih1 m hm1
          rwa [(hc n h).1, (hc n h).2, ← (hc (n + 2) (by omega)).1, ← (hc (n + 2) (by omega)).2] at this
  have h1 := (key U).1 m (by omega)
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show U ≤ d + 2 * U by omega)
  rw [ht, (hPU t).1, (hPU t).2] at h1
  exact h1

/-- **The prefix inequality.** The probability of the event given "at most `m` users do not have exactly one correct guess" is at
most the probability of the event. -/
private lemma ext_prefix_le {E : ℝ} (hE : 1 ≤ E) {U d : ℕ} (hcase : 2 ≤ d ∨ 1 ≤ d ∧ 3 ≤ E ∧ 3 ≤ U) {m : ℕ}
    (hm : m ≤ U) :
    (∑ i ∈ range (m + 1), extV E U d i) * ∑ i ∈ range (U + 1), extW E U i ≤
      (∑ i ∈ range (U + 1), extV E U d i) * ∑ i ∈ range (m + 1), extW E U i := by
  have hE0 : 0 ≤ E := by linarith
  have hd : 1 ≤ d := by omega
  refine prefix_le hd (fun n hn => ?_) (fun n hn => ?_) (fun n hn => ?_) (fun n hn => ?_) (fun n => ?_)
    (fun j => ?_) (fun j hj => ?_) hm
  · have : 0 < U.choose n := Nat.choose_pos hn
    unfold extW
    positivity
  · simp [extW, Nat.choose_eq_zero_of_lt hn]
  · simp [extV, Nat.choose_eq_zero_of_lt hn]
  · rw [extV, signTail_of_lt E (by exact_mod_cast hn), mul_zero]
  · exact mul_nonneg (by positivity) (signTail_nonneg hE0 _ _)
  · obtain ⟨r, hr⟩ : ∃ r, d + 2 * j = r + 1 := ⟨d + 2 * j - 1, by omega⟩
    rw [hr, Nat.add_sub_cancel]
    have z : signPt E r d = 0 := by
      rw [show (d : ℤ) = 2 * ((r : ℤ) + 1 - j) - r - 1 by omega, signPt_odd]
    have p : 0 ≤ signPt E r (d - 1) := by
      rw [show (d : ℤ) - 1 = 2 * ((r - j : ℕ) : ℤ) - r by omega, signPt_eq]
      positivity
    have h := signTail_succ E r d
    have h1 : (1 + E) * signTail E r d ≤ signTail E (r + 1) d := by
      rw [h, z]; nlinarith
    calc _ = (U.choose r * 2 ^ (U - r) * (U.choose (r + 1) * 2 ^ (U - (r + 1))) * (1 + E) ^ r : ℝ) *
          ((1 + E) * signTail E r d) := by unfold extV extW; ring
      _ ≤ (U.choose r * 2 ^ (U - r) * (U.choose (r + 1) * 2 ^ (U - (r + 1))) * (1 + E) ^ r : ℝ) *
          signTail E (r + 1) d := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by unfold extV extW; ring
  · exact pair_step hE (h := d + j) hd (by omega) (by omega) hj (hcase.imp_right And.right)

/-- Abel summation: prefix sums `≤ 0` and a nonincreasing weight `≥ 0`. -/
private lemma abel_nonpos {f ζ : ℕ → ℝ} {U : ℕ} (hf : ∀ m ≤ U, ∑ i ∈ range (m + 1), f i ≤ 0)
    (hζ : ∀ n < U, ζ (n + 1) ≤ ζ n) (h0 : 0 ≤ ζ U) : ∑ i ∈ range (U + 1), f i * ζ i ≤ 0 := by
  have key : ∀ m ≤ U, ∑ i ∈ range (m + 1), f i * ζ i ≤ (∑ i ∈ range (m + 1), f i) * ζ m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [sum_range_succ, sum_range_succ _ (m + 1), add_mul]
      have h1 := ih (by omega)
      have h2 := mul_le_mul_of_nonpos_left (hζ m (by omega)) (hf m (by omega))
      linarith
  exact (key U le_rfl).trans (mul_nonpos_of_nonpos_of_nonneg (hf U le_rfl) h0)

/-! ### Sums over vectors of patterns -/

private lemma sum_cons {τ : Type*} [Fintype τ] {U : ℕ} (f : (Fin (U + 1) → τ) → ℝ) :
    ∑ p, f p = ∑ a : τ, ∑ p : Fin U → τ, f (Fin.cons a p) := by
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (U + 1) => τ) f, Fintype.sum_prod_type]
  rfl

/-- Independent users with the weights `E, 2, 1` for the scores `1, 0, -1`. -/
private lemma sum_iid {τ : Type*} [Fintype τ] {E : ℝ} {wt : τ → ℝ} {sc : τ → ℤ}
    (h : ∀ φ : ℤ → ℝ, ∑ a, wt a * φ (sc a) = E * φ 1 + 2 * φ 0 + φ (-1)) (U : ℕ) (φ : ℤ → ℝ) :
    ∑ p : Fin U → τ, (∏ u, wt (p u)) * φ (∑ u, sc (p u)) =
      ∑ n ∈ range (U + 1), (U.choose n : ℝ) * (2 ^ (U - n) * signSum E n φ) := by
  induction U generalizing φ with
  | zero => simp [signSum]
  | succ U ih =>
    rw [sum_cons]
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc, ← mul_sum]
    have h1 : ∀ a, ∑ p : Fin U → τ, (∏ u, wt (p u)) * φ (sc a + ∑ u, sc (p u)) =
        ∑ n ∈ range (U + 1), (U.choose n : ℝ) * (2 ^ (U - n) * signSum E n fun x => φ (sc a + x)) :=
      fun a => ih fun x => φ (sc a + x)
    simp only [h1]
    rw [h fun j => ∑ n ∈ range (U + 1), (U.choose n : ℝ) * (2 ^ (U - n) * signSum E n fun x => φ (j + x))]
    have hp := sum_pascal U (fun n => 2 ^ (U + 1 - n) * signSum E n φ) fun n => 2 ^ (U - n) * signSum E (n + 1) φ
    symm
    convert hp using 1
    · refine sum_congr rfl fun n _ => ?_
      rcases n with _ | n
      · have : (U : ℝ) + 1 ≠ 0 := by positivity
        simp only [Nat.cast_zero, sub_zero, zero_mul, add_zero]
        field_simp
      · have : (U : ℝ) + 1 ≠ 0 := by positivity
        simp only [Nat.add_sub_cancel, Nat.add_sub_add_right]
        field_simp
        ring
    · rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun n hn => ?_
      have hn : U + 1 - n = U - n + 1 := by have := mem_range.1 hn; omega
      simp only [signSum, hn, pow_succ, zero_add, add_comm (1 : ℤ), sub_eq_add_neg, add_comm (-1 : ℤ)]
      ring

/-- The pattern of a user with two correct guesses has the weight `E`, the three other patterns have the weight `1`. -/
private noncomputable def patW (E : ℝ) (a : Fin 2 → Bool) : ℝ := if a = ![true, true] then E else 1

/-- The number of correct guesses minus one. -/
private def patS (a : Fin 2 → Bool) : ℤ := (#(univ.filter fun i => a i = true) : ℤ) - 1

private lemma sum_pat (f : (Fin 2 → Bool) → ℝ) :
    ∑ a, f a = f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false] := by
  have h : (univ : Finset (Fin 2 → Bool)) =
      {![true, true], ![true, false], ![false, true], ![false, false]} := by decide
  rw [h, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

private lemma patS_tt : patS ![true, true] = 1 := by decide
private lemma patS_tf : patS ![true, false] = 0 := by decide
private lemma patS_ft : patS ![false, true] = 0 := by decide
private lemma patS_ff : patS ![false, false] = -1 := by decide
private lemma patW_tt (E : ℝ) : patW E ![true, true] = E := by simp [patW]
private lemma patW_tf (E : ℝ) : patW E ![true, false] = 1 := by
  rw [patW, ite_eq_right (by decide)]
private lemma patW_ft (E : ℝ) : patW E ![false, true] = 1 := by
  rw [patW, ite_eq_right (by decide)]
private lemma patW_ff (E : ℝ) : patW E ![false, false] = 1 := by
  rw [patW, ite_eq_right (by decide)]

private lemma sum_patW (E : ℝ) (φ : ℤ → ℝ) : ∑ a, patW E a * φ (patS a) = E * φ 1 + 2 * φ 0 + φ (-1) := by
  rw [sum_pat, patW_tt, patW_tf, patW_ft, patW_ff, patS_tt, patS_tf, patS_ft, patS_ff]
  ring

/-! ### The profile: only the number of users with exactly one correct guess matters -/

private noncomputable def low3 (x y w : ℝ) : ℝ := min x (min y w)

/-- The mean of the two largest numbers. -/
private noncomputable def top2 (x y w : ℝ) : ℝ := (x + y + w - low3 x y w) / 2

private lemma low3_mono {x y w x' y' w' : ℝ} (h1 : x ≤ x') (h2 : y ≤ y') (h3 : w ≤ w') :
    low3 x y w ≤ low3 x' y' w' := min_le_min h1 (min_le_min h2 h3)

private lemma top2_mono {x y w x' y' w' : ℝ} (h1 : x ≤ x') (h2 : y ≤ y') (h3 : w ≤ w') :
    top2 x y w ≤ top2 x' y' w' := by
  unfold top2 low3
  rcases min_cases x (min y w) with h | h <;> rcases min_cases y w with h' | h' <;>
    linarith [min_le_left x' (min y' w'), (min_le_right x' (min y' w')).trans (min_le_left y' w'),
      (min_le_right x' (min y' w')).trans (min_le_right y' w')]

private lemma low3_le_top2 (x y w : ℝ) : low3 x y w ≤ top2 x y w := by
  unfold top2 low3
  linarith [min_le_left x (min y w), (min_le_right x (min y w)).trans (min_le_left y w),
    (min_le_right x (min y w)).trans (min_le_right y w)]

/-- The profile of a weight `z` on the patterns of `U` users: a weight for the number `n` of users that do not have exactly one
correct guess. For each new user the two largest of the three "low" values go to "exactly one correct guess". The smallest one is
averaged with the value for two correct guesses. -/
private noncomputable def prof (E : ℝ) : (U : ℕ) → ((Fin U → Fin 2 → Bool) → ℝ) → ℕ → ℝ
  | 0, z, _ => z fun i => i.elim0
  | U + 1, z, n =>
    (((U : ℝ) + 1 - n) * top2 (prof E U (fun p => z (Fin.cons ![true, false] p)) n)
        (prof E U (fun p => z (Fin.cons ![false, true] p)) n) (prof E U (fun p => z (Fin.cons ![false, false] p)) n) +
      n * ((E * prof E U (fun p => z (Fin.cons ![true, true] p)) (n - 1) +
        low3 (prof E U (fun p => z (Fin.cons ![true, false] p)) (n - 1))
          (prof E U (fun p => z (Fin.cons ![false, true] p)) (n - 1))
          (prof E U (fun p => z (Fin.cons ![false, false] p)) (n - 1))) / (1 + E))) / (U + 1)

private lemma prof_mono {E : ℝ} (hE : 0 ≤ E) {U n : ℕ} (hn : n ≤ U) {z z' : (Fin U → Fin 2 → Bool) → ℝ}
    (h : ∀ p, z p ≤ z' p) : prof E U z n ≤ prof E U z' n := by
  induction U generalizing n with
  | zero => exact h _
  | succ U ih =>
    have hc : (0 : ℝ) ≤ (U : ℝ) + 1 - n := by
      have : (n : ℝ) ≤ U + 1 := by exact_mod_cast hn
      linarith
    have t1 : ((U : ℝ) + 1 - n) * top2 (prof E U (fun p => z (Fin.cons ![true, false] p)) n)
        (prof E U (fun p => z (Fin.cons ![false, true] p)) n) (prof E U (fun p => z (Fin.cons ![false, false] p)) n) ≤
        ((U : ℝ) + 1 - n) * top2 (prof E U (fun p => z' (Fin.cons ![true, false] p)) n)
        (prof E U (fun p => z' (Fin.cons ![false, true] p)) n) (prof E U (fun p => z' (Fin.cons ![false, false] p)) n) := by
      rcases Nat.lt_or_ge U n with h1 | h1
      · have : (n : ℝ) = U + 1 := by exact_mod_cast (show n = U + 1 by omega)
        rw [this, sub_self, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (top2_mono (ih h1 fun p => h _) (ih h1 fun p => h _) (ih h1 fun p => h _)) hc
    have h2 : n - 1 ≤ U := by omega
    have t2 := low3_mono (ih h2 fun p => h (Fin.cons ![true, false] p)) (ih h2 fun p => h (Fin.cons ![false, true] p))
      (ih h2 fun p => h (Fin.cons ![false, false] p))
    have t3 := ih h2 fun p => h (Fin.cons ![true, true] p)
    unfold prof
    gcongr

private lemma prof_zero (E : ℝ) (U n : ℕ) : prof E U (fun _ => 0) n = 0 := by
  induction U generalizing n with
  | zero => rfl
  | succ U ih => simp [prof, ih, top2, low3]

private lemma prof_nonneg {E : ℝ} (hE : 0 ≤ E) {U n : ℕ} (hn : n ≤ U) {z : (Fin U → Fin 2 → Bool) → ℝ}
    (h : ∀ p, 0 ≤ z p) : 0 ≤ prof E U z n := by
  have := prof_mono hE hn (z := fun _ => 0) h
  rwa [prof_zero] at this

/-- The weight does not decrease when a user with two correct guesses gets another pattern. -/
private def HighLow {U : ℕ} (z : (Fin U → Fin 2 → Bool) → ℝ) : Prop :=
  ∀ p u a, p u = ![true, true] → z p ≤ z (Function.update p u a)

private lemma HighLow.cons {U : ℕ} {z : (Fin (U + 1) → Fin 2 → Bool) → ℝ} (h : HighLow z) (a : Fin 2 → Bool) :
    HighLow fun p => z (Fin.cons a p) := by
  intro p u b hu
  have := h (Fin.cons a p) u.succ b (by rwa [Fin.cons_succ])
  rwa [← Fin.cons_update] at this

private lemma HighLow.zero {U : ℕ} {z : (Fin (U + 1) → Fin 2 → Bool) → ℝ} (h : HighLow z) (a : Fin 2 → Bool)
    (p : Fin U → Fin 2 → Bool) : z (Fin.cons ![true, true] p) ≤ z (Fin.cons a p) := by
  have := h (Fin.cons ![true, true] p) 0 a (by rw [Fin.cons_zero])
  rwa [Fin.update_cons_zero] at this

/-- The profile is nonincreasing. -/
private lemma prof_anti {E : ℝ} (hE : 0 ≤ E) {U n : ℕ} (hn : n < U) {z : (Fin U → Fin 2 → Bool) → ℝ}
    (h : HighLow z) : prof E U z (n + 1) ≤ prof E U z n := by
  induction U generalizing n with
  | zero => omega
  | succ U ih =>
    have hnU : n ≤ U := by omega
    have hc : (0 : ℝ) ≤ (U : ℝ) - n := by
      have : (n : ℝ) ≤ U := by exact_mod_cast hnU
      linarith
    have hE1 : 0 < 1 + E := by linarith
    -- the averaged value is at most the value for "exactly one correct"
    have a1 : (E * prof E U (fun p => z (Fin.cons ![true, true] p)) n +
        low3 (prof E U (fun p => z (Fin.cons ![true, false] p)) n) (prof E U (fun p => z (Fin.cons ![false, true] p)) n)
          (prof E U (fun p => z (Fin.cons ![false, false] p)) n)) / (1 + E) ≤
        top2 (prof E U (fun p => z (Fin.cons ![true, false] p)) n) (prof E U (fun p => z (Fin.cons ![false, true] p)) n)
          (prof E U (fun p => z (Fin.cons ![false, false] p)) n) := by
      refine le_trans ?_ (low3_le_top2 _ _ _)
      rw [div_le_iff₀ hE1]
      have : prof E U (fun p => z (Fin.cons ![true, true] p)) n ≤
          low3 (prof E U (fun p => z (Fin.cons ![true, false] p)) n) (prof E U (fun p => z (Fin.cons ![false, true] p)) n)
            (prof E U (fun p => z (Fin.cons ![false, false] p)) n) :=
        le_min (prof_mono hE hnU (h.zero _)) (le_min (prof_mono hE hnU (h.zero _)) (prof_mono hE hnU (h.zero _)))
      nlinarith
    have a2 : ((U : ℝ) - n) * top2 (prof E U (fun p => z (Fin.cons ![true, false] p)) (n + 1))
        (prof E U (fun p => z (Fin.cons ![false, true] p)) (n + 1))
        (prof E U (fun p => z (Fin.cons ![false, false] p)) (n + 1)) ≤
        ((U : ℝ) - n) * top2 (prof E U (fun p => z (Fin.cons ![true, false] p)) n)
          (prof E U (fun p => z (Fin.cons ![false, true] p)) n) (prof E U (fun p => z (Fin.cons ![false, false] p)) n) := by
      rcases hnU.eq_or_lt with h1 | h1
      · rw [h1, sub_self, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (top2_mono (ih h1 (h.cons _)) (ih h1 (h.cons _)) (ih h1 (h.cons _))) hc
    have a3 : (n : ℝ) * ((E * prof E U (fun p => z (Fin.cons ![true, true] p)) n +
        low3 (prof E U (fun p => z (Fin.cons ![true, false] p)) n) (prof E U (fun p => z (Fin.cons ![false, true] p)) n)
          (prof E U (fun p => z (Fin.cons ![false, false] p)) n)) / (1 + E)) ≤
        n * ((E * prof E U (fun p => z (Fin.cons ![true, true] p)) (n - 1) +
        low3 (prof E U (fun p => z (Fin.cons ![true, false] p)) (n - 1))
          (prof E U (fun p => z (Fin.cons ![false, true] p)) (n - 1))
          (prof E U (fun p => z (Fin.cons ![false, false] p)) (n - 1))) / (1 + E)) := by
      rcases n with _ | n
      · simp
      · have hn' : n < U := by omega
        rw [Nat.add_sub_cancel]
        have b1 := ih hn' (h.cons ![true, true])
        have b2 := low3_mono (ih hn' (h.cons ![true, false])) (ih hn' (h.cons ![false, true]))
          (ih hn' (h.cons ![false, false]))
        gcongr
    unfold prof
    rw [Nat.add_sub_cancel]
    push_cast
    gcongr ?_ / _
    linarith

/-- **The domination.** For each nondecreasing `φ`, the profile gives an upper bound. -/
private lemma sum_le_prof {E : ℝ} (hE : 0 ≤ E) {U : ℕ} {z : (Fin U → Fin 2 → Bool) → ℝ} (h : HighLow z)
    {φ : ℤ → ℝ} (hφ : Monotone φ) :
    ∑ p, (∏ u, patW E (p u)) * φ (∑ u, patS (p u)) * z p ≤
      ∑ n ∈ range (U + 1), (U.choose n : ℝ) * (2 ^ (U - n) * signSum E n φ * prof E U z n) := by
  induction U generalizing φ with
  | zero =>
    simp only [univ_unique, sum_singleton, univ_eq_empty, prod_empty, sum_empty, zero_add, range_one,
      Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, signSum, prof]
    refine le_of_eq ?_
    congr 2
  | succ U ih =>
    have hE1 : 0 < 1 + E := by linarith
    have hs : ∀ j : ℤ, Monotone fun x => φ (j + x) := fun j x y hxy => hφ (by omega)
    have hp := sum_pascal U (fun n => 2 ^ (U + 1 - n) * signSum E n φ *
        top2 (prof E U (fun p => z (Fin.cons ![true, false] p)) n) (prof E U (fun p => z (Fin.cons ![false, true] p)) n)
          (prof E U (fun p => z (Fin.cons ![false, false] p)) n))
      fun n => 2 ^ (U - n) * signSum E (n + 1) φ * ((E * prof E U (fun p => z (Fin.cons ![true, true] p)) n +
        low3 (prof E U (fun p => z (Fin.cons ![true, false] p)) n) (prof E U (fun p => z (Fin.cons ![false, true] p)) n)
          (prof E U (fun p => z (Fin.cons ![false, false] p)) n)) / (1 + E))
    refine le_of_le_of_eq ?_ (hp.symm.trans (sum_congr rfl fun n _ => ?_))
    swap
    · congr 1
      rcases n with _ | n
      · simp only [prof, Nat.cast_zero, sub_zero, zero_mul, add_zero]
        ring
      · simp only [prof, Nat.add_sub_cancel, Nat.add_sub_add_right]
        ring
    rw [sum_cons, sum_pat]
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, patW_tt, patW_tf, patW_ft,
      patW_ff, patS_tt, patS_tf, patS_ft, patS_ff, mul_assoc, ← mul_sum, one_mul]
    have i1 := mul_le_mul_of_nonneg_left (ih (h.cons ![true, true]) (hs 1)) hE
    have i2 := ih (h.cons ![true, false]) (hs 0)
    have i3 := ih (h.cons ![false, true]) (hs 0)
    have i4 := ih (h.cons ![false, false]) (hs (-1))
    simp only [mul_assoc] at i1 i2 i3 i4
    refine (add_le_add (add_le_add (add_le_add i1 i2) i3) i4).trans ?_
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun n hn => ?_
    have hnU : n ≤ U := by have := mem_range.1 hn; omega
    rw [show U + 1 - n = U - n + 1 by omega]
    have e1 : signSum E (n + 1) φ = E * signSum E n (fun x => φ (1 + x)) + signSum E n fun x => φ (-1 + x) := by
      simp only [signSum, add_comm (1 : ℤ), sub_eq_add_neg, add_comm (-1 : ℤ)]
    have m1 : signSum E n φ ≤ signSum E n fun x => φ (1 + x) := signSum_mono hE n fun x => hφ (by omega)
    have m2 : (signSum E n fun x => φ (-1 + x)) ≤ signSum E n φ := signSum_mono hE n fun x => hφ (by omega)
    have l1 : prof E U (fun p => z (Fin.cons ![true, true] p)) n ≤
          low3 (prof E U (fun p => z (Fin.cons ![true, false] p)) n) (prof E U (fun p => z (Fin.cons ![false, true] p)) n)
            (prof E U (fun p => z (Fin.cons ![false, false] p)) n) :=
        le_min (prof_mono hE hnU (h.zero _)) (le_min (prof_mono hE hnU (h.zero _)) (prof_mono hE hnU (h.zero _)))
    have l2 : low3 (prof E U (fun p => z (Fin.cons ![true, false] p)) n)
        (prof E U (fun p => z (Fin.cons ![false, true] p)) n) (prof E U (fun p => z (Fin.cons ![false, false] p)) n) ≤
        prof E U (fun p => z (Fin.cons ![false, false] p)) n := (min_le_right _ _).trans (min_le_right _ _)
    rw [e1, top2]
    simp only [zero_add]
    generalize prof E U (fun p => z (Fin.cons ![true, true] p)) n = H at *
    generalize prof E U (fun p => z (Fin.cons ![true, false] p)) n = A at *
    generalize prof E U (fun p => z (Fin.cons ![false, true] p)) n = B at *
    generalize prof E U (fun p => z (Fin.cons ![false, false] p)) n = C at *
    generalize low3 A B C = m at *
    generalize signSum E n (fun x => φ (1 + x)) = X at *
    generalize signSum E n (fun x => φ (-1 + x)) = Z at *
    generalize signSum E n (fun x => φ x) = Y at *
    -- the inequality for one user: a rearrangement and Chebyshev's inequality for two points
    have k1 : E * (X * H) + Z * m ≤ (E * X + Z) * ((E * H + m) / (1 + E)) := by
      rw [← mul_div_assoc, le_div_iff₀ hE1]
      nlinarith [mul_nonneg hE (mul_nonneg (sub_nonneg.2 (m2.trans m1)) (sub_nonneg.2 l1))]
    have k2 : Y * A + Y * B + Z * C ≤ Y * (A + B + C - m) + Z * m := by
      nlinarith [mul_nonneg (sub_nonneg.2 m2) (sub_nonneg.2 l2)]
    have k3 : E * (X * H) + Y * A + Y * B + Z * C ≤
        2 * (Y * ((A + B + C - m) / 2)) + (E * X + Z) * ((E * H + m) / (1 + E)) := by linarith
    have hc : (0 : ℝ) ≤ U.choose n * 2 ^ (U - n) := by positivity
    have k4 := mul_le_mul_of_nonneg_left k3 hc
    rw [pow_succ]
    linarith

/-! ### The product value -/

/-- The law `(1, 2, E) / (3 + E)` of the number of correct guesses for one user. -/
noncomputable def pairLaw (E : ℝ) (c : Fin 3) : ℝ := (![1, 2, E] : Fin 3 → ℝ) c / (3 + E)

/-- **The product value**: the probability of `v ≤ C₁ + … + C_U` for independent numbers `C_u` with the law `pairLaw E`. -/
noncomputable def prodTwoTail (E : ℝ) (U v : ℕ) : ℝ :=
  ∑ c : Fin U → Fin 3, if v ≤ ∑ u, (c u : ℕ) then ∏ u, pairLaw E (c u) else 0

theorem pairLaw_nonneg {E : ℝ} (hE : 0 ≤ E) (c : Fin 3) : 0 ≤ pairLaw E c := by
  unfold pairLaw
  fin_cases c <;> simp <;> positivity

theorem pairLaw_sum {E : ℝ} (hE : 0 ≤ E) : ∑ c, pairLaw E c = 1 := by
  have : 3 + E ≠ 0 := by positivity
  simp only [pairLaw, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

private lemma sum_pairW (E : ℝ) (φ : ℤ → ℝ) :
    ∑ c : Fin 3, (![1, 2, E] : Fin 3 → ℝ) c * φ (((c : ℕ) : ℤ) - 1) = E * φ 1 + 2 * φ 0 + φ (-1) := by
  rw [Fin.sum_univ_three]
  simp
  ring

/-- The event `v ≤ ∑ c` in terms of the scores `c - 1`. -/
private lemma event_iff {U : ℕ} (v : ℕ) (c : Fin U → ℕ) :
    v ≤ ∑ u, c u ↔ (v : ℤ) - U ≤ ∑ u, ((c u : ℤ) - 1) := by
  rw [sum_sub_distrib, ← Nat.cast_sum]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  omega

private lemma prodTwoTail_eq_signTail (E : ℝ) (U v : ℕ) :
    prodTwoTail E U v = (∑ n ∈ range (U + 1), (U.choose n : ℝ) * (2 ^ (U - n) * signTail E n ((v : ℤ) - U))) /
      (3 + E) ^ U := by
  unfold signTail
  rw [← sum_iid (sum_pairW E), prodTwoTail, sum_div]
  refine sum_congr rfl fun c _ => ?_
  simp only [event_iff v fun u => (c u : ℕ), pairLaw, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  split_ifs <;> simp

/-- **The closed form.** `n` is the number of users that do not have exactly one correct guess, and `i` of them have two. -/
theorem prodTwoTail_eq (E : ℝ) (U v : ℕ) :
    prodTwoTail E U v = (∑ n ∈ range (U + 1), ∑ i ∈ range (n + 1),
      if v + n ≤ U + 2 * i then (U.choose n : ℝ) * n.choose i * 2 ^ (U - n) * E ^ i else 0) / (3 + E) ^ U := by
  rw [prodTwoTail_eq_signTail]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [signTail, signSum_eq, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have : (v : ℤ) - U ≤ 2 * i - n ↔ v + n ≤ U + 2 * i := by omega
  simp only [this]
  split_ifs <;> ring

/-- Two users, all four guesses correct. -/
theorem prodTwoTail_two_four (E : ℝ) : prodTwoTail E 2 4 = E ^ 2 / (3 + E) ^ 2 := by
  rw [prodTwoTail_eq]
  simp [sum_range_succ]

/-- Two users, at least three correct guesses. -/
theorem prodTwoTail_two_three (E : ℝ) : prodTwoTail E 2 3 = (E ^ 2 + 4 * E) / (3 + E) ^ 2 := by
  rw [prodTwoTail_eq]
  simp [sum_range_succ]
  ring

/-- Three users, at least five correct guesses. -/
theorem prodTwoTail_three_five (E : ℝ) : prodTwoTail E 3 5 = (E ^ 3 + 6 * E ^ 2) / (3 + E) ^ 3 := by
  rw [prodTwoTail_eq]
  simp [sum_range_succ]
  ring

private lemma sum_extW {E : ℝ} (U : ℕ) : ∑ n ∈ range (U + 1), extW E U n = (3 + E) ^ U := by
  rw [show 3 + E = (1 + E) + 2 by ring, add_pow]
  exact sum_congr rfl fun n _ => by unfold extW; ring

/-! ### The upper bound -/

/-- **The linear inequality** for one vector of guesses. -/
private lemma many_linear {E : ℝ} (hE : 1 ≤ E) {U v d : ℕ} (hv : v = U + d) (hcase : 2 ≤ d ∨ 1 ≤ d ∧ 3 ≤ E ∧ 3 ≤ U)
    {x : (Fin U → Fin 2 → Bool) → ℝ} (hx0 : ∀ p, 0 ≤ x p) (hx : ∀ p u a, x p ≤ E * x (Function.update p u a)) :
    ∑ p, x p * ((if (d : ℤ) ≤ ∑ u, patS (p u) then 1 else 0) - prodTwoTail E U v) ≤ 0 := by
  have hE0 : 0 < E := by linarith
  have hW : ∀ a, 0 < patW E a := fun a => by unfold patW; split_ifs <;> linarith
  have hW1 : ∀ a, patW E a ≤ E := fun a => by unfold patW; split_ifs <;> linarith
  have hN : 0 < (3 + E) ^ U := by positivity
  set l := prodTwoTail E U v with hl
  have hl' : l * (3 + E) ^ U = ∑ n ∈ range (U + 1), extV E U d n := by
    rw [hl, prodTwoTail_eq_signTail, div_mul_cancel₀ _ hN.ne', show (v : ℤ) - U = d by omega]
    exact sum_congr rfl fun n _ => by unfold extV; ring
  let z : (Fin U → Fin 2 → Bool) → ℝ := fun p => x p / ∏ u, patW E (p u)
  have hP : ∀ p : Fin U → Fin 2 → Bool, 0 < ∏ u, patW E (p u) := fun p => prod_pos fun u _ => hW _
  have hz0 : ∀ p, 0 ≤ z p := fun p => div_nonneg (hx0 p) (hP p).le
  have hz : HighLow z := by
    intro p u a hu
    simp only [z]
    rw [div_le_div_iff₀ (hP _) (hP _), ← mul_prod_erase univ _ (mem_univ u),
      ← mul_prod_erase univ (fun u => patW E (p u)) (mem_univ u), Function.update_self, hu, patW_tt]
    have e : ∏ w ∈ univ.erase u, patW E (Function.update p u a w) = ∏ w ∈ univ.erase u, patW E (p w) :=
      prod_congr rfl fun w hw => by rw [Function.update_of_ne (ne_of_mem_erase hw)]
    rw [e]
    have hR : 0 < ∏ w ∈ univ.erase u, patW E (p w) := prod_pos fun u _ => hW _
    have h1 : x p * patW E a ≤ x (Function.update p u a) * E := by
      by_cases ha : a = ![true, true]
      · rw [ha, patW_tt, ← hu, Function.update_eq_self]
      · rw [patW, ite_eq_right ha]
        linarith [hx p u a]
    nlinarith [mul_le_mul_of_nonneg_right h1 hR.le]
  have hφ : Monotone fun j : ℤ => (if (d : ℤ) ≤ j then (1 : ℝ) else 0) - l := by
    intro a b hab
    refine sub_le_sub_right ?_ l
    split_ifs
    · exact le_rfl
    · omega
    · norm_num
    · exact le_rfl
  have h1 := sum_le_prof hE0.le hz hφ
  have h2 : ∀ n, signSum E n (fun j : ℤ => (if (d : ℤ) ≤ j then (1 : ℝ) else 0) - l) =
      signTail E n d - (1 + E) ^ n * l := by
    intro n
    simp only [sub_eq_add_neg]
    rw [signSum_add E n (fun j : ℤ => if (d : ℤ) ≤ j then (1 : ℝ) else 0) fun _ => -l, signSum_const]
    unfold signTail
    ring
  have h3 : ∑ n ∈ range (U + 1), (extV E U d n - l * extW E U n) * prof E U z n ≤ 0 := by
    refine abel_nonpos (fun m hm => ?_) (fun n hn => prof_anti hE0.le hn hz) (prof_nonneg hE0.le le_rfl hz0)
    have h4 := ext_prefix_le hE hcase hm
    rw [sum_extW, ← hl'] at h4
    rw [sum_sub_distrib, ← mul_sum, sub_nonpos]
    refine le_of_mul_le_mul_right ?_ hN
    linarith
  refine le_trans (le_of_eq ?_) (h1.trans (le_trans (le_of_eq ?_) h3))
  · refine sum_congr rfl fun p _ => ?_
    have := (hP p).ne'
    simp only [z]
    field_simp
  · refine sum_congr rfl fun n _ => ?_
    rw [h2]
    unfold extV extW
    ring

/-- The secrets for which the guesses `g` have the pattern `p` of correct guesses. -/
private def secOf {U : ℕ} (g p : Fin U → Fin 2 → Bool) : Fin U → Fin 2 → Bool := fun u i => g u i == p u i

private lemma secOf_secOf {U : ℕ} (g p : Fin U → Fin 2 → Bool) : secOf g (secOf g p) = p := by
  funext u i
  simp [secOf]

private lemma secOf_update {U : ℕ} (g p : Fin U → Fin 2 → Bool) (u : Fin U) (a : Fin 2 → Bool) :
    Function.update (secOf g p) u (fun i => g u i == a i) = secOf g (Function.update p u a) := by
  funext w i
  by_cases h : w = u
  · subst h; simp [secOf]
  · simp [secOf, Function.update_of_ne h]

private lemma sum_secOf {U : ℕ} (g : Fin U → Fin 2 → Bool) (f : (Fin U → Fin 2 → Bool) → ℝ) :
    ∑ s, f s = ∑ p, f (secOf g p) :=
  (Equiv.sum_comp (Function.Involutive.toPerm (secOf g) (secOf_secOf g)) f).symm

private lemma userCorrect_secOf {U : ℕ} (g p : Fin U → Fin 2 → Bool) (u : Fin U) :
    ((userCorrect (secOf g p) g u : ℕ) : ℤ) - 1 = patS (p u) := by
  have h : ∀ x y : Bool, x = (x == y) ↔ y = true := by decide
  simp only [userCorrect, patS, secOf, h]

private lemma userCorrect_comm {U : ℕ} (s g : Fin U → Fin 2 → Bool) (u : Fin U) :
    userCorrect s g u = userCorrect g s u := by
  simp only [userCorrect, eq_comm]

private lemma audit_le_aux {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} (hε : 0 ≤ ε) {U v d : ℕ} (hv : v = U + d)
    (hcase : 2 ≤ d ∨ 1 ≤ d ∧ 3 ≤ Real.exp ε ∧ 3 ≤ U)
    (M : (Fin U → Fin 2 → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (hM : UserSecretDP ε M)
    (G : Ω → Fin U → Fin 2 → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => if v ≤ ∑ u, userCorrect s g u then 1 else 0) ≤ prodTwoTail (Real.exp ε) U v := by
  rw [auditMean, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  -- the guesses give a partition of the outcomes
  have htot : ∑ g, ∑ s, (M s).real (G ⁻¹' {g}) = Fintype.card (Fin U → Fin 2 → Bool) := by
    have h1 : ∀ s, ∑ g, (M s).real (G ⁻¹' {g}) = 1 := fun s => by
      rw [sum_measureReal_preimage_singleton univ fun g _ => hG g]
      simp
    rw [sum_comm]
    simp [h1]
  rw [← htot, sum_comm, mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [sum_secOf g, sum_secOf g fun s => (M s).real (G ⁻¹' {g})]
  have key := many_linear (Real.one_le_exp hε) hv hcase (x := fun p => (M (secOf g p)).real (G ⁻¹' {g}))
    (fun _ => measureReal_nonneg) (fun p u a => by
      have := hM (secOf g p) u (fun i => g u i == a i) _ (hG g)
      rwa [secOf_update] at this)
  simp only [event_iff v, userCorrect_secOf, show (v : ℤ) - U = d by omega]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at key
  linarith

/-- **The upper bound.** `U` users, two canaries for each user, `U + 2 ≤ v`: for each `ε`-DP mechanism the probability of at least
`v` correct guesses is at most the product value. -/
theorem manyUsersTwo_tail_le {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} (hε : 0 ≤ ε) {U v : ℕ} (hv : U + 2 ≤ v)
    (M : (Fin U → Fin 2 → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (hM : UserSecretDP ε M)
    (G : Ω → Fin U → Fin 2 → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => if v ≤ ∑ u, userCorrect s g u then 1 else 0) ≤ prodTwoTail (Real.exp ε) U v :=
  audit_le_aux hε (d := v - U) (by omega) (Or.inl (by omega)) M hM G hG

/-- **The upper bound for `v = U + 1`**, if `3 ≤ e^ε` and `3 ≤ U`. -/
theorem manyUsersTwo_tail_succ_le {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} (hε : 3 ≤ Real.exp ε) {U : ℕ} (hU : 3 ≤ U)
    (M : (Fin U → Fin 2 → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (hM : UserSecretDP ε M)
    (G : Ω → Fin U → Fin 2 → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => if U + 1 ≤ ∑ u, userCorrect s g u then 1 else 0) ≤
      prodTwoTail (Real.exp ε) U (U + 1) :=
  audit_le_aux (Real.one_le_exp_iff.1 (by linarith)) (d := 1) rfl (Or.inr ⟨le_rfl, hε, hU⟩) M hM G hG

/-! ### Attainment -/

/-- The channel for one user: the probability of the guess `y` for the secret bits `a`. The guess with two correct bits has the
probability `e^ε / (3 + e^ε)`, each of the three other guesses has the probability `1 / (3 + e^ε)`. -/
noncomputable def pairChannel (ε : ℝ) (a y : Fin 2 → Bool) : ℝ :=
  (if y = a then Real.exp ε else 1) / (3 + Real.exp ε)

/-- The mechanism that uses `pairChannel ε` for each user, independently. Its output is the vector of guesses. -/
noncomputable def pairMech (ε : ℝ) (U : ℕ) (s : Fin U → Fin 2 → Bool) : Measure (Fin U → Fin 2 → Bool) :=
  ∑ g : Fin U → Fin 2 → Bool, ENNReal.ofReal (∏ u, pairChannel ε (s u) (g u)) • Measure.dirac g

theorem pairChannel_pos (ε : ℝ) (a y : Fin 2 → Bool) : 0 < pairChannel ε a y := by
  unfold pairChannel
  split_ifs <;> positivity

theorem pairChannel_sum (ε : ℝ) (a : Fin 2 → Bool) : ∑ y, pairChannel ε a y = 1 := by
  have h : ∀ y, (if y = a then Real.exp ε else 1 : ℝ) = 1 + if y = a then Real.exp ε - 1 else 0 := fun y => by
    split_ifs <;> ring
  simp only [pairChannel, ← sum_div, h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  rw [div_eq_one_iff_eq (by positivity)]
  simp
  ring

theorem pairChannel_le {ε : ℝ} (hε : 0 ≤ ε) (a a' y : Fin 2 → Bool) :
    pairChannel ε a y ≤ Real.exp ε * pairChannel ε a' y := by
  have hE : 1 ≤ Real.exp ε := Real.one_le_exp hε
  unfold pairChannel
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  split_ifs <;> nlinarith

private lemma pairProd_nonneg (ε : ℝ) {U : ℕ} (s g : Fin U → Fin 2 → Bool) :
    0 ≤ ∏ u, pairChannel ε (s u) (g u) := prod_nonneg fun _ _ => (pairChannel_pos ε _ _).le

/-- The probability of an event. -/
private lemma pairMech_real (ε : ℝ) {U : ℕ} (s : Fin U → Fin 2 → Bool) (S : Set (Fin U → Fin 2 → Bool))
    [DecidablePred (· ∈ S)] :
    (pairMech ε U s).real S = ∑ g, if g ∈ S then ∏ u, pairChannel ε (s u) (g u) else 0 := by
  rw [pairMech, measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · refine sum_congr rfl fun g _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : g ∈ S <;> simp [h, pairProd_nonneg ε s g]
  · intro g _
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : g ∈ S <;> simp [h]

/-- The probability of one vector of guesses is a product: the users are independent. -/
theorem pairMech_real_singleton (ε : ℝ) {U : ℕ} (s g : Fin U → Fin 2 → Bool) :
    (pairMech ε U s).real {g} = ∏ u, pairChannel ε (s u) (g u) := by
  classical
  rw [pairMech_real]
  simp

instance isProbabilityMeasure_pairMech (ε : ℝ) (U : ℕ) (s : Fin U → Fin 2 → Bool) :
    IsProbabilityMeasure (pairMech ε U s) := by
  have h1 : ∑ g : Fin U → Fin 2 → Bool, ∏ u, pairChannel ε (s u) (g u) = 1 := by
    rw [← Fintype.prod_sum fun u y => pairChannel ε (s u) y]
    exact prod_eq_one fun u _ => pairChannel_sum ε (s u)
  refine ⟨?_⟩
  rw [pairMech, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun g _ => pairProd_nonneg ε s g, h1, ENNReal.ofReal_one]

theorem userSecretDP_pairMech {ε : ℝ} (hε : 0 ≤ ε) (U : ℕ) : UserSecretDP ε (pairMech ε U) := by
  classical
  intro s u a S _
  rw [pairMech_real, pairMech_real, mul_sum]
  refine sum_le_sum fun g _ => ?_
  split_ifs
  · -- only the factor of the user `u` changes
    rw [← mul_prod_erase univ _ (mem_univ u), ← mul_prod_erase univ
      (fun v => pairChannel ε (Function.update s u a v) (g v)) (mem_univ u), ← mul_assoc]
    have e : ∏ v ∈ univ.erase u, pairChannel ε (Function.update s u a v) (g v) =
        ∏ v ∈ univ.erase u, pairChannel ε (s v) (g v) :=
      prod_congr rfl fun v hv => by rw [Function.update_of_ne (ne_of_mem_erase hv)]
    rw [e, Function.update_self]
    exact mul_le_mul_of_nonneg_right (pairChannel_le hε _ _ _) (prod_nonneg fun v _ => (pairChannel_pos ε _ _).le)
  · simp

private lemma pairChannel_secOf (ε : ℝ) {U : ℕ} (s p : Fin U → Fin 2 → Bool) (u : Fin U) :
    pairChannel ε (s u) (secOf s p u) = patW (Real.exp ε) (p u) / (3 + Real.exp ε) := by
  have h : ∀ x y : Fin 2 → Bool, ((fun i => x i == y i) = x) ↔ y = ![true, true] := by decide
  have h' : secOf s p u = s u ↔ p u = ![true, true] := h (s u) (p u)
  simp only [pairChannel, patW, h']

/-- **Attainment.** The product mechanism has exactly the product value, for all `U` and `v`. -/
theorem pairMech_tail (ε : ℝ) (U v : ℕ) :
    auditMean (pairMech ε U) id (fun s g => if v ≤ ∑ u, userCorrect s g u then 1 else 0) =
      prodTwoTail (Real.exp ε) U v := by
  -- the probability is the same for all secrets
  have hs : ∀ s, ∑ g, (pairMech ε U s).real (id ⁻¹' {g}) * (if v ≤ ∑ u, userCorrect s g u then 1 else 0) =
      prodTwoTail (Real.exp ε) U v := by
    intro s
    simp only [Set.preimage_id, pairMech_real_singleton, userCorrect_comm s]
    rw [sum_secOf s, prodTwoTail_eq_signTail]
    unfold signTail
    rw [← sum_iid (sum_patW (Real.exp ε)), sum_div]
    refine sum_congr rfl fun p _ => ?_
    simp only [event_iff v, userCorrect_secOf, pairChannel_secOf, prod_div_distrib, prod_const, card_univ,
      Fintype.card_fin]
    ring
  have hN : (Fintype.card (Fin U → Fin 2 → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold auditMean
  simp only [hs, sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- **The exact value.** For `U + 2 ≤ v`, the product value is the greatest probability for the mechanisms that output the guesses.
By `manyUsersTwo_tail_le`, a mechanism with a different output space and a measurable guess does not have a larger probability. -/
theorem manyUsersTwo_tail_isGreatest {ε : ℝ} (hε : 0 ≤ ε) {U v : ℕ} (hv : U + 2 ≤ v) :
    IsGreatest {r : ℝ | ∃ M : (Fin U → Fin 2 → Bool) → Measure (Fin U → Fin 2 → Bool),
      (∀ s, IsProbabilityMeasure (M s)) ∧ UserSecretDP ε M ∧
        auditMean M id (fun s g => if v ≤ ∑ u, userCorrect s g u then 1 else 0) = r}
      (prodTwoTail (Real.exp ε) U v) := by
  refine ⟨⟨pairMech ε U, inferInstance, userSecretDP_pairMech hε U, pairMech_tail ε U v⟩, ?_⟩
  rintro r ⟨M, hP, hM, rfl⟩
  exact manyUsersTwo_tail_le hε hv M hM id fun g => (Set.toFinite _).measurableSet

/-- **The exact value for `v = U + 1`**, if `3 ≤ e^ε` and `3 ≤ U`. -/
theorem manyUsersTwo_tail_succ_isGreatest {ε : ℝ} (hε : 3 ≤ Real.exp ε) {U : ℕ} (hU : 3 ≤ U) :
    IsGreatest {r : ℝ | ∃ M : (Fin U → Fin 2 → Bool) → Measure (Fin U → Fin 2 → Bool),
      (∀ s, IsProbabilityMeasure (M s)) ∧ UserSecretDP ε M ∧
        auditMean M id (fun s g => if U + 1 ≤ ∑ u, userCorrect s g u then 1 else 0) = r}
      (prodTwoTail (Real.exp ε) U (U + 1)) := by
  refine ⟨⟨pairMech ε U, inferInstance,
    userSecretDP_pairMech (Real.one_le_exp_iff.1 (by linarith)) U, pairMech_tail ε U (U + 1)⟩, ?_⟩
  rintro r ⟨M, hP, hM, rfl⟩
  exact manyUsersTwo_tail_succ_le hε hU M hM id fun g => (Set.toFinite _).measurableSet

/-! ### Two users -/

/-- For two users and `v = 4` the two exact values agree. -/
theorem twoUserMax_two_four {ε : ℝ} (hε : 0 ≤ ε) : twoUserMax ε 2 4 = prodTwoTail (Real.exp ε) 2 4 :=
  (twoUserAudit_tail_isGreatest hε 2 4).unique (manyUsersTwo_tail_isGreatest hε (by norm_num))

/-- For two users and `v = 3` the condition `U + 2 ≤ v` is false, and for `ε > 0` the product value is smaller than the exact
value. -/
theorem prodTwoTail_lt_twoUserMax_two_three {ε : ℝ} (hε : 0 < ε) :
    prodTwoTail (Real.exp ε) 2 3 < twoUserMax ε 2 3 := by
  have hE : 1 < Real.exp ε := Real.one_lt_exp_iff.2 hε
  rw [prodTwoTail_two_three, twoUserMax_two_three hε.le, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (Real.exp_pos ε) (sub_pos.2 hE)]

theorem prodTwoTail_two_three_zero : prodTwoTail (Real.exp 0) 2 3 = twoUserMax 0 2 3 := by
  rw [prodTwoTail_two_three, twoUserMax_two_three le_rfl, Real.exp_zero]
  norm_num

end DPLean
