import DPLean.Core.GaussianTight

/-!
# The sum of clipped gradients in a low-precision format, before the noise

## The setting

DP-SGD adds the clipped gradients of a step and then adds Gaussian noise. The accountant uses the clip norm `C` as the sensitivity of
the sum. Some training programs keep the sum in a float format with `p` significant bits before the noise (bf16: `p = 8`, fp16: `p = 11`).
Then the noise is added to a rounded sum, and the rounded sums of two neighbouring data sets can differ by more than `C`.

This file models **one cast of the exact sum**. The clipped gradients are real vectors, the sum is exact, and each coordinate of the
sum is rounded once to a nearest number with `p` significant bits. Below, `k = 2 / (2 ^ p + 1)`, `C` is the clip norm, `n` is a public
cap on the number of records of the step, and the neighbours differ by the removal (or the addition) of one record. All statements about
privacy are for one step.

The file is about real numbers. It runs no library and makes no statement about the behaviour of a named program. It does not
examine a printed theorem of a paper.

## The results

* `IsRnd p x X`: the relation "`X` is a rounded value of `x`". `isRnd_iff_nearest` (`p ≥ 1`): this is the same as "`X` is a nearest number
  with `p` significant bits". Each tie rule is allowed. `exists_rounding` (each `p`): a rounding function exists.
* `IsRnd.abs_sub_le` (`p ≥ 1`): the relative error is at most `1 / (2 ^ p + 1)`.
* `rnd_sub_sq_le` (`p ≥ 1`, two real numbers): `(X - Y)² ≤ 3 (x - y)² + k² (max |x| |y|)²`.
* `rnd_sub_sq_le_min` (`p ≥ 3`, two real numbers): `(X - Y)² ≤ 3 (x - y)² + K² (min |x| |y|)²` with `K² = 3 k² / (3 - k²)`
  (`minCoeff p`).
* For a sum `S` of norm at most `(n - 1) C`, one more vector `g` of norm at most `C`, and the rounded vectors `A` of `S + g` and `B` of `S`,
  in each finite dimension and for each tie rule:

| Bound for `‖A - B‖` | Conditions | Theorem |
|---|---|---|
| `C √(3 + k² n²)` | `p ≥ 1`, `C ≥ 0` | `norm_rnd_sub_le_root` |
| `C (1 + (2 n - 1) / (2 ^ p + 1))` | `p ≥ 1` | `norm_rnd_sub_le_linear` |
| `C` times the smaller one of the two factors | `p ≥ 1`, `C ≥ 0` | `norm_rnd_sub_le_min` |
| `C √(3 + K² (n - 1)²)` | `p ≥ 3`, `C ≥ 0`, `n ≥ 1` | `norm_rnd_sub_le_root_min` |

* `linearFactor_le_rootFactor` (each `p` and `n`): the linear factor is at most `2 / √3` times the root factor. So the root form is better
  than the linear form by at most the factor `2 / √3` (about 1.155). For small `n` the linear form is the smaller one.
* Examples for `p = 8`, clip norm 1, dimension 1. `isRnd_sum_4113`, `isRnd_sum_4112`: records with the gradient `1 - 1 / 8226`. The sum of 4113
  records is `4112.5`, and its only rounded value is 4128. The sum of 4112 records is a little below `4111.51`, and its only rounded value is 4096. So one
  record changes the rounded sum by 32, for each tie rule. `isRnd_sum_258`, `isRnd_sum_257`: 258 and 257 records with the gradient
  `1 - 1 / 516` have the rounded sums 258 and 256. `isRnd_eight_4113`, `isRnd_eight_4112`: with gradients equal to 1, the sum 4113 is
  rounded to 4128, and 4112 is a tie between 4096 and 4128. The rule "ties to even" selects 4096.
* `castThenNoise_gdp`, `castThenNoise_gdp_root` (`p ≥ 1`, `C ≥ 0`, each finite dimension, at most `n` records, one step): the rounded sum plus
  `N(0, σ² I)` is `(C F / σ)`-GDP, where `F` is the smaller one of the two factors, or the root factor.
* `castThenNoise_not_gdp` (`p = 8`, `C = 1`, dimension 1, a cap `n ≥ 4113`, one step, removal of one record): for no `μ < 32 / σ` is this mechanism `μ`-GDP. With an
  exact sum it is `(1 / σ)`-GDP (`noise_before_cast_gdp`).
* `noise_before_cast_gdp`: noise on the exact sum, and then any measurable map (for example a cast), is `(C / σ)`-GDP.

*Numerical values, not in Lean*, for `C = 1`:

| `p` | `n` | linear factor | root factor | `√(3 + K² (n - 1)²)` |
|---|---|---|---|---|
| 8 | 258 | 3.0039 | 2.6516 | 2.6458 |
| 8 | 1024 | 8.9650 | 8.1549 | 8.1474 |
| 8 | 4113 | 33.0039 | 32.0546 | 32.0472 |
| 11 | 1024 | 1.9990 | 1.9998 | 1.9993 |
| 11 | 4113 | 5.0142 | 4.3723 | 4.3714 |

For `p = 8` the root factor is the smaller one from `n = 130` on, and for `p = 11` from `n = 1026` on.

## What to do in practice

Accumulate in fp32 or wider, and add the noise before the cast. (`noise_before_cast_gdp` is about an exact sum. The rounding error of an
fp32 accumulator is not in Lean.) If the sum was cast once to `p` bits before the noise, divide the noise multiplier by
`min (1 + (2 n - 1) / (2 ^ p + 1)) (√(3 + k² n²))` in the accountant (`castThenNoise_gdp_corrected`, one step). Here `n` is a public cap on the
records of a step. With Poisson sampling the number of records is random, so the program must enforce such a cap. Sampling and the composition of steps are not in this file.

## The proof

Let `0 < x` and `|y| ≤ x`, let `u` be the step of the grid at `x`, and let `b` be the lower end of the binade of `x`. If `x` is not rounded to `b`,
then `x ≥ b + u / 2`, and this is the same as `k x ≥ u`.

* `y ≤ 0`, or `y` two or more binades below a number `x` that is rounded to `b`: the relative error gives `|X - Y| ≤ (1 + 1 / (2 ^ p + 1)) (x - y)`, and
  `(1 + 1 / (2 ^ p + 1))² ≤ 3`.
* `y` in the same binade: `X - Y = J u` with an integer `J`. For `J ≥ 1`, `x - y ≥ (J - 1) u` and `k x ≥ u`, and `J² ≤ 3 (J - 1)² + 1`. The cases
  `J = 0` and `J = -1` (a tie with `x = y`) are simple.
* `y` in the next lower binade and `x` rounded to `b`: `b - Y = J u / 2`. The case `J = 1` uses `k x ≥ u / 2`, and `J ≥ 2` uses `J² ≤ 3 (J - 1/2)²`.
* `y` in a lower binade and `x` not rounded to `b`: `x - y ≥ (X - Y) - 3 u / 4` and `k x ≥ u`. The remaining quadratic is nonnegative.

For the form with the smaller number, `k² x² ≤ 3 (x - y)² + K² y²` replaces most uses of `k x ≥ u`. Three cases need more: two steps in one
binade, three half steps between two binades, and `y` two or more binades below a number `x` that is not rounded to `b`. The last two use `p ≥ 3`. For vectors, add the bounds of the coordinates and use the
triangle inequality for the vectors of absolute values.

## Modelling choices

| Item | Here |
|---|---|
| clipped gradients | real vectors with norm at most `C`; the rounding in the clipping step is not modelled |
| sum | exact, then one rounding of each coordinate |
| number format | `p` significant bits, no overflow, no subnormal numbers (the exponent is free) |
| ties | each rule; a rounding function `Q` is a fixed function of the real number |
| neighbours | one record is removed or added; a replacement is not treated |
| noise | exact `N(0, σ² I)`, added to the rounded sum in real arithmetic |

## Limits

* The bounds are for one cast of the exact sum. They do not hold if the numbers are added one by one in bf16. *Numerical, not in Lean:* take
  129 or 128 records equal to 1 and then 64 records equal to `-5 / 16`. The two bf16 sums are 129 and 96 (no tie occurs). The distance is 33,
  but the bound for one cast with `n = 193` is 2.293. So do not use the corrected noise multiplier for such a sum. The example of 4113 records
  does not occur there: with gradients equal to 1 and the rule "ties to even" the sum stops at 256 (`isRnd_eight_257` is the step from 257
  to 256). The file does not model accumulation over micro-batches.
* The bounds with a square root are upper bounds. That a value near them occurs for general `n` in high dimension is a paper argument with a limit over
  the dimension: `C √(3 + k² (n - 1)²)` for `p ≥ 3` and `k (n - 1) ≥ 1`. It is not in Lean.
* The lower bound in Lean is one example, for `p = 8`, dimension 1 and a cap of at least 4113 records.

## Earlier work

* KNOWN: the sensitivity of rounded sums of floats is larger than the sensitivity of the real sum. See arXiv 2207.10635 for scalars; it treats one
  rounding of the sum and also repeated rounding. That paper also names DP-SGD.
* FOLLOWS EASILY: the linear bound is the relative error of the rounding and the triangle inequality.
* KNOWN: the documentation of one public library for differential privacy (JAX Privacy) already recommends a float32 accumulator and float32 noise.
  The reasons that it gives are stability and the low cost. It does not name the sensitivity.
* NOT FOUND: the vector inequality `rnd_sub_sq_le` and the closed forms with the square root. The search was not complete.
-/

namespace DPLean
namespace LowPrecision

/-- `X` is a rounded value of `x` with `p` significant bits. For `x ≠ 0`, the number `|x|` is in the binade
`[2 ^ e, 2 ^ (e + 1))`, `X` is a multiple of the step `2 ^ (e + 1 - p)`, and the error is at most half a step. Each tie
rule is allowed. The exponent `e` is free, so there is no overflow and there are no subnormal numbers.
`isRnd_iff_nearest` shows that this is "a nearest number with `p` significant bits". -/
def IsRnd (p : ℕ) (x X : ℝ) : Prop :=
  (x = 0 ∧ X = 0) ∨
  ∃ e j : ℤ, (2:ℝ) ^ e ≤ |x| ∧ |x| < (2:ℝ) ^ (e + 1) ∧
    X = j * (2:ℝ) ^ (e + 1 - p) ∧ |X - x| ≤ (2:ℝ) ^ (e - p)

/-- Rounding is symmetric: `-X` is a rounded value of `-x`. -/
theorem IsRnd.neg {p : ℕ} {x X : ℝ} (h : IsRnd p x X) : IsRnd p (-x) (-X) := by
  rcases h with ⟨h1, h2⟩ | ⟨e, j, h1, h2, h3, h4⟩
  · exact Or.inl ⟨by simp [h1], by simp [h2]⟩
  · refine Or.inr ⟨e, -j, by rwa [abs_neg], by rwa [abs_neg], by rw [h3]; push_cast; ring, ?_⟩
    rw [show -X - -x = -(X - x) by ring, abs_neg]
    exact h4

/-- The only rounded value of `0` is `0`. -/
theorem isRnd_zero {p : ℕ} {X : ℝ} (h : IsRnd p 0 X) : X = 0 := by
  rcases h with ⟨_, h2⟩ | ⟨e, j, h1, _⟩
  · exact h2
  · have : (0:ℝ) < 2 ^ e := by positivity
    simp at h1; linarith

/-- The step of the grid is two times the largest rounding error. -/
private theorem step_eq (e : ℤ) (p : ℕ) : (2:ℝ) ^ (e + 1 - p) = 2 * (2:ℝ) ^ (e - p) := by
  rw [show e + 1 - (p:ℤ) = (e - p) + 1 by ring, zpow_add_one₀ (by norm_num)]; ring

/-- The lower end of the binade is `2 ^ (p - 1)` steps. -/
private theorem binade_eq (e : ℤ) {p : ℕ} (hp : 1 ≤ p) :
    (2:ℝ) ^ e = ((2 ^ (p - 1) : ℤ) : ℝ) * (2:ℝ) ^ (e + 1 - p) := by
  push_cast
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num), Nat.cast_sub hp]
  congr 1; push_cast; ring

private theorem two_pow_eq {p : ℕ} (hp : 1 ≤ p) :
    (2:ℝ) ^ p = 2 * ((2 ^ (p - 1) : ℤ) : ℝ) := by
  push_cast
  rw [← pow_succ', Nat.sub_add_cancel hp]

/-- The data of a rounded positive number: `N u` is the lower end of the binade and `u` is the step. -/
private theorem IsRnd.pos_data {p : ℕ} (hp : 1 ≤ p) {x X : ℝ} (h : IsRnd p x X) (hx : 0 < x) :
    ∃ e j : ℤ, (2:ℝ) ^ e ≤ x ∧ x < 2 * (2:ℝ) ^ e ∧ X = j * (2:ℝ) ^ (e + 1 - p) ∧
      |X - x| ≤ (2:ℝ) ^ (e + 1 - p) / 2 ∧ (2 ^ (p - 1) : ℤ) ≤ j ∧ j ≤ 2 * 2 ^ (p - 1) := by
  rcases h with ⟨h1, _⟩ | ⟨e, j, h1, h2, h3, h4⟩
  · exact absurd h1 hx.ne'
  rw [abs_of_pos hx] at h1 h2
  rw [zpow_add_one₀ (by norm_num), mul_comm] at h2
  have h5 : |X - x| ≤ (2:ℝ) ^ (e + 1 - p) / 2 := by rw [step_eq]; linarith
  have hu : (0:ℝ) < 2 ^ (e + 1 - p) := by positivity
  refine ⟨e, j, h1, h2, h3, h5, ?_, ?_⟩
  · rw [binade_eq e hp] at h1
    rw [h3] at h5
    by_contra hc
    have hc' : (j:ℝ) + 1 ≤ ((2 ^ (p - 1) : ℤ) : ℝ) := by exact_mod_cast (not_le.mp hc)
    have := (abs_le.mp h5).1
    nlinarith
  · rw [binade_eq e hp] at h2
    rw [h3] at h5
    by_contra hc
    have hc' : 2 * ((2 ^ (p - 1) : ℤ) : ℝ) + 1 ≤ (j:ℝ) := by exact_mod_cast (not_le.mp hc)
    have := (abs_le.mp h5).2
    nlinarith

private theorem one_le_N (p : ℕ) : (1:ℝ) ≤ ((2 ^ (p - 1) : ℤ) : ℝ) := by
  push_cast; exact one_le_pow₀ (by norm_num)

private theorem rel_error_pos {p : ℕ} (hp : 1 ≤ p) {x X : ℝ} (h : IsRnd p x X) (hx : 0 < x) :
    |X - x| ≤ x / (2 ^ p + 1) := by
  obtain ⟨e, j, h1, h2, h3, h5, h6, h7⟩ := h.pos_data hp hx
  have hu : (0:ℝ) < 2 ^ (e + 1 - p) := by positivity
  rw [binade_eq e hp] at h1 h2
  rw [two_pow_eq hp, le_div_iff₀ (by have := one_le_N p; linarith)]
  have hN := one_le_N p
  have h6' : ((2 ^ (p - 1) : ℤ) : ℝ) ≤ j := by exact_mod_cast h6
  set N : ℝ := ((2 ^ (p - 1) : ℤ) : ℝ) with hNd
  set u : ℝ := (2:ℝ) ^ (e + 1 - p)
  rcases le_or_gt ((N + 1 / 2) * u) x with hm | hm
  · nlinarith
  · have hj : (j:ℝ) ≤ N := by
      by_contra hc
      have hc' : N + 1 ≤ (j:ℝ) := by
        rw [hNd] at hc ⊢
        exact_mod_cast (Int.cast_lt.mp (not_le.mp hc) : (2 ^ (p - 1) : ℤ) < j)
      rw [h3] at h5
      have := (abs_le.mp h5).2
      nlinarith
    have hjN : (j:ℝ) = N := le_antisymm hj h6'
    rw [h3, hjN, abs_of_nonpos (by linarith)]
    nlinarith

/-- **The relative error.** For `p ≥ 1` the rounding error is at most `|x| / (2 ^ p + 1)`. -/
theorem IsRnd.abs_sub_le {p : ℕ} (hp : 1 ≤ p) {x X : ℝ} (h : IsRnd p x X) :
    |X - x| ≤ |x| / (2 ^ p + 1) := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have := rel_error_pos hp h.neg (neg_pos.mpr hx)
    rwa [abs_of_neg hx, abs_sub_comm, show x - X = -X - -x by ring]
  · subst hx; simp [isRnd_zero h]
  · rw [abs_of_pos hx]; exact rel_error_pos hp h hx

/-- Each real number has a rounded value. -/
theorem exists_isRnd (p : ℕ) (x : ℝ) : ∃ X, IsRnd p x X := by
  rcases eq_or_ne x 0 with hx | hx
  · exact ⟨0, Or.inl ⟨hx, rfl⟩⟩
  have hx' : 0 < |x| := abs_pos.mpr hx
  set e : ℤ := Int.log 2 |x|
  have hu : (0:ℝ) < 2 ^ (e + 1 - p) := by positivity
  refine ⟨round (x / (2:ℝ) ^ (e + 1 - p)) * (2:ℝ) ^ (e + 1 - p), Or.inr ⟨e, _, ?_, ?_, rfl, ?_⟩⟩
  · exact_mod_cast Int.zpow_log_le_self (b := 2) (by norm_num) hx'
  · exact_mod_cast Int.lt_zpow_succ_log_self (b := 2) (by norm_num) |x|
  · have h := abs_sub_round (x / (2:ℝ) ^ (e + 1 - p))
    have h2 : (round (x / (2:ℝ) ^ (e + 1 - p)) : ℝ) * (2:ℝ) ^ (e + 1 - p) - x =
        -((x / (2:ℝ) ^ (e + 1 - p) - round (x / (2:ℝ) ^ (e + 1 - p))) * (2:ℝ) ^ (e + 1 - p)) := by
      field_simp; ring
    rw [h2, abs_neg, abs_mul, abs_of_pos hu]
    have h3 := step_eq e p
    nlinarith

/-- A rounding function exists for each `p`. So the theorems about a rounding function are not empty. -/
theorem exists_rounding (p : ℕ) : ∃ Q : ℝ → ℝ, ∀ x, IsRnd p x (Q x) :=
  ⟨fun x => (exists_isRnd p x).choose, fun x => (exists_isRnd p x).choose_spec⟩

/-! ### Two rounded numbers -/

/-- Two numbers of the same binade. Here `z = k x`. -/
private theorem same_binade {N j i : ℤ} {u x y X Y z : ℝ} (hu : 0 < u) (hj : N ≤ j) (hi : N ≤ i)
    (hxy : y ≤ x) (hX : X = j * u) (hY : Y = i * u) (hXx : |X - x| ≤ u / 2) (hYy : |Y - y| ≤ u / 2)
    (hz : ((N:ℝ) + 1 / 2) * u ≤ x → u ≤ z) : (X - Y) ^ 2 ≤ 3 * (x - y) ^ 2 + z ^ 2 := by
  have h1 := abs_le.mp hXx
  have h2 := abs_le.mp hYy
  have hi' : (N:ℝ) ≤ i := by exact_mod_cast hi
  have hD : X - Y = ((j - i : ℤ) : ℝ) * u := by rw [hX, hY]; push_cast; ring
  rcases lt_trichotomy (j - i) 0 with hJ | hJ | hJ
  · have hJ1 : ((j - i : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : j - i ≤ -1)
    have hij : (j:ℝ) + 1 ≤ i := by push_cast at hJ1; linarith
    have hX0 : -u ≤ X - Y := by linarith
    have hX1 : X - Y ≤ -u := by rw [hD]; nlinarith
    have hj' : (N:ℝ) ≤ j := by exact_mod_cast hj
    have hx : ((N:ℝ) + 1 / 2) * u ≤ x := by
      rw [hY] at h2; nlinarith
    have := hz hx
    nlinarith [sq_nonneg (x - y)]
  · rw [hD, hJ]; simp; positivity
  · have hJ1 : (1:ℝ) ≤ ((j - i : ℤ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j - i)
    have hx : ((N:ℝ) + 1 / 2) * u ≤ x := by
      have : (N:ℝ) + 1 ≤ j := by push_cast at hJ1; linarith
      rw [hX] at h1; nlinarith
    have hzu := hz hx
    have ha : (((j - i : ℤ) : ℝ) - 1) * u ≤ x - y := by nlinarith
    have hJ2 : 0 ≤ (((j - i : ℤ) : ℝ) - 1) * (((j - i : ℤ) : ℝ) - 2) := by
      rcases (by omega : j - i = 1 ∨ 2 ≤ j - i) with h | h
      · rw [h]; norm_num
      · have : (2:ℝ) ≤ ((j - i : ℤ) : ℝ) := by exact_mod_cast h
        nlinarith
    rw [hD]
    set J : ℝ := ((j - i : ℤ) : ℝ)
    have e1 : ((J - 1) * u) ^ 2 ≤ (x - y) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) hu.le) ha 2
    have e2 : u ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hu.le hzu 2
    nlinarith [mul_nonneg hJ2 (sq_nonneg u)]

/-- The number `y` is in the next lower binade and `x` is rounded to the lower end `M u` of its
own binade. The step of `y` is `u`. -/
private theorem next_binade_low {M i : ℤ} {u x y Y R : ℝ} (hu : 0 < u) (hi : i ≤ M)
    (hx : (M:ℝ) * u ≤ x) (hY : Y = i * u) (hYy : |Y - y| ≤ u / 2) (hz : u ^ 2 ≤ R)
    (hR : 3 * (x - y) ^ 2 ≤ R) : ((M:ℝ) * u - Y) ^ 2 ≤ R := by
  have h2 := abs_le.mp hYy
  have hD : (M:ℝ) * u - Y = ((M - i : ℤ) : ℝ) * u := by rw [hY]; push_cast; ring
  have ha : (((M - i : ℤ) : ℝ) - 1 / 2) * u ≤ x - y := by nlinarith
  rw [hD]
  rcases (by omega : M - i = 0 ∨ M - i = 1 ∨ 2 ≤ M - i) with h | h | h
  · rw [h]; simpa using (sq_nonneg u).trans hz
  · rw [h]; simpa using hz
  · have hJ : (2:ℝ) ≤ ((M - i : ℤ) : ℝ) := by exact_mod_cast h
    set J : ℝ := ((M - i : ℤ) : ℝ)
    have e1 : ((J - 1 / 2) * u) ^ 2 ≤ (x - y) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) hu.le) ha 2
    have hJ2 : 0 ≤ 3 * (J - 1 / 2) ^ 2 - J ^ 2 := by nlinarith
    nlinarith [mul_nonneg hJ2 (sq_nonneg u)]

/-- The number `y` is in a lower binade and `x` is not rounded to the lower end of its binade. -/
private theorem lower_binade {u x y X Y z : ℝ} (hu : 0 < u) (hXx : |X - x| ≤ u / 2)
    (hYy : |Y - y| ≤ u / 4) (hXY : u ≤ X - Y) (hz : u ≤ z) :
    (X - Y) ^ 2 ≤ 3 * (x - y) ^ 2 + z ^ 2 := by
  have h1 := abs_le.mp hXx
  have h2 := abs_le.mp hYy
  have e1 : (X - Y - 3 / 4 * u) ^ 2 ≤ (x - y) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have e2 : u ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hu.le hz 2
  nlinarith [sq_nonneg ((X - Y) - 9 / 8 * u)]

/-- The far case: a relative error of at most `ε`, with `(1 + ε) ^ 2 ≤ 3`. -/
private theorem far_case {ε D a z : ℝ} (hε1 : ε ≤ 1 / 2) (ha : 0 ≤ a)
    (h0 : 0 ≤ D) (h : D ≤ (1 + ε) * a) : D ^ 2 ≤ 3 * a ^ 2 + z ^ 2 := by
  have h1 : D ≤ 3 / 2 * a := by nlinarith
  have h2 : D ^ 2 ≤ (3 / 2 * a) ^ 2 := pow_le_pow_left₀ h0 h1 2
  nlinarith [sq_nonneg z, sq_nonneg a]

/-- The main case distinction of the proof of `rnd_sub_sq_le`, for `0 < x` and `|y| ≤ x`. -/
private theorem core {p : ℕ} (hp : 1 ≤ p) {x y X Y : ℝ} (hX : IsRnd p x X) (hY : IsRnd p y Y)
    (hx : 0 < x) (hy : |y| ≤ x) :
    (X - Y) ^ 2 ≤ 3 * (x - y) ^ 2 + (2 / (2 ^ p + 1) * x) ^ 2 := by
  have hN := one_le_N p
  have h2p := two_pow_eq hp
  have hd : (0:ℝ) < 2 ^ p + 1 := by positivity
  have hε1 : 1 / ((2:ℝ) ^ p + 1) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hrX := hX.abs_sub_le hp
  have hrY := hY.abs_sub_le hp
  rw [abs_of_pos hx, div_eq_mul_one_div] at hrX
  rw [div_eq_mul_one_div] at hrY
  have hyx := (abs_le.mp hy).2
  rcases le_or_gt y 0 with hy0 | hy0
  · -- opposite signs
    rw [abs_of_nonpos hy0] at hrY
    rw [← sq_abs (X - Y)]
    refine far_case hε1 (by linarith) (abs_nonneg _) ?_
    have := abs_le.mp hrX
    have := abs_le.mp hrY
    rw [abs_le]; constructor <;> nlinarith
  rw [abs_of_pos hy0] at hrY
  obtain ⟨e, j, h1, h2, h3, h5, h6, h7⟩ := hX.pos_data hp hx
  obtain ⟨e', i, g1, g2, g3, g5, g6, g7⟩ := hY.pos_data hp hy0
  have hu : (0:ℝ) < 2 ^ (e + 1 - p) := by positivity
  have hu' : (0:ℝ) < 2 ^ (e' + 1 - p) := by positivity
  have hbe := binade_eq e hp
  have hbe' := binade_eq e' hp
  have hee : e' ≤ e := by
    have : (2:ℝ) ^ e' < 2 ^ (e + 1) := by
      rw [zpow_add_one₀ (by norm_num)]; linarith
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp this
    omega
  have hz : (((2 ^ (p - 1) : ℤ) : ℝ) + 1 / 2) * (2:ℝ) ^ (e + 1 - p) ≤ x →
      (2:ℝ) ^ (e + 1 - p) ≤ 2 / (2 ^ p + 1) * x := by
    intro h
    rw [div_mul_eq_mul_div, le_div_iff₀ hd, h2p]; linarith
  rcases hee.eq_or_lt with hE | hE
  · subst hE
    exact same_binade hu h6 g6 hyx h3 g3 h5 g5 hz
  -- `y` is in a lower binade
  have hstep : (2:ℝ) ^ (e' + 1 - p) ≤ 2 ^ (e + 1 - p) / 2 := by
    have h : (2:ℝ) ^ (e' + 1 - p) ≤ 2 ^ (e - p) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [step_eq e]; linarith
  have g7' : (i:ℝ) ≤ 2 * ((2 ^ (p - 1) : ℤ) : ℝ) := by exact_mod_cast g7
  have hYb : Y ≤ ((2 ^ (p - 1) : ℤ) : ℝ) * (2:ℝ) ^ (e + 1 - p) := by rw [g3]; nlinarith
  rcases h6.eq_or_lt with hj | hj
  · -- `x` is rounded to the lower end of its binade
    have hXb : X = ((2 ^ (p - 1) : ℤ) : ℝ) * (2:ℝ) ^ (e + 1 - p) := by rw [h3, hj]
    rcases (by omega : e' = e - 1 ∨ e' ≤ e - 2) with hE1 | hE1
    · have hs : (2:ℝ) ^ (e + 1 - p) = 2 * 2 ^ (e' + 1 - p) := by
        rw [step_eq, hE1]; congr 2; ring
      have hXM : X = ((2 * 2 ^ (p - 1) : ℤ) : ℝ) * (2:ℝ) ^ (e' + 1 - p) := by
        rw [hXb, hs]; push_cast; ring
      have hXx : X ≤ x := by rw [hXb, ← hbe]; exact h1
      have hzz : (2:ℝ) ^ (e' + 1 - p) ≤ 2 / (2 ^ p + 1) * x := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hd, h2p]
        rw [hXb, hs] at hXx
        nlinarith
      rw [hXM]
      exact next_binade_low hu' g7 (hXM ▸ hXx) g3 g5
        ((pow_le_pow_left₀ hu'.le hzz 2).trans (by linarith [sq_nonneg (x - y)]))
        (by linarith [sq_nonneg (2 / ((2:ℝ) ^ p + 1) * x)])
    · have hy2 : y ≤ x - y := by
        have h : (2:ℝ) ^ e' ≤ 2 ^ (e - 2) := zpow_le_zpow_right₀ (by norm_num) hE1
        have h' : (2:ℝ) ^ e = 4 * 2 ^ (e - 2) := by
          rw [zpow_sub₀ (by norm_num)]; norm_num; ring
        linarith
      refine far_case hε1 (by linarith) (by linarith) ?_
      have hXx : X ≤ x := by rw [hXb, ← hbe]; exact h1
      have := (abs_le.mp hrY).1
      have hε0 : 0 ≤ 1 / ((2:ℝ) ^ p + 1) := by positivity
      nlinarith
  · have hj' : ((2 ^ (p - 1) : ℤ) : ℝ) + 1 ≤ j := by exact_mod_cast hj
    refine lower_binade hu h5 (by linarith) ?_ (hz ?_)
    · rw [h3]; nlinarith
    · rw [h3] at h5
      have := (abs_le.mp h5).2
      nlinarith

/-- **Two rounded numbers.** For `p ≥ 1`, each tie rule, and `k = 2 / (2 ^ p + 1)`:
`(X - Y)² ≤ 3 (x - y)² + k² (max |x| |y|)²`. -/
theorem rnd_sub_sq_le {p : ℕ} (hp : 1 ≤ p) {x y X Y : ℝ} (hX : IsRnd p x X) (hY : IsRnd p y Y) :
    (X - Y) ^ 2 ≤ 3 * (x - y) ^ 2 + (2 / (2 ^ p + 1)) ^ 2 * (max |x| |y|) ^ 2 := by
  wlog hxy : |y| ≤ |x| generalizing x y X Y with H
  · have := H hY hX (le_of_not_ge hxy)
    rw [max_comm]; linarith [sub_sq_comm x y, sub_sq_comm X Y]
  rw [max_eq_left hxy, ← mul_pow]
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [abs_of_neg hx] at hxy ⊢
    have := core hp hX.neg hY.neg (neg_pos.mpr hx) (by rwa [abs_neg])
    linarith [sub_sq_comm x y, sub_sq_comm X Y, show (-X - -Y) ^ 2 = (X - Y) ^ 2 by ring,
      show (-x - -y) ^ 2 = (x - y) ^ 2 by ring]
  · subst hx
    have hy : y = 0 := by simpa using hxy
    subst hy
    simp [isRnd_zero hX, isRnd_zero hY]
  · rw [abs_of_pos hx] at hxy ⊢
    exact core hp hX hY hx hxy

/-! ### The form with the smaller number -/

/-- The case of two steps between the rounded numbers, for two numbers of the same binade. -/
private theorem two_steps {u k a w R : ℝ} (hu : 0 < u) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (ha : u ≤ a)
    (hw : u - k * (a - u) ≤ w) (hR : 3 * a ^ 2 + w ^ 2 ≤ R) : (2 * u) ^ 2 ≤ R := by
  rcases le_or_gt 0 (u - k * (a - u)) with h | h
  · have e1 : (u - k * (a - u)) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ h hw 2
    have e2 : 0 ≤ (1 - k) * (u * (a - u)) :=
      mul_nonneg (by linarith) (mul_nonneg hu.le (by linarith))
    nlinarith [sq_nonneg (k * (a - u)), sq_nonneg (a - u), mul_nonneg hu.le (sub_nonneg.mpr ha)]
  · have e1 : u ≤ a - u := by nlinarith
    nlinarith [sq_nonneg w]

/-- Two numbers of the same binade. -/
private theorem same_binade_min {N j i : ℤ} {u k x y X Y R : ℝ} (hu : 0 < u) (hj : N ≤ j)
    (hi : N ≤ i) (hxy : y ≤ x) (hX : X = j * u) (hY : Y = i * u) (hXx : |X - x| ≤ u / 2)
    (hYy : |Y - y| ≤ u / 2) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hk : k * ((N:ℝ) + 1 / 2) = 1)
    (hR1 : (k * x) ^ 2 ≤ R) (hR2 : 3 * (x - y) ^ 2 + (k * y) ^ 2 ≤ R) : (X - Y) ^ 2 ≤ R := by
  have hR : 3 * (x - y) ^ 2 ≤ R := by nlinarith [sq_nonneg (k * y)]
  have h1 := abs_le.mp hXx
  have h2 := abs_le.mp hYy
  have hi' : (N:ℝ) ≤ i := by exact_mod_cast hi
  have hj' : (N:ℝ) ≤ j := by exact_mod_cast hj
  have hz : ((N:ℝ) + 1 / 2) * u ≤ x → u ^ 2 ≤ R := by
    intro h
    have h3 : u ≤ k * x := by
      calc u = k * (((N:ℝ) + 1 / 2) * u) := by rw [← mul_assoc, hk, one_mul]
        _ ≤ k * x := by gcongr
    exact (pow_le_pow_left₀ hu.le h3 2).trans hR1
  have hR0 : 0 ≤ R := (sq_nonneg _).trans hR1
  have hD : X - Y = ((j - i : ℤ) : ℝ) * u := by rw [hX, hY]; push_cast; ring
  rcases (by omega : j - i ≤ -1 ∨ j - i = 0 ∨ j - i = 1 ∨ j - i = 2 ∨ 3 ≤ j - i) with
    hJ | hJ | hJ | hJ | hJ
  · have hJ1 : ((j - i : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hJ
    have hij : (j:ℝ) + 1 ≤ i := by push_cast at hJ1; linarith
    have hX0 : -u ≤ X - Y := by linarith
    have hX1 : X - Y ≤ -u := by rw [hD]; nlinarith
    have := hz (by rw [hY] at h2; nlinarith)
    rw [show X - Y = -u by linarith, neg_sq]; exact this
  · rw [hD, hJ]; simpa using hR0
  · have hJ1 : (j:ℝ) = i + 1 := by exact_mod_cast (by omega : j = i + 1)
    have := hz (by rw [hX, hJ1] at h1; nlinarith)
    rw [hD, hJ]; simpa using this
  · have hJ1 : (j:ℝ) = i + 2 := by exact_mod_cast (by omega : j = i + 2)
    have ha : u ≤ x - y := by rw [hX, hJ1] at h1; rw [hY] at h2; linarith
    have hx : ((N:ℝ) + 1 / 2) * u + u ≤ x := by rw [hX, hJ1] at h1; nlinarith
    have hkx : u + k * u ≤ k * x := by
      calc u + k * u = k * (((N:ℝ) + 1 / 2) * u + u) := by
            rw [mul_add, ← mul_assoc, hk, one_mul]
        _ ≤ k * x := by gcongr
    rw [hD, hJ]
    exact_mod_cast two_steps (w := k * y) hu hk0 hk1 ha (by nlinarith) hR2
  · have hJ1 : (3:ℝ) ≤ ((j - i : ℤ) : ℝ) := by exact_mod_cast hJ
    have ha : (((j - i : ℤ) : ℝ) - 1) * u ≤ x - y := by nlinarith
    rw [hD]
    set J : ℝ := ((j - i : ℤ) : ℝ)
    have e1 : ((J - 1) * u) ^ 2 ≤ (x - y) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) hu.le) ha 2
    have hJ2 : 0 ≤ 3 * (J - 1) ^ 2 - J ^ 2 := by nlinarith
    nlinarith [mul_nonneg hJ2 (sq_nonneg u)]

/-- The case of three steps `v` between the rounded numbers, for numbers of two binades. -/
private theorem three_steps {v k w a z R : ℝ} (hv : 0 < v) (hw0 : 0 ≤ w) (hw1 : w ≤ v)
    (hk1 : k ≤ 2 / 9) (ha : 3 / 2 * v + w ≤ a)
    (hz : z = 2 * v - k * (3 / 2 * v + w)) (hR : 3 * a ^ 2 + z ^ 2 ≤ R) : (3 * v) ^ 2 ≤ R := by
  have e1 : (3 / 2 * v + w) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) ha 2
  have e3 : 5 / 3 * v - 2 / 9 * w ≤ z := by
    have : k * (3 / 2 * v + w) ≤ 2 / 9 * (3 / 2 * v + w) := by gcongr
    linarith
  have e2 : (5 / 3 * v - 2 / 9 * w) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ (by linarith) e3 2
  nlinarith [mul_nonneg hw0 hv.le, sq_nonneg w, sq_nonneg v]

/-- The number `y` is in the next lower binade, and `x` is not rounded to the lower end of its own
binade. The step of `y` is `v`, the step of `x` is `2 v`. -/
private theorem next_binade_min {N j i : ℤ} {v k x y X Y R : ℝ} (hv : 0 < v) (hj : N + 1 ≤ j)
    (hi : i ≤ 2 * N) (hX : X = j * (2 * v)) (hY : Y = i * v) (hXx : |X - x| ≤ v)
    (hYy : |Y - y| ≤ v / 2) (hk0 : 0 ≤ k) (hk1 : k ≤ 2 / 9) (hk : k * ((N:ℝ) + 1 / 2) = 1)
    (hR1 : (k * x) ^ 2 ≤ R) (hR2 : 3 * (x - y) ^ 2 + (k * y) ^ 2 ≤ R) : (X - Y) ^ 2 ≤ R := by
  have hR : 3 * (x - y) ^ 2 ≤ R := by nlinarith [sq_nonneg (k * y)]
  have h1 := abs_le.mp hXx
  have h2 := abs_le.mp hYy
  have hj' : (N:ℝ) + 1 ≤ j := by exact_mod_cast hj
  have hx : ((N:ℝ) + 1 / 2) * (2 * v) ≤ x := by rw [hX] at h1; nlinarith
  have hkx : 2 * v ≤ k * x := by
    calc 2 * v = k * (((N:ℝ) + 1 / 2) * (2 * v)) := by rw [← mul_assoc, hk, one_mul]
      _ ≤ k * x := by gcongr
  have hD : X - Y = ((2 * j - i : ℤ) : ℝ) * v := by rw [hX, hY]; push_cast; ring
  rcases (by omega : 2 * j - i = 2 ∨ (j = N + 1 ∧ i = 2 * N - 1) ∨ 4 ≤ 2 * j - i) with
    hT | ⟨hT1, hT2⟩ | hT
  · rw [hD, hT]
    exact_mod_cast (pow_le_pow_left₀ (by linarith) hkx 2).trans hR1
  · have hi' : (i:ℝ) = 2 * N - 1 := by exact_mod_cast hT2
    have hD3 : X - Y = 3 * v := by
      rw [hD, hT1, hT2]; push_cast; ring
    have hy : y ≤ ((N:ℝ) + 1 / 2) * (2 * v) - 3 / 2 * v := by rw [hY, hi'] at h2; nlinarith
    have hy' : ((N:ℝ) + 1 / 2) * (2 * v) - 5 / 2 * v ≤ y := by rw [hY, hi'] at h2; nlinarith
    -- `w` is the distance of `y` from the upper end of its cell
    set w : ℝ := ((N:ℝ) + 1 / 2) * (2 * v) - 3 / 2 * v - y with hw
    have hw0 : 0 ≤ w := by linarith
    have hw1 : w ≤ v := by linarith
    have hky2 : k * y = 2 * v - k * (3 / 2 * v + w) := by
      have : y = ((N:ℝ) + 1 / 2) * (2 * v) - (3 / 2 * v + w) := by rw [hw]; ring
      rw [this, mul_sub, ← mul_assoc, hk, one_mul]
    have ha : 3 / 2 * v + w ≤ x - y := by linarith
    rw [hD3]
    exact three_steps hv hw0 hw1 hk1 ha hky2 hR2
  · have hT' : (4:ℝ) ≤ ((2 * j - i : ℤ) : ℝ) := by exact_mod_cast hT
    have ha : (((2 * j - i : ℤ) : ℝ) - 3 / 2) * v ≤ x - y := by nlinarith
    rw [hD]
    set T : ℝ := ((2 * j - i : ℤ) : ℝ)
    have e1 : ((T - 3 / 2) * v) ^ 2 ≤ (x - y) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) hv.le) ha 2
    have hT2 : 0 ≤ 3 * (T - 3 / 2) ^ 2 - T ^ 2 := by nlinarith
    nlinarith [mul_nonneg hT2 (sq_nonneg v)]

/-- The case distinction of `rnd_sub_sq_le`, with a bound `R` in the place of the right side. -/
private theorem core_min {p : ℕ} (hp3 : 3 ≤ p) {x y X Y R : ℝ} (hX : IsRnd p x X)
    (hY : IsRnd p y Y) (hx : 0 < x) (hy : |y| ≤ x) (hR1 : (2 / (2 ^ p + 1) * x) ^ 2 ≤ R)
    (hR2 : 3 * (x - y) ^ 2 + (2 / (2 ^ p + 1) * y) ^ 2 ≤ R) : (X - Y) ^ 2 ≤ R := by
  have hp : 1 ≤ p := by omega
  have hN : (4:ℝ) ≤ ((2 ^ (p - 1) : ℤ) : ℝ) := by
    push_cast
    calc (4:ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (p - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hR : 3 * (x - y) ^ 2 ≤ R := by nlinarith [sq_nonneg (2 / ((2:ℝ) ^ p + 1) * y)]
  have h2p := two_pow_eq hp
  have hd : (0:ℝ) < 2 ^ p + 1 := by positivity
  have hε1 : 1 / ((2:ℝ) ^ p + 1) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hk0 : 0 ≤ 2 / ((2:ℝ) ^ p + 1) := by positivity
  have hk1 : 2 / ((2:ℝ) ^ p + 1) ≤ 2 / 9 := by gcongr; linarith
  have hk : 2 / ((2:ℝ) ^ p + 1) * (((2 ^ (p - 1) : ℤ) : ℝ) + 1 / 2) = 1 := by
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq hd.ne', h2p]; ring
  have far : ∀ {D : ℝ}, 0 ≤ D → 0 ≤ x - y → D ≤ (1 + 1 / ((2:ℝ) ^ p + 1)) * (x - y) →
      D ^ 2 ≤ R := by
    intro D h0 ha h
    have := far_case (z := 0) hε1 ha h0 h
    linarith
  have hrX := hX.abs_sub_le hp
  have hrY := hY.abs_sub_le hp
  rw [abs_of_pos hx, div_eq_mul_one_div] at hrX
  rw [div_eq_mul_one_div] at hrY
  have hyx := (abs_le.mp hy).2
  rcases le_or_gt y 0 with hy0 | hy0
  · rw [abs_of_nonpos hy0] at hrY
    rw [← sq_abs (X - Y)]
    refine far (abs_nonneg _) (by linarith) ?_
    have := abs_le.mp hrX
    have := abs_le.mp hrY
    rw [abs_le]; constructor <;> nlinarith
  rw [abs_of_pos hy0] at hrY
  obtain ⟨e, j, h1, h2, h3, h5, h6, h7⟩ := hX.pos_data hp hx
  obtain ⟨e', i, g1, g2, g3, g5, g6, g7⟩ := hY.pos_data hp hy0
  have hu : (0:ℝ) < 2 ^ (e + 1 - p) := by positivity
  have hu' : (0:ℝ) < 2 ^ (e' + 1 - p) := by positivity
  have hbe := binade_eq e hp
  have hee : e' ≤ e := by
    have : (2:ℝ) ^ e' < 2 ^ (e + 1) := by
      rw [zpow_add_one₀ (by norm_num)]; linarith
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp this
    omega
  rcases hee.eq_or_lt with hE | hE
  · subst hE
    exact same_binade_min hu h6 g6 hyx h3 g3 h5 g5 hk0 (by linarith) hk hR1 hR2
  rcases (by omega : e' = e - 1 ∨ e' ≤ e - 2) with hE1 | hE1
  · -- `y` is in the next lower binade
    have hs : (2:ℝ) ^ (e + 1 - p) = 2 * 2 ^ (e' + 1 - p) := by
      rw [step_eq, hE1]; congr 2; ring
    rcases h6.eq_or_lt with hj | hj
    · have hXb : X = ((2 ^ (p - 1) : ℤ) : ℝ) * (2:ℝ) ^ (e + 1 - p) := by rw [h3, hj]
      have hXM : X = ((2 * 2 ^ (p - 1) : ℤ) : ℝ) * (2:ℝ) ^ (e' + 1 - p) := by
        rw [hXb, hs]; push_cast; ring
      have hXx : X ≤ x := by rw [hXb, ← hbe]; exact h1
      have hzz : (2:ℝ) ^ (e' + 1 - p) ≤ 2 / (2 ^ p + 1) * x := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hd, h2p]
        rw [hXb, hs] at hXx
        nlinarith
      rw [hXM]
      exact next_binade_low hu' g7 (hXM ▸ hXx) g3 g5
        ((pow_le_pow_left₀ hu'.le hzz 2).trans hR1) hR
    · exact next_binade_min hu' hj g7 (by rw [h3, hs]) g3 (by rw [hs] at h5; linarith) g5
        hk0 hk1 hk hR1 hR2
  · -- `y` is at most `x / 2`
    have hy2 : y < (2:ℝ) ^ e / 2 := by
      have h : (2:ℝ) ^ e' ≤ 2 ^ (e - 2) := zpow_le_zpow_right₀ (by norm_num) hE1
      have h' : (2:ℝ) ^ e = 4 * 2 ^ (e - 2) := by
        rw [zpow_sub₀ (by norm_num)]; norm_num; ring
      linarith
    have := (abs_le.mp hrY)
    have := (abs_le.mp h5).2
    have := (abs_le.mp h5).1
    have g8 : Y ≤ y + y * (1 / (2 ^ p + 1)) := by linarith
    have h6' : ((2 ^ (p - 1) : ℤ) : ℝ) ≤ j := by exact_mod_cast h6
    have hXb : (2:ℝ) ^ e ≤ X := by rw [hbe, h3]; gcongr
    have hε0 : 0 ≤ 1 / ((2:ℝ) ^ p + 1) := by positivity
    have hYX : 0 ≤ X - Y := by nlinarith
    have hub : (2:ℝ) ^ (e + 1 - p) ≤ 2 ^ e / 4 := by rw [hbe]; nlinarith
    have hYu : y - Y ≤ (2:ℝ) ^ (e + 1 - p) / 4 := by
      have h : (2:ℝ) ^ (e' + 1 - p) ≤ 2 ^ (e - 1 - p) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h' : (2:ℝ) ^ (e + 1 - p) = 4 * 2 ^ (e - 1 - p) := by
        rw [show e + 1 - (p:ℤ) = 2 + (e - 1 - p) by ring, zpow_add₀ (by norm_num)]; norm_num
      have := (abs_le.mp g5).1
      linarith
    -- the difference `x - y` is at least two steps
    have hD : X - Y ≤ 3 / 2 * (x - y) := by linarith
    have h9 := pow_le_pow_left₀ hYX hD 2
    have h10 : (3 / 2 * (x - y)) ^ 2 = 9 / 4 * (x - y) ^ 2 := by ring
    rw [h10] at h9
    linarith only [h9, hR, sq_nonneg (x - y)]

/-- The elementary inequality that moves the factor from the larger to the smaller number. -/
private theorem larger_le_smaller {k s t : ℝ} (hk : k ^ 2 < 3) :
    k ^ 2 * t ^ 2 ≤ 3 * (t - s) ^ 2 + 3 * k ^ 2 / (3 - k ^ 2) * s ^ 2 := by
  have h3 : 0 < 3 - k ^ 2 := by linarith
  have h : 3 * (t - s) ^ 2 + 3 * k ^ 2 / (3 - k ^ 2) * s ^ 2 - k ^ 2 * t ^ 2 =
      ((3 - k ^ 2) * (t - s) - k ^ 2 * s) ^ 2 / (3 - k ^ 2) := by
    field_simp; ring
  have := div_nonneg (sq_nonneg ((3 - k ^ 2) * (t - s) - k ^ 2 * s)) h3.le
  linarith

/-- The coefficient `K² = 3 k² / (3 - k²)` with `k = 2 / (2 ^ p + 1)`. It is a little larger than `k²`. -/
noncomputable def minCoeff (p : ℕ) : ℝ :=
  3 * (2 / (2 ^ p + 1)) ^ 2 / (3 - (2 / (2 ^ p + 1)) ^ 2)

private theorem factor_sq_le {p : ℕ} (hp : 1 ≤ p) : (2 / ((2:ℝ) ^ p + 1)) ^ 2 ≤ 1 := by
  have h2 : (2:ℝ) ≤ 2 ^ p := by
    calc (2:ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp
  refine pow_le_one₀ (by positivity) ?_
  rw [div_le_one (by positivity)]; linarith

/-- `k² ≤ K²` for `p ≥ 1`. -/
theorem factor_sq_le_minCoeff {p : ℕ} (hp : 1 ≤ p) :
    (2 / (2 ^ p + 1)) ^ 2 ≤ minCoeff p := by
  have := factor_sq_le hp
  rw [minCoeff, le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg ((2 / ((2:ℝ) ^ p + 1)) ^ 2)]

/-- **Two rounded numbers, with the smaller one on the right side.** For `p ≥ 3` and each tie rule:
`(X - Y)² ≤ 3 (x - y)² + K² (min |x| |y|)²` with `K² = minCoeff p`. -/
theorem rnd_sub_sq_le_min {p : ℕ} (hp : 3 ≤ p) {x y X Y : ℝ} (hX : IsRnd p x X)
    (hY : IsRnd p y Y) :
    (X - Y) ^ 2 ≤ 3 * (x - y) ^ 2 + minCoeff p * (min |x| |y|) ^ 2 := by
  have hp1 : 1 ≤ p := by omega
  wlog hxy : |y| ≤ |x| generalizing x y X Y with H
  · have := H hY hX (le_of_not_ge hxy)
    rw [min_comm]; linarith [sub_sq_comm x y, sub_sq_comm X Y]
  have hk := factor_sq_le hp1
  have hR1 := larger_le_smaller (k := 2 / ((2:ℝ) ^ p + 1)) (s := y) (t := x) (by linarith)
  have hR2 := mul_le_mul_of_nonneg_right (factor_sq_le_minCoeff hp1) (sq_nonneg y)
  rw [min_eq_right hxy, sq_abs]
  rw [← mul_pow] at hR1 hR2
  change _ ≤ 3 * (x - y) ^ 2 + minCoeff p * y ^ 2 at hR1
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have := core_min (R := 3 * (x - y) ^ 2 + minCoeff p * y ^ 2) hp hX.neg hY.neg
      (neg_pos.mpr hx) (by rwa [abs_neg, ← abs_of_neg hx])
      (by linarith [show (2 / ((2:ℝ) ^ p + 1) * -x) ^ 2 = (2 / ((2:ℝ) ^ p + 1) * x) ^ 2 by ring])
      (by linarith [show (2 / ((2:ℝ) ^ p + 1) * -y) ^ 2 = (2 / ((2:ℝ) ^ p + 1) * y) ^ 2 by ring,
        show (-x - -y) ^ 2 = (x - y) ^ 2 by ring])
    linarith [show (-X - -Y) ^ 2 = (X - Y) ^ 2 by ring]
  · subst hx
    have hy : y = 0 := by simpa using hxy
    subst hy
    simp [isRnd_zero hX, isRnd_zero hY]
  · rw [abs_of_pos hx] at hxy
    exact core_min hp hX hY hx hxy hR1 (by linarith)

/-! ### Nearest numbers with `p` significant bits -/

/-- The numbers with `p` significant bits: `m * 2 ^ f` with integers `m`, `f` and `|m| < 2 ^ p`. -/
def IsFloat (p : ℕ) (z : ℝ) : Prop := ∃ m f : ℤ, |m| < 2 ^ p ∧ z = m * (2:ℝ) ^ f

private theorem IsFloat.neg {p : ℕ} {z : ℝ} (h : IsFloat p z) : IsFloat p (-z) := by
  obtain ⟨m, f, h1, h2⟩ := h
  exact ⟨-m, f, by rwa [abs_neg], by rw [h2]; push_cast; ring⟩

/-- A number with `p` significant bits is a multiple of the step, or it is below the binade. -/
private theorem IsFloat.grid_or_lt {p : ℕ} {z : ℝ} (h : IsFloat p z) (e : ℤ) :
    (∃ i : ℤ, z = i * (2:ℝ) ^ (e + 1 - p)) ∨ z < (2:ℝ) ^ e := by
  obtain ⟨m, f, h1, h2⟩ := h
  rcases le_or_gt (e + 1 - p) f with hf | hf
  · left
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hf)
    refine ⟨m * 2 ^ n, ?_⟩
    rw [h2, show f = n + (e + 1 - p) by omega, zpow_add₀ (by norm_num)]
    push_cast; rw [zpow_natCast]; ring
  · right
    have hm : (m:ℝ) < 2 ^ p := by exact_mod_cast (le_abs_self m).trans_lt h1
    have hf' : (2:ℝ) ^ f ≤ 2 ^ (e - p) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h3 : (2:ℝ) ^ e = 2 ^ p * 2 ^ (e - p) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; ring
    have h4 : (0:ℝ) < 2 ^ f := by positivity
    have h5 : (0:ℝ) < 2 ^ p := by positivity
    rw [h2, h3]
    calc (m:ℝ) * 2 ^ f < 2 ^ p * 2 ^ f := by gcongr
      _ ≤ _ := by gcongr

private theorem nearest_of_isRnd_pos {p : ℕ} (hp : 1 ≤ p) {x X : ℝ} (hx : 0 < x)
    (h : IsRnd p x X) : IsFloat p X ∧ ∀ z, IsFloat p z → |X - x| ≤ |z - x| := by
  obtain ⟨e, j, h1, h2, h3, h5, h6, h7⟩ := h.pos_data hp hx
  have hu : (0:ℝ) < 2 ^ (e + 1 - p) := by positivity
  have h2p : (2:ℤ) ^ p = 2 * 2 ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel hp]
  have hN0 : (0:ℤ) < 2 ^ (p - 1) := by positivity
  constructor
  · rcases h7.lt_or_eq with hj | hj
    · exact ⟨j, _, by rw [abs_of_nonneg (by omega), h2p]; exact hj, h3⟩
    · refine ⟨1, e + 1, by rw [abs_one, h2p]; omega, ?_⟩
      rw [h3, hj, zpow_add_one₀ (by norm_num), binade_eq e hp]; push_cast; ring
  · intro z hz
    rcases hz.grid_or_lt e with ⟨i, hi⟩ | hlt
    · by_contra hc
      have hc := not_le.mp hc
      have h8 : |X - z| < 1 * (2:ℝ) ^ (e + 1 - p) := by
        have := abs_sub_le X x z
        rw [abs_sub_comm x z] at this; linarith
      have h9 : X - z = ((j - i : ℤ) : ℝ) * (2:ℝ) ^ (e + 1 - p) := by
        rw [h3, hi]; push_cast; ring
      rw [h9, abs_mul, abs_of_pos hu] at h8
      have h10 : |((j - i : ℤ) : ℝ)| < 1 := lt_of_mul_lt_mul_right h8 hu.le
      have h11 : |j - i| < 1 := by exact_mod_cast h10
      have h12 : j = i := by have := Int.abs_lt_one_iff.mp h11; omega
      rw [h3, hi, h12] at hc
      exact lt_irrefl _ hc
    · rw [abs_of_neg (by linarith : z - x < 0)]
      rw [binade_eq e hp] at h1 hlt
      rcases h6.eq_or_lt with hj | hj
      · rw [h3, ← hj, abs_of_nonpos (by linarith)]; linarith
      · have hj' : ((2 ^ (p - 1) : ℤ) : ℝ) + 1 ≤ j := by exact_mod_cast hj
        have := (abs_le.mp h5).2
        have : (((2 ^ (p - 1) : ℤ) : ℝ) + 1) * (2:ℝ) ^ (e + 1 - p) ≤ X := by rw [h3]; gcongr
        linarith

private theorem isRnd_of_nearest_pos {p : ℕ} (hp : 1 ≤ p) {x X : ℝ} (hx : 0 < x)
    (hX : IsFloat p X) (h : ∀ z, IsFloat p z → |X - x| ≤ |z - x|) : IsRnd p x X := by
  obtain ⟨X₀, h0⟩ := exists_isRnd p x
  have hle := h X₀ (nearest_of_isRnd_pos hp hx h0).1
  rcases h0 with ⟨h1, _⟩ | ⟨e, j, h1, h2, h3, h4⟩
  · exact absurd h1 hx.ne'
  rcases hX.grid_or_lt e with ⟨i, hi⟩ | hlt
  · exact Or.inr ⟨e, i, h1, h2, hi, hle.trans h4⟩
  · exfalso
    rw [abs_of_pos hx] at h1
    have h5 := h ((2:ℝ) ^ e) ⟨1, e, by rw [abs_one]; exact one_lt_pow₀ (by norm_num) (by omega),
      by simp⟩
    rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith)] at h5
    linarith

/-- For `p ≥ 1`, `IsRnd p x X` says that `X` is a number with `p` significant bits and that no such number is
nearer to `x`. -/
theorem isRnd_iff_nearest {p : ℕ} (hp : 1 ≤ p) {x X : ℝ} :
    IsRnd p x X ↔ IsFloat p X ∧ ∀ z, IsFloat p z → |X - x| ≤ |z - x| := by
  have h0 : IsFloat p 0 := ⟨0, 0, by simp, by simp⟩
  have hflip : ∀ {a b : ℝ}, |-a - -b| = |a - b| := by
    intro a b; rw [show -a - -b = -(a - b) by ring, abs_neg]
  rcases lt_trichotomy x 0 with hx | hx | hx
  · constructor
    · intro h
      obtain ⟨h1, h2⟩ := nearest_of_isRnd_pos hp (neg_pos.mpr hx) h.neg
      refine ⟨by simpa using h1.neg, fun z hz => ?_⟩
      have := h2 _ hz.neg
      rwa [hflip, hflip] at this
    · rintro ⟨h1, h2⟩
      have := isRnd_of_nearest_pos hp (neg_pos.mpr hx) h1.neg fun z hz => by
        have := h2 _ hz.neg
        rwa [hflip, show |z - -x| = |-z - x| by rw [← hflip, neg_neg]]
      simpa using this.neg
  · subst hx
    constructor
    · intro h
      rw [isRnd_zero h]
      exact ⟨h0, fun z _ => by simp⟩
    · rintro ⟨_, h2⟩
      have := h2 0 h0
      simp only [sub_zero, abs_zero, abs_nonpos_iff] at this
      exact Or.inl ⟨rfl, this⟩
  · exact ⟨nearest_of_isRnd_pos hp hx, fun h => isRnd_of_nearest_pos hp hx h.1 h.2⟩

/-! ### Vectors -/

section Vectors

variable {ι : Type*} [Fintype ι]

private theorem sum_abs_add_sq_le (S g : EuclideanSpace ℝ ι) :
    ∑ i, (|S i| + |g i|) ^ 2 ≤ (‖S‖ + ‖g‖) ^ 2 := by
  let S' : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => |S i|
  let g' : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => |g i|
  have hS : ‖S'‖ = ‖S‖ := by simp [EuclideanSpace.norm_eq, S']
  have hg : ‖g'‖ = ‖g‖ := by simp [EuclideanSpace.norm_eq, g']
  have h := norm_add_le S' g'
  rw [hS, hg] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [EuclideanSpace.real_norm_sq_eq] at h2
  simpa [S', g'] using h2

/-- **Two rounded vectors.** `A` is a rounded vector of `S + g` and `B` is a rounded vector of `S`, coordinate by
coordinate. For `p ≥ 1`: `‖A - B‖² ≤ 3 ‖g‖² + k² (‖S‖ + ‖g‖)²`. -/
theorem norm_rnd_sub_sq_le {p : ℕ} (hp : 1 ≤ p) {S g A B : EuclideanSpace ℝ ι}
    (hA : ∀ i, IsRnd p (S i + g i) (A i)) (hB : ∀ i, IsRnd p (S i) (B i)) :
    ‖A - B‖ ^ 2 ≤ 3 * ‖g‖ ^ 2 + (2 / (2 ^ p + 1)) ^ 2 * (‖S‖ + ‖g‖) ^ 2 := by
  have h1 : ∀ i, (A i - B i) ^ 2 ≤
      3 * g i ^ 2 + (2 / (2 ^ p + 1)) ^ 2 * (|S i| + |g i|) ^ 2 := by
    intro i
    have h := rnd_sub_sq_le hp (hA i) (hB i)
    have hm : max |S i + g i| |S i| ≤ |S i| + |g i| :=
      max_le (abs_add_le _ _) (by linarith [abs_nonneg (g i)])
    have hm2 := pow_le_pow_left₀ ((abs_nonneg _).trans (le_max_right _ _)) hm 2
    rw [add_sub_cancel_left] at h
    refine h.trans ?_
    gcongr
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq g]
  calc ∑ i, (A - B) i ^ 2
      ≤ ∑ i, (3 * g i ^ 2 + (2 / (2 ^ p + 1)) ^ 2 * (|S i| + |g i|) ^ 2) :=
        Finset.sum_le_sum fun i _ => by simpa using h1 i
    _ = 3 * ∑ i, g i ^ 2 + (2 / (2 ^ p + 1)) ^ 2 * ∑ i, (|S i| + |g i|) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by gcongr; exact sum_abs_add_sq_le S g

/-- The relative error of a rounded vector in the Euclidean norm is at most `1 / (2 ^ p + 1)`. -/
theorem norm_rnd_sub_self_le {p : ℕ} (hp : 1 ≤ p) {S B : EuclideanSpace ℝ ι}
    (hB : ∀ i, IsRnd p (S i) (B i)) : ‖B - S‖ ≤ ‖S‖ / (2 ^ p + 1) := by
  have hd : (0:ℝ) < 2 ^ p + 1 := by positivity
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [div_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq S, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have := pow_le_pow_left₀ (abs_nonneg _) ((hB i).abs_sub_le hp) 2
  rw [div_pow, sq_abs, sq_abs] at this
  simpa using this

/-- The root factor `√(3 + k² n²)` with `k = 2 / (2 ^ p + 1)`. -/
noncomputable def rootFactor (p n : ℕ) : ℝ := √(3 + (2 / (2 ^ p + 1)) ^ 2 * (n:ℝ) ^ 2)

/-- The linear factor `1 + (2 n - 1) / (2 ^ p + 1)`. -/
noncomputable def linearFactor (p n : ℕ) : ℝ := 1 + (2 * n - 1) / (2 ^ p + 1)

variable {p n : ℕ} {C : ℝ} {S g A B : EuclideanSpace ℝ ι}

/-- **The root bound.** `S` has norm at most `(n - 1) C` (for example a sum of `n - 1` clipped vectors), and `g` has norm
at most `C`. Then the rounded vectors of `S + g` and `S` have a distance of at most `C √(3 + k² n²)`. The hypotheses
on `S` and `g` need `n ≥ 1` if `C > 0`. -/
theorem norm_rnd_sub_le_root (hp : 1 ≤ p) (hC : 0 ≤ C) (hS : ‖S‖ ≤ (n - 1) * C)
    (hg : ‖g‖ ≤ C) (hA : ∀ i, IsRnd p (S i + g i) (A i)) (hB : ∀ i, IsRnd p (S i) (B i)) :
    ‖A - B‖ ≤ C * √(3 + (2 / (2 ^ p + 1)) ^ 2 * (n:ℝ) ^ 2) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h1 : ‖S‖ + ‖g‖ ≤ n * C := by linarith
  calc _ ≤ _ := norm_rnd_sub_sq_le hp hA hB
    _ ≤ 3 * C ^ 2 + (2 / (2 ^ p + 1)) ^ 2 * (n * C) ^ 2 := by gcongr
    _ = _ := by ring

/-- **The linear bound.** In the setting of `norm_rnd_sub_le_root`, the distance is at most
`C (1 + (2 n - 1) / (2 ^ p + 1))`. This is the relative error of the two vectors and the triangle inequality. -/
theorem norm_rnd_sub_le_linear (hp : 1 ≤ p) (hS : ‖S‖ ≤ (n - 1) * C)
    (hg : ‖g‖ ≤ C) (hA : ∀ i, IsRnd p (S i + g i) (A i)) (hB : ∀ i, IsRnd p (S i) (B i)) :
    ‖A - B‖ ≤ C * (1 + (2 * n - 1) / (2 ^ p + 1)) := by
  have hd : (0:ℝ) < 2 ^ p + 1 := by positivity
  have h1 : ‖A - (S + g)‖ ≤ ‖S + g‖ / (2 ^ p + 1) := norm_rnd_sub_self_le hp hA
  have h2 := norm_rnd_sub_self_le hp hB
  have h3 : ‖S + g‖ ≤ n * C := (norm_add_le _ _).trans (by linarith)
  have h4 : ‖A - (S + g)‖ ≤ n * C / (2 ^ p + 1) := h1.trans (by gcongr)
  have h5 : ‖B - S‖ ≤ (n - 1) * C / (2 ^ p + 1) := h2.trans (by gcongr)
  calc ‖A - B‖ = ‖(A - (S + g)) + g - (B - S)‖ := by congr 1; abel
    _ ≤ ‖A - (S + g)‖ + ‖g‖ + ‖B - S‖ := (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ n * C / (2 ^ p + 1) + C + (n - 1) * C / (2 ^ p + 1) := by gcongr
    _ = _ := by ring

/-- The smaller one of the linear bound and the root bound. -/
theorem norm_rnd_sub_le_min (hp : 1 ≤ p) (hC : 0 ≤ C) (hS : ‖S‖ ≤ (n - 1) * C)
    (hg : ‖g‖ ≤ C) (hA : ∀ i, IsRnd p (S i + g i) (A i)) (hB : ∀ i, IsRnd p (S i) (B i)) :
    ‖A - B‖ ≤ C * min (linearFactor p n) (rootFactor p n) := by
  rw [mul_min_of_nonneg _ _ hC]
  exact le_min (norm_rnd_sub_le_linear hp hS hg hA hB) (norm_rnd_sub_le_root hp hC hS hg hA hB)

/-- The root form is better than the linear form by at most the factor `2 / √3`. -/
theorem linearFactor_le_rootFactor (p n : ℕ) :
    linearFactor p n ≤ 2 / √3 * rootFactor p n := by
  have hd : (0:ℝ) < 2 ^ p + 1 := by positivity
  have h3 : (0:ℝ) < √3 := by positivity
  set t : ℝ := 2 / (2 ^ p + 1) * n with ht
  have ht0 : 0 ≤ t := by positivity
  have h1 : linearFactor p n ≤ 1 + t := by
    have : 1 + t - linearFactor p n = 1 / (2 ^ p + 1) := by
      rw [linearFactor, ht]; field_simp; ring
    have : (0:ℝ) < 1 / (2 ^ p + 1) := by positivity
    linarith
  refine h1.trans (le_of_sq_le_sq ?_ (by unfold rootFactor; positivity))
  have s1 : √(3:ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s2 : rootFactor p n ^ 2 = 3 + t ^ 2 := by
    rw [rootFactor, Real.sq_sqrt (by positivity), ht, mul_pow]
  rw [mul_pow, div_pow, s1, s2]
  nlinarith [sq_nonneg (t - 3)]

/-- The root bound with `n - 1` in the place of `n` and `K²` in the place of `k²`, for `p ≥ 3`. -/
theorem norm_rnd_sub_le_root_min (hp : 3 ≤ p) (hC : 0 ≤ C) (hn : 1 ≤ n)
    (hS : ‖S‖ ≤ (n - 1) * C) (hg : ‖g‖ ≤ C) (hA : ∀ i, IsRnd p (S i + g i) (A i))
    (hB : ∀ i, IsRnd p (S i) (B i)) :
    ‖A - B‖ ≤ C * √(3 + minCoeff p * ((n:ℝ) - 1) ^ 2) := by
  have hK : 0 ≤ minCoeff p := (sq_nonneg _).trans (factor_sq_le_minCoeff (by omega))
  have hn' : (0:ℝ) ≤ n - 1 := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h1 : ∀ i, (A i - B i) ^ 2 ≤ 3 * g i ^ 2 + minCoeff p * S i ^ 2 := by
    intro i
    have h := rnd_sub_sq_le_min hp (hA i) (hB i)
    have hm2 := pow_le_pow_left₀ (le_min (abs_nonneg _) (abs_nonneg _))
      (min_le_right |S i + g i| |S i|) 2
    rw [sq_abs] at hm2
    rw [add_sub_cancel_left] at h
    exact h.trans (by gcongr)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc ‖A - B‖ ^ 2 = ∑ i, (A - B) i ^ 2 := EuclideanSpace.real_norm_sq_eq _
    _ ≤ ∑ i, (3 * g i ^ 2 + minCoeff p * S i ^ 2) :=
        Finset.sum_le_sum fun i _ => by simpa using h1 i
    _ = 3 * ‖g‖ ^ 2 + minCoeff p * ‖S‖ ^ 2 := by
        rw [Finset.sum_add_distrib, EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 3 * C ^ 2 + minCoeff p * ((n - 1) * C) ^ 2 := by gcongr
    _ = _ := by ring

end Vectors

/-! ### Examples -/

/-- If the binade of the positive number `x` is known, then the exponent in `IsRnd` is known. -/
theorem isRnd_iff_of_binade {p : ℕ} {e : ℤ} {x X : ℝ} (h1 : (2:ℝ) ^ e ≤ x)
    (h2 : x < (2:ℝ) ^ (e + 1)) :
    IsRnd p x X ↔ ∃ j : ℤ, X = j * (2:ℝ) ^ (e + 1 - p) ∧ |X - x| ≤ (2:ℝ) ^ (e - p) := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) h1
  constructor
  · rintro (⟨h, _⟩ | ⟨e', j, g1, g2, g3, g4⟩)
    · exact absurd h hx.ne'
    · rw [abs_of_pos hx] at g1 g2
      have a1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp (g1.trans_lt h2)
      have a2 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp (h1.trans_lt g2)
      obtain rfl : e' = e := by omega
      exact ⟨j, g3, g4⟩
  · rintro ⟨j, g3, g4⟩
    exact Or.inr ⟨e, j, by rwa [abs_of_pos hx], by rwa [abs_of_pos hx], g3, g4⟩

/-- Rounding to 8 bits in the binade `[4096, 8192)`: the step is 32. -/
private theorem isRnd_eight_4096 {x X : ℝ} (h1 : 4096 ≤ x) (h2 : x < 8192) :
    IsRnd 8 x X ↔ ∃ j : ℤ, X = j * 32 ∧ |X - x| ≤ 16 := by
  rw [isRnd_iff_of_binade (e := 12) (by norm_num; exact h1) (by norm_num; exact h2)]
  norm_num

/-- Rounding to 8 bits in the binade `[256, 512)`: the step is 2. -/
private theorem isRnd_eight_256 {x X : ℝ} (h1 : 256 ≤ x) (h2 : x < 512) :
    IsRnd 8 x X ↔ ∃ j : ℤ, X = j * 2 ∧ |X - x| ≤ 1 := by
  rw [isRnd_iff_of_binade (e := 8) (by norm_num; exact h1) (by norm_num; exact h2)]
  norm_num

/-- If only one multiple `m s` of the step `s` is near `x`, then it is the rounded value. -/
private theorem unique_multiple {m : ℤ} {s x X : ℝ} (hs : 0 < s)
    (h1 : x + s / 2 < (m + 1) * s) (h2 : (m - 1) * s < x - s / 2) (h3 : |m * s - x| ≤ s / 2) :
    (∃ j : ℤ, X = j * s ∧ |X - x| ≤ s / 2) ↔ X = m * s := by
  constructor
  · rintro ⟨j, hj, h⟩
    rw [hj] at h
    have h := abs_le.mp h
    have a1 : (j:ℝ) < m + 1 := lt_of_mul_lt_mul_right (by linarith) hs.le
    have a2 : (m:ℝ) - 1 < j := lt_of_mul_lt_mul_right (by linarith) hs.le
    have b1 : j < m + 1 := by exact_mod_cast a1
    have b2 : m - 1 < j := by exact_mod_cast a2
    rw [hj, show j = m by omega]
  · rintro rfl
    exact ⟨m, rfl, h3⟩

/-- With 8 bits, the only rounded value of 4113 is 4128. -/
theorem isRnd_eight_4113 {X : ℝ} : IsRnd 8 4113 X ↔ X = 4128 := by
  rw [isRnd_eight_4096 (by norm_num) (by norm_num)]
  have := unique_multiple (m := 129) (s := 32) (x := 4113) (X := X) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [abs_le])
  norm_num at this ⊢; exact this

/-- With 8 bits, 4112 is a tie: 4096 (the choice of "ties to even") and 4128 are rounded values. -/
theorem isRnd_eight_4112 : IsRnd 8 4112 4096 ∧ IsRnd 8 4112 4128 := by
  rw [isRnd_eight_4096 (by norm_num) (by norm_num), isRnd_eight_4096 (by norm_num) (by norm_num)]
  exact ⟨⟨128, by norm_num, by norm_num⟩, ⟨129, by norm_num, by norm_num⟩⟩

/-- With 8 bits, 256 is a rounded value of 257 (the choice of "ties to even"). -/
theorem isRnd_eight_257 : IsRnd 8 257 256 := by
  rw [isRnd_eight_256 (by norm_num) (by norm_num)]
  exact ⟨128, by norm_num, by norm_num⟩

/-- The sum of 4113 numbers `1 - 1 / 8226` is `4112.5`. With 8 bits its only rounded value is 4128. -/
theorem isRnd_sum_4113 {X : ℝ} : IsRnd 8 (4113 * (1 - 1 / 8226)) X ↔ X = 4128 := by
  rw [isRnd_eight_4096 (by norm_num) (by norm_num)]
  have := unique_multiple (m := 129) (s := 32) (x := 4113 * (1 - 1 / 8226)) (X := X)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [abs_le])
  norm_num at this ⊢; exact this

/-- The sum of 4112 numbers `1 - 1 / 8226` is below 4112. With 8 bits its only rounded value is 4096. -/
theorem isRnd_sum_4112 {X : ℝ} : IsRnd 8 (4112 * (1 - 1 / 8226)) X ↔ X = 4096 := by
  rw [isRnd_eight_4096 (by norm_num) (by norm_num)]
  have := unique_multiple (m := 128) (s := 32) (x := 4112 * (1 - 1 / 8226)) (X := X)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [abs_le])
  norm_num at this ⊢; exact this

/-- The sum of 258 numbers `1 - 1 / 516` is `257.5`. With 8 bits its only rounded value is 258. -/
theorem isRnd_sum_258 {X : ℝ} : IsRnd 8 (258 * (1 - 1 / 516)) X ↔ X = 258 := by
  rw [isRnd_eight_256 (by norm_num) (by norm_num)]
  have := unique_multiple (m := 129) (s := 2) (x := 258 * (1 - 1 / 516)) (X := X)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [abs_le])
  norm_num at this ⊢; exact this

/-- The sum of 257 numbers `1 - 1 / 516` is below 257. With 8 bits its only rounded value is 256. -/
theorem isRnd_sum_257 {X : ℝ} : IsRnd 8 (257 * (1 - 1 / 516)) X ↔ X = 256 := by
  rw [isRnd_eight_256 (by norm_num) (by norm_num)]
  have := unique_multiple (m := 128) (s := 2) (x := 257 * (1 - 1 / 516)) (X := X)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [abs_le])
  norm_num at this ⊢; exact this

/-! ### The Gaussian mechanism -/

section Gaussian

variable {ι : Type*} [Fintype ι]

/-- The data of one step: a finite family (multiset) of at most `n` vectors with norm at most `C`. -/
def ClippedData (ι : Type*) [Fintype ι] (C : ℝ) (n : ℕ) : Type _ :=
  {D : Multiset (EuclideanSpace ℝ ι) // D.card ≤ n ∧ ∀ v ∈ D, ‖v‖ ≤ C}

/-- The data set `D'` is `D` without one record. -/
def RemoveOne {C : ℝ} {n : ℕ} (D D' : ClippedData ι C n) : Prop := ∃ v, D.1 = v ::ₘ D'.1

/-- The exact sum of the clipped vectors. -/
noncomputable def exactSum {C : ℝ} {n : ℕ} (D : ClippedData ι C n) : EuclideanSpace ℝ ι := D.1.sum

/-- The function `Q` on each coordinate of a vector. -/
noncomputable def roundVec (Q : ℝ → ℝ) (v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => Q (v i)

private theorem norm_multiset_sum_le {C : ℝ} (s : Multiset (EuclideanSpace ℝ ι))
    (h : ∀ v ∈ s, ‖v‖ ≤ C) : ‖s.sum‖ ≤ s.card * C := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    have h1 := h a (Multiset.mem_cons_self a s)
    have h2 := ih fun v hv => h v (Multiset.mem_cons_of_mem hv)
    have h3 := norm_add_le a s.sum
    push_cast; linarith

variable {C : ℝ} {p n : ℕ}

/-- The exact sum has sensitivity `C` for the removal or the addition of one record. -/
theorem sens_exactSum : Sens (fun D D' : ClippedData ι C n => RemoveOne D D' ∨ RemoveOne D' D) C
    exactSum := by
  have key : ∀ D D' : ClippedData ι C n, RemoveOne D D' → dist (exactSum D) (exactSum D') ≤ C := by
    rintro D D' ⟨v, hv⟩
    have : exactSum D - exactSum D' = v := by simp [exactSum, hv]
    rw [dist_eq_norm, this]
    exact D.2.2 v (by rw [hv]; exact Multiset.mem_cons_self _ _)
  rintro D D' (h | h)
  · exact key D D' h
  · rw [dist_comm]; exact key D' D h

/-- **The sensitivity of the rounded sum.** For the removal or the addition of one record, the rounded sum of at most `n`
clipped vectors has sensitivity at most `C` times the smaller one of the two factors. -/
theorem sens_roundVec_exactSum (hp : 1 ≤ p) (hC : 0 ≤ C) {Q : ℝ → ℝ}
    (hQ : ∀ x, IsRnd p x (Q x)) :
    Sens (fun D D' : ClippedData ι C n => RemoveOne D D' ∨ RemoveOne D' D)
      (C * min (linearFactor p n) (rootFactor p n)) (fun D => roundVec Q (exactSum D)) := by
  have key : ∀ D D' : ClippedData ι C n, RemoveOne D D' →
      dist (roundVec Q (exactSum D)) (roundVec Q (exactSum D')) ≤
        C * min (linearFactor p n) (rootFactor p n) := by
    rintro D D' ⟨v, hv⟩
    have hsum : exactSum D = exactSum D' + v := by simp [exactSum, hv, add_comm]
    have hcard : ((D'.1.card : ℕ) : ℝ) ≤ n - 1 := by
      have := D.2.1
      rw [hv, Multiset.card_cons] at this
      have : ((D'.1.card + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
      push_cast at this; linarith
    rw [dist_eq_norm, hsum]
    refine norm_rnd_sub_le_min (S := exactSum D') (g := v) hp hC ?_ ?_
      (fun i => hQ _) (fun i => hQ _)
    · exact (norm_multiset_sum_le _ D'.2.2).trans (by gcongr)
    · exact D.2.2 v (by rw [hv]; exact Multiset.mem_cons_self _ _)
  rintro D D' (h | h)
  · exact key D D' h
  · rw [dist_comm]; exact key D' D h

/-- One step: the exact sum, one cast of each coordinate with `Q`, and then the noise `N(0, σ² I)`. -/
noncomputable def castThenNoise (Q : ℝ → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ClippedData ι C n → MeasureTheory.Measure (EuclideanSpace ℝ ι) :=
  (ShiftNoise.ofGDP (isoGaussian (EuclideanSpace ℝ ι) σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
    fun D => roundVec Q (exactSum D)

/-- One step without a cast: the exact sum plus the noise `N(0, σ² I)`. -/
noncomputable def noiseOnExactSum {σ : ℝ} (hσ : 0 < σ) :
    ClippedData ι C n → MeasureTheory.Measure (EuclideanSpace ℝ ι) :=
  (ShiftNoise.ofGDP (isoGaussian (EuclideanSpace ℝ ι) σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
    exactSum

/-- **Upper bound for one step.** The rounded sum plus `N(0, σ² I)` is `(C F / σ)`-GDP, where `F` is the smaller one of the
linear factor and the root factor. -/
theorem castThenNoise_gdp (hp : 1 ≤ p) (hC : 0 ≤ C) {Q : ℝ → ℝ} (hQ : ∀ x, IsRnd p x (Q x))
    {σ : ℝ} (hσ : 0 < σ) :
    DP (fun D D' : ClippedData ι C n => RemoveOne D D' ∨ RemoveOne D' D)
      (Curve.gdp (C * min (linearFactor p n) (rootFactor p n) / σ)) (castThenNoise Q hσ) :=
  gaussian_mechanism_gdp_iso hσ (sens_roundVec_exactSum hp hC hQ)

/-- The upper bound for one step with the root factor: `(C √(3 + k² n²) / σ)`-GDP. -/
theorem castThenNoise_gdp_root (hp : 1 ≤ p) (hC : 0 ≤ C) {Q : ℝ → ℝ}
    (hQ : ∀ x, IsRnd p x (Q x)) {σ : ℝ} (hσ : 0 < σ) :
    DP (fun D D' : ClippedData ι C n => RemoveOne D D' ∨ RemoveOne D' D)
      (Curve.gdp (C * √(3 + (2 / (2 ^ p + 1)) ^ 2 * (n:ℝ) ^ 2) / σ)) (castThenNoise Q hσ) :=
  gaussian_mechanism_gdp_iso hσ ((sens_roundVec_exactSum hp hC hQ).mono
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC))

/-- **The corrected noise multiplier.** The noise has the standard deviation `τ C`. Then one step is `(1 / τ')`-GDP, where
`τ' = τ / F` is the noise multiplier `τ` divided by the smaller one of the two factors. -/
theorem castThenNoise_gdp_corrected (hp : 1 ≤ p) (hC : 0 < C) {Q : ℝ → ℝ}
    (hQ : ∀ x, IsRnd p x (Q x)) {τ : ℝ} (hσ : 0 < τ * C) :
    DP (fun D D' : ClippedData ι C n => RemoveOne D D' ∨ RemoveOne D' D)
      (Curve.gdp (1 / (τ / min (linearFactor p n) (rootFactor p n)))) (castThenNoise Q hσ) := by
  have h := castThenNoise_gdp (ι := ι) (n := n) hp hC.le hQ hσ
  have e : C * min (linearFactor p n) (rootFactor p n) / (τ * C) =
      1 / (τ / min (linearFactor p n) (rootFactor p n)) := by
    rw [one_div_div, mul_comm τ C, mul_div_mul_left _ _ hC.ne']
  rwa [e] at h

/-- **Noise before the cast.** Noise on the exact sum, and then a measurable map `q` (for example a cast), is `(C / σ)`-GDP.
This is post-processing. -/
theorem noise_before_cast_gdp {σ : ℝ} (hσ : 0 < σ) {Ω : Type*} [MeasurableSpace Ω]
    {q : EuclideanSpace ℝ ι → Ω} (hq : Measurable q) :
    DP (fun D D' : ClippedData ι C n => RemoveOne D D' ∨ RemoveOne D' D)
      (Curve.gdp (C / σ)) (fun D => (noiseOnExactSum hσ D).map q) :=
  DP.postprocess (gaussian_mechanism_gdp_iso hσ sens_exactSum) hq

/-! ### The example of 4113 records as a lower bound -/

private noncomputable def exampleVec : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ => 1 - 1 / 8226

private theorem norm_exampleVec_le : ‖exampleVec‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [exampleVec, Finset.univ_unique, Finset.sum_singleton, Real.norm_eq_abs, sq_abs]
  rw [Real.sqrt_sq (by norm_num)]; norm_num

/-- The data set of `m` equal records. -/
private noncomputable def exampleData {n : ℕ} (m : ℕ) (h : m ≤ n) :
    ClippedData (Fin 1) 1 n :=
  ⟨Multiset.replicate m exampleVec, by simpa using h, fun v hv => by
    rw [Multiset.eq_of_mem_replicate hv]; exact norm_exampleVec_le⟩

private theorem exactSum_exampleData {n : ℕ} (m : ℕ) (h : m ≤ n) (i : Fin 1) :
    exactSum (exampleData m h) i = m * (1 - 1 / 8226) := by
  simp [exactSum, exampleData, exampleVec, Multiset.sum_replicate]

/-- With 8 bits, clip norm 1, dimension 1 and a cap of at least 4113 records, two neighbouring data sets have rounded sums
with the distance 32, for each rounding function. -/
theorem exists_dist_eq_32 {n : ℕ} (hn : 4113 ≤ n) {Q : ℝ → ℝ} (hQ : ∀ x, IsRnd 8 x (Q x)) :
    ∃ D D' : ClippedData (Fin 1) 1 n, RemoveOne D D' ∧
      dist (roundVec Q (exactSum D)) (roundVec Q (exactSum D')) = 32 := by
  refine ⟨exampleData 4113 hn, exampleData 4112 (by omega),
    ⟨exampleVec, Multiset.replicate_succ _ _⟩, ?_⟩
  have h1 : Q (((4113 : ℕ) : ℝ) * (1 - 1 / 8226)) = 4128 :=
    isRnd_sum_4113.mp (by exact_mod_cast hQ _)
  have h2 : Q (((4112 : ℕ) : ℝ) * (1 - 1 / 8226)) = 4096 :=
    isRnd_sum_4112.mp (by exact_mod_cast hQ _)
  rw [EuclideanSpace.dist_eq]
  simp only [roundVec, exactSum_exampleData, h1, h2, Finset.univ_unique, Finset.sum_singleton]
  rw [Real.sqrt_sq dist_nonneg, Real.dist_eq]; norm_num

/-- **An example as a lower bound.** With 8 bits, clip norm 1, dimension 1 and a cap of at least 4113 records: if one step is
`μ`-GDP for the removal of one record, then `μ ≥ 32 / σ`. -/
theorem castThenNoise_gdp_lower {n : ℕ} (hn : 4113 ≤ n) {Q : ℝ → ℝ}
    (hQ : ∀ x, IsRnd 8 x (Q x)) {σ : ℝ} (hσ : 0 < σ) {μ : ℝ}
    (h : DP (RemoveOne (ι := Fin 1) (C := 1) (n := n)) (Curve.gdp μ) (castThenNoise Q hσ)) :
    32 / σ ≤ μ := by
  obtain ⟨D, D', hDD, hd⟩ := exists_dist_eq_32 hn hQ
  rw [← hd]
  exact gaussian_mechanism_gdp_lower (f := fun D => roundVec Q (exactSum D)) hσ hDD
    (dist_pos.mp (by rw [hd]; norm_num)) h

/-- In the setting of `castThenNoise_gdp_lower`, one step is not `μ`-GDP for any `μ < 32 / σ`. -/
theorem castThenNoise_not_gdp {n : ℕ} (hn : 4113 ≤ n) {Q : ℝ → ℝ}
    (hQ : ∀ x, IsRnd 8 x (Q x)) {σ : ℝ} (hσ : 0 < σ) {μ : ℝ} (hμ : μ < 32 / σ) :
    ¬ DP (RemoveOne (ι := Fin 1) (C := 1) (n := n)) (Curve.gdp μ) (castThenNoise Q hσ) :=
  fun h => absurd (castThenNoise_gdp_lower hn hQ hσ h) (not_le.mpr hμ)

end Gaussian

end LowPrecision
end DPLean
