import DPLean.PostTraining.RewardBaselines

/-!
# Batch whitening when one patient owns several prompts

One policy gradient update uses the rewards of the whole batch. Deleting a patient removes
`r` rollouts and leaves `m` rollouts. Write `n = m + r`. The retained rewards and scores stay
fixed. Both the mean and the population standard deviation are computed again.

| Choice | Definition |
|---|---|
| Adjacency | Add or remove all prompts of one patient, with all their rollouts; at least one prompt remains |
| Observer | One update, with isotropic Gaussian noise in `patient_gdp_iff` |
| Sampling | One full batch, no sampling |
| Scores | One arbitrary vector per rollout, clipped to the ball of radius `C` |
| Coefficient | `white c` subtracts the mean and divides by the deviation plus `c` |
| Construction | Multiply each clipped score by its coefficient, sum and divide by public `G` (or by the current rollout count, only in the part on a positive stabiliser) |

Zero deviation gives zero coefficients. The statistic `change c x` is the sum of the absolute
changes in coefficients, with zeros on the deleted block in the smaller batch.

## Results

* For finite nonempty rollout types `M` and `R` of sizes `m` and `r`, all real rewards and `c ≥ 0`,
  `change_le_sqrt` gives `√(n(n+m))`. The bound in `change_le_sign` is `signBound m r`, the
  maximum of `√(m²-s²) + √(n(r+s²/m)-(s+t)²)` over sums `s,t` of `m,r` signs.
* With the same sizes and `c = 0`, `sign_isLUB` gives this least upper bound for rewards
  in `[0,1]`. Along the reward sequence of `sign_sequence`, `change 0` converges to this bound.
  For every `η > 0`, `exists_sign_near` gives change above `signBound m r - η`.
  For even `m,r`, `exists_even_near` gives change above `m + √(nr) - η`.
* For binary rewards, `m ≥ 1`, `r ≥ 0` and `c ≥ 0`, `change_le_binary` and `exists_binary_eq`
  give the maximum `2q/(√q + nc)`, with `j = min(r, ⌊n/2⌋)` and `q = j(n-j)`.
  Retained rewards are zero in the witness and exactly `j` deleted rewards are one.
* For disjoint finite prompt sets `S,U`, `G` rollouts per prompt, `m = #S * G`, `r = #U * G`,
  `C ≥ 0`, `c = 0`, real rewards and any real normed space, `update_le` bounds the norm
  of the update difference by `(C/G) change` for `clipThenWhiten`. Given a vector `e`
  of norm `C`, `exists_update_eq` attains it with scores `±e`.
  The transfer also covers empty sets and `G = 0` with Lean's zero division convention.
* For `G ≥ 1`, `C > 0`, `σ > 0`, `c = 0`, rewards in `[0,1]`, a real inner product space of
  positive finite dimension with its Borel measurable space, and any fixed family `P` of
  pairs of prompt counts, `patient_gdp_iff` characterises one release with noise
  `N(0, σ² I)`. For real `μ` it is `μ`-GDP iff `(C/G) signBound m r / σ ≤ μ` for every
  disjoint nonempty pair `S,U` with `P #S #U`.

## With a positive stabiliser

* For finite rollout types, real rewards and `c`, a real normed space and `C ≥ 0`,
  `transfer_divisors` bounds the distance between updates by `C` times the sum of
  absolute differences of the divided coefficients. This holds for all real divisors,
  with zero division giving zero. For every vector `e` of norm `C`, scores `±e` attain
  the bound. With a common public `G > 0`, `transfer_public` gives
  `(C/G) changeR 1 c x`. With `m > 0`, `transfer_counts` uses divisors `n,m` and gives
  `(C/m) changeR (m/n) c x`. Here `changeR` scales the full coefficients by `ρ`
  before subtraction. For all real `c` and rewards, `changeR_one` recovers `change`.
* For `m,r ≥ 1`, rewards in `[0,1]`, `c ≥ 0` and `ρ = 1` or `ρ = m/n`,
  `changeR_le_stabBound` gives the closed-form upper bound `stabBound m r c ρ`.
  Over the same sign sums as `signBound`, multiply the retained square root by
  `(1 - √(2ρc/(1+2c)))²` and the pooled square root by `ρ/(1+2c)` before maximising.
  For all natural `m,r`, `stabBound_zero` gives `stabBound m r 0 1 = signBound m r`.
  Thus the public bound is sharp at `c = 0` for positive sizes by `sign_isLUB`.
* For the same two ratios, even positive sizes, `c > 0` and `0 < h ≤ 1/2`,
  `exists_stab_witness` gives equal halves at `1/2 ± h` on the retained block and
  at zero and one on the deleted block. With `D = √((mh²+r/4)/n)`, its change is
  `mh(1/(h+c) - ρ/(D+c)) + ρr/(2(D+c))`. Under the same conditions,
  `exists_stab_lower` takes `D₀ = √(r/n)/2` and `h = √(c(D₀+c)/ρ) - c`.
  The change is at least `m(1 - √(ρc/(D₀+c)))² + ρr/(2(D+c))`.
* For `G ≥ 1` rollouts per prompt, `c,C ≥ 0`, rewards in `[0,1]`, real `μ`, `σ > 0`
  and a finite dimensional real inner product space with its Borel measurable space,
  `stab_patient_gdp` gives `μ`-GDP for one full batch update with noise `N(0, σ² I)`
  after division. For every disjoint nonempty pair `S,U` with `P #S #U`, require
  `(C/b) stabBound m r c ρ ≤ μσ`, where `m = #S * G` and `r = #U * G`.
  The public choice uses `(b,ρ) = (G,1)`. Actual counts use `(m,m/n)`.

The proof uses `D ≤ 1/2` for the full deviation and keeps the factor `D/(D+c)`
in the pooled estimate. Completing a square bounds the retained term.
If deletion raises the deviation with the public divisor, the sum of squared
changes is at most `r(D/(D+c))²`.

Not in Lean. For `c > 0` a hand argument reduces the maximum to rewards with at most
two levels per block. This gives finitely many nonconvex problems. A feasible value
from numerical optimisation is a lower estimate and can give too little noise.
Numerical only. For both divisors, at the tested `c ≤ 10⁻⁴` the upper bound was
at most 7 per cent above the numerical maximum in the comparisons for
`(n,r) = (512,16), (512,1), (64,4)`. For `c = 10⁻²` and `(n,r) = (512,1)`
it was about 2.1 times the numerical maximum.

Not in Lean. The loss of the per-record bound with shared batch statistics is known.
The within-prompt guarantee of arXiv 2610.07212v1, Theorem 1, is unaffected.
Proposition 6 of arXiv 2403.13041v4 concerns one common scaled point.
We did not find the stabilised deletion bound in the search of 29 December 2026.

## Proof

The inner product of the two whitened vectors is nonnegative. If deletion raises the
deviation, the squares of the changes sum to at most `r`, so the change is at most
`√(nr) ≤ signBound m r`. Otherwise, take the signs of the
coefficient changes and replace the retained signs by their mean to obtain `v`.
The two terms of the sign bound follow by applying the Cauchy Schwarz inequality to
the retained fluctuations and to `v` after centring. For maximising signs `w`, take
`1/2 + (v - t w)/9` as `t` tends to zero through positive values. The retained whitening
cancels the scale and the full whitening is continuous at zero. The GDP lower bound
uses this limit. For binary rewards, complementing the rewards preserves the change.
With the larger fraction of ones in the full batch, only deleted ones can contribute
positive differences. The differences sum to zero.

## Interpretation and limits (not in Lean)

The batch size is private under addition and removal. For a finite nonempty family of
feasible splits the noise depends on the maximum over that family. For even positive
`m,r` and real rewards in `[0,1]`, whitening with `c = 0` costs the order of the whole batch.
With `G ≥ 1` and a vector of norm `C`, the supremum lies between `n C/G` and `√2 n C/G`.
This is a worst case: the score vectors are free, and the approaching rewards are almost
constant on the retained block. For fixed rewards of this kind a positive stabiliser can make
the change much smaller, but the worst rewards then change too. Numerical only: for
`n ∈ {64, 256, 512}` and `r ∈ {1, 4, 16}` the maximum was at most 0.1 per cent below its value at
`c = 0` for `c = 10⁻⁸`, and 1.5 to 8.9 per cent below it for `c = 10⁻⁴`, for both divisors.
Division by the actual count is therefore no remedy: for `(n,r) = (512,16)` and `c = 10⁻⁴`
the numerical maximum was `142.444 C` with public `G = 4` and `1.1428 C` with the actual counts.
With the actual counts the whole update is smaller by the factor `G/m = 4/496`, so the change
relative to the update is about the same.
For comparison, `RewardBaseline.norm_clipThenCentre_sub_le` gives `2(1 - 1/N) C` for
deleting one prompt from `N ≥ 2` prompts. Here `N` counts prompts and `n` counts rollouts.
Numerical only: for a patient with 4 of 128 prompts, `G = 4` and rewards in `[0,1]`, centring
alone changes the update by at most `7.75 C`, against the supremum `148.2552 C` with whitening.
Practical rule: compute the reward statistics inside one prompt group or inside the patient's
own rollouts, or use public statistics. Then deleting a patient does not change the
coefficients of the other rollouts.

Numerical only. The sign value was nondecreasing in each size separately for
`1 ≤ m < 70` and `1 ≤ r < 40`. At fixed `n = 3` it decreases from `3.4142` for `r = 1`
to `2.8284` for `r = 2`. For `m = 496`, `r = 16`, `G = 4` and `c = 0` the binary and real
values divided by `G` are about `44.5421` and `148.2552`.

Not in Lean. By hand, the supremum for real rewards is attained for `m = 1` and is not
attained for `m ≥ 2`. This attainment claim concerns `c = 0` and remains open in Lean.
For positive stabilisers the file gives an upper bound for both divisors and
witnesses for even positive sizes.
For positive stabilisers the exact maximum is not in Lean, and the numerical comparisons above indicate that the upper bound is not sharp.
The results do not cover the sample deviation (divisor `n - 1`), a stabiliser under the root,
private divisors other than the rollout count, correlated score constraints,
repeated updates or sampling.

## Earlier work (not in Lean)

Partly known. The one prompt example in `RewardBaseline.norm_clipThenWhiten_sub_eq`
attains the binary maximum for one deleted prompt (`r = G`, `c = 0`). Proposition 6 of
arXiv 2403.13041v4 bounds the change of one scaled record after a single replacement, using
a minimum deviation. Section III-D of arXiv 2610.07212v1
uses statistics within each prompt group and warns about whitening across prompts, without a number.
No printed privacy guarantee is tested here. We did not find the general deletion formulas
in the arXiv, Zenodo, GitHub and open web searches.
-/

open Finset DPLean.RewardBaseline

namespace DPLean.WhiteningPatientUnit

noncomputable section

variable {I M R : Type*} [Fintype I] [Fintype M] [Fintype R]

/-- Number of rollouts, as a real number. -/
def countR (I : Type*) [Fintype I] : ℝ := Fintype.card I

private theorem count_pos (I : Type*) [Fintype I] [Nonempty I] : 0 < countR I := by
  unfold countR
  positivity

private theorem count_add : countR (M ⊕ R) = countR M + countR R := by
  simp [countR]

/-- Mean over the rollout index type. -/
def rewardMean (x : I → ℝ) : ℝ := (∑ i, x i) / countR I

/-- Population standard deviation over the rollout index type. -/
def rewardSD (x : I → ℝ) : ℝ := √((∑ i, (x i - rewardMean x) ^ 2) / countR I)

/-- Standardised reward with an additive stabiliser. Division by zero gives zero. -/
def white (c : ℝ) (x : I → ℝ) (i : I) : ℝ := (x i - rewardMean x) / (rewardSD x + c)

/-- Coefficient difference, with zero padding for deleted rollouts. -/
def whiteDiff (c : ℝ) (x : M ⊕ R → ℝ) (i : M ⊕ R) : ℝ :=
  white c x i - Sum.elim (white c (x ∘ Sum.inl)) (fun _ => 0) i

/-- Sum of absolute coefficient differences. -/
def change (c : ℝ) (x : M ⊕ R → ℝ) : ℝ := ∑ i, |whiteDiff c x i|

private theorem sd_nn (x : I → ℝ) : 0 ≤ rewardSD x := Real.sqrt_nonneg _

private theorem centered_zero [Nonempty I] (x : I → ℝ) :
    ∑ i, (x i - rewardMean x) = 0 := by
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, rewardMean]
  exact sub_eq_zero.mpr (mul_div_cancel₀ _ (count_pos I).ne').symm

private theorem white_zero [Nonempty I] (x : I → ℝ) (c : ℝ) : ∑ i, white c x i = 0 := by
  simp only [white, ← sum_div, centered_zero, zero_div]

private theorem energy [Nonempty I] (x : I → ℝ) :
    ∑ i, (x i - rewardMean x) ^ 2 = countR I * rewardSD x ^ 2 := by
  have hi := count_pos I
  rw [rewardSD, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hi.ne']

private theorem energy_white [Nonempty I] (x : I → ℝ) (c : ℝ) :
    ∑ i, white c x i ^ 2 = countR I * (rewardSD x / (rewardSD x + c)) ^ 2 := by
  simp only [white, div_pow, ← sum_div, energy, mul_div_assoc]

private theorem energy_le [Nonempty I] (x : I → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ i, white c x i ^ 2 ≤ countR I := by
  rw [energy_white]
  have hd := sd_nn x
  exact mul_le_of_le_one_right (count_pos I).le
    (pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity)))

variable [Nonempty M]

private theorem shift_energy (x : M ⊕ R → ℝ) (c : ℝ) :
    let y := x ∘ Sum.inl
    ∑ i, whiteDiff c x i ^ 2 = (∑ i, white c x i ^ 2) + (∑ j, white c y j ^ 2) -
      2 * ((∑ j, (y j - rewardMean y) ^ 2) / (rewardSD x + c) / (rewardSD y + c)) := by
  intro y
  have h : ∑ j : M, white c x (.inl j) * white c y j =
      (∑ j, (y j - rewardMean y) ^ 2) / (rewardSD x + c) / (rewardSD y + c) := by
    have e : ∀ j : M, white c x (.inl j) * white c y j =
        ((y j - rewardMean y) ^ 2 + (rewardMean y - rewardMean x) * (y j - rewardMean y)) /
          (rewardSD x + c) / (rewardSD y + c) := by
      intro j
      unfold white
      change (y j - _) / _ * _ = _
      ring
    simp only [e, ← sum_div, sum_add_distrib, ← mul_sum, centered_zero, mul_zero, add_zero]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type (f := fun i => white c x i ^ 2), ← h]
  simp only [whiteDiff, Sum.elim_inl, Sum.elim_inr, sub_zero, sub_sq, sum_add_distrib,
    sum_sub_distrib, mul_assoc, ← mul_sum, y]
  ring

/-- All real rewards and any nonnegative stabiliser. -/
theorem change_le_sqrt [Nonempty R] (x : M ⊕ R → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    change c x ≤ √(countR (M ⊕ R) * (countR (M ⊕ R) + countR M)) := by
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |whiteDiff c x i|)
  simp only [sq_abs, card_univ] at h
  apply Real.le_sqrt_of_sq_le
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (count_pos (M ⊕ R)).le)
  rw [shift_energy]
  have hd := sd_nn x
  have he := sd_nn (x ∘ Sum.inl)
  exact (sub_le_self _ (by positivity)).trans (add_le_add (energy_le _ hc) (energy_le _ hc))

/-! ### Binary rewards -/

/-- Size of the deleted subset receiving reward one in the attaining batch. -/
def onesTarget (m r : ℕ) : ℕ := min r ((m + r) / 2)

/-- Change for a batch of size `n` with `h` ones, all deleted. -/
def binaryValue (n h c : ℝ) : ℝ :=
  2 * (h * (n - h)) / (√(h * (n - h)) + n * c)

/-- Binary change with the specified number of retained and deleted rollouts. -/
def binaryBound (m r : ℕ) (c : ℝ) : ℝ := binaryValue (m + r : ℕ) (onesTarget m r) c

private def binaryRate (p c : ℝ) : ℝ := (1 - p) / (√(p * (1 - p)) + c)

private theorem rate_le {p q c : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ 1) (hc : 0 ≤ c) :
    binaryRate q c ≤ binaryRate p c := by
  have hp1 := sub_nonneg.mpr (hpq.trans hq)
  have hq1 := sub_nonneg.mpr hq
  unfold binaryRate
  rcases hq.eq_or_lt with h | h
  · rw [h, sub_self, zero_div]
    positivity
  have hp' := sub_pos.mpr (hpq.trans_lt h)
  have hq' := sub_pos.mpr h
  have hq0 := hp.trans_le hpq
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hs : (1 - q) * √(p * (1 - p)) ≤ (1 - p) * √(q * (1 - q)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith only [mul_nonneg (mul_nonneg hp1 hq1) (sub_nonneg.mpr hpq)]
  nlinarith only [hs, mul_le_mul_of_nonneg_right hpq hc]

private theorem rate_eq {n h : ℝ} (hn : 0 < n) (hh : 0 ≤ h) (hh' : h ≤ n) (c : ℝ) :
    2 * h * binaryRate (h / n) c = binaryValue n h c := by
  have e : h / n * (1 - h / n) = h * (n - h) / n ^ 2 := by field_simp
  unfold binaryRate binaryValue
  rw [e, Real.sqrt_div (mul_nonneg hh (sub_nonneg.mpr hh')), Real.sqrt_sq hn.le]
  rw [show √(h * (n - h)) / n + c = (√(h * (n - h)) + n * c) / n by field_simp]
  rw [div_div_eq_mul_div]
  field_simp

private theorem binaryValue_le {h m r : ℕ} (hh : h ≤ r) {c : ℝ} (hc : 0 ≤ c) :
    binaryValue (m + r : ℕ) h c ≤ binaryBound m r c := by
  let j := onesTarget m r
  let n := m + r
  have hj : j ≤ n := by unfold j onesTarget n; omega
  have hhn : h ≤ n := by unfold n; omega
  have hprod : h * (n - h) ≤ j * (n - j) := by
    have hh₂ : min h (n - h) ≤ j := by unfold j onesTarget n; omega
    have hj₂ : 2 * j ≤ n := by unfold j onesTarget n; omega
    zify [hhn, hj]
    rcases le_or_gt h j with e | e
    · nlinarith [mul_nonneg (show 0 ≤ (j : ℤ) - h by omega) (show 0 ≤ (n : ℤ) - j - h by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ (h : ℤ) - j by omega) (show 0 ≤ (h : ℤ) + j - n by omega)]
  have hp : (h : ℝ) * (n - (h : ℝ)) ≤ j * (n - (j : ℝ)) := by
    rw [← Nat.cast_sub hhn, ← Nat.cast_sub hj]
    exact_mod_cast hprod
  have hp0 : (0 : ℝ) ≤ h * (n - (h : ℝ)) := by rw [← Nat.cast_sub hhn]; positivity
  let a := (h : ℝ) * (n - (h : ℝ))
  let b := (j : ℝ) * (n - (j : ℝ))
  change 2 * a / (√a + n * c) ≤ 2 * b / (√b + n * c)
  change a ≤ b at hp
  change 0 ≤ a at hp0
  have hb := hp0.trans hp
  rcases hp0.eq_or_lt with ha | ha
  · rw [← ha, mul_zero, zero_div]
    positivity
  have hb' := ha.trans_le hp
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hs : a * √b ≤ b * √a := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow a, mul_pow b, Real.sq_sqrt hb, Real.sq_sqrt hp0]
    nlinarith only [mul_le_mul_of_nonneg_right hp (mul_nonneg hp0 hb)]
  nlinarith only [hs, mul_le_mul_of_nonneg_right hp (show 0 ≤ (n : ℝ) * c by positivity)]

private theorem binary_facts [Nonempty I] {x : I → ℝ} (hx : ∀ i, x i = 0 ∨ x i = 1) :
    0 ≤ rewardMean x ∧ rewardMean x ≤ 1 ∧
    rewardSD x = √(rewardMean x * (1 - rewardMean x)) := by
  have hi := count_pos I
  have h0 : 0 ≤ ∑ i, x i := sum_nonneg fun i _ => by rcases hx i with h | h <;> simp [h]
  have h1 : ∑ i, x i ≤ countR I := by
    simpa [countR] using sum_le_sum (s := univ) (f := x) (g := fun _ => (1 : ℝ))
      (fun i _ => by rcases hx i with h | h <;> simp [h])
  refine ⟨div_nonneg h0 hi.le, div_le_one_of_le₀ h1 hi.le, ?_⟩
  have e : ∀ i, x i ^ 2 = x i := fun i => by rcases hx i with h | h <;> simp [h]
  unfold rewardSD
  congr 1
  simp only [sub_sq, e, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    card_univ, nsmul_eq_mul, rewardMean]
  change (_ - _ + countR I * _) / _ = _
  field_simp
  ring

private theorem mean_pos [Nonempty I] {x : I → ℝ} (hx : ∀ i, x i = 0 ∨ x i = 1)
    {i : I} (hi : x i = 1) : 0 < rewardMean x := by
  apply div_pos _ (count_pos I)
  exact sum_pos' (fun j _ => by rcases hx j with h | h <;> simp [h])
    ⟨i, mem_univ _, by simp [hi]⟩

private theorem mean_flip [Nonempty I] (x : I → ℝ) :
    rewardMean (fun i => 1 - x i) = 1 - rewardMean x := by
  have hi := count_pos I
  simp only [rewardMean, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  change (countR I - _) / _ = _
  field_simp

private theorem white_flip [Nonempty I] (x : I → ℝ) (i : I) (c : ℝ) :
    white c (fun i => 1 - x i) i = -white c x i := by
  have e : ∀ i, 1 - x i - (1 - rewardMean x) = -(x i - rewardMean x) := by intro i; ring
  simp only [white, rewardSD, mean_flip, e, neg_sq, neg_div]

omit [Fintype I] in
private theorem flip_binary {x : I → ℝ} (hx : ∀ i, x i = 0 ∨ x i = 1) :
    ∀ i, 1 - x i = 0 ∨ 1 - x i = 1 := by
  intro i
  rcases hx i with h | h <;> simp [h]

private theorem white_one [Nonempty I] {x : I → ℝ} (hx : ∀ i, x i = 0 ∨ x i = 1)
    {i : I} (hi : x i = 1) (c : ℝ) : white c x i = binaryRate (rewardMean x) c := by
  rw [white, hi, (binary_facts hx).2.2, binaryRate]

private theorem kept_nonpos {x : M ⊕ R → ℝ} (hx : ∀ i, x i = 0 ∨ x i = 1)
    {c : ℝ} (hc : 0 ≤ c) (hp : rewardMean (x ∘ Sum.inl) ≤ rewardMean x) (i : M) :
    whiteDiff c x (.inl i) ≤ 0 := by
  let y := x ∘ Sum.inl
  have hy : ∀ i, y i = 0 ∨ y i = 1 := fun i => hx (.inl i)
  change white c x (.inl i) - white c y i ≤ 0
  apply sub_nonpos.mpr
  rcases hx (.inl i) with h | h
  · have hx' := flip_binary hx
    have hy' := flip_binary hy
    have hz : 1 - x (.inl i) = 1 := by rw [h, sub_zero]
    rw [← neg_le_neg_iff, ← white_flip y, ← white_flip x, white_one hx' hz,
      white_one hy' (i := i) hz]
    apply rate_le (mean_pos hx' hz) _ (binary_facts hy').2.1 hc
    rw [mean_flip, mean_flip]
    exact sub_le_sub_left hp _
  · rw [white_one hx h, white_one hy (i := i) h]
    exact rate_le (mean_pos hy (i := i) h) hp (binary_facts hx).2.1 hc

private theorem binary_formula {x : M ⊕ R → ℝ} (hx : ∀ i, x i = 0 ∨ x i = 1)
    {c : ℝ} (hc : 0 ≤ c) (hp : rewardMean (x ∘ Sum.inl) ≤ rewardMean x) :
    change c x = 2 * (∑ j, x (.inr j)) * binaryRate (rewardMean x) c := by
  have h0 : ∑ i, whiteDiff c x i = 0 := by
    rw [show (∑ i, whiteDiff c x i) = (∑ i, white c x i) -
        ∑ i : M ⊕ R, Sum.elim (white c (x ∘ Sum.inl)) (fun _ => 0) i from sum_sub_distrib _ _]
    simp [Fintype.sum_sum_type (f := Sum.elim (white c (x ∘ Sum.inl)) (fun _ : R => 0)), white_zero]
  have h1 : ∀ j : R, |whiteDiff c x (.inr j)| + whiteDiff c x (.inr j) =
      2 * x (.inr j) * binaryRate (rewardMean x) c := by
    intro j
    simp only [whiteDiff, Sum.elim_inr, sub_zero]
    rcases hx (.inr j) with h | h
    · have he : white c x (.inr j) ≤ 0 := by
        rw [white, h]
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (binary_facts hx).1)
          (add_nonneg (sd_nn _) hc)
      rw [abs_of_nonpos he, h]
      ring
    · have he : 0 ≤ white c x (.inr j) := by
        rw [white, h]
        exact div_nonneg (sub_nonneg.mpr (binary_facts hx).2.1) (add_nonneg (sd_nn _) hc)
      rw [abs_of_nonneg he, white_one hx h, h]
      ring
  have h2 : ∀ i : M, |whiteDiff c x (.inl i)| + whiteDiff c x (.inl i) = 0 := by
    intro i
    rw [abs_of_nonpos (kept_nonpos hx hc hp i), neg_add_cancel]
  rw [change, ← add_zero (∑ i, |whiteDiff c x i|), ← h0, ← sum_add_distrib, Fintype.sum_sum_type]
  simp only [h1, h2, sum_const_zero, zero_add, ← sum_mul, ← mul_sum]

private theorem binary_upper {x : M ⊕ R → ℝ} (hx : ∀ i, x i = 0 ∨ x i = 1)
    {c : ℝ} (hc : 0 ≤ c) (hp : rewardMean (x ∘ Sum.inl) ≤ rewardMean x) :
    change c x ≤ binaryBound (Fintype.card M) (Fintype.card R) c := by
  classical
  let h := #(univ.filter fun j : R => x (.inr j) = 1)
  have hh : h ≤ Fintype.card R := card_filter_le _ _ |>.trans_eq card_univ
  have he : ∑ j : R, x (.inr j) = (h : ℝ) := by
    have e : ∀ j : R, x (.inr j) = if x (.inr j) = 1 then (1 : ℝ) else 0 := by
      intro j
      rcases hx (.inr j) with h | h <;> simp [h]
    rw [sum_congr rfl fun j _ => e j, sum_boole]
  have hn := count_pos (M ⊕ R)
  have hh' : (h : ℝ) ≤ countR (M ⊕ R) := by
    unfold countR
    rw [Fintype.card_sum]
    exact_mod_cast hh.trans (Nat.le_add_left _ _)
  have hm : (h : ℝ) / countR (M ⊕ R) ≤ rewardMean x := by
    rw [rewardMean, Fintype.sum_sum_type, he]
    apply div_le_div_of_nonneg_right _ hn.le
    exact le_add_of_nonneg_left (sum_nonneg fun i _ => by rcases hx (.inl i) with e | e <;> simp [e])
  rw [binary_formula hx hc hp, he]
  have hv := binaryValue_le (m := Fintype.card M) hh hc
  rw [← Fintype.card_sum] at hv
  change binaryValue (countR (M ⊕ R)) h c ≤ _ at hv
  refine le_trans ?_ hv
  rw [← rate_eq hn (by positivity) hh']
  rcases Nat.eq_zero_or_pos h with h0 | h0
  · simp [h0]
  exact mul_le_mul_of_nonneg_left (rate_le (by positivity) hm (binary_facts hx).2.1 hc) (by positivity)

/-- Binary rewards and a nonnegative stabiliser, including constant retained batches. -/
theorem change_le_binary {x : M ⊕ R → ℝ} (hx : ∀ i, x i = 0 ∨ x i = 1)
    {c : ℝ} (hc : 0 ≤ c) :
    change c x ≤ binaryBound (Fintype.card M) (Fintype.card R) c := by
  rcases le_total (rewardMean (x ∘ Sum.inl)) (rewardMean x) with h | h
  · exact binary_upper hx hc h
  have he : change c x = change c (fun i => 1 - x i) := by
    apply sum_congr rfl
    intro i _
    cases i with
    | inl j =>
      change |white c x (.inl j) - white c (x ∘ Sum.inl) j| =
        |white c (fun i => 1 - x i) (.inl j) - white c (fun i => 1 - (x ∘ Sum.inl) i) j|
      rw [white_flip, white_flip, neg_sub_neg, abs_sub_comm]
    | inr j => simp [whiteDiff, white_flip]
  rw [he]
  apply binary_upper (flip_binary hx) hc
  change rewardMean (fun i => 1 - (x ∘ Sum.inl) i) ≤ _
  rw [mean_flip, mean_flip]
  exact sub_le_sub_left h _

/-- Attainment with all retained rewards zero and exactly the specified number of deleted ones. -/
theorem exists_binary_eq (M R : Type*) [Fintype M] [Fintype R] [Nonempty M] {c : ℝ} (hc : 0 ≤ c) :
    ∃ x : M ⊕ R → ℝ, (∀ i, x i = 0 ∨ x i = 1) ∧ (∀ i, x (.inl i) = 0) ∧
      (∑ j, x (.inr j)) = onesTarget (Fintype.card M) (Fintype.card R) ∧
      change c x = binaryBound (Fintype.card M) (Fintype.card R) c := by
  classical
  let j := onesTarget (Fintype.card M) (Fintype.card R)
  have hj : j ≤ Fintype.card R := min_le_left _ _
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset R)) (hj.trans_eq card_univ.symm)
  let x : M ⊕ R → ℝ := Sum.elim (fun _ => 0) (fun i => if i ∈ T then 1 else 0)
  have hx : ∀ i, x i = 0 ∨ x i = 1 := by
    rintro (i | i)
    · exact Or.inl rfl
    · simp only [x, Sum.elim_inr]; split <;> simp
  have hs : ∑ i, x (.inr i) = (j : ℝ) := by simp [x, hT]
  refine ⟨x, hx, fun _ => rfl, hs, ?_⟩
  have hz : rewardMean (x ∘ Sum.inl) = 0 := by simp [rewardMean, x]
  have hm : rewardMean x = (j : ℝ) / countR (M ⊕ R) := by
    rw [rewardMean, Fintype.sum_sum_type, hs]
    simp [x]
  rw [binary_formula hx hc (hz.trans_le (binary_facts hx).1), hs, hm,
    rate_eq (count_pos _) (by positivity) (by
      unfold countR
      rw [Fintype.card_sum]
      exact_mod_cast hj.trans (Nat.le_add_left _ _))]
  simp only [binaryBound, countR, Fintype.card_sum, j]

/-! ### Transfer to the update -/

section Transfer

variable {ι E A : Type*} {G : ℕ} {S U : Finset ι}

/-- The rollouts belonging to a finite set of prompts. -/
abbrev Rolls (S : Finset ι) (G : ℕ) := ↥S × Fin G

private def singleBlock (S : Finset ι) (f : ι → Fin G → A) (i : Rolls S G) : A :=
  f i.1.val i.2

/-- Read rewards or scores on retained and deleted rollouts. -/
def blocks (S U : Finset ι) (f : ι → Fin G → A) : Rolls S G ⊕ Rolls U G → A :=
  Sum.elim (singleBlock S f) (singleBlock U f)

private theorem extend_blocks [DecidableEq ι] (h : Disjoint S U) (a : A)
    (x : Rolls S G ⊕ Rolls U G → A) (p : A → Prop) (ha : p a) (hx : ∀ i, p (x i)) :
    ∃ f : ι → Fin G → A, blocks S U f = x ∧ ∀ i g, p (f i g) := by
  let f := fun i g => if hi : i ∈ S then x (.inl (⟨i, hi⟩, g))
    else if hj : i ∈ U then x (.inr (⟨i, hj⟩, g)) else a
  refine ⟨f, ?_, ?_⟩
  · funext i
    rcases i with ⟨⟨i, hi⟩, g⟩ | ⟨⟨i, hi⟩, g⟩
    · simp [blocks, singleBlock, f, hi]
    · have hn : i ∉ S := fun e => disjoint_left.mp h e hi
      simp [blocks, singleBlock, f, hn, hi]
  · intro i g
    unfold f
    split_ifs <;> first | apply hx | exact ha

private theorem single_sum [AddCommMonoid A] (S : Finset ι) (f : ι → Fin G → A) :
    ∑ i, singleBlock S f i = ∑ i ∈ S, ∑ g, f i g := by
  rw [Fintype.sum_prod_type, sum_subtype S (p := fun i => i ∈ S) (fun _ => Iff.rfl)]
  rfl

variable [DecidableEq ι]

private theorem blocks_sum [AddCommMonoid A] (h : Disjoint S U) (f : ι → Fin G → A) :
    ∑ i, blocks S U f i = ∑ i ∈ S ∪ U, ∑ g, f i g := by
  simp only [Fintype.sum_sum_type, blocks, Sum.elim_inl, Sum.elim_inr, single_sum, sum_union h]

omit [DecidableEq ι] in
private theorem single_white (S : Finset ι) (r : ι → Fin G → ℝ) :
    white 0 (singleBlock S r) =
      singleBlock S (fun i g => (r i g - batchMean S r) / batchStd S r) := by
  have hm : rewardMean (singleBlock S r) = batchMean S r := by
    simp [rewardMean, batchMean, single_sum, countR, Rolls]
  have hd : rewardSD (singleBlock S r) = batchStd S r := by
    rw [rewardSD, hm]
    change √((∑ i, singleBlock S (fun j g => (r j g - batchMean S r) ^ 2) i) / _) = _
    simp [batchStd, single_sum, countR, Rolls]
  funext i
  rw [white, hm, hd, add_zero]
  rfl

private theorem blocks_white (h : Disjoint S U) (r : ι → Fin G → ℝ) :
    white 0 (blocks S U r) =
      blocks S U (fun i g => (r i g - batchMean (S ∪ U) r) / batchStd (S ∪ U) r) := by
  have hn : countR (Rolls S G ⊕ Rolls U G) = (#(S ∪ U) : ℝ) * G := by
    simp [countR, Rolls, card_union_of_disjoint h, add_mul]
  have hm : rewardMean (blocks S U r) = batchMean (S ∪ U) r := by
    rw [rewardMean, blocks_sum h, hn, batchMean]
  have hd : rewardSD (blocks S U r) = batchStd (S ∪ U) r := by
    have he : ∀ i, (blocks S U r i - batchMean (S ∪ U) r) ^ 2 =
        blocks S U (fun j g => (r j g - batchMean (S ∪ U) r) ^ 2) i := by
      rintro (i | i) <;> rfl
    simp only [rewardSD, hm, he, hn, blocks_sum h, batchStd]
  funext i
  rw [white, hm, hd, add_zero]
  cases i <;> rfl

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem update_diff (h : Disjoint S U) (C : ℝ) (r : ι → Fin G → ℝ) (w : ι → Fin G → E) :
    clipThenWhiten C (S ∪ U) r w - clipThenWhiten C S r w =
      (G : ℝ)⁻¹ • ∑ i, whiteDiff 0 (blocks S U r) i • clip C (blocks S U w i) := by
  let a := fun i g => (r i g - batchMean (S ∪ U) r) / batchStd (S ∪ U) r
  let b := fun i g => (r i g - batchMean S r) / batchStd S r
  have e : ∀ i, blocks S U a i • clip C (blocks S U w i) =
      blocks S U (fun j g => a j g • clip C (w j g)) i := by rintro (i | i) <;> rfl
  have d : (∑ i, Sum.elim (singleBlock S b) (fun _ : Rolls U G => (0 : ℝ)) i •
      clip C (blocks S U w i)) = ∑ j ∈ S, ∑ g, b j g • clip C (w j g) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, zero_smul, sum_const_zero, add_zero]
    exact single_sum S (fun j g => b j g • clip C (w j g))
  have he : blocks S U r ∘ Sum.inl = singleBlock S r := rfl
  simp only [whiteDiff, he, blocks_white h, single_white, sub_smul, sum_sub_distrib]
  rw [sum_congr rfl fun i _ => e i, d, blocks_sum h, smul_sub]
  simp only [clipThenWhiten, rolloutAverage, ← smul_sum, a, b]

/-- The update uses a public divisor and recomputes the statistics after deletion. -/
theorem update_le (h : Disjoint S U) {C : ℝ} (hC : 0 ≤ C)
    (r : ι → Fin G → ℝ) (w : ι → Fin G → E) :
    ‖clipThenWhiten C (S ∪ U) r w - clipThenWhiten C S r w‖ ≤
      C / G * change 0 (blocks S U r) := by
  rw [update_diff h, norm_smul, Real.norm_of_nonneg (by positivity),
    div_eq_mul_inv, mul_comm C, mul_assoc, change, mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm C]
  exact mul_le_mul_of_nonneg_left (norm_clip_le hC _) (abs_nonneg _)

/-- Scores in the two opposite directions attain the transfer bound. -/
theorem exists_update_eq (h : Disjoint S U) {C : ℝ} {e : E} (he : ‖e‖ = C)
    (r : ι → Fin G → ℝ) :
    ∃ w : ι → Fin G → E, (∀ i g, w i g = e ∨ w i g = -e) ∧
      ‖clipThenWhiten C (S ∪ U) r w - clipThenWhiten C S r w‖ =
        C / G * change 0 (blocks S U r) := by
  let d := whiteDiff 0 (blocks S U r)
  obtain ⟨w, hw, hw'⟩ := extend_blocks h e (fun i => if 0 ≤ d i then e else -e)
    (fun v => v = e ∨ v = -e) (Or.inl rfl) (fun i => by split <;> simp)
  refine ⟨w, hw', ?_⟩
  have ha : ∀ i, d i • clip C (blocks S U w i) = |d i| • e := by
    intro i
    simp only [hw]
    split_ifs with hi
    · rw [clip_of_norm_le he.le, abs_of_nonneg hi]
    · rw [clip_of_norm_le (by rw [norm_neg, he]), abs_of_neg (not_le.mp hi), neg_smul, smul_neg]
  rw [update_diff h, sum_congr rfl fun i _ => ha i, ← sum_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), he, change]
  unfold d
  ring

end Transfer

/-! ### Two blocks of signs -/

open Filter Topology

private def leftPart (w : M ⊕ R → ℝ) : M → ℝ := w ∘ Sum.inl

private def pooled (w : M ⊕ R → ℝ) : M ⊕ R → ℝ :=
  Sum.elim (fun _ => rewardMean (leftPart w)) (w ∘ Sum.inr)

private def pairing (w x : I → ℝ) : ℝ := ∑ i, w i * white 0 x i

private theorem sum_mean [Nonempty I] (x : I → ℝ) :
    countR I * rewardMean x = ∑ i, x i := mul_div_cancel₀ _ (count_pos I).ne'

private theorem centered_energy [Nonempty I] (x : I → ℝ) :
    ∑ i, (x i - rewardMean x) ^ 2 = ∑ i, x i ^ 2 - (∑ i, x i) ^ 2 / countR I := by
  have hi := count_pos I
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    card_univ, nsmul_eq_mul, rewardMean]
  change _ - _ + countR I * _ = _
  field_simp
  ring

private theorem self_pair [Nonempty I] (x : I → ℝ) :
    pairing x x = √(countR I * ∑ i, (x i - rewardMean x) ^ 2) := by
  have h : ∑ i, x i * (x i - rewardMean x) = ∑ i, (x i - rewardMean x) ^ 2 := by
    calc
      _ = ∑ i, ((x i - rewardMean x) ^ 2 + rewardMean x * (x i - rewardMean x)) := by
        apply sum_congr rfl
        intros
        ring
      _ = _ := by rw [sum_add_distrib, ← mul_sum, centered_zero, mul_zero, add_zero]
  simp only [pairing, white, add_zero, ← mul_div_assoc, ← sum_div, h, energy]
  rw [← mul_assoc, ← sq, ← mul_pow, Real.sqrt_sq (mul_nonneg (count_pos I).le (sd_nn x))]
  rcases (sd_nn x).eq_or_lt with e | e
  · rw [← e]; simp
  field_simp

private theorem pooled_pair (w : M ⊕ R → ℝ) :
    pairing w (pooled w) = pairing (pooled w) (pooled w) := by
  let a := rewardMean (leftPart w)
  let b := (a - rewardMean (pooled w)) / (rewardSD (pooled w) + 0)
  have he : ∀ i : M, white 0 (pooled w) (.inl i) = b := fun _ => rfl
  simp only [pairing, Fintype.sum_sum_type, he, ← sum_mul]
  congr 1
  change (∑ i, leftPart w i) * b = (∑ _ : M, a) * b
  rw [sum_const, card_univ, nsmul_eq_mul, ← sum_mean]
  rfl

private theorem affine_white [Nonempty I] (x : I → ℝ) (a b : ℝ) (i : I) :
    white 0 (fun j => a + b * x j) i = b / |b| * white 0 x i := by
  have hi := count_pos I
  have h : rewardMean (fun j => a + b * x j) = a + b * rewardMean x := by
    simp only [rewardMean, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    change (countR I * a + _) / _ = _
    field_simp
  have e : ∀ j, a + b * x j - (a + b * rewardMean x) = b * (x j - rewardMean x) := by
    intro j
    ring
  have d : rewardSD (fun j => a + b * x j) = |b| * rewardSD x := by
    simp only [rewardSD, h, e, mul_pow, ← mul_sum]
    rw [mul_div_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rw [white, d, h, e, add_zero, white, add_zero, div_mul_div_comm]

omit [Nonempty M] in
private theorem pair_le_change (w x : M ⊕ R → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    pairing w x - pairing (leftPart w) (leftPart x) ≤ change 0 x := by
  have h : ∑ i, w i * whiteDiff 0 x i = pairing w x - pairing (leftPart w) (leftPart x) := by
    simp only [whiteDiff, mul_sub, sum_sub_distrib, pairing]
    congr 1
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, sum_const_zero, add_zero]
    rfl
  rw [← h]
  exact sum_le_sum fun i _ => (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hw i))

private theorem mean_bound [Nonempty I] {w : I → ℝ} (hw : ∀ i, |w i| ≤ 1) :
    |rewardMean w| ≤ 1 := by
  rw [rewardMean, abs_div, abs_of_pos (count_pos I)]
  apply div_le_one_of_le₀ _ (count_pos I).le
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa [countR] using sum_le_sum (s := univ) (fun i _ => hw i)

private theorem approach (w : M ⊕ R → ℝ) (hw : ∀ i, |w i| ≤ 1) (hd : rewardSD (pooled w) ≠ 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ x : M ⊕ R → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
      pairing (leftPart w) (leftPart w) + pairing (pooled w) (pooled w) - η < change 0 x := by
  let v := pooled w
  let f := fun (t : ℝ) i => v i - t * w i
  have hf : f 0 = v := by ext; simp [f]
  have hcont : ContinuousAt (fun t => pairing w (f t)) 0 := by
    have hs : rewardSD (f 0) + 0 ≠ 0 := by rw [hf, add_zero]; exact hd
    refine tendsto_finsetSum (f := fun i t => w i * white 0 (f t) i) univ fun i _ => ?_
    change ContinuousAt (fun t => w i * white 0 (f t) i) 0
    unfold white
    apply ContinuousAt.mul continuousAt_const
    refine ContinuousAt.div₀ ?_ ?_ ?_
    · unfold rewardMean f; fun_prop
    · unfold rewardSD rewardMean f; fun_prop
    · exact hs
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), pairing w v - η < pairing w (f t) := by
    apply (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
    apply lt_mem_nhds
    rw [hf]
    exact sub_lt_self _ hη
  obtain ⟨t, ht', ht0, ht1⟩ := (ht.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  let x := fun i => 1 / 2 + (1 / 9) * f t i
  refine ⟨x, ?_, lt_of_lt_of_le ?_ (pair_le_change w x hw)⟩
  · intro i
    have hv : |v i| ≤ 1 := by
      cases i with
      | inl j => exact mean_bound (w := leftPart w) fun k => hw (.inl k)
      | inr j => exact hw (.inr j)
    have h1 := abs_le.mp hv
    have h2 := abs_le.mp (hw i)
    unfold x f
    constructor <;> nlinarith
  have hx : pairing w x = pairing w (f t) := by
    have e : ∀ i, white 0 x i = white 0 (f t) i := by
      intro i
      unfold x
      rw [affine_white]
      norm_num
    simp only [pairing, e]
  have hy : pairing (leftPart w) (leftPart x) = -pairing (leftPart w) (leftPart w) := by
    have e : leftPart x = fun i => (1 / 2 + (1 / 9) * rewardMean (leftPart w)) +
        (-(t / 9)) * leftPart w i := by
      funext i
      change 1 / 2 + (1 / 9) * (rewardMean (leftPart w) - t * leftPart w i) = _
      ring
    have ht2 : 0 < t / 9 := by positivity
    rw [e]
    simp only [pairing, affine_white, abs_neg, abs_of_pos ht2,
      neg_div, div_self ht2.ne', neg_one_mul, mul_neg, sum_neg_distrib]
  rw [hx, hy, ← pooled_pair]
  change pairing w (pooled w) - η < _ at ht'
  linarith

private theorem sign_exists (I : Type*) [Fintype I] {k : ℕ} (hk : k ≤ Fintype.card I) :
    ∃ w : I → ℝ, (∀ i, |w i| = 1) ∧ ∑ i, w i = 2 * k - countR I := by
  classical
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset I)) (hk.trans_eq card_univ.symm)
  refine ⟨fun i => 2 * (if i ∈ T then 1 else 0) - 1, ?_, ?_⟩
  · intro i
    by_cases h : i ∈ T <;> norm_num [h]
  · simp [sum_sub_distrib, hT, countR, mul_comm]

private theorem sign_energy {w : I → ℝ} (hw : ∀ i, |w i| = 1) :
    ∑ i, w i ^ 2 = countR I := by
  have h : ∀ i, w i ^ 2 = 1 := fun i => by rw [← sq_abs, hw, one_pow]
  simp [h, countR]

private theorem pooled_energy (w : M ⊕ R → ℝ) (hw : ∀ i, |w i| = 1) :
    let s := ∑ i, leftPart w i
    let t := ∑ j, w (.inr j)
    ∑ i, (pooled w i - rewardMean (pooled w)) ^ 2 =
      countR R + s ^ 2 / countR M - (s + t) ^ 2 / countR (M ⊕ R) := by
  intro s t
  have hm := count_pos M
  have h : ∑ i, pooled w i = s + t := by
    rw [Fintype.sum_sum_type]
    change (∑ _ : M, rewardMean (leftPart w)) + t = _
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact congrArg (· + t) (sum_mean (leftPart w))
  rw [centered_energy, h, Fintype.sum_sum_type]
  change (∑ _ : M, (s / countR M) ^ 2) + (∑ j, w (.inr j) ^ 2) - _ = _
  rw [sum_const, card_univ, nsmul_eq_mul, sign_energy (w := fun j => w (.inr j)) (fun j => hw _)]
  change countR M * _ + _ - _ = _
  congr 1
  field_simp
  ring

private theorem half_signs (I : Type*) [Fintype I] (h : Even (Fintype.card I)) :
    ∃ w : I → ℝ, (∀ i, |w i| = 1) ∧ ∑ i, w i = 0 := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨w, hw, he⟩ := sign_exists I (show k ≤ Fintype.card I by omega)
  refine ⟨w, hw, ?_⟩
  rw [he, countR, hk, Nat.cast_add]
  ring

/-- For even positive block sizes, rewards in the unit interval approach the stated lower bound. -/
theorem exists_even_near (M R : Type*) [Fintype M] [Fintype R] [Nonempty M] [Nonempty R]
    (hm : Even (Fintype.card M)) (hr : Even (Fintype.card R)) {η : ℝ} (hη : 0 < η) :
    ∃ x : M ⊕ R → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
      countR M + √(countR (M ⊕ R) * countR R) - η < change 0 x := by
  obtain ⟨a, ha, ha0⟩ := half_signs M hm
  obtain ⟨b, hb, hb0⟩ := half_signs R hr
  let w := Sum.elim a b
  have hw : ∀ i, |w i| = 1 := by rintro (i | i); exact ha i; exact hb i
  have hp : ∑ i, (pooled w i - rewardMean (pooled w)) ^ 2 = countR R := by
    rw [pooled_energy w hw, show leftPart w = a from rfl, ha0,
      show (∑ j, w (.inr j)) = 0 from hb0]
    simp
  have hd : rewardSD (pooled w) ≠ 0 := by
    intro h
    rw [energy, h, zero_pow (by decide : 2 ≠ 0), mul_zero] at hp
    exact (count_pos R).ne hp
  have he := approach w (fun i => (hw i).le) hd hη
  rw [self_pair, self_pair, hp, show leftPart w = a from rfl, centered_energy, sign_energy ha, ha0,
    zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero, Real.sqrt_mul_self (count_pos M).le] at he
  exact he

/-! ### The finite sign maximum -/

/-- Value for sign sums `s` on the retained block and `t` on the deleted block. -/
def signScore (m r s t : ℝ) : ℝ :=
  √(m ^ 2 - s ^ 2) + √((m + r) * (r + s ^ 2 / m) - (s + t) ^ 2)

/-- The two finite indices count positive signs on their respective blocks. -/
def signBound (m r : ℕ) : ℝ :=
  univ.sup' univ_nonempty fun p : Fin (m + 1) × Fin (r + 1) =>
    signScore m r (2 * (p.1.val : ℝ) - m) (2 * (p.2.val : ℝ) - r)

private theorem sign_identity (w : M ⊕ R → ℝ) (hw : ∀ i, |w i| = 1) :
    pairing (leftPart w) (leftPart w) + pairing (pooled w) (pooled w) =
      signScore (countR M) (countR R) (∑ i, leftPart w i) (∑ j, w (.inr j)) := by
  have hm := count_pos M
  have hn := count_pos (M ⊕ R)
  rw [self_pair, self_pair, pooled_energy w hw, centered_energy,
    sign_energy (w := leftPart w) (fun i => hw (.inl i)), signScore]
  rw [mul_sub, mul_div_cancel₀ _ hm.ne', ← sq, mul_sub, mul_div_cancel₀ _ hn.ne', count_add]

private theorem sign_index {w : I → ℝ} (hw : ∀ i, |w i| = 1) :
    ∃ k : Fin (Fintype.card I + 1), ∑ i, w i = 2 * (k.val : ℝ) - countR I := by
  classical
  let T := univ.filter fun i => w i = 1
  have hT : #T ≤ Fintype.card I := (card_filter_le _ _).trans_eq card_univ
  refine ⟨⟨#T, Nat.lt_succ_of_le hT⟩, ?_⟩
  have e : ∀ i, w i = 2 * (if w i = 1 then (1 : ℝ) else 0) - 1 := by
    intro i
    rcases le_total 0 (w i) with h | h
    · have h1 := (abs_of_nonneg h).symm.trans (hw i)
      norm_num [h1]
    · have h1 := (abs_of_nonpos h).symm.trans (hw i)
      norm_num [show w i = -1 by linarith]
  rw [sum_congr rfl fun i _ => e i]
  simp only [sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, nsmul_eq_mul,
    mul_one, countR, T]

private theorem signScore_le (w : M ⊕ R → ℝ) (hw : ∀ i, |w i| = 1) :
    pairing (leftPart w) (leftPart w) + pairing (pooled w) (pooled w) ≤
      signBound (Fintype.card M) (Fintype.card R) := by
  obtain ⟨k, hk⟩ := sign_index (w := leftPart w) (fun i => hw (.inl i))
  obtain ⟨l, hl⟩ := sign_index (w := fun j => w (.inr j)) (fun j => hw _)
  rw [sign_identity w hw, hk, hl, signBound]
  refine le_sup'_of_le _ (mem_univ (k, l)) ?_
  exact le_rfl

private theorem attaining_signs (M R : Type*) [Fintype M] [Fintype R] [Nonempty M] :
    ∃ w : M ⊕ R → ℝ, (∀ i, |w i| = 1) ∧
      pairing (leftPart w) (leftPart w) + pairing (pooled w) (pooled w) =
        signBound (Fintype.card M) (Fintype.card R) := by
  unfold signBound
  obtain ⟨⟨k, l⟩, -, e⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty
    (fun p : Fin (Fintype.card M + 1) × Fin (Fintype.card R + 1) =>
      signScore (countR M) (countR R) (2 * (p.1.val : ℝ) - countR M) (2 * (p.2.val : ℝ) - countR R))
  obtain ⟨a, ha, ea⟩ := sign_exists M (Nat.le_of_lt_succ k.isLt)
  obtain ⟨b, hb, eb⟩ := sign_exists R (Nat.le_of_lt_succ l.isLt)
  let w := Sum.elim a b
  have hw : ∀ i, |w i| = 1 := by rintro (i | i); exact ha i; exact hb i
  refine ⟨w, hw, ?_⟩
  rw [sign_identity w hw, show leftPart w = a from rfl, ea, show (∑ j, w (.inr j)) = _ from eb]
  exact e.symm

private theorem sign_floor {m : ℕ} (hm : 0 < m) (r : ℕ) :
    √(((m : ℝ) + r) * r) ≤ signBound m r := by
  let k : Fin (m + 1) := ⟨m, by omega⟩
  let l : Fin (r + 1) := ⟨r / 2, by omega⟩
  unfold signBound
  refine le_sup'_of_le _ (mem_univ (k, l)) ?_
  change _ ≤ signScore m r (2 * (m : ℝ) - m) (2 * ((r / 2 : ℕ) : ℝ) - r)
  rw [signScore, show 2 * (m : ℝ) - m = m by ring, sub_self, Real.sqrt_zero, zero_add,
    show (m : ℝ) ^ 2 / m = m by field_simp]
  apply Real.sqrt_le_sqrt
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ht1 : 2 * ((r / 2 : ℕ) : ℝ) ≤ r := by exact_mod_cast (show 2 * (r / 2) ≤ r by omega)
  have ht2 : (r : ℝ) ≤ 2 * ((r / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show r ≤ 2 * (r / 2) + 1 by omega)
  have hs : ((m : ℝ) + (2 * ((r / 2 : ℕ) : ℝ) - r)) ^ 2 ≤ (m : ℝ) ^ 2 := by
    apply pow_le_pow_left₀ <;> linarith
  nlinarith [show (0 : ℝ) ≤ m * (r : ℝ) by positivity]

private theorem weighted_le [Nonempty I] (w x : I → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    |∑ i, w i * white c x i| ≤ pairing w w := by
  have he : ∑ i, (w i - rewardMean w) * white c x i = ∑ i, w i * white c x i := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, white_zero, mul_zero, sub_zero]
  rw [← he, self_pair, mul_comm]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (energy_le x hc) (by positivity)

private theorem dot_split (w x : M ⊕ R → ℝ) (c : ℝ) :
    let a := leftPart w
    let y := leftPart x
    let d := ∑ i, a i * (y i - rewardMean y)
    ∑ i, w i * whiteDiff c x i =
      d / (rewardSD x + c) - d / (rewardSD y + c) + ∑ i, pooled w i * white c x i := by
  intro a y d
  have e : ∑ i, w i * whiteDiff c x i =
      (∑ i, w i * white c x i) - ∑ i, a i * white c y i := by
    simp only [whiteDiff, mul_sub, sum_sub_distrib]
    congr 1
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, sum_const_zero, add_zero]
    rfl
  have h : (∑ i, w i * white c x i) - (∑ i, pooled w i * white c x i) = d / (rewardSD x + c) := by
    rw [← sum_sub_distrib, Fintype.sum_sum_type]
    have hz : ∀ i : R, w (.inr i) * white c x (.inr i) - pooled w (.inr i) * white c x (.inr i) = 0 :=
      fun i => sub_self _
    simp only [hz, sum_const_zero, add_zero]
    simp only [← sub_mul]
    simp only [white, ← mul_div_assoc, ← sum_div]
    congr 1
    change (∑ i, (a i - rewardMean a) * (y i - rewardMean x)) = _
    calc
      _ = ∑ i, (a i * (y i - rewardMean y) - rewardMean a * (y i - rewardMean y) +
          (a i - rewardMean a) * (rewardMean y - rewardMean x)) := by
        apply sum_congr rfl
        intros
        ring
      _ = d := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, centered_zero, ← sum_mul, centered_zero]
        simp [d]
  have h' : ∑ i, a i * white c y i = d / (rewardSD y + c) := by
    simp only [white, ← mul_div_assoc, ← sum_div, d]
  rw [e, h']
  linarith

private theorem dot_upper (w x : M ⊕ R → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hd : rewardSD (leftPart x) ≤ rewardSD x) :
    ∑ i, w i * whiteDiff c x i ≤ pairing (leftPart w) (leftPart w) + pairing (pooled w) (pooled w) := by
  rw [dot_split]
  refine add_le_add ?_ ((le_abs_self _).trans (weighted_le _ _ hc))
  let a := leftPart w
  let y := leftPart x
  let d := ∑ i, a i * (y i - rewardMean y)
  have hs : 0 ≤ rewardSD x - rewardSD y + c := add_nonneg (sub_nonneg.mpr hd) hc
  have h1 := weighted_le a y hs
  have h2 := weighted_le a y hc
  simp only [white, ← mul_div_assoc, ← sum_div, show rewardSD y + (rewardSD x - rewardSD y + c) =
    rewardSD x + c by ring] at h1 h2
  change d / (rewardSD x + c) - d / (rewardSD y + c) ≤ _
  rcases le_total 0 d with h | h
  · exact (sub_le_self _ (div_nonneg h (add_nonneg (sd_nn _) hc))).trans ((le_abs_self _).trans h1)
  · have e := div_nonpos_of_nonpos_of_nonneg h (add_nonneg (sd_nn x) hc)
    exact (sub_le_sub_left (abs_le.mp h2).1 _).trans (by linarith)

private theorem sd_zero [Nonempty I] {x : I → ℝ} (h : rewardSD x = 0) (i : I) :
    x i = rewardMean x := by
  have he := energy x
  rw [h, zero_pow (by decide : 2 ≠ 0), mul_zero] at he
  have hz := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j - rewardMean x))).mp he i (mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)

private theorem sd_constant [Nonempty I] {x : I → ℝ} {a : ℝ} (h : ∀ i, x i = a) :
    rewardSD x = 0 := by
  have hm : rewardMean x = a := by
    simp only [rewardMean, h, sum_const, card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ a (count_pos I).ne'
  simp [rewardSD, hm, h]

private theorem drop_energy [Nonempty R] (x : M ⊕ R → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hd : rewardSD x < rewardSD (leftPart x)) :
    ∑ i, whiteDiff c x i ^ 2 ≤ countR R := by
  let y := leftPart x
  have hx : 0 < rewardSD x := by
    refine (sd_nn x).lt_of_ne fun e => ?_
    have h : rewardSD (leftPart x) = 0 := sd_constant (a := rewardMean x) fun i => sd_zero e.symm (.inl i)
    linarith
  have hy : 0 < rewardSD y := hx.trans hd
  have he : ∑ j, white c y j ^ 2 ≤
      (∑ j, (y j - rewardMean y) ^ 2) / (rewardSD x + c) / (rewardSD y + c) := by
    simp only [white, div_pow, ← sum_div]
    rw [sq (rewardSD y + c), div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (add_le_add_left hd.le _)) (by positivity)
  have ht : rewardSD x / (rewardSD x + c) ≤ rewardSD y / (rewardSD y + c) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    change rewardSD x < rewardSD y at hd
    nlinarith only [mul_le_mul_of_nonneg_right hd.le hc]
  have hl : (∑ i, white c x i ^ 2) ≤ countR R + ∑ j, white c y j ^ 2 := by
    rw [energy_white, energy_white, count_add, add_mul, add_comm]
    exact add_le_add (mul_le_of_le_one_right (count_pos R).le
      (pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht _) (count_pos M).le)
  rw [shift_energy]
  change (∑ i, white c x i ^ 2) + (∑ j, white c y j ^ 2) -
      2 * ((∑ j, (y j - rewardMean y) ^ 2) / (rewardSD x + c) / (rewardSD y + c)) ≤ _
  linarith only [he, hl]

/-- All real rewards. The sign maximum bounds every nonnegative stabiliser. -/
theorem change_le_sign [Nonempty R] (x : M ⊕ R → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    change c x ≤ signBound (Fintype.card M) (Fintype.card R) := by
  rcases le_or_gt (rewardSD (leftPart x)) (rewardSD x) with hd | hd
  · let w := fun i => if 0 ≤ whiteDiff c x i then (1 : ℝ) else -1
    have hw : ∀ i, |w i| = 1 := by intro i; unfold w; split <;> norm_num
    have e : change c x = ∑ i, w i * whiteDiff c x i := by
      apply sum_congr rfl
      intro i _
      unfold w
      split_ifs with h
      · rw [abs_of_nonneg h, one_mul]
      · rw [abs_of_neg (not_le.mp h), neg_one_mul]
    rw [e]
    exact (dot_upper w x hc hd).trans (signScore_le w hw)
  · refine le_trans ?_ (sign_floor (Fintype.card_pos (α := M)) (Fintype.card R))
    have hs := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |whiteDiff c x i|)
    simp only [sq_abs, card_univ] at hs
    apply Real.le_sqrt_of_sq_le
    change _ ≤ (countR M + countR R) * countR R
    rw [← count_add]
    exact hs.trans (mul_le_mul_of_nonneg_left (drop_energy x hc hd) (count_pos _).le)

private theorem bound_pos (M R : Type*) [Fintype M] [Fintype R] [Nonempty M] [Nonempty R] :
    0 < signBound (Fintype.card M) (Fintype.card R) :=
  lt_of_lt_of_le (by positivity) (sign_floor (Fintype.card_pos (α := M)) (Fintype.card R))

private theorem pooled_nonzero [Nonempty R] (w : M ⊕ R → ℝ) (hw : ∀ i, |w i| = 1)
    (h : 0 < pairing (leftPart w) (leftPart w) + pairing (pooled w) (pooled w)) :
    rewardSD (pooled w) ≠ 0 := by
  intro hz
  obtain ⟨i⟩ := (inferInstance : Nonempty M)
  obtain ⟨j⟩ := (inferInstance : Nonempty R)
  have hm : rewardMean (leftPart w) = w (.inr j) :=
    (sd_zero hz (.inl i)).trans (sd_zero hz (.inr j)).symm
  have he : ∑ i, (leftPart w i - rewardMean (leftPart w)) ^ 2 = 0 := by
    rw [centered_energy, sign_energy (w := leftPart w) (fun k => hw (.inl k)), ← sum_mean,
      hm, mul_pow, ← sq_abs (w (.inr j)), hw, one_pow, mul_one]
    have hM := count_pos M
    field_simp
    ring
  rw [self_pair, self_pair, he, energy, hz] at h
  simp at h

/-- A sequence in the unit cube approaches the finite sign maximum with zero stabiliser. -/
theorem sign_sequence (M R : Type*) [Fintype M] [Fintype R] [Nonempty M] [Nonempty R] :
    ∃ x : ℕ → M ⊕ R → ℝ, (∀ k i, x k i ∈ Set.Icc (0 : ℝ) 1) ∧
      Tendsto (fun k => change 0 (x k)) atTop (𝓝 (signBound (Fintype.card M) (Fintype.card R))) := by
  obtain ⟨w, hw, e⟩ := attaining_signs M R
  have hd := pooled_nonzero w hw (e.symm ▸ bound_pos M R)
  let B := signBound (Fintype.card M) (Fintype.card R)
  have h (k : ℕ) : ∃ x : M ⊕ R → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
      B - 1 / ((k : ℝ) + 1) < change 0 x := by
    unfold B
    rw [← e]
    exact approach w (fun i => (hw i).le) hd (by positivity)
  choose x hx he using h
  refine ⟨x, hx, ?_⟩
  have ht : Tendsto (fun k : ℕ => B - 1 / ((k : ℝ) + 1)) atTop (𝓝 B) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := B)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun k => (he k).le) (fun k => change_le_sign _ le_rfl)

/-- For zero stabiliser, the sign maximum is the least upper bound already on the unit cube. -/
theorem sign_isLUB (M R : Type*) [Fintype M] [Fintype R] [Nonempty M] [Nonempty R] :
    IsLUB {d | ∃ x : M ⊕ R → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ change 0 x = d}
      (signBound (Fintype.card M) (Fintype.card R)) := by
  constructor
  · rintro _ ⟨x, -, rfl⟩
    exact change_le_sign _ le_rfl
  · intro b hb
    obtain ⟨x, hx, ht⟩ := sign_sequence M R
    exact le_of_tendsto ht (Eventually.of_forall fun k => hb ⟨x k, hx k, rfl⟩)

/-- Unit interval rewards within any prescribed positive tolerance. -/
theorem exists_sign_near (M R : Type*) [Fintype M] [Fintype R] [Nonempty M] [Nonempty R]
    {η : ℝ} (hη : 0 < η) :
    ∃ x : M ⊕ R → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
      signBound (Fintype.card M) (Fintype.card R) - η < change 0 x := by
  obtain ⟨d, ⟨x, hx, rfl⟩, hd⟩ := (lt_isLUB_iff (sign_isLUB M R)).mp (sub_lt_self _ hη)
  exact ⟨x, hx, hd⟩

/-! ### Gaussian release for a public family of sizes -/

section Gaussian

variable {ι E : Type*} [DecidableEq ι] {G : ℕ}

/-- The allowed retained and deleted prompt counts are specified by `P`. -/
def allowedPair (P : ℕ → ℕ → Prop) (S U : Finset ι) : Prop :=
  S.Nonempty ∧ U.Nonempty ∧ Disjoint S U ∧ P #S #U

/-- One patient owns all prompts of the deleted set. The retained data agree. -/
def patientRemoval (P : ℕ → ℕ → Prop) (a b : Batch ι E G) : Prop :=
  ∃ U, allowedPair P b.prompts U ∧ a.prompts = b.prompts ∪ U ∧
    (∀ i ∈ a.prompts, ∀ g, a.reward i g ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ i ∈ b.prompts, b.reward i = a.reward i ∧ b.score i = a.score i

/-- Symmetric patient addition or removal for unit interval rewards. -/
def whiteAdj (P : ℕ → ℕ → Prop) (a b : Batch ι E G) : Prop :=
  patientRemoval P a b ∨ patientRemoval P b a

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The single batch update before Gaussian noise. -/
def patientUpdate (C : ℝ) (a : Batch ι E G) : E :=
  clipThenWhiten C a.prompts a.reward a.score

omit [DecidableEq ι] in
private theorem kept_update (C : ℝ) (S : Finset ι) {r r' : ι → Fin G → ℝ} {w w' : ι → Fin G → E}
    (h : ∀ i ∈ S, r i = r' i ∧ w i = w' i) :
    clipThenWhiten C S r w = clipThenWhiten C S r' w' := by
  have hm : batchMean S r = batchMean S r' := by
    rw [batchMean, batchMean, sum_congr rfl fun i hi => by rw [(h i hi).1]]
  have hd : batchStd S r = batchStd S r' := by
    rw [batchStd, batchStd, hm, sum_congr rfl fun i hi => by rw [(h i hi).1]]
  rw [clipThenWhiten, clipThenWhiten, hm, hd]
  exact sum_congr rfl fun i hi => by rw [(h i hi).1, (h i hi).2]

private theorem removal_upper {C Δ : ℝ} (hC : 0 ≤ C) (hG : 0 < G) {P : ℕ → ℕ → Prop}
    (hΔ : ∀ S U : Finset ι, allowedPair P S U → C / G * signBound (#S * G) (#U * G) ≤ Δ)
    {a b : Batch ι E G} (h : patientRemoval P a b) :
    dist (patientUpdate C a) (patientUpdate C b) ≤ Δ := by
  obtain ⟨U, hp, e, -, he⟩ := h
  have := hp.1.coe_sort
  have := hp.2.1.coe_sort
  have : NeZero G := ⟨hG.ne'⟩
  rw [dist_eq_norm, patientUpdate, patientUpdate, kept_update C _ he, e]
  refine (update_le hp.2.2.1 hC _ _).trans (le_trans ?_ (hΔ _ _ hp))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [Rolls, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] using
    change_le_sign (blocks b.prompts U a.reward) (le_refl 0)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem removal_lower [Nontrivial E] {C σ μ : ℝ} (hC : 0 < C) (hσ : 0 < σ)
    (hG : 0 < G) {P : ℕ → ℕ → Prop}
    (h : DP (whiteAdj P) (Curve.gdp μ) (noisyRelease hσ (patientUpdate (ι := ι) (E := E) (G := G) C)))
    (S U : Finset ι) (hp : allowedPair P S U) :
    C / G * signBound (#S * G) (#U * G) / σ ≤ μ := by
  have := hp.1.coe_sort
  have := hp.2.1.coe_sort
  have : NeZero G := ⟨hG.ne'⟩
  obtain ⟨e, he⟩ := exists_norm_eq E hC.le
  obtain ⟨x, hx, ht⟩ := sign_sequence (Rolls S G) (Rolls U G)
  have ht' := (ht.const_mul (C / G)).div_const σ
  simp only [Rolls, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at ht'
  refine le_of_tendsto ht' ?_
  filter_upwards [ht.eventually (lt_mem_nhds (bound_pos _ _))] with k hk
  obtain ⟨r, er, hr⟩ := extend_blocks hp.2.2.1 0 (x k) (fun z => z ∈ Set.Icc (0 : ℝ) 1)
    ⟨le_rfl, zero_le_one⟩ (hx k)
  obtain ⟨w, -, ew⟩ := exists_update_eq hp.2.2.1 he r
  rw [er] at ew
  let a : Batch ι E G := ⟨S ∪ U, r, w⟩
  let b : Batch ι E G := ⟨S, r, w⟩
  have hab : whiteAdj P a b :=
    Or.inl ⟨U, hp, rfl, fun i _ => hr i, fun _ _ => ⟨rfl, rfl⟩⟩
  have ed : dist (patientUpdate C a) (patientUpdate C b) = C / G * change 0 (x k) := by
    rw [dist_eq_norm]
    exact ew
  have hn : patientUpdate C a ≠ patientUpdate C b := by
    apply dist_pos.mp
    rw [ed]
    exact mul_pos (by positivity) hk
  rw [← ed]
  exact gaussian_mechanism_gdp_lower hσ hab hn h

/-- One Gaussian release in positive finite dimension. Each allowed split must meet the GDP budget. -/
theorem patient_gdp_iff [Nontrivial E] (P : ℕ → ℕ → Prop) {C σ μ : ℝ}
    (hC : 0 < C) (hσ : 0 < σ) (hG : 0 < G) :
    DP (whiteAdj P) (Curve.gdp μ) (noisyRelease hσ (patientUpdate (ι := ι) (E := E) (G := G) C)) ↔
    ∀ S U : Finset ι, allowedPair P S U → C / G * signBound (#S * G) (#U * G) / σ ≤ μ := by
  refine ⟨removal_lower hC hσ hG, fun h => ?_⟩
  have hΔ : ∀ S U : Finset ι, allowedPair P S U → C / G * signBound (#S * G) (#U * G) ≤ μ * σ :=
    fun S U hp => (div_le_iff₀ hσ).mp (h S U hp)
  have hs : Sens (whiteAdj P) (μ * σ) (patientUpdate (ι := ι) (E := E) (G := G) C) := by
    rintro a b (hab | hba)
    · exact removal_upper hC.le hG hΔ hab
    · rw [dist_comm]
      exact removal_upper hC.le hG hΔ hba
  have hg := gaussian_mechanism_gdp _ σ hσ (isoGaussian_isGDPNoise hσ) hs
  rw [mul_div_cancel_right₀ _ hσ.ne'] at hg
  exact hg

end Gaussian

/-! ### With a positive stabiliser -/

section Stabilised

/-- Scale the full coefficients by `ρ` and pad the retained ones with zeros. -/
def diffR (ρ c : ℝ) (x : M ⊕ R → ℝ) (i : M ⊕ R) : ℝ :=
  ρ * white c x i - Sum.elim (white c (x ∘ Sum.inl)) (fun _ => 0) i

/-- Coefficient change in units of the retained divisor. -/
def changeR (ρ c : ℝ) (x : M ⊕ R → ℝ) : ℝ := ∑ i, |diffR ρ c x i|

omit [Nonempty M] in
theorem changeR_one (c : ℝ) (x : M ⊕ R → ℝ) : changeR 1 c x = change c x := by
  simp only [changeR, diffR, one_mul, change, whiteDiff]

section Divisors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Clip each score, weight it by the whitened reward, then divide the sum by `b`. -/
def whiteUpdate (C b c : ℝ) (x : I → ℝ) (g : I → E) : E :=
  b⁻¹ • ∑ i, white c x i • clip C (g i)

/-- A uniform bound on the update distance, attained by opposite scores for each eligible `e`. -/
def Transfers (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C b₁ b₂ c : ℝ) (x : M ⊕ R → ℝ) (B : ℝ) : Prop :=
  let f := fun g : M ⊕ R → E =>
    ‖whiteUpdate C b₁ c x g - whiteUpdate C b₂ c (x ∘ Sum.inl) (g ∘ Sum.inl)‖
  (∀ g, f g ≤ B) ∧ ∀ e : E, ‖e‖ = C → ∃ g, (∀ i, g i = e ∨ g i = -e) ∧ f g = B

omit [Nonempty M] in
/-- Two divisors and arbitrary real rewards and stabiliser. Division by zero gives zero. -/
theorem transfer_divisors (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ℝ} (hC : 0 ≤ C) (b₁ b₂ c : ℝ) (x : M ⊕ R → ℝ) :
    Transfers E C b₁ b₂ c x (C * ∑ i, |white c x i / b₁ -
      Sum.elim (white c (x ∘ Sum.inl)) (fun _ => 0) i / b₂|) := by
  let a := Sum.elim (white c (x ∘ Sum.inl)) (fun _ : R => (0 : ℝ))
  let d := fun i => white c x i / b₁ - a i / b₂
  have hd (g : M ⊕ R → E) :
      whiteUpdate C b₁ c x g - whiteUpdate C b₂ c (x ∘ Sum.inl) (g ∘ Sum.inl) =
        ∑ i, d i • clip C (g i) := by
    have ha : ∑ i, a i • clip C (g i) =
        ∑ j, white c (x ∘ Sum.inl) j • clip C (g (.inl j)) := by
      rw [Fintype.sum_sum_type]
      simp [a]
    simp only [whiteUpdate, d, sub_smul, sum_sub_distrib, div_eq_inv_mul, mul_smul,
      ← smul_sum, ha, Function.comp_apply]
  constructor
  · intro g
    dsimp only
    rw [hd, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_comm C]
    exact mul_le_mul_of_nonneg_left (norm_clip_le hC _) (abs_nonneg _)
  · intro e he
    let g := fun i => if 0 ≤ d i then e else -e
    refine ⟨g, fun i => by unfold g; split <;> simp, ?_⟩
    have heq (i) : d i • clip C (g i) = |d i| • e := by
      unfold g
      split_ifs with hi
      · rw [clip_of_norm_le he.le, abs_of_nonneg hi]
      · rw [clip_of_norm_le (by rw [norm_neg, he]), abs_of_neg (not_le.mp hi), neg_smul, smul_neg]
    dsimp only
    rw [hd, sum_congr rfl fun i _ => heq i, ← sum_smul, norm_smul,
      Real.norm_of_nonneg (by positivity), he, mul_comm]

omit [Nonempty M] in
private theorem scaled_transfer (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C b₁ b₂ : ℝ} (hC : 0 ≤ C) (hb₂ : 0 < b₂) (c : ℝ) (x : M ⊕ R → ℝ) :
    Transfers E C b₁ b₂ c x (C / b₂ * changeR (b₂ / b₁) c x) := by
  have he (u v : ℝ) : u / b₁ - v / b₂ = (b₂ / b₁ * u - v) / b₂ := by
    rw [sub_div, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hb₂.ne']
  simpa only [he, abs_div, abs_of_pos hb₂, ← sum_div, changeR, diffR, ← mul_div_assoc,
    div_mul_eq_mul_div] using transfer_divisors E hC b₁ b₂ c x

omit [Nonempty M] in
/-- The public divisor is the same for both batches. -/
theorem transfer_public (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C G : ℝ} (hC : 0 ≤ C) (hG : 0 < G) (c : ℝ) (x : M ⊕ R → ℝ) :
    Transfers E C G G c x (C / G * changeR 1 c x) := by
  simpa only [div_self hG.ne'] using scaled_transfer E (b₁ := G) hC hG c x

/-- Each batch uses its own rollout count. -/
theorem transfer_counts (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ℝ} (hC : 0 ≤ C) (c : ℝ) (x : M ⊕ R → ℝ) :
    Transfers E C (countR (M ⊕ R)) (countR M) c x
      (C / countR M * changeR (countR M / countR (M ⊕ R)) c x) :=
  scaled_transfer E hC (count_pos M) c x

end Divisors

/-- The sign value uses two different factors for the retained and pooled fluctuations. -/
def stabScore (m r c ρ s t : ℝ) : ℝ :=
  (1 - √(2 * ρ * c / (1 + 2 * c))) ^ 2 * √(m ^ 2 - s ^ 2) +
    ρ / (1 + 2 * c) * √((m + r) * (r + s ^ 2 / m) - (s + t) ^ 2)

/-- Finite upper bound indexed by the counts of positive signs. -/
def stabBound (m r : ℕ) (c ρ : ℝ) : ℝ :=
  univ.sup' univ_nonempty fun p : Fin (m + 1) × Fin (r + 1) =>
    stabScore m r c ρ (2 * (p.1.val : ℝ) - m) (2 * (p.2.val : ℝ) - r)

/-- With the public divisor and zero stabiliser this gives the sign supremum. -/
theorem stabBound_zero (m r : ℕ) : stabBound m r 0 1 = signBound m r := by
  simp [stabBound, stabScore, signBound, signScore]

private theorem gain_identity {d c a : ℝ} (hd : 0 ≤ d) (hc : 0 < c) (ha : 0 ≤ a) :
    d * (1 / (d + c) - a) = (1 - √(a * c)) ^ 2 -
      ((d + c) * √(a * c) - c) ^ 2 / (c * (d + c)) := by
  have h : 0 < d + c := by positivity
  rw [sub_sq, sub_sq, mul_pow, Real.sq_sqrt (mul_nonneg ha hc.le)]
  field_simp
  ring

private theorem retained_gain {d D c ρ : ℝ} (hd : 0 ≤ d) (hD : D ≤ 1 / 2)
    (hDc : 0 < D + c) (hc : 0 ≤ c) (hρ : 0 ≤ ρ) :
    d * (1 / (d + c) - ρ / (D + c)) ≤ (1 - √(2 * ρ * c / (1 + 2 * c))) ^ 2 := by
  have h := div_le_div_of_nonneg_left hρ hDc (add_le_add_left hD c)
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) hd).trans ?_
  rcases hc.eq_or_lt with e | e
  · rw [← e]
    simp only [add_zero, mul_zero, zero_div, Real.sqrt_zero, sub_zero, one_pow]
    rw [mul_sub, ← mul_div_assoc, mul_one]
    exact (sub_le_self _ (by positivity)).trans (div_le_one_of_le₀ le_rfl hd)
  · rw [gain_identity hd e (by positivity),
      show ρ / (1 / 2 + c) * c = 2 * ρ * c / (1 + 2 * c) by field_simp]
    exact sub_le_self _ (by positivity)

private theorem sd_ratio_le {D c : ℝ} (hD : 0 ≤ D) (hu : D ≤ 1 / 2) (hc : 0 ≤ c) :
    D / (D + c) ≤ 1 / (1 + 2 * c) := by
  rcases (add_nonneg hD hc).eq_or_lt with e | e
  · rw [← e, div_zero]
    positivity
  rw [div_le_div_iff₀ e (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hu hc]

private theorem sd_min_energy [Nonempty I] (x : I → ℝ) (a : ℝ) :
    countR I * rewardSD x ^ 2 ≤ ∑ i, (x i - a) ^ 2 := by
  have e (i) : (x i - a) ^ 2 = (x i - rewardMean x) ^ 2 +
      2 * (rewardMean x - a) * (x i - rewardMean x) + (rewardMean x - a) ^ 2 := by ring
  simp only [e, sum_add_distrib, ← mul_sum, centered_zero, mul_zero, add_zero, energy]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

private theorem sd_half [Nonempty I] {x : I → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    rewardSD x ≤ 1 / 2 := by
  apply le_of_sq_le_sq _ (by norm_num)
  apply (mul_le_mul_iff_right₀ (count_pos I)).mp
  refine (sd_min_energy x (1 / 2)).trans ?_
  have h (i) : (x i - 1 / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    nlinarith [(hx i).1, (hx i).2]
  simpa only [sum_const, card_univ, nsmul_eq_mul, countR] using
    sum_le_sum (s := univ) (fun i _ => h i)

private theorem count_slope [Nonempty R] (x : M ⊕ R → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    countR M / countR (M ⊕ R) * (rewardSD (leftPart x) + c) ≤ rewardSD x + c := by
  have hm := count_pos M
  have hn := count_pos (M ⊕ R)
  have hmn : countR M ≤ countR (M ⊕ R) := by
    rw [count_add]
    exact le_add_of_nonneg_right (count_pos R).le
  have hv : countR M * rewardSD (leftPart x) ^ 2 ≤ countR (M ⊕ R) * rewardSD x ^ 2 := by
    rw [← energy x, Fintype.sum_sum_type]
    exact (sd_min_energy (leftPart x) (rewardMean x)).trans
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))
  have hsd : countR M * rewardSD (leftPart x) ≤ countR (M ⊕ R) * rewardSD x := by
    apply le_of_sq_le_sq _ (mul_nonneg hn.le (sd_nn x))
    rw [mul_pow, mul_pow, sq (countR M), sq (countR (M ⊕ R)), mul_assoc, mul_assoc]
    exact mul_le_mul hmn hv (by positivity) hn.le
  rw [div_mul_eq_mul_div, div_le_iff₀' hn, mul_add, mul_add]
  exact add_le_add hsd (mul_le_mul_of_nonneg_right hmn hc)

private theorem centered_pair_le [Nonempty I] (w x : I → ℝ) :
    |∑ i, w i * (x i - rewardMean x)| ≤ pairing w w * rewardSD x := by
  have he : ∑ i, (w i - rewardMean w) * (x i - rewardMean x) =
      ∑ i, w i * (x i - rewardMean x) := by
    simp only [sub_mul]
    rw [sum_sub_distrib, ← mul_sum, centered_zero, mul_zero, sub_zero]
  rw [← he, self_pair]
  have hi := count_pos I
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (sd_nn _))
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [energy x]
  exact le_of_eq (by ring)

private theorem stab_weighted [Nonempty I] (w x : I → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hu : rewardSD x ≤ 1 / 2) :
    ∑ i, w i * white c x i ≤ pairing w w * (1 / (1 + 2 * c)) := by
  have hd := sd_nn x
  have hp : 0 ≤ pairing w w := by rw [self_pair]; positivity
  refine (le_abs_self _).trans ?_
  simp only [white, ← mul_div_assoc, ← sum_div, abs_div, abs_of_nonneg (add_nonneg hd hc)]
  refine (div_le_div_of_nonneg_right (centered_pair_le w x) (add_nonneg hd hc)).trans ?_
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (sd_ratio_le hd hu hc) hp

private theorem stab_split (w x : M ⊕ R → ℝ) (ρ c : ℝ) :
    let y := leftPart x
    let Q := ∑ i, leftPart w i * (y i - rewardMean y)
    ∑ i, w i * diffR ρ c x i =
      -Q * (1 / (rewardSD y + c) - ρ / (rewardSD x + c)) +
        ρ * ∑ i, pooled w i * white c x i := by
  intro y Q
  let z := Sum.elim (white c y) (fun _ : R => (0 : ℝ))
  have hz : ∑ i, w i * z i = Q / (rewardSD y + c) := by
    rw [Fintype.sum_sum_type]
    simp only [z, Sum.elim_inl, Sum.elim_inr, mul_zero, sum_const_zero, add_zero,
      white, ← mul_div_assoc, ← sum_div]
    rfl
  have he (i) : w i * diffR ρ c x i =
      ρ * (w i * whiteDiff c x i) + (ρ - 1) * (w i * z i) := by
    change w i * (ρ * white c x i - z i) =
      ρ * (w i * (white c x i - z i)) + (ρ - 1) * (w i * z i)
    ring
  simp only [he, sum_add_distrib, ← mul_sum, hz, dot_split]
  unfold Q y
  ring

private theorem stab_dot (w x : M ⊕ R → ℝ) {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 ≤ c)
    (hu : rewardSD x ≤ 1 / 2) (hs : ρ * (rewardSD (leftPart x) + c) ≤ rewardSD x + c) :
    ∑ i, w i * diffR ρ c x i ≤
      (1 - √(2 * ρ * c / (1 + 2 * c))) ^ 2 * pairing (leftPart w) (leftPart w) +
        ρ / (1 + 2 * c) * pairing (pooled w) (pooled w) := by
  rw [stab_split]
  refine add_le_add ?_ ((mul_le_mul_of_nonneg_left (stab_weighted (pooled w) x hc hu)
    hρ.le).trans (le_of_eq (by ring)))
  let y := leftPart x
  let a := leftPart w
  let Q := ∑ i, a i * (y i - rewardMean y)
  have hd := sd_nn y
  have hQ : |Q| ≤ pairing a a * rewardSD y := centered_pair_le a y
  have ha : 0 ≤ pairing a a := by rw [self_pair]; positivity
  change -Q * (1 / (rewardSD y + c) - ρ / (rewardSD x + c)) ≤ _ * pairing a a
  rcases (add_nonneg hd hc).eq_or_lt with e | e
  · have hz : rewardSD y = 0 := by linarith
    rw [hz, mul_zero] at hQ
    rw [abs_nonpos_iff.mp hQ, neg_zero, zero_mul]
    positivity
  have hD := (mul_pos hρ e).trans_le hs
  have hsub : 0 ≤ 1 / (rewardSD y + c) - ρ / (rewardSD x + c) := by
    rw [sub_nonneg, div_le_div_iff₀ hD e, one_mul]
    exact hs
  refine (mul_le_mul_of_nonneg_right ((neg_le_abs Q).trans hQ) hsub).trans ?_
  rw [mul_assoc, mul_comm _ (pairing a a)]
  exact mul_le_mul_of_nonneg_left (retained_gain hd hu hD hc hρ.le) ha

private theorem stab_index (w : M ⊕ R → ℝ) (hw : ∀ i, |w i| = 1) (c ρ : ℝ) :
    (1 - √(2 * ρ * c / (1 + 2 * c))) ^ 2 * pairing (leftPart w) (leftPart w) +
      ρ / (1 + 2 * c) * pairing (pooled w) (pooled w) ≤
        stabBound (Fintype.card M) (Fintype.card R) c ρ := by
  have hm := count_pos M
  have hn := count_pos (M ⊕ R)
  obtain ⟨k, hk⟩ := sign_index (w := leftPart w) (fun i => hw (.inl i))
  obtain ⟨l, hl⟩ := sign_index (w := fun j => w (.inr j)) (fun j => hw _)
  rw [self_pair, self_pair, pooled_energy w hw, centered_energy,
    sign_energy (w := leftPart w) (fun i => hw (.inl i)), mul_sub, mul_div_cancel₀ _ hm.ne',
    ← sq (countR M), mul_sub, mul_div_cancel₀ _ hn.ne', count_add, hk, hl, stabBound]
  refine le_sup'_of_le _ (mem_univ (k, l)) ?_
  exact le_rfl

private theorem stab_floor {m : ℕ} (hm : 0 < m) (r : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    1 / (1 + 2 * c) * √(((m : ℝ) + r) * r) ≤ stabBound m r c 1 := by
  let k : Fin (m + 1) := ⟨m, by omega⟩
  let l : Fin (r + 1) := ⟨r / 2, by omega⟩
  unfold stabBound
  refine le_sup'_of_le _ (mem_univ (k, l)) ?_
  change _ ≤ stabScore m r c 1 (2 * (m : ℝ) - m) (2 * ((r / 2 : ℕ) : ℝ) - r)
  rw [stabScore, show 2 * (m : ℝ) - m = m by ring, sub_self, Real.sqrt_zero, mul_zero,
    zero_add, show (m : ℝ) ^ 2 / m = m by field_simp]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ht1 : 2 * ((r / 2 : ℕ) : ℝ) ≤ r := by exact_mod_cast (show 2 * (r / 2) ≤ r by omega)
  have ht2 : (r : ℝ) ≤ 2 * ((r / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show r ≤ 2 * (r / 2) + 1 by omega)
  have hs : ((m : ℝ) + (2 * ((r / 2 : ℕ) : ℝ) - r)) ^ 2 ≤ (m : ℝ) ^ 2 := by
    apply pow_le_pow_left₀ <;> linarith
  nlinarith [show (0 : ℝ) ≤ m * (r : ℝ) by positivity]

private theorem stab_drop [Nonempty R] (x : M ⊕ R → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hu : rewardSD x ≤ 1 / 2) (hd : rewardSD x < rewardSD (leftPart x)) :
    change c x ≤ stabBound (Fintype.card M) (Fintype.card R) c 1 := by
  let y := leftPart x
  have hx : 0 < rewardSD x := by
    refine (sd_nn x).lt_of_ne fun e => ?_
    have h : rewardSD (leftPart x) = 0 :=
      sd_constant (a := rewardMean x) fun i => sd_zero e.symm (.inl i)
    linarith
  have hy : 0 < rewardSD y := hx.trans hd
  have he : ∑ j, white c y j ^ 2 ≤
      (∑ j, (y j - rewardMean y) ^ 2) / (rewardSD x + c) / (rewardSD y + c) := by
    simp only [white, div_pow, ← sum_div]
    rw [sq (rewardSD y + c), div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (add_le_add_left hd.le _))
      (by positivity)
  let a := rewardSD x / (rewardSD x + c)
  have ht : a ≤ rewardSD y / (rewardSD y + c) := by
    unfold a
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    change rewardSD x < rewardSD y at hd
    nlinarith only [mul_le_mul_of_nonneg_right hd.le hc]
  have ha : 0 ≤ a := div_nonneg hx.le (by positivity)
  have hl : (∑ i, white c x i ^ 2) ≤ countR R * a ^ 2 + ∑ j, white c y j ^ 2 := by
    rw [energy_white, energy_white, count_add, add_mul, add_comm]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha ht _) (count_pos M).le)
  have hsq : ∑ i, whiteDiff c x i ^ 2 ≤ countR R * a ^ 2 := by
    rw [shift_energy]
    change (∑ i, white c x i ^ 2) + (∑ j, white c y j ^ 2) -
      2 * ((∑ j, (y j - rewardMean y) ^ 2) / (rewardSD x + c) / (rewardSD y + c)) ≤ _
    linarith only [he, hl]
  have hs := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |whiteDiff c x i|)
  simp only [sq_abs, card_univ] at hs
  refine le_trans ?_ (stab_floor (Fintype.card_pos (α := M)) (Fintype.card R) hc)
  change _ ≤ 1 / (1 + 2 * c) * √((countR M + countR R) * countR R)
  rw [← count_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sd_ratio_le hx.le hu hc) (Real.sqrt_nonneg _))
  have hn := count_pos (M ⊕ R)
  have hr := count_pos R
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine hs.trans ((mul_le_mul_of_nonneg_left hsq hn.le).trans ?_)
  unfold a
  exact le_of_eq (by ring)

private theorem white_ratio_range [Nonempty R] {ρ : ℝ}
    (hρ : ρ = 1 ∨ ρ = countR M / countR (M ⊕ R)) : 0 < ρ ∧ ρ ≤ 1 := by
  rcases hρ with rfl | rfl
  · exact ⟨zero_lt_one, le_rfl⟩
  refine ⟨div_pos (count_pos _) (count_pos _), div_le_one_of_le₀ ?_ (count_pos _).le⟩
  rw [count_add]
  exact le_add_of_nonneg_right (count_pos R).le

/-- Unit interval rewards, nonnegative stabiliser, public divisor or actual counts. -/
theorem changeR_le_stabBound [Nonempty R] {x : M ⊕ R → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) {c ρ : ℝ} (hc : 0 ≤ c)
    (hρ : ρ = 1 ∨ ρ = countR M / countR (M ⊕ R)) :
    changeR ρ c x ≤ stabBound (Fintype.card M) (Fintype.card R) c ρ := by
  have hu := sd_half hx
  by_cases hs : ρ * (rewardSD (leftPart x) + c) ≤ rewardSD x + c
  · let w := fun i => if 0 ≤ diffR ρ c x i then (1 : ℝ) else -1
    have hw : ∀ i, |w i| = 1 := by intro i; unfold w; split <;> norm_num
    have e : changeR ρ c x = ∑ i, w i * diffR ρ c x i := by
      apply sum_congr rfl
      intro i _
      unfold w
      split_ifs with h
      · rw [abs_of_nonneg h, one_mul]
      · rw [abs_of_neg (not_le.mp h), neg_one_mul]
    rw [e]
    exact (stab_dot w x (white_ratio_range hρ).1 hc hu hs).trans (stab_index w hw c ρ)
  rcases hρ with rfl | rfl
  · rw [changeR_one]
    exact stab_drop x hc hu (by linarith)
  exact (hs (count_slope x hc)).elim

/-- Both blocks have mean one half and constant distance from that mean within each block. -/
def symmetricBatch (h : ℝ) (x : M ⊕ R → ℝ) : Prop :=
  rewardMean (x ∘ Sum.inl) = 1 / 2 ∧ rewardMean (x ∘ Sum.inr) = 1 / 2 ∧
    (∀ i, |x (.inl i) - 1 / 2| = h) ∧ ∀ j, |x (.inr j) - 1 / 2| = 1 / 2

private theorem half_block [Nonempty I] (a : I → ℝ) (ha : ∀ i, |a i| = 1)
    (hz : ∑ i, a i = 0) {h : ℝ} (hh : 0 ≤ h) :
    let y := fun i => 1 / 2 + h * a i
    rewardMean y = 1 / 2 ∧ (∀ i, |y i - 1 / 2| = h) ∧
      ∑ i, (y i - 1 / 2) ^ 2 = countR I * h ^ 2 := by
  intro y
  have he (i) : |y i - 1 / 2| = h := by
    unfold y
    rw [add_sub_cancel_left, abs_mul, ha, abs_of_nonneg hh, mul_one]
  refine ⟨?_, he, ?_⟩
  · simp only [rewardMean, y, sum_add_distrib, ← mul_sum, hz, mul_zero, add_zero,
      sum_const, card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (count_pos I).ne'
  · have hs (i) : (y i - 1 / 2) ^ 2 = h ^ 2 := by rw [← sq_abs, he]
    simp only [hs, sum_const, card_univ, nsmul_eq_mul, countR]

/-- For even positive sizes, the retained rewards are one half plus or minus `h`.
The deleted rewards are zero and one. The formula holds for both divisors. -/
theorem exists_stab_witness (M R : Type*) [Fintype M] [Fintype R] [Nonempty M] [Nonempty R]
    (hm : Even (Fintype.card M)) (hr : Even (Fintype.card R)) {c ρ h : ℝ}
    (hc : 0 < c) (hρ : ρ = 1 ∨ ρ = countR M / countR (M ⊕ R))
    (hh : 0 < h) (hu : h ≤ 1 / 2) :
    let D := √((countR M * h ^ 2 + countR R / 4) / countR (M ⊕ R))
    ∃ x : M ⊕ R → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ symmetricBatch h x ∧
      changeR ρ c x = countR M * h * (1 / (h + c) - ρ / (D + c)) +
        ρ * countR R / (2 * (D + c)) := by
  intro D
  obtain ⟨a, ha, ea⟩ := half_signs M hm
  obtain ⟨b, hb, eb⟩ := half_signs R hr
  let y := fun i => 1 / 2 + h * a i
  let z := fun j => 1 / 2 + (1 / 2) * b j
  let x := Sum.elim y z
  obtain ⟨hy, ay, ey⟩ := half_block a ha ea hh.le
  obtain ⟨hz, az, ez⟩ := half_block b hb eb (h := 1 / 2) (by norm_num)
  refine ⟨x, ?_, ⟨hy, hz, ay, az⟩, ?_⟩
  · intro i
    have hi : |x i - 1 / 2| ≤ 1 / 2 := by
      cases i with
      | inl j => exact (ay j).trans_le hu
      | inr j => exact (az j).le
    constructor <;> linarith [(abs_le.mp hi).1, (abs_le.mp hi).2]
  have hm' := count_pos M
  have hr' := count_pos R
  have hn := count_pos (M ⊕ R)
  have hx : rewardMean x = 1 / 2 := by
    rw [rewardMean, Fintype.sum_sum_type, div_eq_iff hn.ne']
    change (∑ i, y i) + ∑ j, z j = _
    rw [← sum_mean y, ← sum_mean z, show rewardMean y = _ from hy,
      show rewardMean z = _ from hz, count_add]
    ring
  have hd : rewardSD y = h := by
    rw [rewardSD, show rewardMean y = _ from hy, ey, mul_div_cancel_left₀ _ hm'.ne',
      Real.sqrt_sq hh.le]
  have hD : rewardSD x = D := by
    rw [rewardSD, hx, Fintype.sum_sum_type]
    change √(((∑ i, (y i - 1 / 2) ^ 2) + ∑ j, (z j - 1 / 2) ^ 2) / _) = _
    rw [ey, ez, show countR R * (1 / 2) ^ 2 = countR R / 4 by ring]
  have hhD : h ≤ D := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hn, count_add]
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le hu 2) hr'.le]
  obtain ⟨hρ0, hρ1⟩ := white_ratio_range hρ
  have hDc : 0 < D + c := add_pos (hh.trans_le hhD) hc
  have hs : 0 ≤ 1 / (h + c) - ρ / (D + c) := by
    rw [sub_nonneg, div_le_div_iff₀ hDc (by positivity), one_mul]
    exact (mul_le_of_le_one_left (by positivity) hρ1).trans (add_le_add_left hhD _)
  have hy' : rewardMean y = 1 / 2 := hy
  have hl (i : M) : |diffR ρ c x (.inl i)| = h * (1 / (h + c) - ρ / (D + c)) := by
    change |ρ * ((y i - rewardMean x) / (rewardSD x + c)) -
      (y i - rewardMean y) / (rewardSD y + c)| = _
    rw [hx, hy', hd, hD, show ρ * ((y i - 1 / 2) / (D + c)) - (y i - 1 / 2) / (h + c) =
      -((y i - 1 / 2) * (1 / (h + c) - ρ / (D + c))) by ring, abs_neg, abs_mul,
      show |y i - 1 / 2| = h from ay i, abs_of_nonneg hs]
  have hrw (j : R) : |diffR ρ c x (.inr j)| = ρ * ((1 / 2) / (D + c)) := by
    change |ρ * ((z j - rewardMean x) / (rewardSD x + c)) - 0| = _
    rw [sub_zero, hx, hD, abs_mul, abs_div, abs_of_pos hρ0, abs_of_pos hDc,
      show |z j - 1 / 2| = 1 / 2 from az j]
  rw [changeR, Fintype.sum_sum_type]
  simp only [hl, hrw, sum_const, card_univ, nsmul_eq_mul]
  change countR M * _ + countR R * _ = _
  rw [div_mul_eq_div_div]
  ring

/-- The chosen retained spread gives a lower bound whenever it lies in `(0, 1/2]`. -/
theorem exists_stab_lower (M R : Type*) [Fintype M] [Fintype R] [Nonempty M] [Nonempty R]
    (hm : Even (Fintype.card M)) (hr : Even (Fintype.card R)) {c ρ : ℝ}
    (hc : 0 < c) (hρ : ρ = 1 ∨ ρ = countR M / countR (M ⊕ R)) :
    let D₀ := √(countR R / countR (M ⊕ R)) / 2
    let h := √(c * (D₀ + c) / ρ) - c
    let D := √((countR M * h ^ 2 + countR R / 4) / countR (M ⊕ R))
    0 < h → h ≤ 1 / 2 → ∃ x : M ⊕ R → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
      symmetricBatch h x ∧ countR M * (1 - √(ρ * c / (D₀ + c))) ^ 2 +
        ρ * countR R / (2 * (D + c)) ≤ changeR ρ c x := by
  intro D₀ h D hh hu
  obtain ⟨x, hx, hsym, he⟩ := exists_stab_witness M R hm hr hc hρ hh hu
  refine ⟨x, hx, hsym, ?_⟩
  have hm' := count_pos M
  have hr' := count_pos R
  have hn := count_pos (M ⊕ R)
  have hrho := (white_ratio_range hρ).1
  have h0 : 0 ≤ D₀ := by unfold D₀; positivity
  have hDc := add_pos_of_nonneg_of_pos h0 hc
  have hD : D₀ ≤ D := by
    apply Real.le_sqrt_of_sq_le
    unfold D₀
    rw [div_pow, Real.sq_sqrt (by positivity)]
    calc
      _ = countR R / 4 / countR (M ⊕ R) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hn.le
  have hz : (h + c) * √(ρ / (D₀ + c) * c) = c := by
    unfold h
    rw [sub_add_cancel, ← Real.sqrt_mul (by positivity),
      show c * (D₀ + c) / ρ * (ρ / (D₀ + c) * c) = c ^ 2 by field_simp,
      Real.sqrt_sq hc.le]
  have hg := gain_identity hh.le hc (show 0 ≤ ρ / (D₀ + c) by positivity)
  rw [hz, sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero, div_mul_eq_mul_div] at hg
  rw [he, ← hg, mul_assoc (countR M) h]
  refine add_le_add_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) hh.le) hm'.le) _
  exact div_le_div_of_nonneg_left hrho.le hDc (add_le_add_left hD _)

section StabilisedGaussian

variable {ι E : Type*} [DecidableEq ι] {G : ℕ} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Use the current rollout count when `actual` is true and the public `G` otherwise. -/
def stabPatientUpdate (actual : Bool) (C c : ℝ) (a : Batch ι E G) : E :=
  whiteUpdate C (if actual then countR (Rolls a.prompts G) else G) c
    (singleBlock a.prompts a.reward) (singleBlock a.prompts a.score)

/-- Upper bound for the change of the update for one allowed pair of rollout counts. -/
def stabSensitivity (actual : Bool) (G m r : ℕ) (C c : ℝ) : ℝ :=
  if actual then C / m * stabBound m r c ((m : ℝ) / (m + r : ℕ))
  else C / G * stabBound m r c 1

private theorem whiteUpdate_union {S U : Finset ι} (h : Disjoint S U) (C b c : ℝ)
    (x : ι → Fin G → ℝ) (g : ι → Fin G → E) :
    whiteUpdate C b c (singleBlock (S ∪ U) x) (singleBlock (S ∪ U) g) =
      whiteUpdate C b c (blocks S U x) (blocks S U g) := by
  have hn : countR (Rolls (S ∪ U) G) = countR (Rolls S G ⊕ Rolls U G) := by
    simp [countR, Rolls, card_union_of_disjoint h, add_mul]
  have hm : rewardMean (singleBlock (S ∪ U) x) = rewardMean (blocks S U x) := by
    rw [rewardMean, rewardMean, hn, single_sum, blocks_sum h]
  let f := fun i j => (x i j - rewardMean (blocks S U x)) ^ 2
  have hd : rewardSD (singleBlock (S ∪ U) x) = rewardSD (blocks S U x) := by
    have e (i) : (blocks S U x i - rewardMean (blocks S U x)) ^ 2 = blocks S U f i := by
      cases i <;> rfl
    simp only [rewardSD, hn, hm, e, blocks_sum h]
    rw [← single_sum (S ∪ U) f]
    rfl
  let v := fun i j =>
    ((x i j - rewardMean (blocks S U x)) / (rewardSD (blocks S U x) + c)) • clip C (g i j)
  have ev (i) : white c (blocks S U x) i • clip C (blocks S U g i) = blocks S U v i := by
    cases i <;> rfl
  rw [whiteUpdate, whiteUpdate, sum_congr rfl fun i _ => ev i, blocks_sum h,
    ← single_sum (S ∪ U) v]
  simp only [white, hm, hd]
  rfl

private theorem stab_removal {C c Δ : ℝ} (actual : Bool) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hG : 0 < G) {P : ℕ → ℕ → Prop}
    (hΔ : ∀ S U : Finset ι, allowedPair P S U →
      stabSensitivity actual G (#S * G) (#U * G) C c ≤ Δ)
    {a b : Batch ι E G} (h : patientRemoval P a b) :
    dist (stabPatientUpdate actual C c a) (stabPatientUpdate actual C c b) ≤ Δ := by
  obtain ⟨U, hp, e, hx, he⟩ := h
  have := hp.1.coe_sort
  have := hp.2.1.coe_sort
  have : NeZero G := ⟨hG.ne'⟩
  have hn : countR (Rolls (b.prompts ∪ U) G) = countR (Rolls b.prompts G ⊕ Rolls U G) := by
    simp [countR, Rolls, card_union_of_disjoint hp.2.2.1, add_mul]
  have hr : singleBlock b.prompts b.reward = singleBlock b.prompts a.reward := by
    funext i
    exact congrFun (he i.1 i.1.property).1 i.2
  have hg : singleBlock b.prompts b.score = singleBlock b.prompts a.score := by
    funext i
    exact congrFun (he i.1 i.1.property).2 i.2
  let x := blocks b.prompts U a.reward
  let g := blocks b.prompts U a.score
  have hx' (i) : x i ∈ Set.Icc (0 : ℝ) 1 := by
    rw [e] at hx
    rcases i with ⟨⟨j, hj⟩, k⟩ | ⟨⟨j, hj⟩, k⟩
    · exact hx j (mem_union_left _ hj) k
    · exact hx j (mem_union_right _ hj) k
  have hb : stabSensitivity actual G (Fintype.card (Rolls b.prompts G))
      (Fintype.card (Rolls U G)) C c ≤ Δ := by
    simpa only [Rolls, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] using hΔ _ _ hp
  rw [dist_eq_norm, stabPatientUpdate, stabPatientUpdate, e, hn, hr, hg, whiteUpdate_union hp.2.2.1]
  refine le_trans ?_ hb
  cases actual
  · have hG' : 0 < (G : ℝ) := by positivity
    exact ((transfer_public E hC hG' c x).1 g).trans
      (mul_le_mul_of_nonneg_left (changeR_le_stabBound hx' hc (Or.inl rfl)) (by positivity))
  · have hm := count_pos (Rolls b.prompts G)
    have hle := ((transfer_counts E hC c x).1 g).trans
      (mul_le_mul_of_nonneg_left (changeR_le_stabBound hx' hc (Or.inr rfl)) (by positivity))
    unfold stabSensitivity
    rw [← Fintype.card_sum]
    exact hle

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Sufficient GDP budget for one noisy update with either divisor. -/
theorem stab_patient_gdp (actual : Bool) (P : ℕ → ℕ → Prop) {C c σ μ : ℝ}
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hσ : 0 < σ) (hG : 0 < G)
    (hΔ : ∀ S U : Finset ι, allowedPair P S U →
      stabSensitivity actual G (#S * G) (#U * G) C c ≤ μ * σ) :
    DP (whiteAdj P) (Curve.gdp μ)
      (noisyRelease hσ (stabPatientUpdate (ι := ι) (E := E) (G := G) actual C c)) := by
  have hs : Sens (whiteAdj P) (μ * σ)
      (stabPatientUpdate (ι := ι) (E := E) (G := G) actual C c) := by
    rintro a b (hab | hba)
    · exact stab_removal actual hC hc hG hΔ hab
    · rw [dist_comm]
      exact stab_removal actual hC hc hG hΔ hba
  have hg := gaussian_mechanism_gdp _ σ hσ (isoGaussian_isGDPNoise hσ) hs
  rw [mul_div_cancel_right₀ _ hσ.ne'] at hg
  exact hg

end StabilisedGaussian

end Stabilised

end

end DPLean.WhiteningPatientUnit
