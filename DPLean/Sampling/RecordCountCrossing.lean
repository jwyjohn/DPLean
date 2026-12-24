import DPLean.Sampling.TwoLevelHospital
import DPLean.OneDirection.GroupStep
import DPLean.Literature.GroupSampling

/-!
# A fixed compute budget for one user: `K + 1` records against `K` records

## The setting

One user has `K` records. The expected number of sampled records of this user in one step is fixed: it is `m`. So each record is
sampled with the probability `m / K`, independently. The sum of the sampled contributions gets Gaussian noise `N(0, σ²)`. The privacy
unit is the user with all records. The question: is it better for the privacy of the user to split the budget `m` over more records?

`recordBudgetStep K m σ` is the output for a user with `K` aligned records (`patientStep` with the rate `m / K` and the contributions
`1`). It is the mixture `∑ j, Binomial(K, m / K)(j) • N(j, σ²)` (`recordBudgetStep_eq`). The other output of the pair is `N(0, σ²)`.
This pair dominates the one-step hockey-stick curves in both directions, for each protected group of at most `K` records with
contributions of norm at most `1` (`recordBudgetStep_dominates`, from `DPLean.OneDirection.GroupStep`). A data set that consists of
exactly `K` records with the same unit contribution, against the empty data set, attains the pair after the projection onto the common
direction (`recordBudgetStep_attained`).

Remove direction: the output with the user against the noise. Add direction: the noise against the output with the user.
`hockeyStick ε P Q` is the smallest `δ` for the pair `(P, Q)` at the level `ε`.

## The results

Let `K ≥ 1`, `0 < m ≤ K` and `σ > 0`. The number `m` is real.

* `recordCount_tv_lt`, `recordCount_zero_eps_lt`: at `ε = 0` the value for `K + 1` records is strictly smaller than the value for `K`
  records (total variation distance; hockey-stick form). `recordCount_tv_lt_of_lt`: the same for each pair `K < K'`.
* `recordCount_unique_crossing`: in the remove direction there is one level `εs > 0`. For `0 ≤ ε < εs` the `K + 1` records have the
  strictly smaller `δ`; at `εs` the two values are equal; for each `ε > εs` the `K` records have the strictly smaller `δ`.
  `recordCount_existsUnique_crossing` is the form with `∃!` on `ε ≥ 0`.
* `recordCount_add_direction`: in the add direction there is no change of the order. For each `ε ≥ 0` the `δ` of `K + 1` records is at
  most the `δ` of `K` records. It is strictly smaller exactly if `e ^ (-ε) > (1 - m / K) ^ K`.
* `recordCount_curve_unique_crossing`: the two-sided curves (the larger one of the two directions) cross exactly once on `ε ≥ 0`.
* `recordCount_zero_lt`: the probability of no sampled record is strictly larger for `K + 1` records.

So a comparison at one `ε` does not decide which number of records is better at another `ε`. Numerical values (not proved here, from
a working script that is not in the repository) for `σ = 1`: the level `εs` is about `0.0613` for `m = 0.1`, `K = 1` (with `δ` about `0.024`),
and about `0.356` for `m = 0.5`, `K = 4` (with `δ` about `0.108`).

## The proof

**The step at `ε = 0`.** Let `τ` be the best threshold in standard normal coordinates (the output divided by `σ`) for `K + 1` records.
For `J ~ Binomial(K + 1, m / (K + 1))` the mean likelihood ratio at `τ` is `1`, and the inequality `1 + x ≤ exp x` gives
`2 τ σ ≤ E[J²] / E[J]` (`rcc_threshold_le`). Keep this threshold fixed. Go from `K` records to `K + 1` records on a path: `K` records have
the rate `p = (m - r) / K` and one more record has the rate `r`, for `0 ≤ r ≤ m / (K + 1)`. At each interior point of the path the
derivative of the gain of the test in `r` is `p - r` times the mean of a second difference of the normal distribution function under
`Binomial(K - 1, p)`. The weights of this law do not decrease up to the floor of `m - r`. The threshold bound and a telescoping sum
show that this mean is strictly negative (`rcc_telescope`, `rcc_second_diff`). The gain is continuous at the end points, so this one test
has a strictly larger gain for `K` records than for `K + 1` records. The best test for `K` records is at least as good.

The referee report uses the best threshold at each point of the path and differentiates it. That is not necessary: the bound for the
best threshold at the end point of the path is sufficient for the whole path.

**The crossing.** For `m < K` and `0 ≤ j ≤ K`, the quotient of the binomial weights for `K + 1` and for `K` records at the count `j` is
`c θ ^ j / (K + 1 - j)`, with `c, θ > 0`. So the sign of the difference (the weight for `K + 1` minus the weight for `K`)
is the sign of the convex function `c θ ^ j - (K + 1 - j)`, and
the counts where the difference is not positive form an interval (`rcc_interval`). The difference is strictly positive at `0` and at
`K + 1` (the weight for `K` records is `0` there). For `m = K` the count for `K` records is always `K`, and the sign condition has a
direct proof. This is the sign pattern `+, -, +` of `hospitalCall_mixture_crossing`, the integral form of `mixGauss_unique_crossing` in
`DPLean.Sampling.TwoLevelHospital`. That theorem gives exactly one crossing above the likelihood level `(1 - m / K) ^ K`. The strict
comparison at `ε = 0` shows that it is at a positive `ε`.

## Limits

* One step only. The theorems say nothing about the `(ε, δ)` curve of many steps.
* The noise `σ` is the same for both numbers of records. The clip norm of one record is `1`, and the sum of the user is not clipped
  again. The sampled records stay hidden, and the sampling rates do not depend on the data.
* The comparison is for the dominating pairs, that is, for the worst case over the data. For one fixed data set the order can differ.
* The theorems give no formula for `εs`.

Maintenance: the proofs use sixteen private declarations of three other modules (`open private` below). A change of one of these names or
statements can break this file. The public statements use only public definitions.

## Earlier work

The source is the referee report `reviews/codex_scan8_train_check.md`, Section 5 (item U3). The report has `0 < m < K` and the remove
direction. The case `m = K` (with `K` records each record is always sampled), the add direction and the two-sided curve are additions
of this file.

* The closest source is arXiv 2407.07737 (Charles et al., July 2024). It has the setting of a fixed compute budget and compares group
  sizes for sampling of single records by numerical calculations (of the noise variance).
* The dominating Gaussian mixture pair for a group of records is known: arXiv 2401.10294 (Ganesh).
* The proof uses the Gaussian mixture crossing theorem that was already in this library. The added step is the strict decrease of the
  total variation distance; it puts the crossing at a positive `ε`.
* We did not find an earlier source that states this strict comparison for consecutive numbers of records or the resulting unique
  positive crossing.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace DPLean

open private mixTV_els from DPLean.Sampling.UserSamplingAllRates
open private binE binE_eq binE_one binE_sub binE_const_mul binE_mono hasDerivAt_binE gain binE_gain_le exists_threshold
  from DPLean.Sampling.BinomialTVRatio
open private tlh_mixTV_eq_call tlh_ofReal_lt tlh_call_nonneg tlh_call_eq_put tlh_integral_mixRatio
  from DPLean.Sampling.TwoLevelHospital

/-! ### Cells of the normal law and a telescoping sum -/

/-- The mass of the cell `[x, x + d]` is larger than the mass of `[y, y + d]` if `x < y` and the first cell is closer to `0`. -/
private lemma rcc_cell_lt {d x y : ℝ} (hd : 0 < d) (hxy : x < y) (h : 0 < x + y + d) :
    Phi (y + d) - Phi y < Phi (x + d) - Phi x := by
  have hder : ∀ s, HasDerivAt (fun s => Phi (s + d) - Phi s) (phi (s + d) - phi s) s := fun s =>
    HasDerivAt.fun_sub ((hasDerivAt_Phi (s + d)).comp_add_const s d) (hasDerivAt_Phi s)
  have hanti : StrictAntiOn (fun s => Phi (s + d) - Phi s) (Set.Ici (-(d / 2))) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici _) (fun s _ => (hder s).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    have hs0 : -(d / 2) < s := hs
    have : phi (s + d) < phi s := by
      rw [phi_eq, phi_eq]
      have : Real.exp (-(s + d) ^ 2 / 2) < Real.exp (-s ^ 2 / 2) :=
        Real.exp_lt_exp.2 (by nlinarith [mul_pos hd (show 0 < s + d / 2 by linarith)])
      gcongr
    rw [(hder s).deriv]; linarith
  rcases le_or_gt (-(d / 2)) x with hx | hx
  · exact hanti (Set.mem_Ici.2 hx) (Set.mem_Ici.2 (hx.trans hxy.le)) hxy
  · -- reflect the first cell
    have h1 := hanti (Set.mem_Ici.2 (show -(d / 2) ≤ -(x + d) by linarith)) (Set.mem_Ici.2 (show -(d / 2) ≤ y by linarith))
      (show -(x + d) < y by linarith)
    simp only at h1
    rw [show -(x + d) + d = -x by ring, Phi_neg, Phi_neg] at h1
    linarith

/-- **The telescoping lemma.** The weights increase up to the index `L`; each of `b 0, …, b L` is larger than `b (L + 1)`; after `L`
the sequence `b` does not increase. Then the weighted sum of the decrements of `b` is positive. -/
private lemma rcc_telescope {w b : ℕ → ℝ} {L n : ℕ} (hLn : L ≤ n) (hw0 : 0 < w 0) (hw : ∀ j, 0 ≤ w j)
    (hmono : ∀ j < L, w j ≤ w (j + 1)) (hb1 : ∀ i ≤ L, b (L + 1) < b i) (hb2 : ∀ j, L < j → b (j + 1) ≤ b j) :
    0 < ∑ j ∈ range (n + 1), w j * (b j - b (j + 1)) := by
  have hA : ∀ k ≤ L, w 0 * (b 0 - b (L + 1)) ≤
      ∑ j ∈ range (k + 1), w j * (b j - b (j + 1)) + w k * (b (k + 1) - b (L + 1)) := fun k => by
    induction k with
    | zero => intro _; simp only [zero_add, Finset.sum_range_one]; linarith
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := mul_le_mul_of_nonneg_right (hmono k (by omega)) (sub_nonneg.2 (hb1 (k + 1) hk).le)
      rw [Finset.sum_range_succ]
      linarith
  induction n, hLn using Nat.le_induction with
  | base =>
    have h1 := hA L le_rfl
    rw [sub_self, mul_zero, add_zero] at h1
    exact (mul_pos hw0 (sub_pos.2 (hb1 0 (Nat.zero_le _)))).trans_le h1
  | succ n hn ih =>
    rw [Finset.sum_range_succ]
    exact add_pos_of_pos_of_nonneg ih (mul_nonneg (hw _) (sub_nonneg.2 (hb2 _ (by omega))))

/-! ### Two identities for the binomial mean -/

/-- Condition on one record. -/
private lemma rcc_binE_succ (n : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    binE (n + 1) p f = (1 - p) * binE n p f + p * binE n p (fun j => f (j + 1)) := by
  have h1 : (1 - p) * binE n p f
      = ∑ j ∈ range (n + 2), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j) * f j := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self, binE, Finset.mul_sum]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [Nat.succ_sub this, pow_succ]; ring
  rw [h1, binE, binE, Finset.sum_range_succ', Finset.sum_range_succ' _ (n + 1), Finset.mul_sum, add_right_comm,
    ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.choose_succ_succ, Nat.add_sub_add_right, pow_succ]; push_cast; ring
  · simp

/-- Size bias: `E_{n+1}[J g(J)] = (n + 1) p E_n[g(J + 1)]`. -/
private lemma rcc_binE_mul (n : ℕ) (p : ℝ) (g : ℕ → ℝ) :
    binE (n + 1) p (fun j => j * g j) = (n + 1) * p * binE n p (fun j => g (j + 1)) := by
  rw [binE, binE, Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ((n : ℝ) + 1) * n.choose j = (n + 1).choose (j + 1) * ((j : ℝ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n j
  rw [Nat.add_sub_add_right, pow_succ]; push_cast
  linear_combination (-(p ^ j * p * (1 - p) ^ (n - j) * g (j + 1))) * h

private lemma rcc_binE_id (n : ℕ) (p : ℝ) : binE n p (fun j => (j : ℝ)) = n * p := by
  rcases n with _ | n
  · simp [binE]
  · have h := rcc_binE_mul n p (fun _ => 1)
    simp only [mul_one, binE_one] at h
    rw [h]; push_cast; ring

private lemma rcc_binE_add (K : ℕ) (p : ℝ) (f g : ℕ → ℝ) : binE K p (fun j => f j + g j) = binE K p f + binE K p g := by
  simp only [binE, mul_add, Finset.sum_add_distrib]

/-- **The threshold bound.** At the best threshold `τ` the mean likelihood ratio is `1`. The inequality `1 + x ≤ exp x` gives
`2 τ ≤ d E[J²] / E[J] = d (n p + 1)` for `n + 1` records. -/
private lemma rcc_threshold_le {n : ℕ} {p d τ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hd : 0 < d)
    (hτ : binE (n + 1) p (fun j => stepRatio (d * j) τ) = 1) : 2 * τ ≤ d * (n * p + 1) := by
  have h1 : binE (n + 1) p (fun j => 1 + (d * τ * j - d ^ 2 / 2 * (j * (j : ℝ)))) ≤ 1 := by
    refine (binE_mono hp0.le hp1 fun j _ => ?_).trans hτ.le
    refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
    ring
  have h2 := rcc_binE_mul n p (fun j => (j : ℝ))
  push_cast at h2
  rw [rcc_binE_add n p (fun j => (j : ℝ)) (fun _ => 1), rcc_binE_id, binE_one] at h2
  rw [rcc_binE_add, binE_one, binE_sub, binE_const_mul, binE_const_mul, rcc_binE_id, h2] at h1
  push_cast at h1
  have h3 : 0 < d * ((n + 1) * p) := by positivity
  refine le_of_mul_le_mul_left ?_ h3
  linarith

/-! ### The interpolation -/

/-- The mean of a second difference is negative: `E[f(S + 2) - 2 f(S + 1) + f(S)] < 0` for `S ~ Binomial(n, p)`, written with the
cells of the normal law. -/
private lemma rcc_second_diff {n : ℕ} {p d τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hd : 0 < d)
    (hτ : 2 * τ < d * ((n + 1) * p + 1)) :
    0 < binE n p (fun j => (gain d τ (j + 1) - gain d τ j) - (gain d τ (j + 1 + 1) - gain d τ (j + 1))) := by
  have hq : 0 < 1 - p := by linarith
  have hnp : 0 ≤ ((n : ℝ) + 1) * p := by positivity
  have hfl := Nat.floor_le hnp
  have hfl2 := Nat.lt_floor_add_one (((n : ℝ) + 1) * p)
  have hcell : ∀ i k : ℕ, i < k → ⌊((n : ℝ) + 1) * p⌋₊ + 1 ≤ k →
      gain d τ (k + 1) - gain d τ k < gain d τ (i + 1) - gain d τ i := fun i k hik hk => by
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hik' : (i : ℝ) < k := by exact_mod_cast hik
    have hk' : ((⌊((n : ℝ) + 1) * p⌋₊ : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast hk
    have h := rcc_cell_lt (d := d) (x := d * i - τ) (y := d * k - τ) hd (by nlinarith) (by nlinarith [mul_nonneg hd.le hi])
    simp only [gain]
    push_cast
    rw [show d * ((k : ℝ) + 1) - τ = d * k - τ + d by ring, show d * ((i : ℝ) + 1) - τ = d * i - τ + d by ring]
    linarith
  have hLn : ⌊((n : ℝ) + 1) * p⌋₊ ≤ n := by
    have : ⌊((n : ℝ) + 1) * p⌋₊ < n + 1 := (Nat.floor_lt hnp).2 (by push_cast; nlinarith)
    omega
  refine rcc_telescope (w := fun j => (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)) (b := fun j => gain d τ (j + 1) - gain d τ j)
    hLn (by simp; positivity) (fun j => by positivity) (fun j hj => ?_) (fun i hi => hcell _ _ (by omega) le_rfl)
    (fun j hj => (hcell _ _ (by omega) (by omega)).le)
  -- the binomial weights increase up to the floor of `(n + 1) p`
  have hj1 : ((j : ℝ) + 1) ≤ (n + 1) * p := le_trans (by exact_mod_cast hj) hfl
  obtain ⟨k, rfl⟩ : ∃ k, n = j + 1 + k := ⟨n - (j + 1), by omega⟩
  have hc : ((j + 1 + k).choose (j + 1) : ℝ) * ((j : ℝ) + 1) = (j + 1 + k).choose j * ((k : ℝ) + 1) := by
    have h := Nat.choose_succ_right_eq (j + 1 + k) j
    rw [show j + 1 + k - j = k + 1 by omega] at h
    exact_mod_cast h
  simp only [show j + 1 + k - j = k + 1 by omega, show j + 1 + k - (j + 1) = k by omega]
  push_cast at hj1
  have h1 : ((j : ℝ) + 1) * (1 - p) ≤ (k + 1) * p := by linarith
  have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  refine le_of_mul_le_mul_left ?_ hj0
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ((j + 1 + k).choose j : ℝ) * p ^ j * (1 - p) ^ k by positivity)
  calc _ = ((j + 1 + k).choose j : ℝ) * p ^ j * (1 - p) ^ k * (((j : ℝ) + 1) * (1 - p)) := by ring
    _ ≤ _ := h2
    _ = _ := by rw [pow_succ p j]; linear_combination (-(p ^ j * p * (1 - p) ^ k)) * hc

/-- **The comparison at one fixed threshold.** If `2 τ ≤ d ((n + 1) m / (n + 2) + 1)`, then the threshold test has a strictly larger
gain for `n + 1` records than for `n + 2` records, at the same expected number `m`. -/
private lemma rcc_gain_lt {n : ℕ} {m d τ : ℝ} (hm0 : 0 < m) (hm : m ≤ n + 1) (hd : 0 < d)
    (hτ : 2 * τ ≤ d * ((n + 1) * (m / (n + 2)) + 1)) :
    binE (n + 2) (m / (n + 2)) (gain d τ) < binE (n + 1) (m / (n + 1)) (gain d τ) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  set r₁ := m / ((n : ℝ) + 2) with hr₁
  have hr0 : 0 < r₁ := by positivity
  have hr₁m : r₁ * (n + 2) = m := div_mul_cancel₀ _ hn2.ne'
  set G := gain d τ with hG
  set P : ℝ → ℝ := fun r => (m - r) / (n + 1) with hP
  -- `n + 1` records with the rate `P r` and one record with the rate `r`
  set H : ℝ → ℝ := fun r => (1 - r) * binE (n + 1) (P r) G + r * binE (n + 1) (P r) (fun j => G (j + 1)) with hH
  have hPm : ∀ r, ((n : ℝ) + 1) * P r = m - r := fun r => by simp only [hP]; field_simp
  have hcont : Continuous H := by simp only [hH, hP, binE]; fun_prop
  have hanti : StrictAntiOn H (Set.Icc 0 r₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn fun r hr => ?_
    rw [interior_Icc] at hr
    have e := hPm r
    have hPr : r < P r := by nlinarith [hr.2]
    have hP0 : 0 < P r := hr.1.trans hPr
    have hP1 : P r < 1 := by nlinarith [hr.1]
    have hsd := rcc_second_diff (n := n) hP0 hP1 hd (τ := τ) (lt_of_le_of_lt hτ (by
      refine mul_lt_mul_of_pos_left ?_ hd
      nlinarith [hr.2]))
    rw [← hG] at hsd
    have hPd : HasDerivAt P (-1 / (n + 1)) r := ((hasDerivAt_id r).const_sub m).div_const _
    have hB : ∀ f : ℕ → ℝ, HasDerivAt (fun r => binE (n + 1) (P r) f)
        (-(binE n (P r) (fun j => f (j + 1)) - binE n (P r) f)) r := fun f => by
      refine ((hasDerivAt_binE (n + 1) f hP0.ne').comp r hPd).congr_deriv ?_
      rw [rcc_binE_mul n (P r) (fun j => f j - f (j - 1))]
      simp only [Nat.add_sub_cancel]
      rw [binE_sub]
      field_simp
    have hHd := (((hasDerivAt_id r).const_sub 1).mul (hB G)).add ((hasDerivAt_id r).mul (hB fun j => G (j + 1)))
    rw [HasDerivAt.deriv (f := H) hHd]
    rw [binE_sub, binE_sub, binE_sub] at hsd
    simp only [id]
    rw [rcc_binE_succ n (P r) G, rcc_binE_succ n (P r) fun j => G (j + 1)]
    have := mul_pos (sub_pos.2 hPr) hsd
    linarith
  have h := hanti (Set.left_mem_Icc.2 hr0.le) (Set.right_mem_Icc.2 hr0.le) hr0
  have hP₁ : P r₁ = r₁ := by simp only [hP]; rw [div_eq_iff hn.ne']; linarith
  simp only [hH, hP₁, sub_zero, one_mul, zero_mul, add_zero] at h
  rw [rcc_binE_succ (n + 1)]
  simpa [hP] using h

/-- **Strict decrease of the total variation distance.** One user has the fixed expected number `m` of sampled records per step, split
over `K` records. For `K ≥ 1`, `0 < m ≤ K` and `σ > 0`, the distance between the output and the noise is strictly smaller for `K + 1`
records than for `K` records. -/
theorem recordCount_tv_lt {K : ℕ} (hK : 1 ≤ K) {m σ : ℝ} (hm0 : 0 < m) (hm : m ≤ K) (hσ : 0 < σ) :
    mixTV (binomWeight (K + 1) (m / (K + 1 : ℕ))) (fun j : Fin (K + 1 + 1) => ((j : ℕ) : ℝ) / σ) <
      mixTV (binomWeight K (m / K)) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  rw [mixTV_els (by omega), mixTV_els (by omega)]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  push_cast at hm
  have e2 : ((n + 1 + 1 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
  have e1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hp0 : 0 < m / ((n : ℝ) + 2) := by positivity
  have hp1 : m / ((n : ℝ) + 2) ≤ 1 := (div_le_one hn2).2 (by linarith)
  -- the best threshold for `K + 1` records is used for both counts
  obtain ⟨τ, -, -, hτ, hF⟩ := exists_threshold (K := n + 1 + 1) (by omega) (a := ((n + 1 + 1 : ℕ) : ℝ) / σ)
    (by positivity) hp0 hp1
  have hd : ((n + 1 + 1 : ℕ) : ℝ) / σ / ((n + 1 + 1 : ℕ) : ℝ) = 1 / σ := by field_simp
  have hd' : ((n + 1 : ℕ) : ℝ) / σ / ((n + 1 : ℕ) : ℝ) = 1 / σ := by field_simp
  rw [hd] at hτ hF
  have hle := binE_gain_le (K := n + 1) (p := m / ((n : ℝ) + 1)) (by positivity) ((div_le_one hn).2 hm)
    (((n + 1 : ℕ) : ℝ) / σ) τ
  rw [hd'] at hle
  have hτ' := rcc_threshold_le hp0 hp1 (one_div_pos.2 hσ) hτ
  push_cast at hτ'
  rw [e2, e1] at *
  rw [hF]
  exact (rcc_gain_lt hm0 hm (one_div_pos.2 hσ) hτ').trans_le hle

/-- The distance is strictly decreasing in the number of records: `K` against each larger number `K'`. -/
theorem recordCount_tv_lt_of_lt {K K' : ℕ} (hK : 1 ≤ K) (hKK : K < K') {m σ : ℝ} (hm0 : 0 < m) (hm : m ≤ K) (hσ : 0 < σ) :
    mixTV (binomWeight K' (m / K')) (fun j : Fin (K' + 1) => ((j : ℕ) : ℝ) / σ) <
      mixTV (binomWeight K (m / K)) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) := by
  induction K', hKK using Nat.le_induction with
  | base => exact recordCount_tv_lt hK hm0 hm hσ
  | succ n hn ih =>
    have h1 : (K : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_succ_le hn)
    exact (recordCount_tv_lt (by omega) hm0 (hm.trans h1) hσ).trans ih

/-! ### The sign pattern of the two binomial laws -/

/-- The law `Binomial(K, p)` on the larger set `{0, …, K + 1}`. The weight of `K + 1` is `0`. -/
private noncomputable def rccExt (K : ℕ) (p : ℝ) (j : Fin (K + 1 + 1)) : ℝ :=
  (K.choose j : ℝ) * p ^ (j : ℕ) * (1 - p) ^ (K - j)

private lemma rccExt_castSucc (K : ℕ) (p : ℝ) (j : Fin (K + 1)) : rccExt K p j.castSucc = binomWeight K p j := by
  simp [rccExt, binomWeight]

private lemma rccExt_last (K : ℕ) (p : ℝ) : rccExt K p (Fin.last (K + 1)) = 0 := by simp [rccExt]

private lemma sum_rccExt (K : ℕ) (p : ℝ) : ∑ j, rccExt K p j = 1 := by
  rw [Fin.sum_univ_castSucc, rccExt_last, add_zero, ← sum_binomWeight K p]
  exact Finset.sum_congr rfl fun j _ => rccExt_castSucc K p j

private lemma mixRatio_rccExt (K : ℕ) (p σ : ℝ) :
    mixRatio (rccExt K p) (fun j : Fin (K + 1 + 1) => ((j : ℕ) : ℝ) / σ)
      = mixRatio (binomWeight K p) fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ := by
  funext z
  rw [mixRatio, mixRatio, Fin.sum_univ_castSucc, rccExt_last, zero_mul, add_zero]
  exact Finset.sum_congr rfl fun j _ => by rw [rccExt_castSucc, Fin.val_castSucc]

private lemma rccExt_nonneg {K : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : Fin (K + 1 + 1)) : 0 ≤ rccExt K p j := by
  have : 0 ≤ 1 - p := by linarith
  unfold rccExt; positivity

/-- The probability of no sampled record strictly increases with the number of records. -/
theorem recordCount_zero_lt {K : ℕ} (hK : 1 ≤ K) {m : ℝ} (hm0 : 0 < m) (hm : m ≤ K) :
    (1 - m / K) ^ K < (1 - m / (K + 1 : ℕ)) ^ (K + 1) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hK1 : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  have hq : 0 < 1 - m / (K + 1 : ℕ) := by
    rw [sub_pos, div_lt_one hK1]; push_cast; linarith
  rcases hm.eq_or_lt with h | h
  · rw [h, div_self hK0.ne', sub_self, zero_pow (by omega), ← h]; exact pow_pos hq _
  have hp : 0 < 1 - m / K := by rw [sub_pos, div_lt_one hK0]; exact h
  -- Bernoulli's inequality for the quotient of the two bases
  set s := (1 - m / (K + 1 : ℕ)) / (1 - m / K) - 1 with hs
  have e : (((K + 1 : ℕ) : ℝ)) * s = m / K / (1 - m / K) := by
    rw [hs]
    have h1 : (K : ℝ) - m ≠ 0 := by linarith
    have h2 : 1 - m / K ≠ 0 := hp.ne'
    push_cast
    have h3 : (K : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hs0 : 0 < s := by
    have : 0 < ((K + 1 : ℕ) : ℝ) * s := by rw [e]; positivity
    exact pos_of_mul_pos_right this hK1.le
  have hb := one_add_mul_self_lt_rpow_one_add (s := s) (by linarith) hs0.ne' (p := ((K + 1 : ℕ) : ℝ))
    (by push_cast; linarith)
  rw [Real.rpow_natCast, e, hs, add_sub_cancel, div_pow, lt_div_iff₀ (pow_pos hp _)] at hb
  refine lt_of_eq_of_lt ?_ hb
  rw [pow_succ]
  field_simp
  ring

/-- For `m < K` and a count `j ≤ K` the difference of the two weights has the sign of `c θ ^ j - (K + 1 - j)`, a convex function of
`j`. -/
private lemma rcc_diff {K : ℕ} {m : ℝ} (hm0 : 0 < m) (hm : m < K) :
    ∃ c θ : ℝ, 0 < θ ∧ 0 < c ∧ ∀ j : Fin (K + 1 + 1), (j : ℕ) ≤ K →
      0 < rccExt K (m / K) j ∧
      (binomWeight (K + 1) (m / (K + 1 : ℕ)) j - rccExt K (m / K) j) * ((K : ℝ) + 1 - (j : ℕ))
        = rccExt K (m / K) j * (c * θ ^ (j : ℕ) - ((K : ℝ) + 1 - (j : ℕ))) := by
  have hK0 : (0 : ℝ) < K := hm0.trans hm
  have hK1 : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  set p := m / K with hp
  set r := m / (K + 1 : ℕ) with hr
  have hp0 : 0 < p := by positivity
  have hr0 : 0 < r := by positivity
  have hp1 : 0 < 1 - p := by rw [sub_pos, hp, div_lt_one hK0]; exact hm
  have hr1 : 0 < 1 - r := by rw [sub_pos, hr, div_lt_one hK1]; push_cast; linarith
  refine ⟨((K : ℝ) + 1) * ((1 - r) ^ (K + 1) / (1 - p) ^ K), r * (1 - p) / (p * (1 - r)), by positivity, by positivity,
    fun j hj => ?_⟩
  have hc0 : 0 < (K.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  refine ⟨by unfold rccExt; positivity, ?_⟩
  have hc : (K.choose j : ℝ) * ((K : ℝ) + 1) = (K + 1).choose j * ((K : ℝ) + 1 - (j : ℕ)) := by
    have h := Nat.choose_mul_succ_eq K (j : ℕ)
    have h2 : (((K + 1 - (j : ℕ) : ℕ)) : ℝ) = (K : ℝ) + 1 - (j : ℕ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← h2]; exact_mod_cast h
  obtain ⟨k, hk⟩ : ∃ k, K = (j : ℕ) + k := ⟨K - j, by omega⟩
  have hk1 : K + 1 - (j : ℕ) = k + 1 := by omega
  have hk2 : K - (j : ℕ) = k := by omega
  clear_value p r
  have e : r ^ (j : ℕ) * (1 - r) ^ (k + 1)
      = p ^ (j : ℕ) * (1 - p) ^ k * ((1 - r) ^ (K + 1) / (1 - p) ^ K * (r * (1 - p) / (p * (1 - r))) ^ (j : ℕ)) := by
    have h1 : (1 - r) ^ (K + 1) = (1 - r) ^ (j : ℕ) * (1 - r) ^ (k + 1) := by rw [← pow_add]; congr 1; omega
    have h2 : (1 - p) ^ K = (1 - p) ^ (j : ℕ) * (1 - p) ^ k := by rw [← pow_add]; congr 1
    rw [h1, h2, div_pow, mul_pow, mul_pow]
    field_simp
  unfold rccExt binomWeight
  rw [hk1, hk2]
  linear_combination (-(r ^ (j : ℕ) * (1 - r) ^ (k + 1))) * hc + (K.choose j : ℝ) * ((K : ℝ) + 1) * e

/-- The counts at which `K + 1` records do not have the larger weight form an interval. -/
private lemma rcc_interval {K : ℕ} (hK : 1 ≤ K) {m : ℝ} (hm0 : 0 < m) (hm : m ≤ K) {a j b : Fin (K + 1 + 1)} (haj : a ≤ j)
    (hjb : j ≤ b) (hbK : (b : ℕ) ≤ K) (ha : binomWeight (K + 1) (m / (K + 1 : ℕ)) a ≤ rccExt K (m / K) a)
    (hb : binomWeight (K + 1) (m / (K + 1 : ℕ)) b ≤ rccExt K (m / K) b) :
    binomWeight (K + 1) (m / (K + 1 : ℕ)) j ≤ rccExt K (m / K) j := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have haj' : (a : ℕ) ≤ j := haj
  have hjb' : (j : ℕ) ≤ b := hjb
  rcases hm.eq_or_lt with h | h
  · -- `m = K`: the law for `K` records is the point `K`
    have haK : (a : ℕ) = K := by
      by_contra hne
      have h0 : rccExt K (m / K) a = 0 := by
        rw [h, div_self hK0.ne', rccExt, sub_self, zero_pow (by omega), mul_zero]
      have hK1 : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
      have h1 : 0 < 1 - m / (K + 1 : ℕ) := by rw [sub_pos, div_lt_one hK1]; push_cast; linarith
      have h2 : 0 < ((K + 1).choose a : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
      have h3 : 0 < binomWeight (K + 1) (m / (K + 1 : ℕ)) a := by unfold binomWeight; positivity
      linarith
    have : j = a := Fin.ext (by omega)
    rwa [this]
  obtain ⟨c, θ, hθ, hc, hd⟩ := rcc_diff hm0 h
  have hiff : ∀ i : Fin (K + 1 + 1), (i : ℕ) ≤ K → (binomWeight (K + 1) (m / (K + 1 : ℕ)) i ≤ rccExt K (m / K) i ↔
      c * θ ^ ((i : ℕ) : ℝ) + (((i : ℕ) : ℝ) + -((K : ℝ) + 1)) ≤ 0) := fun i hi => by
    obtain ⟨h1, h2⟩ := hd i hi
    have hi' : ((i : ℕ) : ℝ) ≤ K := by exact_mod_cast hi
    have h3 : 0 < (K : ℝ) + 1 - (i : ℕ) := by linarith
    rw [Real.rpow_natCast]
    constructor <;> intro h4
    · by_contra h5
      have := mul_pos h1 (show 0 < c * θ ^ (i : ℕ) - ((K : ℝ) + 1 - (i : ℕ)) by linarith)
      rw [← h2] at this
      linarith [pos_of_mul_pos_left this h3.le]
    · by_contra h5
      have := mul_pos (show 0 < binomWeight (K + 1) (m / (K + 1 : ℕ)) i - rccExt K (m / K) i by linarith) h3
      rw [h2] at this
      linarith [pos_of_mul_pos_right this h1.le]
  have hconv : ConvexOn ℝ Set.univ fun x : ℝ => c * θ ^ x + (x + -((K : ℝ) + 1)) :=
    ((convexOn_rpow_left hθ).smul hc.le).add (ConvexOn.add (convexOn_id convex_univ) (convexOn_const _ convex_univ))
  have h1 := hconv.le_max_of_mem_Icc (Set.mem_univ (((a : ℕ) : ℝ))) (Set.mem_univ (((b : ℕ) : ℝ)))
    (z := ((j : ℕ) : ℝ)) ⟨by exact_mod_cast haj', by exact_mod_cast hjb'⟩
  rw [hiff j (by omega)]
  exact h1.trans (max_le ((hiff a (by omega)).1 ha) ((hiff b hbK).1 hb))

/-- The sign pattern `+, -, +` in the form of `hospitalCall_mixture_crossing`. -/
private lemma rcc_sign_form {K : ℕ} (hK : 1 ≤ K) {m σ : ℝ} (hm0 : 0 < m) (hm : m ≤ K) (hσ : 0 < σ) :
    rccExt K (m / K) 0 < binomWeight (K + 1) (m / (K + 1 : ℕ)) 0 ∧
    rccExt K (m / K) (Fin.last (K + 1)) < binomWeight (K + 1) (m / (K + 1 : ℕ)) (Fin.last (K + 1)) ∧
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ ∀ j : Fin (K + 1 + 1),
      0 ≤ (binomWeight (K + 1) (m / (K + 1 : ℕ)) j - rccExt K (m / K) j) *
        ((((j : ℕ) : ℝ) / σ - x) * (((j : ℕ) : ℝ) / σ - y)) := by
  have h0 : rccExt K (m / K) 0 < binomWeight (K + 1) (m / (K + 1 : ℕ)) 0 := by
    simpa [rccExt, binomWeight] using recordCount_zero_lt hK hm0 hm
  have hl : rccExt K (m / K) (Fin.last (K + 1)) < binomWeight (K + 1) (m / (K + 1 : ℕ)) (Fin.last (K + 1)) := by
    rw [rccExt_last]
    simp only [binomWeight, Fin.val_last, Nat.choose_self, Nat.sub_self, pow_zero, mul_one, Nat.cast_one, one_mul]
    positivity
  refine ⟨h0, hl, ?_⟩
  classical
  set S : Finset (Fin (K + 1 + 1)) := univ.filter fun j => binomWeight (K + 1) (m / (K + 1 : ℕ)) j ≤ rccExt K (m / K) j with hS
  have hmem : ∀ j, j ∈ S ↔ binomWeight (K + 1) (m / (K + 1 : ℕ)) j ≤ rccExt K (m / K) j := fun j => by simp [hS]
  have hne : S.Nonempty := by
    obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le (s := univ) univ_nonempty
      (f := binomWeight (K + 1) (m / (K + 1 : ℕ))) (g := rccExt K (m / K)) (by rw [sum_binomWeight, sum_rccExt])
    exact ⟨j, (hmem j).2 hj⟩
  have hpos : ∀ j ∈ S, 0 < ((j : ℕ) : ℝ) / σ := fun j hj => by
    refine div_pos ?_ hσ
    have : (j : ℕ) ≠ 0 := fun h => by
      have : j = 0 := Fin.ext (by simpa using h)
      rw [hmem, this] at hj; linarith
    exact_mod_cast Nat.pos_of_ne_zero this
  have hmono : ∀ i j : Fin (K + 1 + 1), i ≤ j → ((i : ℕ) : ℝ) / σ ≤ ((j : ℕ) : ℝ) / σ := fun i j hij =>
    div_le_div_of_nonneg_right (by exact_mod_cast hij) hσ.le
  have hmin := S.min'_mem hne
  have hmax := S.max'_mem hne
  refine ⟨((S.min' hne : ℕ) : ℝ) / σ, ((S.max' hne : ℕ) : ℝ) / σ, hpos _ hmin, hpos _ hmax, fun j => ?_⟩
  by_cases hj : j ∈ S
  · have h1 := hmono _ _ (S.min'_le j hj)
    have h2 := hmono _ _ (S.le_max' j hj)
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith [(hmem j).1 hj])
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  · have hj' : rccExt K (m / K) j < binomWeight (K + 1) (m / (K + 1 : ℕ)) j := not_le.1 fun h => hj ((hmem j).2 h)
    refine mul_nonneg (by linarith) ?_
    have hbK : ((S.max' hne : Fin (K + 1 + 1)) : ℕ) ≤ K := by
      by_contra hcon
      have : S.max' hne = Fin.last (K + 1) := Fin.ext (by rw [Fin.val_last]; omega)
      rw [hmem, this] at hmax
      linarith
    rcases lt_or_ge j (S.min' hne) with h | h
    · have h1 := hmono _ _ h.le
      have h2 := hmono _ _ (h.le.trans (S.min'_le _ hmax))
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · rcases lt_or_ge (S.max' hne) j with h' | h'
      · have h1 := hmono _ _ h'.le
        have h2 := hmono _ _ h
        exact mul_nonneg (by linarith) (by linarith)
      · exact absurd ((hmem j).2 (rcc_interval hK hm0 hm h h' hbK ((hmem _).1 hmin) ((hmem _).1 hmax))) hj

/-! ### The step of one user -/

/-- **The step for a user with `K` records at the expected number `m` of sampled records.** Each record is sampled with the
probability `m / K` and each sampled record adds `1` to the sum (clip norm `1`, all contributions aligned); the noise is `N(0, σ²)`.
The other output of the pair is `gaussianReal 0 (σ ^ 2)`. -/
noncomputable def recordBudgetStep (K : ℕ) (m : ℝ) (σ : ℝ≥0) : Measure ℝ :=
  patientStep (ENNReal.ofReal (m / K)) (fun _ : Fin K => 1) σ

private lemma rcc_rate {K : ℕ} (hK : 1 ≤ K) {m : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ K) : 0 ≤ m / K ∧ m / K ≤ 1 := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  exact ⟨by positivity, (div_le_one hK0).2 hm⟩

/-- The step is the binomial mixture `∑ j, Binomial(K, m / K)(j) • N(j, σ²)`. -/
theorem recordBudgetStep_eq {K : ℕ} (hK : 1 ≤ K) {m : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ K) (σ : ℝ≥0) :
    recordBudgetStep K m σ = hospitalOutput (binomWeight K (m / K)) σ := by
  obtain ⟨hp0, hp1⟩ := rcc_rate hK hm0 hm
  have hq : ENNReal.ofReal (m / K) ≤ 1 := ENNReal.ofReal_le_one.2 hp1
  ext S hS
  rw [recordBudgetStep, patientStep, Measure.bind_apply hS Measurable.of_discrete.aemeasurable]
  have e : ∀ b : Fin K → Bool, (∑ j, if b j then (1 : ℝ) else 0) = ((univ.filter fun j => b j = true).card : ℝ) :=
    fun b => by simp
  simp only [e]
  rw [lintegral_mask_card hq (A := (univ : Finset (Fin K))) (k := K) (by simp) (fun n => gaussianReal (n : ℝ) (σ ^ 2) S)]
  simp only [hospitalOutput, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul, binomWeight]
  rw [Fin.sum_univ_eq_sum_range (fun j => ENNReal.ofReal ((K.choose j : ℝ) * (m / K) ^ j * (1 - m / K) ^ (K - j)) *
    gaussianReal (j : ℝ) (σ ^ 2) S)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : 0 ≤ 1 - m / K := by linarith
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow hp0, ENNReal.ofReal_pow h1, ENNReal.ofReal_sub _ hp0, ENNReal.ofReal_one]

section Dominates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {U : Type*} [Fintype U] [DecidableEq U]

/-- **The pair dominates each step, in both directions.** The user owns the set `A` of at most `K` records in the data set `D`. Each
record is sampled with the probability `m / K` and has a contribution of norm at most `1`. -/
theorem recordBudgetStep_dominates {K : ℕ} (hK : 1 ≤ K) {m : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ K) {σ : ℝ≥0} (hσ : σ ≠ 0)
    (D A : Finset U) (hA : A ⊆ D) (hn : A.card ≤ K) (g : U → E) (hg : ∀ u ∈ A, ‖g u‖ ≤ 1) :
    Dominates (recordBudgetStep K m σ) (gaussianReal 0 (σ ^ 2))
        (sampledStep (ENNReal.ofReal (m / K)) σ D g) (sampledStep (ENNReal.ofReal (m / K)) σ (D \ A) g) ∧
      Dominates (gaussianReal 0 (σ ^ 2)) (recordBudgetStep K m σ)
        (sampledStep (ENNReal.ofReal (m / K)) σ (D \ A) g) (sampledStep (ENNReal.ofReal (m / K)) σ D g) :=
  have hq := ENNReal.ofReal_le_one.2 (rcc_rate hK hm0 hm).2
  ⟨dominates_groupStep_remove hq hσ zero_le_one D A hA hn g hg, dominates_groupStep_add hq hσ zero_le_one D A hA hn g hg⟩

/-- **The pair is attained.** The data set of exactly `K` records that all have the contribution `e` (a unit vector), against the empty
data set, gives this pair after the projection onto `e`. -/
theorem recordBudgetStep_attained {K : ℕ} (hK : 1 ≤ K) {m : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ K) {σ : ℝ≥0} (hσ : σ ≠ 0) {e : E}
    (he : ‖e‖ = 1) (A : Finset U) (hA : A.card = K) :
    (sampledStep (ENNReal.ofReal (m / K)) σ A (fun _ => (1 : ℝ) • e)).map (fun x => inner ℝ e x) = recordBudgetStep K m σ ∧
      (sampledStep (ENNReal.ofReal (m / K)) σ (∅ : Finset U) (fun _ => (1 : ℝ) • e)).map (fun x => inner ℝ e x)
        = gaussianReal 0 (σ ^ 2) := by
  subst hA
  exact groupStep_reaches (ENNReal.ofReal_le_one.2 (rcc_rate hK hm0 hm).2) hσ 1 he A

end Dominates

/-! ### The crossing -/

/-- The crossing in the integral form. The crossing level is larger than `1`. -/
private lemma rcc_core {K : ℕ} (hK : 1 ≤ K) {m σ : ℝ} (hm0 : 0 < m) (hm : m ≤ K) (hσ : 0 < σ) :
    let W := hospitalCall (gaussianReal 0 1)
      (mixRatio (binomWeight (K + 1) (m / (K + 1 : ℕ))) fun j : Fin (K + 1 + 1) => ((j : ℕ) : ℝ) / σ)
    let F := hospitalCall (gaussianReal 0 1) (mixRatio (binomWeight K (m / K)) fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ)
    ∃ s, 1 < s ∧ W s = F s ∧ (∀ t ≤ (1 - m / K) ^ K, W t = F t) ∧ (∀ t, (1 - m / K) ^ K < t → t < s → W t < F t) ∧
      ∀ t, s < t → F t < W t := by
  intro W F
  obtain ⟨hp0, hp1⟩ := rcc_rate hK hm0.le hm
  obtain ⟨hr0, hr1⟩ := rcc_rate (K := K + 1) (by omega) hm0.le (by push_cast; linarith)
  have hw := binomWeight_nonneg_of_mem (K := K + 1) hr0 hr1
  obtain ⟨h0, h1, x, y, hx, hy, hs⟩ := rcc_sign_form hK hm0 hm hσ
  obtain ⟨s, -, hs, heq, hlow, hhigh⟩ := hospitalCall_mixture_crossing (v := fun j : Fin (K + 1 + 1) => ((j : ℕ) : ℝ) / σ)
    (i₀ := 0) (i₁ := Fin.last (K + 1)) hw (rccExt_nonneg hp0 hp1) (sum_binomWeight _ _) (sum_rccExt _ _) (by simp)
    (fun j hj => div_pos (by exact_mod_cast Nat.pos_of_ne_zero fun h => hj (Fin.ext (by simpa using h))) hσ)
    (fun j hj => div_lt_div_of_pos_right (by exact_mod_cast Fin.lt_last_iff_ne_last.2 hj) hσ) h0 h1 hx hy hs
  have e0 : rccExt K (m / K) 0 = (1 - m / K) ^ K := by simp [rccExt]
  rw [mixRatio_rccExt] at hs heq hlow hhigh
  rw [e0] at heq hlow
  refine ⟨s, ?_, hs, heq, hlow, hhigh⟩
  -- the strict comparison of the total variation distances
  have htv := recordCount_tv_lt hK hm0 hm hσ
  rw [tlh_mixTV_eq_call hw (sum_binomWeight _ _),
    tlh_mixTV_eq_call (binomWeight_nonneg_of_mem hp0 hp1) (sum_binomWeight _ _)] at htv
  rcases lt_trichotomy s 1 with h2 | h2 | h2
  · exact absurd (hhigh 1 h2) htv.asymm
  · rw [h2] at hs
    exact absurd hs htv.ne
  · exact h2

private lemma rcc_step_eq {K : ℕ} (hK : 1 ≤ K) {m : ℝ} (hm0 : 0 < m) (hm : m ≤ K) {σ : ℝ≥0} (hσ : σ ≠ 0) (ε : ℝ) :
    hockeyStick ε (recordBudgetStep K m σ) (gaussianReal 0 (σ ^ 2))
        = ENNReal.ofReal (hospitalCall (gaussianReal 0 1)
            (mixRatio (binomWeight K (m / K)) fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) (Real.exp ε)) ∧
      hockeyStick ε (gaussianReal 0 (σ ^ 2)) (recordBudgetStep K m σ)
        = ENNReal.ofReal (1 - Real.exp ε + Real.exp ε * hospitalCall (gaussianReal 0 1)
            (mixRatio (binomWeight K (m / K)) fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) (Real.exp (-ε))) := by
  obtain ⟨hp0, hp1⟩ := rcc_rate hK hm0.le hm
  have hw := binomWeight_nonneg_of_mem (K := K) hp0 hp1
  rw [recordBudgetStep_eq hK hm0.le hm, (hockeyStick_hospitalOutput _ hσ _).1, (hockeyStick_hospitalOutput _ hσ _).2,
    hockeyStick_mixGauss_eq_hospitalCall hw, hockeyStick_mixGauss_add_eq hw (sum_binomWeight _ _)]
  exact ⟨rfl, rfl⟩

private lemma rcc_succ {K : ℕ} {m : ℝ} (hm : m ≤ K) : m ≤ (K + 1 : ℕ) := by push_cast; linarith

/-- **The unique crossing (remove direction).** Let `K ≥ 1`, `0 < m ≤ K` and `σ > 0`. There is one level `εs > 0` such that `K + 1`
records have the strictly smaller `δ` for `0 ≤ ε < εs` (and also for the negative `ε` with `e ^ ε > (1 - m / K) ^ K`), the same `δ` at
`εs`, and the strictly larger `δ` for each `ε > εs`. For `e ^ ε ≤ (1 - m / K) ^ K` the two values are equal. -/
theorem recordCount_unique_crossing {K : ℕ} (hK : 1 ≤ K) {m : ℝ} (hm0 : 0 < m) (hm : m ≤ K) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    ∃ εs : ℝ, 0 < εs ∧
      hockeyStick εs (recordBudgetStep (K + 1) m σ) (gaussianReal 0 (σ ^ 2))
        = hockeyStick εs (recordBudgetStep K m σ) (gaussianReal 0 (σ ^ 2)) ∧
      (∀ ε, Real.exp ε ≤ (1 - m / K) ^ K →
        hockeyStick ε (recordBudgetStep (K + 1) m σ) (gaussianReal 0 (σ ^ 2))
          = hockeyStick ε (recordBudgetStep K m σ) (gaussianReal 0 (σ ^ 2))) ∧
      (∀ ε, (1 - m / K) ^ K < Real.exp ε → ε < εs →
        hockeyStick ε (recordBudgetStep (K + 1) m σ) (gaussianReal 0 (σ ^ 2))
          < hockeyStick ε (recordBudgetStep K m σ) (gaussianReal 0 (σ ^ 2))) ∧
      (∀ ε, εs < ε →
        hockeyStick ε (recordBudgetStep K m σ) (gaussianReal 0 (σ ^ 2))
          < hockeyStick ε (recordBudgetStep (K + 1) m σ) (gaussianReal 0 (σ ^ 2))) := by
  obtain ⟨s, hs1, hs, heq, hlow, hhigh⟩ := rcc_core hK hm0 hm (σ := σ) (by positivity)
  have hspos : 0 < s := by linarith
  simp only [(rcc_step_eq hK hm0 hm hσ _).1, (rcc_step_eq (K := K + 1) (by omega) hm0 (rcc_succ hm) hσ _).1]
  refine ⟨Real.log s, Real.log_pos hs1, by rw [Real.exp_log hspos, hs], fun ε hε => by rw [heq _ hε],
    fun ε hε h => ?_, fun ε h => ?_⟩
  · exact tlh_ofReal_lt (tlh_call_nonneg _ _) (hlow _ hε ((Real.lt_log_iff_exp_lt hspos).1 h))
  · exact tlh_ofReal_lt (tlh_call_nonneg _ _) (hhigh _ ((Real.log_lt_iff_lt_exp hspos).1 h))

private lemma rcc_zero_lt_one {K : ℕ} (hK : 1 ≤ K) {m : ℝ} (hm0 : 0 < m) (hm : m ≤ K) : (1 - m / K) ^ K < 1 := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : 0 < m / K := by positivity
  exact pow_lt_one₀ (by linarith [(rcc_rate hK hm0.le hm).2]) (by linarith) (by omega)

/-- **At `ε = 0`, `K + 1` records have the strictly smaller `δ`** (the total variation distance), at the same expected number `m`. -/
theorem recordCount_zero_eps_lt {K : ℕ} (hK : 1 ≤ K) {m : ℝ} (hm0 : 0 < m) (hm : m ≤ K) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    hockeyStick 0 (recordBudgetStep (K + 1) m σ) (gaussianReal 0 (σ ^ 2))
      < hockeyStick 0 (recordBudgetStep K m σ) (gaussianReal 0 (σ ^ 2)) := by
  obtain ⟨εs, hpos, -, -, hlow, -⟩ := recordCount_unique_crossing hK hm0 hm hσ
  exact hlow 0 (by rw [Real.exp_zero]; exact rcc_zero_lt_one hK hm0 hm) hpos

/-- There is exactly one nonnegative `ε` at which `K` and `K + 1` records have the same `δ` (remove direction). It is positive. -/
theorem recordCount_existsUnique_crossing {K : ℕ} (hK : 1 ≤ K) {m : ℝ} (hm0 : 0 < m) (hm : m ≤ K) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    ∃! ε : ℝ, 0 ≤ ε ∧ hockeyStick ε (recordBudgetStep (K + 1) m σ) (gaussianReal 0 (σ ^ 2))
      = hockeyStick ε (recordBudgetStep K m σ) (gaussianReal 0 (σ ^ 2)) := by
  obtain ⟨εs, hpos, heq, -, hlow, hhigh⟩ := recordCount_unique_crossing hK hm0 hm hσ
  refine ⟨εs, ⟨hpos.le, heq⟩, fun ε ⟨hε, he⟩ => ?_⟩
  rcases lt_trichotomy ε εs with h2 | h2 | h2
  · exact absurd he (hlow ε ((rcc_zero_lt_one hK hm0 hm).trans_le (Real.one_le_exp hε)) h2).ne
  · exact h2
  · exact absurd he (hhigh ε h2).ne'

/-- **Add direction: no crossing.** For each `ε ≥ 0` the `δ` of `K + 1` records is at most the `δ` of `K` records. It is strictly
smaller if `e ^ (-ε) > (1 - m / K) ^ K`, and equal in the other case. -/
theorem recordCount_add_direction {K : ℕ} (hK : 1 ≤ K) {m : ℝ} (hm0 : 0 < m) (hm : m ≤ K) {σ : ℝ≥0} (hσ : σ ≠ 0) {ε : ℝ}
    (hε : 0 ≤ ε) :
    (Real.exp (-ε) ≤ (1 - m / K) ^ K →
      hockeyStick ε (gaussianReal 0 (σ ^ 2)) (recordBudgetStep (K + 1) m σ)
        = hockeyStick ε (gaussianReal 0 (σ ^ 2)) (recordBudgetStep K m σ)) ∧
    ((1 - m / K) ^ K < Real.exp (-ε) →
      hockeyStick ε (gaussianReal 0 (σ ^ 2)) (recordBudgetStep (K + 1) m σ)
        < hockeyStick ε (gaussianReal 0 (σ ^ 2)) (recordBudgetStep K m σ)) := by
  obtain ⟨s, hs1, -, heq, hlow, -⟩ := rcc_core hK hm0 hm (σ := σ) (by positivity)
  obtain ⟨hr0, hr1⟩ := rcc_rate (K := K + 1) (by omega) hm0.le (rcc_succ hm)
  have hw := binomWeight_nonneg_of_mem (K := K + 1) hr0 hr1
  rw [(rcc_step_eq hK hm0 hm hσ _).2, (rcc_step_eq (K := K + 1) (by omega) hm0 (rcc_succ hm) hσ _).2]
  refine ⟨fun h2 => by rw [heq _ h2], fun h2 => tlh_ofReal_lt ?_ ?_⟩
  · -- the value is not negative: the call is at least the mean minus the level
    set L := mixRatio (binomWeight (K + 1) (m / (K + 1 : ℕ))) fun j : Fin (K + 1 + 1) => ((j : ℕ) : ℝ) / σ with hL
    have h3 := tlh_call_eq_put (μ := gaussianReal 0 1) (A := L) (integrable_mixRatio _ _) (Real.exp (-ε))
    rw [hL, tlh_integral_mixRatio hw (sum_binomWeight _ _), ← hL] at h3
    have h4 : 0 ≤ ∫ z, max (Real.exp (-ε) - L z) 0 ∂(gaussianReal 0 1) := integral_nonneg fun _ => le_max_right _ _
    have hee : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
    rw [h3]
    nlinarith [mul_nonneg (Real.exp_pos ε).le h4]
  · have h3 := hlow _ h2 ((Real.exp_le_one_iff.2 (by linarith)).trans_lt hs1)
    linarith [mul_lt_mul_of_pos_left h3 (Real.exp_pos ε)]

/-- **Both directions together.** The two-sided `δ` is the larger one of the two directions (`hospitalCurve`). For `ε ≥ 0` the curves
of `K` and of `K + 1` records cross exactly once: `K + 1` records are strictly better for `0 ≤ ε < εs` and strictly worse for
`ε > εs`. -/
theorem recordCount_curve_unique_crossing {K : ℕ} (hK : 1 ≤ K) {m : ℝ} (hm0 : 0 < m) (hm : m ≤ K) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    let δ : ℕ → ℝ → ℝ≥0∞ := fun k ε => max (hockeyStick ε (recordBudgetStep k m σ) (gaussianReal 0 (σ ^ 2)))
      (hockeyStick ε (gaussianReal 0 (σ ^ 2)) (recordBudgetStep k m σ))
    ∃ εs : ℝ, 0 < εs ∧ δ (K + 1) εs = δ K εs ∧ (∀ ε, 0 ≤ ε → ε < εs → δ (K + 1) ε < δ K ε) ∧
      ∀ ε, εs < ε → δ K ε < δ (K + 1) ε := by
  intro δ
  obtain ⟨εs, hpos, heq, -, hlow, hhigh⟩ := recordCount_unique_crossing hK hm0 hm hσ
  have e : ∀ k : ℕ, 1 ≤ k → m ≤ k → ∀ ε, 0 ≤ ε →
      δ k ε = hockeyStick ε (recordBudgetStep k m σ) (gaussianReal 0 (σ ^ 2)) := fun k hk hmk ε hε => by
    obtain ⟨h1, h2⟩ := rcc_rate hk hm0.le hmk
    refine max_eq_left ?_
    rw [recordBudgetStep_eq hk hm0.le hmk]
    exact hospitalOutput_add_le_remove (binomWeight_nonneg_of_mem h1 h2) (sum_binomWeight _ _) hσ hε
  have e1 := e K hK hm
  have e2 := e (K + 1) (by omega) (rcc_succ hm)
  refine ⟨εs, hpos, by rw [e1 _ hpos.le, e2 _ hpos.le, heq], fun ε hε h2 => ?_, fun ε h2 => ?_⟩
  · rw [e1 _ hε, e2 _ hε]
    exact hlow ε ((rcc_zero_lt_one hK hm0 hm).trans_le (Real.one_le_exp hε)) h2
  · rw [e1 _ (hpos.trans h2).le, e2 _ (hpos.trans h2).le]
    exact hhigh ε h2

end DPLean
