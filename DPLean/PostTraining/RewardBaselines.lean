import DPLean.Core.GaussianTight

/-!
# Reward baselines and clipping in policy-gradient training

In post-training with reinforcement learning (policy gradient, GRPO), prompt `i` has `G` rollouts with rewards `r i g` and score vectors
`w i g`. The update is a sum over the prompts of the average of (advantage × score). The advantage subtracts a baseline from the reward.
If the baseline is a statistic of the whole batch, the terms of all prompts depend on each prompt. This file gives the sensitivity of four
rules for the removal (or the addition) of ONE prompt with all its rollouts, for ONE update.

## The setting

`C` is the clip norm, and `n` is the number of prompts of the larger batch. In the theorems `n = #S + 1`: the batch `insert u S` has the
prompt `u`, and the batch `S` does not. The sums have no divisor `n`. A public divisor (not `0`) is post-processing. **A division by the
private batch size needs its own account**; it is not in this file.

| Rule | Definition | Advantage | Clip |
|---|---|---|---|
| clip, then centre | `clipThenCentre` | reward minus the batch mean | each score vector |
| own group | `ownGroupSum` | reward minus the group mean, divided by the group sample deviation (`ownAdvantage`) | each score vector |
| centre, then clip | `centreThenClip` | reward minus the batch mean | the gradient of each prompt |
| clip, then whiten | `clipThenWhiten` | reward minus the batch mean, divided by the batch population deviation | each score vector |

The group sample deviation has the divisor `G - 1` (`groupStd`). The batch population deviation has the divisor `n G` (`batchStd`).
If a deviation is `0`, the advantage is `0`. The deviations have no stabiliser in the denominator.

## The results

* **Clip, then centre: `2 (1 - 1 / n) C`.** `norm_clipThenCentre_sub_le`: `n ≥ 2` prompts, `G ≥ 1` rollouts, rewards in `[0, 1]`, a real normed
  space. `norm_clipThenCentre_sub_eq`: the value is attained for each `n ≥ 2` and each `G ≥ 1`, if the space has a vector of the norm `C`.
  `norm_centred_sum_sub_le` and `exists_norm_centred_sum_sub_eq` are the same for `G = 1`, in the notation `∑ i, (ρ i - mean) • v i`. For `n = 1` the
  upper bound is `C / 2` (`norm_clipThenCentre_singleton_le`).
* **Own group: `C √((G - 1) / G)`, less than `C` for `C > 0`.** This is for clipped score vectors and the sample deviation (divisor `G - 1`).
  With the divisor `G` in the deviation, even `G` and one half of the rewards `1` and the others `0`, the change can be `C` (not in Lean).
  `norm_ownGroupSum_sub_le`: `G ≥ 1`, each batch size, all real rewards.
  `ownGroup_factor_lt`: the value is less than `C`. `norm_rolloutAverage_le_of_sq`: the abstract form for numbers with `∑ A² ≤ G - 1`.
  `norm_ownGroup_even`, `exists_rolloutAverage_eq`: the value is attained for even `G ≥ 2`. For odd `G` the factor is
  `√((G - 1) / G * (1 - 1 / G²))` (`norm_ownGroupSum_sub_le_of_odd`), and it is attained for odd `G ≥ 3` (`norm_ownGroup_odd`).
* **Centre, then clip: `(2 n - 1) C`.** `norm_centreThenClip_sub_le`: `n ≥ 1`, `G ≥ 0`, all real rewards, all raw scores.
  `norm_centreThenClip_sub_eq`: the value is attained for `G = 2` and each `n ≥ 2`, with rewards `0` and `1`.
  `centreThenClip_two_prompts`: the example with `n = 2`, `G = 2`, dimension `1`; the change is `3 C`. For `G = 1` and `n ≥ 2` the
  value is not attained: the change is at most `(2 n - 2) C` (not in Lean). For `G ≥ 3` the value is attained (not in Lean).
* **The raw scores of such an example are large.** `norm_centreThenClip_sub_le_of_raw`: if the rewards are in `[0, 1]` and the raw scores of the
  other prompts have norms at most `B`, the change is at most `C + (1 - 1 / n) B` (`n ≥ 1`, `G ≥ 1`, an inner product space).
  `exists_raw_score_ge`: a change of `(2 n - 1) C` needs a raw score of norm at least `2 n C` (`n ≥ 2`). The example has raw scores up to
  `(4 n + 2) C`. If `C` is much smaller than the raw norms, this condition does not exclude the worst case. Numerical, not in Lean: for
  `C = 0.055` and a batch of `n = 128` prompts, `2 n C = 14.08`. So `(2 n - 1) C` is a statement about the worst case of the rule, and a privacy
  guarantee must use the worst case.
* **Clip, then whiten: no bound of the form constant times `C`.** `norm_clipThenWhiten_sub_eq`: an example with rewards `0` and `1`, `n ≥ 2` prompts
  and `G ≥ 1` rollouts, in which the change is `2 √(n - 1) C`. `exists_clipThenWhiten_sub_gt`: for each `K` some batch has a change of more than
  `K C`. The size of this batch depends on `K`. This file gives no upper bound for the rule. If the denominator is the deviation plus a public
  `s > 0` and the rewards are in `[0, 1]`, the change is at most `(2 / s + 1 / s²) C`, for each `n` (elementary, not in Lean). This bound is
  large for a small `s`, and it does not hold for all real rewards. For odd `n ≥ 3` and rewards in `[0, 1]`, the change without `s` can be
  more than `(n - 1 + √(n - 1)) C - η` for each `η > 0` (elementary, not in Lean). Example: one half of the other prompts have the reward
  `h > 0` and the score `-e`, the others have the reward `0` and the score `e`; `u` has the reward `1` and the score `e`; let `h` go to `0`.
* **Gaussian noise `N(0, σ² I)`, one release, a finite-dimensional inner product space.** `clipThenCentre_gdp`: `(2 (1 - 1 / N) C / σ)`-GDP for
  batches with at most `N ≥ 2` prompts and rewards in `[0, 1]`. `ownGroupSum_gdp`: `(C √((G - 1) / G) / σ)`-GDP for all batches. For `C > 0` the first parameter is exact
  (`clipThenCentre_gdp_iff`), and the second is exact for even `G` (`ownGroupSum_gdp_iff`; for odd `G` the smaller factor above applies), in a
  dimension of at least `1`, if the type of prompts has enough elements.
  `centreThenClip_gdp_iff`: for `G = 2`, `N ≥ 2`, rewards in `[0, 1]` and raw scores without a bound, the exact parameter is
  `(2 N - 1) C / σ` (also for `C > 0`, a dimension of at least `1` and at least `N` prompts in the type).

**Rule for a practitioner.** Clip each score vector and use the mean and the sample deviation of the own group (`ownGroupSum`, sensitivity
below `C`), or clip each score vector first and then centre (rewards in `[0, 1]`; use the noise for the sensitivity `2 C`, not `C`). Do not
whiten over the batch without a separate sensitivity bound. Use a public final divisor.

## The proof

*Clip, then centre.* Let `m` and `m'` be the batch means with and without `u`, and let `a` be the mean reward of `u`. Then `n m = (n - 1) m' + a`. So
the baseline of each other prompt moves by `|a - m'| / n`. For rewards and a baseline in `[0, 1]`, the average of `|r - m|` over the rollouts of `u`
is at most `a + m - 2 a m`. The sum of the changes of the coefficients is then at most `2 (1 - 1 / n)`, if `n ≥ 2`. In the example `u` has the
reward `1`, the other prompts have the reward `0`, and their scores are opposite to the score of `u`.

*Own group.* The other terms do not depend on `u`, so only the term of `u` counts. The Cauchy–Schwarz inequality gives `∑ |A| ≤ √(G (G - 1))`. For odd
`G` give the sign `+1` to each advantage `≥ 0` and `-1` to each other advantage. The sum `q` of the signs is an odd integer, so `q² ≥ 1`. With `∑ A = 0`, subtract the mean `q / G` from the signs before the
Cauchy–Schwarz inequality.

*Centre, then clip.* Each of the `n - 1` other terms is in the ball of the radius `C` before and after, and the term of `u` has a norm of at most `C`. In
the example the other prompts have one correct and one wrong rollout. Their gradient is a positive multiple of `(m₀ - m) e`, and the two batch
means are on different sides of `m₀`. So each gradient changes its sign. The bound with `B` uses that the clip is 1-Lipschitz and that the
batch mean moves by at most `1 / n`.

## Limits

* One update and one prompt. Sampling of the prompts, several updates and replacement of a prompt are not in this file.
* The rewards and the scores of the other prompts do not change if one prompt is removed.
* The rewards must be in `[0, 1]` for clip-then-centre. For another public range, shift and scale the rewards first (not in Lean).

## Earlier work

* KNOWN: the principle that a statistic of the batch can break a sensitivity bound for each record (arXiv 2303.00654). arXiv 2310.03104v2
  (Section 2.3) gives a bound `O(n B)` for clipped terms of a loss that is not a sum over the records.
* RELATED ALGORITHM: Algorithm 1 (DP-GRPO) of arXiv 2610.07212v1 is not one of the four rules. It uses own-group advantages with a small
  constant in the denominator and a KL term, clips the complete gradient of each prompt, samples the prompts, and divides by the public
  expected batch size. Under the assumptions of the paper, one prompt changes the sum by at most `C`. Section III-D says that a normalisation
  over the prompts of the batch would break the isolation of the records; the batch rules of this file are examples of this effect. This file
  tests no guarantee of the paper.
* PARTLY KNOWN: for `G = 1` the change is `(1 - 1 / n) (ρ u - m') (v u - v')`, where `m'` and `v'` are the means without `u` (not in Lean).
  arXiv 2509.04919v1 (Appendix D.3.2, for Lemma 5.2) has this identity for scalar data and add/remove. With `v` in `[-C, C]` it gives
  `2 (1 - 1 / n) C`. arXiv 2007.05157 (appendix) proves the sensitivity `1 - 1 / n` of the same sum for data in `[0, 1]` and the
  replacement of one record.
* FOLLOWS EASILY: the value `C √((G - 1) / G)` follows from the Cauchy–Schwarz inequality.
* NOT FOUND: we did not find these statements for reward baselines with groups of `G` rollouts in earlier work.
-/

open Finset

namespace DPLean

namespace RewardBaseline

/-! ### The rules -/

section Definitions

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ℕ}

/-- The average over the `G` rollouts of one prompt of (advantage × vector). -/
noncomputable def rolloutAverage (A : Fin G → ℝ) (v : Fin G → E) : E := (G : ℝ)⁻¹ • ∑ g, A g • v g

/-- The mean reward of the `G` rollouts of one prompt. -/
noncomputable def groupMean (ρ : Fin G → ℝ) : ℝ := (∑ g, ρ g) / G

/-- The sample standard deviation (divisor `G - 1`) of the rewards of one prompt. -/
noncomputable def groupStd (ρ : Fin G → ℝ) : ℝ := √((∑ g, (ρ g - groupMean ρ) ^ 2) / (G - 1))

/-- The own-group advantage: the reward minus the mean of the own group, divided by the sample standard deviation of the own group.
It is `0` if the standard deviation is `0` (in Lean `x / 0 = 0`). -/
noncomputable def ownAdvantage (ρ : Fin G → ℝ) (g : Fin G) : ℝ := (ρ g - groupMean ρ) / groupStd ρ

/-- The mean reward of all rollouts of the prompts in `S`. It is `0` for an empty batch. -/
noncomputable def batchMean (S : Finset ι) (r : ι → Fin G → ℝ) : ℝ := (∑ i ∈ S, ∑ g, r i g) / (#S * G)

/-- The population standard deviation of the rewards of all rollouts of the prompts in `S`. -/
noncomputable def batchStd (S : Finset ι) (r : ι → Fin G → ℝ) : ℝ :=
  √((∑ i ∈ S, ∑ g, (r i g - batchMean S r) ^ 2) / (#S * G))

/-- Clip each score vector to the norm `C`, then centre the rewards with the mean of the batch. -/
noncomputable def clipThenCentre (C : ℝ) (S : Finset ι) (r : ι → Fin G → ℝ) (w : ι → Fin G → E) : E :=
  ∑ i ∈ S, rolloutAverage (fun g => r i g - batchMean S r) fun g => clip C (w i g)

/-- Centre the rewards with the mean of the batch, then clip the gradient of each prompt to the norm `C`. -/
noncomputable def centreThenClip (C : ℝ) (S : Finset ι) (r : ι → Fin G → ℝ) (w : ι → Fin G → E) : E :=
  ∑ i ∈ S, clip C (rolloutAverage (fun g => r i g - batchMean S r) (w i))

/-- Clip each score vector to the norm `C`, then whiten the rewards with the mean and the standard deviation of the batch.
The advantages are `0` if the standard deviation is `0`. -/
noncomputable def clipThenWhiten (C : ℝ) (S : Finset ι) (r : ι → Fin G → ℝ) (w : ι → Fin G → E) : E :=
  ∑ i ∈ S, rolloutAverage (fun g => (r i g - batchMean S r) / batchStd S r) fun g => clip C (w i g)

/-- Clip each score vector to the norm `C`, and use the own-group advantages. -/
noncomputable def ownGroupSum (C : ℝ) (S : Finset ι) (r : ι → Fin G → ℝ) (w : ι → Fin G → E) : E :=
  ∑ i ∈ S, rolloutAverage (ownAdvantage (r i)) fun g => clip C (w i g)

end Definitions

/-! ### Elementary facts -/

section Basic

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ℕ}

private theorem norm_rolloutAverage_le (A : Fin G → ℝ) {v : Fin G → E} {C : ℝ} (hv : ∀ g, ‖v g‖ ≤ C) :
    ‖rolloutAverage A v‖ ≤ (G : ℝ)⁻¹ * (∑ g, |A g|) * C := by
  rw [rolloutAverage, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, sum_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun g _ => ?_)) (by positivity)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hv g) (abs_nonneg _)

private theorem rolloutAverage_const (hG : 0 < G) (a : ℝ) (v : E) :
    rolloutAverage (fun _ : Fin G => a) (fun _ => v) = a • v := by
  have : (G : ℝ) ≠ 0 := by positivity
  simp only [rolloutAverage, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [inv_mul_cancel_left₀ this]

private theorem rolloutAverage_sub (A B : Fin G → ℝ) (v : Fin G → E) :
    rolloutAverage A v - rolloutAverage B v = rolloutAverage (fun g => A g - B g) v := by
  simp only [rolloutAverage, ← smul_sub, ← sum_sub_distrib, sub_smul]

private theorem groupMean_mem {ρ : Fin G → ℝ} (h : ∀ g, ρ g ∈ Set.Icc (0 : ℝ) 1) :
    groupMean ρ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (sum_nonneg fun g _ => (h g).1) (by positivity), div_le_one_of_le₀ ?_ (by positivity)⟩
  simpa using sum_le_sum fun g (_ : g ∈ univ) => (h g).2

private theorem batchMean_mem {S : Finset ι} {r : ι → Fin G → ℝ}
    (h : ∀ i ∈ S, ∀ g, r i g ∈ Set.Icc (0 : ℝ) 1) : batchMean S r ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (sum_nonneg fun i hi => sum_nonneg fun g _ => (h i hi g).1) (by positivity),
    div_le_one_of_le₀ ?_ (by positivity)⟩
  have := sum_le_sum fun i (hi : i ∈ S) => sum_le_sum fun g (_ : g ∈ univ) => (h i hi g).2
  simpa using this

variable [DecidableEq ι]

/-- The mean with the prompt `u`, from the mean without it. -/
private theorem batchMean_insert (hG : 0 < G) {S : Finset ι} {u : ι} (hu : u ∉ S) (r : ι → Fin G → ℝ) :
    ((#S : ℝ) + 1) * batchMean (insert u S) r = #S * batchMean S r + groupMean (r u) := by
  have hG' : (G : ℝ) ≠ 0 := by positivity
  have h1 : (#S : ℝ) + 1 ≠ 0 := by positivity
  rw [batchMean, batchMean, groupMean, sum_insert hu, card_insert_of_notMem hu]
  push_cast
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · have : (#S : ℝ) ≠ 0 := by simpa using hS.ne_empty
    field_simp
    ring

/-- One removal moves the batch mean by at most `1 / n`. -/
private theorem abs_batchMean_sub (hG : 0 < G) {S : Finset ι} {u : ι} (hu : u ∉ S) (r : ι → Fin G → ℝ) :
    ((#S : ℝ) + 1) * |batchMean (insert u S) r - batchMean S r| = |groupMean (r u) - batchMean S r| := by
  rw [← abs_of_pos (by positivity : (0 : ℝ) < #S + 1), ← abs_mul]
  congr 1
  linear_combination batchMean_insert hG hu r

/-- The absolute advantages of one prompt with the baseline `m`. -/
private theorem average_abs_sub_le (hG : 0 < G) {ρ : Fin G → ℝ} (h : ∀ g, ρ g ∈ Set.Icc (0 : ℝ) 1) {m : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    (G : ℝ)⁻¹ * ∑ g, |ρ g - m| ≤ groupMean ρ + m - 2 * groupMean ρ * m := by
  have hG' : (0 : ℝ) < G := by positivity
  have h1 : ∑ g, |ρ g - m| ≤ ∑ g, (ρ g * (1 - 2 * m) + m) := by
    refine sum_le_sum fun g _ => abs_le.2 ⟨?_, ?_⟩
    · nlinarith [mul_nonneg (h g).1 (sub_nonneg.2 hm.2)]
    · nlinarith [mul_nonneg hm.1 (sub_nonneg.2 (h g).2)]
  rw [sum_add_distrib, ← sum_mul] at h1
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  calc (G : ℝ)⁻¹ * ∑ g, |ρ g - m| ≤ (G : ℝ)⁻¹ * ((∑ g, ρ g) * (1 - 2 * m) + G * m) := by gcongr
    _ = _ := by rw [groupMean]; field_simp; ring

end Basic

/-! ### Clip the scores, then centre with the mean of the batch -/

section ClipThenCentre

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ℕ} [DecidableEq ι]

/-- The change of the sum, bounded by the changes of the coefficients. -/
private theorem clipThenCentre_change (hG : 0 < G) {C : ℝ} (hC : 0 ≤ C) {S : Finset ι} {u : ι} (hu : u ∉ S)
    {r : ι → Fin G → ℝ} (hr : ∀ i ∈ insert u S, ∀ g, r i g ∈ Set.Icc (0 : ℝ) 1) (w : ι → Fin G → E) :
    ‖clipThenCentre C (insert u S) r w - clipThenCentre C S r w‖ ≤
      (groupMean (r u) + batchMean (insert u S) r - 2 * groupMean (r u) * batchMean (insert u S) r
        + #S * |batchMean (insert u S) r - batchMean S r|) * C := by
  have hG' : (0 : ℝ) < G := by positivity
  set m := batchMean (insert u S) r
  set m' := batchMean S r
  have hm : m ∈ Set.Icc (0 : ℝ) 1 := batchMean_mem hr
  have e : clipThenCentre C (insert u S) r w - clipThenCentre C S r w =
      rolloutAverage (fun g => r u g - m) (fun g => clip C (w u g)) +
        ∑ i ∈ S, rolloutAverage (fun _ => m' - m) fun g => clip C (w i g) := by
    rw [clipThenCentre, clipThenCentre, sum_insert hu, add_sub_assoc, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [rolloutAverage_sub]
    congr 1; funext g; ring
  rw [e, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_rolloutAverage_le _ fun g => norm_clip_le hC _).trans ?_
    exact mul_le_mul_of_nonneg_right (average_abs_sub_le hG (hr u (mem_insert_self _ _)) hm) hC
  · refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => norm_rolloutAverage_le _ fun g => norm_clip_le hC _).trans
      (le_of_eq ?_))
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ hG'.ne', abs_sub_comm]
    ring

/-- **Clip, then centre.** The batch has `n = #S + 1 ≥ 2` prompts with `G ≥ 1` rollouts each, and rewards in `[0, 1]`. The removal of the
prompt `u` changes the sum by at most `2 (1 - 1 / n) C`. -/
theorem norm_clipThenCentre_sub_le (hG : 0 < G) {C : ℝ} (hC : 0 ≤ C) {S : Finset ι} (hS : S.Nonempty) {u : ι}
    (hu : u ∉ S) {r : ι → Fin G → ℝ} (hr : ∀ i ∈ insert u S, ∀ g, r i g ∈ Set.Icc (0 : ℝ) 1) (w : ι → Fin G → E) :
    ‖clipThenCentre C (insert u S) r w - clipThenCentre C S r w‖ ≤ 2 * (1 - 1 / ((#S : ℝ) + 1)) * C := by
  refine (clipThenCentre_change hG hC hu hr w).trans (mul_le_mul_of_nonneg_right ?_ hC)
  have hN : (1 : ℝ) ≤ #S := by exact_mod_cast hS.card_pos
  have e1 := batchMean_insert hG hu r
  have e2 := abs_batchMean_sub hG hu r
  obtain ⟨a0, a1⟩ := groupMean_mem (hr u (mem_insert_self _ _))
  obtain ⟨b0, b1⟩ := batchMean_mem fun i hi => hr i (mem_insert_of_mem hi)
  generalize batchMean (insert u S) r = m at *
  generalize batchMean S r = m' at *
  generalize groupMean (r u) = a at *
  generalize (#S : ℝ) = N at *
  have hN1 : 0 < N + 1 := by linarith
  have e3 : 2 * (1 - 1 / (N + 1)) = 2 * N / (N + 1) := by field_simp; ring
  rw [e3, le_div_iff₀ hN1]
  have e4 : (a + m - 2 * a * m + N * |m - m'|) * (N + 1) = (N + 1) * a + (1 - 2 * a) * (N * m' + a) + N * |a - m'| := by
    rw [← e1, ← e2]; ring
  rw [e4]
  have k0 := mul_nonneg a0 (sub_nonneg.2 a1)
  have k1 := mul_nonneg (sub_nonneg.2 hN) (sub_nonneg.2 a1)
  have k2 := mul_nonneg (mul_nonneg a0 b0) (by linarith : 0 ≤ N)
  have k3 := mul_nonneg (mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a1)) (by linarith : 0 ≤ N)
  have k4 := mul_nonneg a0 (sub_nonneg.2 hN)
  have k5 := mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a1)
  rcases abs_cases (a - m') with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith

/-- If the batch has only the prompt `u`, its removal changes the sum by at most `C / 2`. For `G = 2` the
rewards `1, 0` and the scores `e, -e` with `‖e‖ = C` give the change `C / 2` (not in Lean). So for `C > 0` the
formula `2 (1 - 1 / n) C` does not hold for `n = 1`. -/
theorem norm_clipThenCentre_singleton_le (hG : 0 < G) {C : ℝ} (hC : 0 ≤ C) {u : ι} {r : ι → Fin G → ℝ}
    (hr : ∀ g, r u g ∈ Set.Icc (0 : ℝ) 1) (w : ι → Fin G → E) :
    ‖clipThenCentre C {u} r w - clipThenCentre C ∅ r w‖ ≤ C / 2 := by
  have h := clipThenCentre_change (S := ∅) hG hC (notMem_empty u) (r := r) (by simpa using hr) w
  have e1 := batchMean_insert (S := ∅) hG (notMem_empty u) r
  simp only [insert_empty_eq, card_empty, Nat.cast_zero, zero_mul, zero_add, one_mul, add_zero] at h e1
  rw [e1] at h
  refine h.trans ?_
  nlinarith [mul_nonneg hC (sq_nonneg (2 * groupMean (r u) - 1))]

/-- The rewards of the example: `1` for each rollout of `u`, and `0` for all other prompts. -/
def oneReward (G : ℕ) (u : ι) : ι → Fin G → ℝ := fun i _ => if i = u then 1 else 0

/-- The scores of the example: `e` for the prompt `u`, and `-e` for all other prompts. -/
def oppositeScore (G : ℕ) (u : ι) (e : E) : ι → Fin G → E := fun i _ => if i = u then e else -e

theorem oneReward_mem (u i : ι) (g : Fin G) : oneReward G u i g ∈ Set.Icc (0 : ℝ) 1 := by
  unfold oneReward; split_ifs <;> simp

private theorem oneReward_other {S : Finset ι} {u : ι} (hu : u ∉ S) {i : ι} (hi : i ∈ S) :
    oneReward G u i = fun _ => 0 := by
  funext g; simp [oneReward, ne_of_mem_of_not_mem hi hu]

private theorem batchMean_oneReward {S : Finset ι} {u : ι} (hu : u ∉ S) : batchMean S (oneReward G u) = 0 := by
  rw [batchMean, sum_eq_zero fun i hi => by simp [oneReward_other hu hi], zero_div]

private theorem batchMean_oneReward_insert (hG : 0 < G) {S : Finset ι} {u : ι} (hu : u ∉ S) :
    batchMean (insert u S) (oneReward G u) = 1 / ((#S : ℝ) + 1) := by
  have h := batchMean_insert hG hu (oneReward G u)
  have h1 : groupMean (oneReward G u u) = 1 := by
    have : (G : ℝ) ≠ 0 := by positivity
    simp [groupMean, oneReward, this]
  rw [batchMean_oneReward hu, h1] at h
  rw [eq_div_iff (by positivity)]
  linarith

/-- **The bound `2 (1 - 1 / n) C` is attained**, for each `n = #S + 1 ≥ 2` and each `G ≥ 1` (for `n = 1` the change of this example is `0`): the prompt `u` has the reward `1`, all other
prompts have the reward `0`, and their scores are opposite to the score `e` of `u`, with `‖e‖ = C`. -/
theorem norm_clipThenCentre_sub_eq (hG : 0 < G) {C : ℝ} {S : Finset ι} {u : ι} (hu : u ∉ S) {e : E} (he : ‖e‖ = C) :
    ‖clipThenCentre C (insert u S) (oneReward G u) (oppositeScore G u e) -
      clipThenCentre C S (oneReward G u) (oppositeScore G u e)‖ = 2 * (1 - 1 / ((#S : ℝ) + 1)) * C := by
  have h0 : clipThenCentre C S (oneReward G u) (oppositeScore G u e) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [batchMean_oneReward hu, oneReward_other hu hi]
    simp [rolloutAverage]
  have hN : (0 : ℝ) < #S + 1 := by positivity
  have h1 : clipThenCentre C (insert u S) (oneReward G u) (oppositeScore G u e) = (2 * (1 - 1 / ((#S : ℝ) + 1))) • e := by
    rw [clipThenCentre, batchMean_oneReward_insert hG hu, sum_insert hu]
    have a1 : rolloutAverage (fun g => oneReward G u u g - 1 / ((#S : ℝ) + 1))
        (fun g => clip C (oppositeScore G u e u g)) = (1 - 1 / ((#S : ℝ) + 1)) • e := by
      simp only [oneReward, oppositeScore, ite_true, clip_of_norm_le he.le]
      exact rolloutAverage_const hG _ _
    have a2 : ∀ i ∈ S, rolloutAverage (fun g => oneReward G u i g - 1 / ((#S : ℝ) + 1))
        (fun g => clip C (oppositeScore G u e i g)) = (1 / ((#S : ℝ) + 1)) • e := by
      intro i hi
      have hne := ne_of_mem_of_not_mem hi hu
      simp only [oneReward, oppositeScore, hne, ite_false, clip_of_norm_le ((norm_neg e).trans_le he.le)]
      rw [rolloutAverage_const hG, zero_sub, smul_neg, neg_smul, neg_neg]
    rw [a1, sum_congr rfl a2, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← add_smul]
    congr 1
    field_simp
    ring
  rw [h0, sub_zero, h1, norm_smul, he, Real.norm_of_nonneg]
  have : 1 / ((#S : ℝ) + 1) ≤ 1 := by rw [div_le_one hN]; linarith [(#S).cast_nonneg (α := ℝ)]
  linarith

/-- **The same bound for one rollout for each prompt (`G = 1`), without the clip in the notation.** The vectors `v i` have norms at most `C`,
the rewards `ρ i` are in `[0, 1]`, and the batch `insert u S` has `n = #S + 1 ≥ 2` prompts. -/
theorem norm_centred_sum_sub_le {C : ℝ} {S : Finset ι} (hS : S.Nonempty) {u : ι} (hu : u ∉ S) {ρ : ι → ℝ}
    (hρ : ∀ i ∈ insert u S, ρ i ∈ Set.Icc (0 : ℝ) 1) {v : ι → E} (hv : ∀ i ∈ insert u S, ‖v i‖ ≤ C) :
    ‖∑ i ∈ insert u S, (ρ i - (∑ j ∈ insert u S, ρ j) / #(insert u S)) • v i -
      ∑ i ∈ S, (ρ i - (∑ j ∈ S, ρ j) / #S) • v i‖ ≤ 2 * (1 - 1 / ((#S : ℝ) + 1)) * C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hv u (mem_insert_self _ _))
  have key : ∀ T ⊆ insert u S, clipThenCentre C T (fun i (_ : Fin 1) => ρ i) (fun i _ => v i) =
      ∑ i ∈ T, (ρ i - (∑ j ∈ T, ρ j) / #T) • v i := by
    intro T hT
    refine sum_congr rfl fun i hi => ?_
    simp [rolloutAverage, batchMean, clip_of_norm_le (hv i (hT hi))]
  have h := norm_clipThenCentre_sub_le (G := 1) one_pos hC hS hu (r := fun i _ => ρ i) (fun i hi _ => hρ i hi)
    (fun i _ => v i)
  rwa [key _ Subset.rfl, key _ (subset_insert _ _)] at h

/-- **The bound for `G = 1` is attained** if the space has a nonzero vector. -/
theorem exists_norm_centred_sum_sub_eq [Nontrivial E] {C : ℝ} (hC : 0 ≤ C) {S : Finset ι} {u : ι} (hu : u ∉ S) :
    ∃ (ρ : ι → ℝ) (v : ι → E), (∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ i, ‖v i‖ ≤ C) ∧
      ‖∑ i ∈ insert u S, (ρ i - (∑ j ∈ insert u S, ρ j) / #(insert u S)) • v i -
        ∑ i ∈ S, (ρ i - (∑ j ∈ S, ρ j) / #S) • v i‖ = 2 * (1 - 1 / ((#S : ℝ) + 1)) * C := by
  obtain ⟨e, he⟩ := exists_norm_eq E hC
  have hv : ∀ i, ‖oppositeScore 1 u e i 0‖ ≤ C := by
    intro i; unfold oppositeScore; split_ifs <;> simp [he]
  refine ⟨fun i => oneReward 1 u i 0, fun i => oppositeScore 1 u e i 0, fun i => oneReward_mem u i 0, hv, ?_⟩
  rw [← norm_clipThenCentre_sub_eq (G := 1) one_pos hu he]
  simp [clipThenCentre, rolloutAverage, batchMean, clip_of_norm_le (hv _)]

end ClipThenCentre

/-! ### Clip the scores, then whiten with the standard deviation of the batch: an example -/

section ClipThenWhiten

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ℕ} [DecidableEq ι]

private theorem batchStd_oneReward {S : Finset ι} {u : ι} (hu : u ∉ S) : batchStd S (oneReward G u) = 0 := by
  rw [batchStd, batchMean_oneReward hu, sum_eq_zero fun i hi => by simp [oneReward_other hu hi], zero_div, Real.sqrt_zero]

private theorem batchStd_oneReward_insert (hG : 0 < G) {S : Finset ι} {u : ι} (hu : u ∉ S) :
    batchStd (insert u S) (oneReward G u) = √(#S : ℝ) / ((#S : ℝ) + 1) := by
  have hG' : (G : ℝ) ≠ 0 := by positivity
  have h1 : (#S : ℝ) + 1 ≠ 0 := by positivity
  have h2 : ∀ i ∈ S, ∑ g : Fin G, (oneReward G u i g - 1 / ((#S : ℝ) + 1)) ^ 2 = G * (1 / ((#S : ℝ) + 1)) ^ 2 := by
    intro i hi
    simp [oneReward_other hu hi]
  have h3 : ∑ g : Fin G, (oneReward G u u g - 1 / ((#S : ℝ) + 1)) ^ 2 = G * (1 - 1 / ((#S : ℝ) + 1)) ^ 2 := by
    simp [oneReward]
  have h4 : (∑ i ∈ insert u S, ∑ g : Fin G, (oneReward G u i g - 1 / ((#S : ℝ) + 1)) ^ 2) / (#(insert u S) * G) =
      #S / ((#S : ℝ) + 1) ^ 2 := by
    rw [sum_insert hu, card_insert_of_notMem hu, sum_congr rfl h2, h3, sum_const, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  rw [batchStd, batchMean_oneReward_insert hG hu, h4, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]

/-- **An example for clip, then whiten.** The batch has `n = #S + 1 ≥ 2` prompts. With the rewards `oneReward` and the scores
`oppositeScore`, the removal of `u` changes the sum by exactly `2 √(n - 1) C`. This is not an upper bound for all rewards. -/
theorem norm_clipThenWhiten_sub_eq (hG : 0 < G) {C : ℝ} {S : Finset ι} (hS : S.Nonempty) {u : ι} (hu : u ∉ S) {e : E}
    (he : ‖e‖ = C) :
    ‖clipThenWhiten C (insert u S) (oneReward G u) (oppositeScore G u e) -
      clipThenWhiten C S (oneReward G u) (oppositeScore G u e)‖ = 2 * √(#S : ℝ) * C := by
  have hN : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  have hs : 0 < √(#S : ℝ) := Real.sqrt_pos.2 hN
  have hq : √(#S : ℝ) * √(#S : ℝ) = #S := Real.mul_self_sqrt hN.le
  have h0 : clipThenWhiten C S (oneReward G u) (oppositeScore G u e) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [batchStd_oneReward hu]
    simp [rolloutAverage]
  have h1 : clipThenWhiten C (insert u S) (oneReward G u) (oppositeScore G u e) = (2 * √(#S : ℝ)) • e := by
    rw [clipThenWhiten, batchMean_oneReward_insert hG hu, batchStd_oneReward_insert hG hu, sum_insert hu]
    set s := √(#S : ℝ)
    have a1 : rolloutAverage (fun g => (oneReward G u u g - 1 / ((#S : ℝ) + 1)) / (s / ((#S : ℝ) + 1)))
        (fun g => clip C (oppositeScore G u e u g)) = s • e := by
      simp only [oneReward, oppositeScore, ite_true, clip_of_norm_le he.le]
      rw [rolloutAverage_const hG]
      congr 1
      field_simp
      linarith
    have a2 : ∀ i ∈ S, rolloutAverage (fun g => (oneReward G u i g - 1 / ((#S : ℝ) + 1)) / (s / ((#S : ℝ) + 1)))
        (fun g => clip C (oppositeScore G u e i g)) = (1 / s) • e := by
      intro i hi
      have hne := ne_of_mem_of_not_mem hi hu
      simp only [oneReward, oppositeScore, hne, ite_false, clip_of_norm_le ((norm_neg e).trans_le he.le)]
      rw [rolloutAverage_const hG, smul_neg, ← neg_smul]
      congr 1
      field_simp
      ring
    rw [a1, sum_congr rfl a2, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← add_smul]
    congr 1
    field_simp
    linarith
  rw [h0, sub_zero, h1, norm_smul, he, Real.norm_of_nonneg (by positivity)]

/-- **Clip, then whiten has no sensitivity bound that is a constant times `C`.** For each `K` there is a batch with rewards in `[0, 1]`
and a prompt whose removal changes the sum by more than `K * C`. The size of the batch depends on `K`. -/
theorem exists_clipThenWhiten_sub_gt [Infinite ι] [Nontrivial E] (hG : 0 < G) {C : ℝ} (hC : 0 < C) (K : ℝ) :
    ∃ (S : Finset ι) (u : ι) (r : ι → Fin G → ℝ) (w : ι → Fin G → E), u ∉ S ∧ (∀ i g, r i g ∈ Set.Icc (0 : ℝ) 1) ∧
      K * C < ‖clipThenWhiten C (insert u S) r w - clipThenWhiten C S r w‖ := by
  obtain ⟨e, he⟩ := exists_norm_eq E hC.le
  obtain ⟨N, hN⟩ := exists_nat_gt (K ^ 2)
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq ι (N + 1)
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset S
  refine ⟨S, u, oneReward G u, oppositeScore G u e, hu, oneReward_mem u, ?_⟩
  rw [norm_clipThenWhiten_sub_eq hG (card_pos.1 (by omega)) hu he, hS]
  refine mul_lt_mul_of_pos_right ?_ hC
  have h1 : |K| < √((N + 1 : ℕ) : ℝ) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg K) (by push_cast; linarith)
  linarith [le_abs_self K, abs_nonneg K]

end ClipThenWhiten

/-! ### Centre with the mean of the batch, then clip for each prompt -/

section CentreThenClip

variable {ι E : Type*} [NormedAddCommGroup E] {G : ℕ} [DecidableEq ι]

private theorem centreThenClip_sub [NormedSpace ℝ E] {C : ℝ} {S : Finset ι} {u : ι} (hu : u ∉ S) (r : ι → Fin G → ℝ)
    (w : ι → Fin G → E) :
    centreThenClip C (insert u S) r w - centreThenClip C S r w =
      clip C (rolloutAverage (fun g => r u g - batchMean (insert u S) r) (w u)) +
        ∑ i ∈ S, (clip C (rolloutAverage (fun g => r i g - batchMean (insert u S) r) (w i)) -
          clip C (rolloutAverage (fun g => r i g - batchMean S r) (w i))) := by
  rw [centreThenClip, centreThenClip, sum_insert hu, add_sub_assoc, ← sum_sub_distrib]

/-- **Centre, then clip: the upper bound `(2 n - 1) C`** for the removal of one prompt from a batch with `n = #S + 1 ≥ 1` prompts. It needs
no condition on the rewards or on the scores. -/
theorem norm_centreThenClip_sub_le [NormedSpace ℝ E] {C : ℝ} (hC : 0 ≤ C) {S : Finset ι} {u : ι} (hu : u ∉ S)
    (r : ι → Fin G → ℝ) (w : ι → Fin G → E) :
    ‖centreThenClip C (insert u S) r w - centreThenClip C S r w‖ ≤ (2 * ((#S : ℝ) + 1) - 1) * C := by
  rw [centreThenClip_sub hu]
  refine (norm_add_le _ _).trans ((add_le_add (norm_clip_le hC _) ((norm_sum_le _ _).trans
    (sum_le_sum fun i _ => norm_clip_sub_clip_le_two hC _ _))).trans (le_of_eq ?_))
  simp only [sum_const, nsmul_eq_mul]
  ring

/-- **Centre, then clip, with bounded raw scores.** If the rewards are in `[0, 1]` and the raw scores of the other prompts have norms at most
`B`, the change is at most `C + (1 - 1 / n) B`, with `n = #S + 1`. So a change of `(2 n - 1) C` needs a raw score of norm at least
`2 n C` (`exists_raw_score_ge`). -/
theorem norm_centreThenClip_sub_le_of_raw [InnerProductSpace ℝ E] (hG : 0 < G) {C B : ℝ} (hC : 0 ≤ C) {S : Finset ι}
    {u : ι} (hu : u ∉ S) {r : ι → Fin G → ℝ} (hr : ∀ i ∈ insert u S, ∀ g, r i g ∈ Set.Icc (0 : ℝ) 1)
    {w : ι → Fin G → E} (hw : ∀ i ∈ S, ∀ g, ‖w i g‖ ≤ B) :
    ‖centreThenClip C (insert u S) r w - centreThenClip C S r w‖ ≤ C + (1 - 1 / ((#S : ℝ) + 1)) * B := by
  have hG' : (0 : ℝ) < G := by positivity
  rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · refine (norm_centreThenClip_sub_le hC hu r w).trans (le_of_eq ?_)
    simp; ring
  have hB : 0 ≤ B := (norm_nonneg _).trans (hw j hj ⟨0, hG⟩)
  have hN : (0 : ℝ) < #S + 1 := by positivity
  have hm : |batchMean (insert u S) r - batchMean S r| ≤ 1 / ((#S : ℝ) + 1) := by
    rw [le_div_iff₀ hN, mul_comm, abs_batchMean_sub hG hu r, abs_le]
    obtain ⟨a0, a1⟩ := groupMean_mem (hr u (mem_insert_self _ _))
    obtain ⟨b0, b1⟩ := batchMean_mem fun i hi => hr i (mem_insert_of_mem hi)
    constructor <;> linarith
  rw [centreThenClip_sub hu]
  refine (norm_add_le _ _).trans (add_le_add (norm_clip_le hC _) ?_)
  have h1 : ∀ i ∈ S, ‖clip C (rolloutAverage (fun g => r i g - batchMean (insert u S) r) (w i)) -
      clip C (rolloutAverage (fun g => r i g - batchMean S r) (w i))‖ ≤ 1 / ((#S : ℝ) + 1) * B := by
    intro i hi
    refine (norm_clip_sub_clip_le hC _ _).trans ?_
    rw [rolloutAverage_sub]
    refine (norm_rolloutAverage_le _ (hw i hi)).trans (mul_le_mul_of_nonneg_right ?_ hB)
    simp only [sub_sub_sub_cancel_left, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ hG'.ne', abs_sub_comm]
    exact hm
  refine (norm_sum_le _ _).trans ((sum_le_sum h1).trans (le_of_eq ?_))
  simp only [sum_const, nsmul_eq_mul]
  field_simp
  ring

/-- A change of `(2 n - 1) C` needs a raw score of norm at least `2 n C`, for rewards in `[0, 1]` and `n = #S + 1 ≥ 2`. -/
theorem exists_raw_score_ge [InnerProductSpace ℝ E] (hG : 0 < G) {C : ℝ} (hC : 0 ≤ C) {S : Finset ι} (hS : S.Nonempty)
    {u : ι} (hu : u ∉ S) {r : ι → Fin G → ℝ} (hr : ∀ i ∈ insert u S, ∀ g, r i g ∈ Set.Icc (0 : ℝ) 1)
    {w : ι → Fin G → E}
    (h : ‖centreThenClip C (insert u S) r w - centreThenClip C S r w‖ = (2 * ((#S : ℝ) + 1) - 1) * C) :
    ∃ i ∈ S, ∃ g, 2 * ((#S : ℝ) + 1) * C ≤ ‖w i g‖ := by
  have : Nonempty (Fin G) := ⟨⟨0, hG⟩⟩
  obtain ⟨p, hp, hmax⟩ := (S ×ˢ (univ : Finset (Fin G))).exists_max_image (fun p => ‖w p.1 p.2‖)
    (hS.product univ_nonempty)
  refine ⟨p.1, (mem_product.1 hp).1, p.2, ?_⟩
  have h1 := norm_centreThenClip_sub_le_of_raw hG hC hu hr (w := w) (B := ‖w p.1 p.2‖)
    fun i hi g => hmax (i, g) (mem_product.2 ⟨hi, mem_univ g⟩)
  rw [h] at h1
  have hN : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  have e1 : 1 - 1 / ((#S : ℝ) + 1) = #S / (#S + 1) := by field_simp; ring
  rw [e1] at h1
  have h2 : 2 * (#S : ℝ) * C ≤ #S / (#S + 1) * ‖w p.1 p.2‖ := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h2
  exact le_of_mul_le_mul_left (by linarith) hN

/-- The rewards of the example with `G = 2`: `u` has two correct rollouts, and each other prompt has one correct and one wrong rollout. -/
def mixedReward (u : ι) : ι → Fin 2 → ℝ := fun i => if i = u then ![1, 1] else ![1, 0]

/-- The raw scores of the example with `G = 2` and `N` other prompts. With `n = N + 1` they are `-(2 n / (n - 1)) e` for both rollouts of `u`,
and `(4 n + 2) e` and `(4 n - 2) e` for the correct and the wrong rollout of each other prompt. -/
noncomputable def largeScore [NormedSpace ℝ E] (u : ι) (N : ℝ) (e : E) : ι → Fin 2 → E := fun i =>
  if i = u then ![(-(2 * (N + 1) / N)) • e, (-(2 * (N + 1) / N)) • e]
  else ![(4 * (N + 1) + 2) • e, (4 * (N + 1) - 2) • e]

omit [DecidableEq ι] in
private theorem rolloutAverage_two [NormedSpace ℝ E] (A : Fin 2 → ℝ) (a b : ℝ) (e : E) :
    rolloutAverage A ![a • e, b • e] = ((A 0 * a + A 1 * b) / 2) • e := by
  simp only [rolloutAverage, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul, ← add_smul]
  congr 1
  push_cast
  ring

theorem mixedReward_mem (u i : ι) (g : Fin 2) : mixedReward u i g ∈ Set.Icc (0 : ℝ) 1 := by
  unfold mixedReward; split_ifs <;> fin_cases g <;> simp

/-- **The bound `(2 n - 1) C` is attained for `G = 2` and each `n = #S + 1 ≥ 2`**, by the rewards `mixedReward` and the raw scores
`largeScore`, with `‖e‖ = C`. -/
theorem norm_centreThenClip_sub_eq [NormedSpace ℝ E] {C : ℝ} {S : Finset ι} (hS : S.Nonempty) {u : ι} (hu : u ∉ S)
    {e : E} (he : ‖e‖ = C) :
    ‖centreThenClip C (insert u S) (mixedReward u) (largeScore u #S e) -
      centreThenClip C S (mixedReward u) (largeScore u #S e)‖ = (2 * ((#S : ℝ) + 1) - 1) * C := by
  have hN : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  have hN1 : (0 : ℝ) < #S + 1 := by positivity
  have hoth : ∀ i ∈ S, mixedReward u i = ![1, 0] := fun i hi => by
    simp [mixedReward, ne_of_mem_of_not_mem hi hu]
  have m0 : batchMean S (mixedReward u) = 1 / 2 := by
    rw [batchMean, sum_congr rfl fun i hi => by rw [hoth i hi]]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sum_const, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  have m1 : batchMean (insert u S) (mixedReward u) = ((#S : ℝ) + 2) / (2 * (#S + 1)) := by
    have h := batchMean_insert (G := 2) two_pos hu (mixedReward u)
    have h1 : groupMean (mixedReward u u) = 1 := by simp [groupMean, mixedReward]
    rw [m0, h1] at h
    rw [eq_div_iff (by positivity)]
    linarith
  have hu' : clip C (rolloutAverage (fun g => mixedReward u u g - batchMean (insert u S) (mixedReward u))
      (largeScore u #S e u)) = -e := by
    have : rolloutAverage (fun g => mixedReward u u g - batchMean (insert u S) (mixedReward u))
        (largeScore u #S e u) = -e := by
      simp only [largeScore, ite_true]
      rw [rolloutAverage_two, m1, ← neg_one_smul ℝ e]
      congr 1
      simp only [mixedReward, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      ring
    rw [this, clip_of_norm_le ((norm_neg e).trans_le he.le)]
  have hw : ∀ i ∈ S, clip C (rolloutAverage (fun g => mixedReward u i g - batchMean (insert u S) (mixedReward u))
      (largeScore u #S e i)) - clip C (rolloutAverage (fun g => mixedReward u i g - batchMean S (mixedReward u))
      (largeScore u #S e i)) = (-2 : ℝ) • e := by
    intro i hi
    have hne := ne_of_mem_of_not_mem hi hu
    have a1 : rolloutAverage (fun g => mixedReward u i g - batchMean (insert u S) (mixedReward u))
        (largeScore u #S e i) = -e := by
      simp only [largeScore, hne, ite_false]
      rw [rolloutAverage_two, m1, hoth i hi, ← neg_one_smul ℝ e]
      congr 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      ring
    have a2 : rolloutAverage (fun g => mixedReward u i g - batchMean S (mixedReward u)) (largeScore u #S e i) = e := by
      simp only [largeScore, hne, ite_false]
      rw [rolloutAverage_two, m0, hoth i hi]
      nth_rewrite 2 [← one_smul ℝ e]
      congr 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [a1, a2, clip_of_norm_le he.le, clip_of_norm_le ((norm_neg e).trans_le he.le), neg_smul, two_smul]
    abel
  rw [centreThenClip_sub hu, hu', sum_congr rfl hw, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    ← neg_one_smul ℝ e, ← add_smul, norm_smul, he, Real.norm_eq_abs, abs_of_neg (by linarith)]
  ring

/-- **The smallest example in numbers**: two prompts, two rollouts for each prompt, dimension `1`. The prompt `0` has the rewards `1, 0` and
the raw scores `10 C, 6 C`. The prompt `1` has the rewards `1, 1` and the raw scores `-4 C, -4 C`. The sum is `C` without the prompt `1` and
`-2 C` with it. The change is `3 C`. -/
theorem centreThenClip_two_prompts {C : ℝ} (hC : 0 ≤ C) :
    centreThenClip C {0} ![![1, 0], ![1, 1]] ![![10 * C, 6 * C], ![-4 * C, -4 * C]] = C ∧
      centreThenClip C {0, 1} ![![1, 0], ![1, 1]] ![![10 * C, 6 * C], ![-4 * C, -4 * C]] = -2 * C ∧
      ‖centreThenClip C {0, 1} ![![1, 0], ![1, 1]] ![![10 * C, 6 * C], ![-4 * C, -4 * C]] -
        centreThenClip C ({0} : Finset (Fin 2)) ![![1, 0], ![1, 1]] ![![10 * C, 6 * C], ![-4 * C, -4 * C]]‖ = 3 * C := by
  have c1 : clip C C = C := clip_of_norm_le (by rw [Real.norm_of_nonneg hC])
  have c2 : clip C (-C) = -C := clip_of_norm_le (by rw [norm_neg, Real.norm_of_nonneg hC])
  have h1 : centreThenClip C ({0} : Finset (Fin 2)) ![![1, 0], ![1, 1]] ![![10 * C, 6 * C], ![-4 * C, -4 * C]] = C := by
    simp only [centreThenClip, batchMean, rolloutAverage, sum_singleton, card_singleton, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    convert c1 using 2
    push_cast; ring
  have h2 : centreThenClip C ({0, 1} : Finset (Fin 2)) ![![1, 0], ![1, 1]] ![![10 * C, 6 * C], ![-4 * C, -4 * C]] =
      -2 * C := by
    have hc : #({0, 1} : Finset (Fin 2)) = 2 := rfl
    simp only [centreThenClip, batchMean, rolloutAverage, sum_pair (zero_ne_one' (Fin 2)), hc, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    have e : ∀ x y : ℝ, x = -C → y = -C → clip C x + clip C y = -2 * C := by
      rintro x y rfl rfl; rw [c2]; ring
    apply e <;> (push_cast; ring)
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  ring

end CentreThenClip

/-! ### Own-group advantages -/

section OwnGroup

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ℕ}

/-- **Own-group advantages, one prompt.** `G ≥ 1` numbers with `∑ A² ≤ G - 1` and vectors with norms at most `C` give an average of norm at
most `C √((G - 1) / G)`. The condition `∑ A = 0` is not necessary here. -/
theorem norm_rolloutAverage_le_of_sq (hG : 0 < G) {C : ℝ} (hC : 0 ≤ C) {A : Fin G → ℝ} (hA : ∑ g, A g ^ 2 ≤ G - 1)
    {v : Fin G → E} (hv : ∀ g, ‖v g‖ ≤ C) : ‖rolloutAverage A v‖ ≤ C * √(((G : ℝ) - 1) / G) := by
  have hG' : (0 : ℝ) < G := by positivity
  refine (norm_rolloutAverage_le A hv).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) hC
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun g => |A g|)
  simp only [sq_abs, card_univ, Fintype.card_fin] at h
  rw [mul_pow, inv_pow, inv_mul_le_iff₀ (by positivity)]
  calc (∑ g, |A g|) ^ 2 ≤ G * ∑ g, A g ^ 2 := h
    _ ≤ G * (G - 1) := by gcongr
    _ = G ^ 2 * ((G - 1) / G) := by field_simp

/-- **One prompt, odd `G`.** With `∑ A = 0` the factor is `√((G - 1) / G * (1 - 1 / G²))`, a little smaller than for even `G`. -/
theorem norm_rolloutAverage_le_of_odd (hG : Odd G) {C : ℝ} (hC : 0 ≤ C) {A : Fin G → ℝ} (h0 : ∑ g, A g = 0)
    (hA : ∑ g, A g ^ 2 ≤ G - 1) {v : Fin G → E} (hv : ∀ g, ‖v g‖ ≤ C) :
    ‖rolloutAverage A v‖ ≤ C * √(((G : ℝ) - 1) / G * (1 - 1 / (G : ℝ) ^ 2)) := by
  have hG' : (0 : ℝ) < G := by exact_mod_cast hG.pos
  have hG1 : (1 : ℝ) ≤ G := by exact_mod_cast hG.pos
  refine (norm_rolloutAverage_le A hv).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) hC
  -- the signs `s g` have an odd sum `q`
  set s : Fin G → ℝ := fun g => if 0 ≤ A g then 1 else -1
  set k := #(univ.filter fun g => 0 ≤ A g)
  have hq : ∑ g, s g = 2 * k - G := by
    have e : ∀ g, s g = 2 * (if 0 ≤ A g then 1 else 0) - 1 := by
      intro g; simp only [s]; split_ifs <;> norm_num
    simp only [e, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, k]
  have hq1 : 1 ≤ (∑ g, s g) ^ 2 := by
    rw [hq]
    have h1 : (2 * (k : ℤ) - G) ≠ 0 := by obtain ⟨j, hj⟩ := hG; omega
    have h2 : 1 ≤ (2 * (k : ℤ) - G) ^ 2 := by have := sq_pos_of_ne_zero h1; omega
    exact_mod_cast h2
  have hs : ∑ g, s g ^ 2 = G := by
    have e : ∀ g, s g ^ 2 = 1 := by intro g; simp only [s]; split_ifs <;> norm_num
    simp [e]
  set q := ∑ g, s g
  have h1 : ∑ g, |A g| = ∑ g, A g * (s g - q / G) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h0, zero_mul, sub_zero]
    refine sum_congr rfl fun g _ => ?_
    simp only [s]
    split_ifs with h
    · rw [abs_of_nonneg h, mul_one]
    · rw [abs_of_neg (not_le.1 h), mul_neg_one]
  have h2 : ∑ g, (s g - q / G) ^ 2 = G - q ^ 2 / G := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hs, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    change (G : ℝ) - 2 * q * (q / G) + G * (q / G) ^ 2 = _
    field_simp
    ring
  have h3 : (∑ g, |A g|) ^ 2 ≤ (G - 1) * (G - 1 / G) := by
    rw [h1]
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    rw [h2]
    refine mul_le_mul hA (by gcongr) ?_ (by linarith)
    rw [← h2]
    exact sum_nonneg fun _ _ => sq_nonneg _
  rw [mul_pow, inv_pow, inv_mul_le_iff₀ (by positivity)]
  refine h3.trans (le_of_eq ?_)
  field_simp

/-- The own-group advantages of one prompt have the sum `0`. -/
theorem sum_ownAdvantage (hG : 0 < G) (ρ : Fin G → ℝ) : ∑ g, ownAdvantage ρ g = 0 := by
  have hG' : (G : ℝ) ≠ 0 := by positivity
  simp only [ownAdvantage, ← sum_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [groupMean, mul_div_cancel₀ _ hG', sub_self, zero_div]

/-- The squares of the own-group advantages of one prompt have the sum `G - 1`, if the rewards of the group are not all equal. -/
theorem sum_sq_ownAdvantage {ρ : Fin G → ℝ} (h : groupStd ρ ≠ 0) : ∑ g, ownAdvantage ρ g ^ 2 = G - 1 := by
  simp only [ownAdvantage, div_pow, ← sum_div]
  have hpos : 0 < (∑ g, (ρ g - groupMean ρ) ^ 2) / ((G : ℝ) - 1) := Real.sqrt_ne_zero'.1 h
  rw [groupStd, Real.sq_sqrt hpos.le]
  have h1 := (div_ne_zero_iff.1 hpos.ne')
  field_simp [h1.1, h1.2]

private theorem sum_sq_ownAdvantage_le (hG : 0 < G) (ρ : Fin G → ℝ) : ∑ g, ownAdvantage ρ g ^ 2 ≤ G - 1 := by
  by_cases h : groupStd ρ = 0
  · have : (1 : ℝ) ≤ G := by exact_mod_cast hG
    simp [ownAdvantage, h, this]
  · exact (sum_sq_ownAdvantage h).le

/-- Binary rewards of one prompt: the first `k` rollouts have the reward `1`, the others have the reward `0`. -/
def binaryReward (G k : ℕ) : Fin G → ℝ := fun g => if (g : ℕ) < k then 1 else 0

/-- The scores of the example: `e` for the first `k` rollouts, and `-e` for the others. -/
def signedScore (G k : ℕ) (e : E) : Fin G → E := fun g => if (g : ℕ) < k then e else -e

private theorem sum_split {k : ℕ} (hk : k ≤ G) (a b : ℝ) :
    ∑ g : Fin G, (if (g : ℕ) < k then a else b) = k * a + (G - k) * b := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then a else b) G, ← sum_range_add_sum_Ico _ hk,
    sum_congr rfl fun i hi => by rw [ite_eq_left (mem_range.1 hi)],
    sum_congr (s₁ := Ico k G) rfl fun i hi => by rw [ite_eq_right (not_lt.2 (mem_Ico.1 hi).1)]]
  simp [Nat.cast_sub hk]

/-- The value for binary rewards with the share `p = k / G` of ones: `2 √(p (1 - p) (G - 1) / G) C`. -/
private theorem norm_binary {k : ℕ} (hk0 : 0 < k) (hk : k < G) {C : ℝ} {e : E} (he : ‖e‖ = C) :
    ‖rolloutAverage (ownAdvantage (binaryReward G k)) (signedScore G k e)‖ =
      C * √(4 * ((k : ℝ) / G * (1 - k / G)) * ((G - 1) / G)) := by
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hk' : (k : ℝ) < G := by exact_mod_cast hk
  have hG' : (0 : ℝ) < G := by linarith
  have hG1 : (0 : ℝ) < G - 1 := by
    have : (2 : ℝ) ≤ G := by exact_mod_cast (by omega : 2 ≤ G)
    linarith
  set p : ℝ := k / G with hp
  have hp0 : 0 < p := by positivity
  have hp1 : 0 < 1 - p := by rw [hp, sub_pos, div_lt_one hG']; exact hk'
  have hkp : (k : ℝ) = G * p := by rw [hp]; field_simp
  have hm : groupMean (binaryReward G k) = p := by
    rw [groupMean]; unfold binaryReward
    rw [sum_split hk.le]; simp [hp]
  have hstd : groupStd (binaryReward G k) = √(G * (p * (1 - p)) / (G - 1)) := by
    rw [groupStd, hm]
    have e1 : ∀ g : Fin G, (binaryReward G k g - p) ^ 2 = if (g : ℕ) < k then (1 - p) ^ 2 else p ^ 2 := by
      intro g; unfold binaryReward; split_ifs <;> ring
    rw [sum_congr rfl fun g _ => e1 g, sum_split hk.le, hkp]
    congr 2
    ring
  have hx : 0 < p * (1 - p) := mul_pos hp0 hp1
  set s := √(G * (p * (1 - p)) / (G - 1)) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hsum : rolloutAverage (ownAdvantage (binaryReward G k)) (signedScore G k e) = (2 * (p * (1 - p)) / s) • e := by
    have e1 : ∀ g : Fin G, ownAdvantage (binaryReward G k) g • signedScore G k e g =
        (if (g : ℕ) < k then (1 - p) / s else p / s) • e := by
      intro g
      rw [ownAdvantage, hm, hstd]
      unfold binaryReward signedScore
      split_ifs
      · rfl
      · rw [smul_neg, ← neg_smul]; congr 1; ring
    rw [rolloutAverage, sum_congr rfl fun g _ => e1 g, ← sum_smul, sum_split hk.le, smul_smul, hkp]
    congr 1
    field_simp
    ring
  rw [hsum, norm_smul, he, Real.norm_of_nonneg (by positivity), mul_comm]
  congr 1
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), div_mul_div_comm, Real.mul_self_sqrt (by positivity)]
  field_simp
  ring

/-- **The factor `√((G - 1) / G)` is attained for even `G ≥ 2`**: one half of the rewards are `1`, the others are `0`, and the scores are
`e` and `-e`. -/
theorem norm_ownGroup_even (h0 : 0 < G) (hG : Even G) {C : ℝ} {e : E} (he : ‖e‖ = C) :
    ‖rolloutAverage (ownAdvantage (binaryReward G (G / 2))) (signedScore G (G / 2) e)‖ = C * √(((G : ℝ) - 1) / G) := by
  obtain ⟨j, rfl⟩ := hG
  rw [norm_binary (by omega) (by omega) he]
  have hj : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have : (j + j) / 2 = j := by omega
  rw [this]
  congr 2
  push_cast
  field_simp
  ring

/-- **The factor for odd `G ≥ 3` is attained**: `(G - 1) / 2` rewards are `1`, the others are `0`, and the scores are `e` and `-e`. -/
theorem norm_ownGroup_odd (h1 : 1 < G) (hG : Odd G) {C : ℝ} {e : E} (he : ‖e‖ = C) :
    ‖rolloutAverage (ownAdvantage (binaryReward G (G / 2))) (signedScore G (G / 2) e)‖ =
      C * √(((G : ℝ) - 1) / G * (1 - 1 / (G : ℝ) ^ 2)) := by
  obtain ⟨j, rfl⟩ := hG
  rw [norm_binary (by omega) (by omega) he]
  have hj : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have : (2 * j + 1) / 2 = j := by omega
  rw [this]
  congr 2
  push_cast
  field_simp
  ring

/-- **The constants of the abstract statement.** For even `G ≥ 2` there are numbers with `∑ A = 0` and `∑ A² = G - 1`, all of the size
`√((G - 1) / G)`, and vectors of norm `C`, that attain the bound of `norm_rolloutAverage_le_of_sq`. -/
theorem exists_rolloutAverage_eq [Nontrivial E] (h0 : 0 < G) (hG : Even G) {C : ℝ} (hC : 0 ≤ C) :
    ∃ (A : Fin G → ℝ) (v : Fin G → E), ∑ g, A g = 0 ∧ ∑ g, A g ^ 2 = G - 1 ∧ (∀ g, |A g| = √(((G : ℝ) - 1) / G)) ∧
      (∀ g, ‖v g‖ = C) ∧ ‖rolloutAverage A v‖ = C * √(((G : ℝ) - 1) / G) := by
  obtain ⟨e, he⟩ := exists_norm_eq E hC
  have hG' : (0 : ℝ) < G := by positivity
  have hG1 : (1 : ℝ) ≤ G := by exact_mod_cast h0
  set a := √(((G : ℝ) - 1) / G)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = ((G : ℝ) - 1) / G := Real.sq_sqrt (div_nonneg (by linarith) hG'.le)
  have h2 : ((G / 2 : ℕ) : ℝ) = G / 2 := by
    obtain ⟨j, rfl⟩ := hG
    rw [(by omega : (j + j) / 2 = j)]; push_cast; ring
  have hv : ∀ g : Fin G, (if (g : ℕ) < G / 2 then a else -a) • signedScore G (G / 2) e g = a • e := by
    intro g; unfold signedScore; split_ifs <;> simp
  refine ⟨fun g => if (g : ℕ) < G / 2 then a else -a, signedScore G (G / 2) e, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sum_split (Nat.div_le_self _ _), h2]; ring
  · have : ∀ g : Fin G, (if (g : ℕ) < G / 2 then a else -a) ^ 2 = a ^ 2 := by intro g; split_ifs <;> ring
    simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ha2]
    field_simp
  · intro g; dsimp only; split_ifs <;> simp [abs_of_nonneg ha]
  · intro g; unfold signedScore; split_ifs <;> simp [he]
  · rw [rolloutAverage, sum_congr rfl fun g _ => hv g, sum_const, card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hG'.ne', norm_smul, he, Real.norm_of_nonneg ha, mul_comm]

/-- **Own-group advantages, the batch.** The removal of one prompt changes the sum by the term of this prompt only, so by at most
`C √((G - 1) / G)`. It holds for each batch size and for all real rewards. -/
theorem norm_ownGroupSum_sub_le [DecidableEq ι] (hG : 0 < G) {C : ℝ} (hC : 0 ≤ C) {S : Finset ι} {u : ι} (hu : u ∉ S)
    (r : ι → Fin G → ℝ) (w : ι → Fin G → E) :
    ‖ownGroupSum C (insert u S) r w - ownGroupSum C S r w‖ ≤ C * √(((G : ℝ) - 1) / G) := by
  rw [ownGroupSum, ownGroupSum, sum_insert hu, add_sub_cancel_right]
  exact norm_rolloutAverage_le_of_sq hG hC (sum_sq_ownAdvantage_le hG _) fun g => norm_clip_le hC _

/-- The same for odd `G`, with the smaller factor. -/
theorem norm_ownGroupSum_sub_le_of_odd [DecidableEq ι] (hG : Odd G) {C : ℝ} (hC : 0 ≤ C) {S : Finset ι} {u : ι}
    (hu : u ∉ S) (r : ι → Fin G → ℝ) (w : ι → Fin G → E) :
    ‖ownGroupSum C (insert u S) r w - ownGroupSum C S r w‖ ≤ C * √(((G : ℝ) - 1) / G * (1 - 1 / (G : ℝ) ^ 2)) := by
  rw [ownGroupSum, ownGroupSum, sum_insert hu, add_sub_cancel_right]
  exact norm_rolloutAverage_le_of_odd hG hC (sum_ownAdvantage hG.pos _) (sum_sq_ownAdvantage_le hG.pos _)
    fun g => norm_clip_le hC _

/-- The value for own-group advantages is below `C`. -/
theorem ownGroup_factor_lt (hG : 0 < G) {C : ℝ} (hC : 0 < C) : C * √(((G : ℝ) - 1) / G) < C := by
  have hG' : (0 : ℝ) < G := by positivity
  refine mul_lt_of_lt_one_right hC ?_
  rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one hG']
  linarith

end OwnGroup

/-! ### Batches, add/remove adjacency, and the Gaussian mechanism -/

section Privacy

variable {ι E : Type*} {G : ℕ}

/-- A batch: the finite set of its prompts, and for each prompt the rewards and the raw score vectors of its `G` rollouts. The values at
prompts that are not in `prompts` have no meaning, and the rules do not use them. -/
structure Batch (ι E : Type*) (G : ℕ) where
  /-- The prompts of the batch. -/
  prompts : Finset ι
  /-- The reward of each rollout. -/
  reward : ι → Fin G → ℝ
  /-- The raw score vector of each rollout. -/
  score : ι → Fin G → E

/-- `b` is the batch `a` without one prompt. The other prompts keep their rewards and scores. -/
def IsRemoval [DecidableEq ι] (a b : Batch ι E G) : Prop :=
  ∃ u, u ∉ b.prompts ∧ a.prompts = insert u b.prompts ∧ ∀ i ∈ b.prompts, b.reward i = a.reward i ∧ b.score i = a.score i

/-- Add/remove adjacency for one prompt, among the batches that satisfy `P`. -/
def AddRemove [DecidableEq ι] (P : Batch ι E G → Prop) (a b : Batch ι E G) : Prop :=
  P a ∧ P b ∧ (IsRemoval a b ∨ IsRemoval b a)

/-- The batch has at most `N` prompts, and all its rewards are in `[0, 1]`. -/
def BoundedBatch (N : ℕ) (a : Batch ι E G) : Prop :=
  #a.prompts ≤ N ∧ ∀ i ∈ a.prompts, ∀ g, a.reward i g ∈ Set.Icc (0 : ℝ) 1

private theorem sens_of_removal [DecidableEq ι] [NormedAddCommGroup E] {P : Batch ι E G → Prop} {Δ : ℝ}
    {f : Batch ι E G → E} (h : ∀ a b, P a → P b → IsRemoval a b → ‖f a - f b‖ ≤ Δ) : Sens (AddRemove P) Δ f := by
  rintro a b ⟨ha, hb, hab | hba⟩
  · rw [dist_eq_norm]; exact h a b ha hb hab
  · rw [dist_comm, dist_eq_norm]; exact h b a hb ha hba

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem batchMean_congr {S : Finset ι} {r r' : ι → Fin G → ℝ} (h : ∀ i ∈ S, r i = r' i) :
    batchMean S r = batchMean S r' := by
  rw [batchMean, batchMean, sum_congr rfl fun i hi => by rw [h i hi]]

private theorem clipThenCentre_congr (C : ℝ) {S : Finset ι} {r r' : ι → Fin G → ℝ} {w w' : ι → Fin G → E}
    (h : ∀ i ∈ S, r i = r' i ∧ w i = w' i) : clipThenCentre C S r w = clipThenCentre C S r' w' := by
  rw [clipThenCentre, clipThenCentre, batchMean_congr fun i hi => (h i hi).1]
  exact sum_congr rfl fun i hi => by rw [(h i hi).1, (h i hi).2]

private theorem centreThenClip_congr (C : ℝ) {S : Finset ι} {r r' : ι → Fin G → ℝ} {w w' : ι → Fin G → E}
    (h : ∀ i ∈ S, r i = r' i ∧ w i = w' i) : centreThenClip C S r w = centreThenClip C S r' w' := by
  rw [centreThenClip, centreThenClip, batchMean_congr fun i hi => (h i hi).1]
  exact sum_congr rfl fun i hi => by rw [(h i hi).1, (h i hi).2]

private theorem ownGroupSum_congr (C : ℝ) {S : Finset ι} {r r' : ι → Fin G → ℝ} {w w' : ι → Fin G → E}
    (h : ∀ i ∈ S, r i = r' i ∧ w i = w' i) : ownGroupSum C S r w = ownGroupSum C S r' w' :=
  sum_congr rfl fun i hi => by rw [(h i hi).1, (h i hi).2]

variable [DecidableEq ι]

/-- The sensitivity of clip-then-centre for batches with at most `N` prompts, `N ≥ 2`, rewards in `[0, 1]` and `G ≥ 1`. -/
theorem sens_clipThenCentre (hG : 0 < G) {N : ℕ} (hN : 2 ≤ N) {C : ℝ} (hC : 0 ≤ C) :
    Sens (AddRemove (BoundedBatch N)) (2 * (1 - 1 / (N : ℝ)) * C)
      (fun a : Batch ι E G => clipThenCentre C a.prompts a.reward a.score) := by
  refine sens_of_removal fun a b ha _ ⟨u, hu, hins, hag⟩ => ?_
  rw [clipThenCentre_congr C hag, hins]
  have hr : ∀ i ∈ insert u b.prompts, ∀ g, a.reward i g ∈ Set.Icc (0 : ℝ) 1 := hins ▸ ha.2
  have hc := ha.1
  rw [hins, card_insert_of_notMem hu] at hc
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rcases b.prompts.eq_empty_or_nonempty with h0 | hne
  · rw [h0] at hr ⊢
    refine (norm_clipThenCentre_singleton_le hG hC (hr u (mem_insert_self _ _)) a.score).trans ?_
    have : 1 / (N : ℝ) ≤ 1 / 2 := by gcongr
    nlinarith
  · refine (norm_clipThenCentre_sub_le hG hC hne hu hr a.score).trans ?_
    have hc' : (#b.prompts : ℝ) + 1 ≤ N := by exact_mod_cast hc
    gcongr

/-- The sensitivity bound `(2 N - 1) C` of centre-then-clip for batches with at most `N ≥ 1` prompts and rewards in `[0, 1]`. (For `N = 0` there
are no adjacent batches, and the statement says nothing.) -/
theorem sens_centreThenClip {N : ℕ} {C : ℝ} (hC : 0 ≤ C) :
    Sens (AddRemove (BoundedBatch N)) ((2 * (N : ℝ) - 1) * C)
      (fun a : Batch ι E G => centreThenClip C a.prompts a.reward a.score) := by
  refine sens_of_removal fun a b ha _ ⟨u, hu, hins, hag⟩ => ?_
  rw [centreThenClip_congr C hag, hins]
  have hc := ha.1
  rw [hins, card_insert_of_notMem hu] at hc
  have hc' : (#b.prompts : ℝ) + 1 ≤ N := by exact_mod_cast hc
  refine (norm_centreThenClip_sub_le hC hu _ _).trans ?_
  gcongr

/-- The sensitivity of the sum with own-group advantages, for all batches (each size, all real rewards) and `G ≥ 1`. -/
theorem sens_ownGroupSum (hG : 0 < G) {C : ℝ} (hC : 0 ≤ C) :
    Sens (AddRemove fun _ => True) (C * √(((G : ℝ) - 1) / G))
      (fun a : Batch ι E G => ownGroupSum C a.prompts a.reward a.score) := by
  refine sens_of_removal fun a b _ _ ⟨u, hu, hins, hag⟩ => ?_
  rw [ownGroupSum_congr C hag, hins]
  exact norm_ownGroupSum_sub_le hG hC hu _ _

/-- A set of `N ≥ 2` prompts, divided into one prompt and the other prompts. -/
private theorem exists_split {N : ℕ} (hN : 2 ≤ N) (hι : ∃ T : Finset ι, #T = N) :
    ∃ (S : Finset ι) (u : ι), u ∉ S ∧ S.Nonempty ∧ #S + 1 = N := by
  obtain ⟨T, hT⟩ := hι
  obtain ⟨u, hu⟩ := card_pos.1 (by omega : 0 < #T)
  have h := card_erase_add_one hu
  exact ⟨T.erase u, u, notMem_erase u T, card_pos.1 (by omega), h.trans hT⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A pair of adjacent batches with common functions for the rewards and the scores. -/
private theorem addRemove_pair {N : ℕ} {S : Finset ι} {u : ι} (hu : u ∉ S) (hS : #S + 1 = N) {r : ι → Fin G → ℝ}
    (hr : ∀ i g, r i g ∈ Set.Icc (0 : ℝ) 1) (w : ι → Fin G → E) :
    AddRemove (BoundedBatch N) (⟨insert u S, r, w⟩ : Batch ι E G) ⟨S, r, w⟩ :=
  ⟨⟨(card_insert_of_notMem hu).trans hS |>.le, fun i _ => hr i⟩, ⟨by change #S ≤ N; omega, fun i _ => hr i⟩,
    Or.inl ⟨u, hu, rfl, fun _ _ => ⟨rfl, rfl⟩⟩⟩

end Privacy

section Gaussian

variable {ι E : Type*} {G : ℕ} [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The release `f(batch) + N(0, σ² I)`. -/
noncomputable def noisyRelease {σ : ℝ} (hσ : 0 < σ) (f : Batch ι E G → E) (a : Batch ι E G) : MeasureTheory.Measure E :=
  (ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech f a

/-- **Clip, then centre, with Gaussian noise.** For batches with at most `N ≥ 2` prompts, rewards in `[0, 1]`, `G ≥ 1` rollouts and one release,
the release is `(2 (1 - 1 / N) C / σ)`-GDP for add/remove of one prompt. -/
theorem clipThenCentre_gdp (hG : 0 < G) {N : ℕ} (hN : 2 ≤ N) {C σ : ℝ} (hC : 0 ≤ C) (hσ : 0 < σ) :
    DP (AddRemove (BoundedBatch N)) (Curve.gdp (2 * (1 - 1 / (N : ℝ)) * C / σ))
      (noisyRelease hσ fun a : Batch ι E G => clipThenCentre C a.prompts a.reward a.score) :=
  gaussian_mechanism_gdp _ σ hσ (isoGaussian_isGDPNoise hσ) (sens_clipThenCentre hG hN hC)

/-- **The GDP parameter of clip-then-centre is exact**, if there are `N` different prompts and the dimension is at least `1`. -/
theorem clipThenCentre_gdp_iff [Nontrivial E] (hG : 0 < G) {N : ℕ} (hN : 2 ≤ N) (hι : ∃ T : Finset ι, #T = N) {C σ : ℝ}
    (hC : 0 < C) (hσ : 0 < σ) {μ : ℝ} :
    DP (AddRemove (BoundedBatch N)) (Curve.gdp μ)
      (noisyRelease hσ fun a : Batch ι E G => clipThenCentre C a.prompts a.reward a.score) ↔
        2 * (1 - 1 / (N : ℝ)) * C / σ ≤ μ := by
  have hN' : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hpos : 0 < 1 - 1 / (N : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; exact hN'
  refine gaussian_mechanism_gdp_iff hσ (by positivity) (sens_clipThenCentre hG hN hC.le) ?_
  obtain ⟨S, u, hu, -, hS⟩ := exists_split hN hι
  obtain ⟨e, he⟩ := exists_norm_eq E hC.le
  refine ⟨_, _, addRemove_pair hu hS (oneReward_mem u) (oppositeScore G u e), ?_⟩
  rw [dist_eq_norm, norm_clipThenCentre_sub_eq hG hu he, ← hS]
  push_cast
  rfl

/-- **Own-group advantages with Gaussian noise.** For all batches, `G ≥ 1` rollouts and one release, the release is `(C √((G - 1) / G) / σ)`-GDP for
add/remove of one prompt. -/
theorem ownGroupSum_gdp (hG : 0 < G) {C σ : ℝ} (hC : 0 ≤ C) (hσ : 0 < σ) :
    DP (AddRemove fun _ => True) (Curve.gdp (C * √(((G : ℝ) - 1) / G) / σ))
      (noisyRelease hσ fun a : Batch ι E G => ownGroupSum C a.prompts a.reward a.score) :=
  gaussian_mechanism_gdp _ σ hσ (isoGaussian_isGDPNoise hσ) (sens_ownGroupSum hG hC)

/-- **The GDP parameter for own-group advantages is exact for even `G ≥ 2`**, if there is a prompt and the dimension is at least `1`. -/
theorem ownGroupSum_gdp_iff [Nontrivial E] [Nonempty ι] (h0 : 0 < G) (hG : Even G) {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ)
    {μ : ℝ} :
    DP (AddRemove fun _ => True) (Curve.gdp μ)
      (noisyRelease hσ fun a : Batch ι E G => ownGroupSum C a.prompts a.reward a.score) ↔
        C * √(((G : ℝ) - 1) / G) / σ ≤ μ := by
  have hG2 : (1 : ℝ) < G := by
    obtain ⟨j, hj⟩ := hG
    exact_mod_cast (by omega : 1 < G)
  have hpos : 0 < √(((G : ℝ) - 1) / G) := Real.sqrt_pos.2 (div_pos (by linarith) (by linarith))
  refine gaussian_mechanism_gdp_iff hσ (by positivity) (sens_ownGroupSum h0 hC.le) ?_
  obtain ⟨u⟩ := ‹Nonempty ι›
  obtain ⟨e, he⟩ := exists_norm_eq E hC.le
  refine ⟨⟨{u}, fun _ => binaryReward G (G / 2), fun _ => signedScore G (G / 2) e⟩,
    ⟨∅, fun _ => binaryReward G (G / 2), fun _ => signedScore G (G / 2) e⟩,
    ⟨trivial, trivial, Or.inl ⟨u, notMem_empty u, rfl, fun _ _ => ⟨rfl, rfl⟩⟩⟩, ?_⟩
  have hv : ∀ g, clip C (signedScore G (G / 2) e g) = signedScore G (G / 2) e g := by
    intro g
    refine clip_of_norm_le ?_
    unfold signedScore; split_ifs <;> simp [he]
  simp only [ownGroupSum, sum_singleton, sum_empty, dist_zero_right, hv]
  exact norm_ownGroup_even h0 hG he

/-- **Centre, then clip, with Gaussian noise: the GDP parameter is exactly `(2 N - 1) C / σ`** for `G = 2` rollouts, batches with at most `N ≥ 2`
prompts and rewards in `[0, 1]`, if there are `N` different prompts and the dimension is at least `1`. The raw scores have no bound. -/
theorem centreThenClip_gdp_iff [Nontrivial E] {N : ℕ} (hN : 2 ≤ N) (hι : ∃ T : Finset ι, #T = N) {C σ : ℝ}
    (hC : 0 < C) (hσ : 0 < σ) {μ : ℝ} :
    DP (AddRemove (BoundedBatch N)) (Curve.gdp μ)
      (noisyRelease hσ fun a : Batch ι E 2 => centreThenClip C a.prompts a.reward a.score) ↔
        (2 * (N : ℝ) - 1) * C / σ ≤ μ := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  refine gaussian_mechanism_gdp_iff hσ (mul_pos (by linarith) hC) (sens_centreThenClip hC.le) ?_
  obtain ⟨S, u, hu, hne, hS⟩ := exists_split hN hι
  obtain ⟨e, he⟩ := exists_norm_eq E hC.le
  refine ⟨_, _, addRemove_pair hu hS (mixedReward_mem u) (largeScore u #S e), ?_⟩
  rw [dist_eq_norm, norm_centreThenClip_sub_eq hne hu he, ← hS]
  push_cast
  rfl

end Gaussian

end RewardBaseline

end DPLean
