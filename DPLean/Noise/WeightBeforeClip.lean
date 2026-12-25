import DPLean.Core.GaussianTight
import DPLean.OneDirection.ImpliedGDP
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Weights before the clip: the sensitivity if a weight depends on other records

DP-SGD clips the gradient of each record to the norm `C`. Then one added record moves the clipped sum by at most `C`, and one replaced record
by at most `2 C`. Many training programs multiply each gradient by a weight *before* the clip. If the weight depends on other records, one
record changes the weights of all the other records. Then the clipped gradients of the other records also move. This file gives the exact size of this
effect for two weights: a division by the number of tokens of the batch, and class weights from the label counts of the data set.

## The printed statement

arXiv 2411.05733, version 1, Algorithm 4 and Proposition 12 (weighted DP-SGD, replace-one adjacency). The paper is also in the proceedings of
ICML 2025. The proceedings version was not read. The proposition says that weighted DP-SGD is `(ε, δ)`-DP, because each weighted gradient is
clipped. The proof writes the sensitivity `C`; for replace-one the value is `2 C`. Algorithm 4 does not say where the weights come from.
There are three readings.

| Reading of the weights | Status of the proposition |
|---|---|
| public weights | it holds with the sensitivity `2 C` for replace-one (`sens_publicWeights`, `publicWeights_gdp`, one full-batch step) |
| weights from a DP release of the class counts | it holds, if the privacy cost of the release is added (not in Lean) |
| inverse class frequencies from the private labels, without noise | with one noise vector for each batch, calibrated to the sensitivity `2 C`, the stated guarantee fails for these weights (one full-batch step) |

The paper describes the third choice for its Algorithm 3. For Algorithm 4 it gives no formula. The text before Proposition 12 permits weights by
class prevalence, and Appendix B.2.1 names weights inverse to the class prevalence as the default of its weighted methods. The paper does not
say if the prevalence is public, released with noise, or computed from the private labels in Algorithm 4. An example with three records is
`dist_threeRecords`: the sum moves by `3 C`, not by `2 C`. So the step with *one* noise value `N(0, σ²)` for the sum is not `(2C/σ)`-GDP
(`not_logisticStep_gdp`). Here `σ` is the standard deviation; the paper writes `σ C`. The printed line adds noise to each clipped gradient. With
that noise the three records do not contradict `(2C/σ)`-GDP; a larger data set is necessary (not in Lean).
These are not the parameters of the experiments of the paper. The batch size, `δ` for all experiments, and the way that its runs computed the
weights are not known to us. This file says nothing about the privacy of these experiments.

## The results

`E` is a real normed space. The equality statements need a nontrivial `E`; dimension 1 is sufficient. The weights are `s` in the first data set
and `s'` in the second data set, and `ρ = min(s/s', s'/s)` (`weightRatio`). All statements are for the sum of *one* step before the noise.

*One old record, two weights.*
* `norm_clip_smul_sub_le`: `‖clip C (s h) - clip C (s' h)‖ ≤ C (1 - ρ)` for each raw gradient `h`.
* `norm_clip_smul_sub_eq`: equality for each `h` with `‖h‖ = C / max s s'`.
* `clip_smul_eq_of_le`: a record that is clipped in both data sets does not move.

*`n` old records with the positive weights `s_j` and `s'_j`; the gradients are free.*
* `isGreatest_add`: one record is added. The largest change is `C (1 + Σ_j (1 - ρ_j))`.
* `isGreatest_replace`: one more record is replaced. The largest change is `C (2 + Σ_j (1 - ρ_j))`.
* `norm_add_sub_le_of_eq`: if the old weights do not change (a mean per record, a public divisor), the bound is `C`.

*Division by the tokens of the batch.* There are `n` old records. All token counts are real numbers in `[ℓ, L]`, `0 < ℓ ≤ L`. The maximum
uses only the counts `ℓ` and `L`, so it is the same for natural numbers if `ℓ` and `L` are natural. The old records have `N` tokens,
and the added record has `m` tokens. The largest changes over the token counts and the gradients are:

| Rule | Weight before and after | Largest change | Equal lengths | Theorem |
|---|---|---|---|---|
| A, add | `κ/N`, `κ/(N+m)`, `κ` public | `C (1 + n L/(n ℓ + L))` | `(2 - 1/(n+1)) C` | `isGreatest_ruleA`, `ruleA_equal_lengths` |
| B, add | `n/N`, `(n+1)/(N+m)` | `C (1 + n (L-ℓ)/(n ℓ + L))` | `C` | `isGreatest_ruleB`, `ruleB_equal_lengths` |
| A or B, replace, `n + 1` records | the same factor `κ` | `C (2 + n (L-ℓ)/(n ℓ + L))` | `2 C` | `isGreatest_tokenReplace` |

For each `n`, the value of rule A is less than `C (1 + L/ℓ)` (`ruleA_lt`), and the value of rule B is at most `C L/ℓ` (`ruleB_le`).

*Class weights, two classes, one full batch of `n` records.* The label of one record `r` changes. The class of `r` has `a` records with `r`, and the
other class has `b` records. The direction of the change is free: `r` can be in the majority class or in the minority class.
* `isGreatest_l1`: inverse frequencies with the sum `1`, `a ≥ 2`, `b ≥ 1`. The largest change is `C (2 + (a-1)/(b+1) + b/a)`.
  `norm_l1Step_sub_le` is the upper bound without the conditions on `a` and `b`. For `a = 1` the bound is not attained; the exact value is
  `n C` (not in Lean).
* `norm_l1Step_sub_le_of_norm_le`: if all raw gradients have a norm of at most `C`, the change is at most `2 C (n-1)/n`. So a violation for these
  weights needs a raw gradient with a norm above `C`. This is only for the weights with the sum `1`. For the weights `n/n_c` (Appendix B.3 of
  the paper) raw norms of at most `(2/3) C` are sufficient: the three records below with the features `(2/3) C, -(4/3) C, (2/3) C` also move
  the sum by `3 C` (calculated by hand, not in Lean).
* `exists_l1_change_ge`, `exists_l1_change_gt`: for `b = 1` the change can be `C (a+3)/2` or more. So no constant bounds the change for all `n`.
* `l1Step_gdp_lower`: each valid GDP parameter of the full-batch step is at least the value of `isGreatest_l1`, divided by `σ`.
* `isGreatest_l1_join`: a record of the class `d` is added to `a ≥ 1` records of this class and `b ≥ 1` other records, `n = a + b`. The largest
  change is `C (1 + a/(n+1) + b²/(n (a+1)))`.
* `isGreatest_balanced`, `norm_balancedStep_sub_le`, `balanced_lt_four`: the balanced weights `n/n_c`. The largest change is
  `C (2 + (a-1)/a + b/(b+1))`, and this is less than `4 C`.
* `sens_clipThenWeightStep`: clip first, then multiply by the inverse frequency with the sum `1`. This has the sensitivity `2 C (n-1)/n` for one
  full batch.

*Three records, dimension 1.* Weighted logistic regression at the model `0`, the features `3C, -6C, 3C`, and the labels `0, 0, 1` or `0, 1, 1`.
The paper assumes features in a known range `[-R, R]`. The example needs `R ≥ 6 C`. If all features have a norm of at most `C`, all raw
gradients have a norm of at most `C`, and `norm_l1Step_sub_le_of_norm_le` applies.
* `logisticStep_threeRecords`, `logisticStep_threeRecords'`, `dist_threeRecords`: the sum goes from `-(3/2) C` to `(3/2) C`.
* `logisticStep_gdp_lower`, `not_logisticStep_gdp`: each valid `μ` is at least `3C/σ`, for each `σ > 0`.
* `logisticStep_approx_lower`, `not_logisticStep_approx`: each valid `δ` at `ε` is at least `deltaGauss ε (3C/σ)`. This is more than the value for the
  sensitivity `2 C`.

## The proof

Let `s ≤ s'` and `x = ‖h‖`. The two clipped vectors have the same direction. So the distance is `min(s' x, C) - min(s x, C)`. If `s' x ≤ C`, this is
`(1 - ρ) s' x ≤ (1 - ρ) C`. If `s' x > C`, then `min(s x, C) ≥ ρ C`. For the sum, use the triangle inequality. For equality, all old gradients
are multiples of one unit vector `e`. The sign of an old gradient is `+` if its weight rises and `-` if its weight falls (`signedGradient`). Then all
old records move in the direction `e`. With class weights, one class gets a larger weight and the other class gets
a smaller weight. So equal signs would give moves that partly cancel (not in Lean). For rule B the weight can rise or fall, so the proof has two cases.

## Modelling choices

| Item | Printed (Algorithm 4) | Here |
|---|---|---|
| labels | `{0, 1}` | `Bool` |
| gradient | `w_i (ŷ_i - y_i) x_i`, clipped after the weight | free raw gradients; in the example the same formula (`logisticGrad`) |
| weights | the origin is not stated | a rule `W` that computes the weights from the labels (`weightedStep`) |
| batch | sampled | the full data set, one step |
| noise | added to each clipped gradient in the printed line; the proof does not say which; one noise vector per batch is the usual form | one noise vector for the sum |
| neighbours | one entry is replaced | the same (`Grouping.record`, `RecRel.replace`); the example changes only one label |
| formula of the weights | the printed normalisation gives values above `1` | `(1/π_c)/Σ_k (1/π_k)` (`l1Weight_eq`) and `n/n_c` |

The comparison of the definitions with the paper is a reading. It is not a Lean theorem.

The token rules A and B are properties of loss code. No paper was found that prints one of them as its DP algorithm. A mean over the tokens of the
batch is the default loss of common libraries. Without a privacy claim this is not an error.

## Limits

* The lemma needs that the weight does not change the *direction* of the gradient. Batch centring, whitening, batch normalisation and in-batch
  negatives change the direction. Then only the bound `2 C` for each old record holds in general (`norm_clip_sub_clip_le_two` of the library).
* The file has no statement about sampled batches or about many steps.
* The equality examples need parallel gradients. Gradients in different directions can move the sum much less.
* *Numerical, not in Lean*: the size of the effect for the data set sizes of the paper, 20 epochs, sampled batches of 64 records, and one noise vector per
  batch. The batch size and `δ` are choices of this check, not of the paper. The check uses a normal approximation and the weights with the sum `1`.
  With parallel raw gradients of a norm of at most `2 C`, the true `δ` at a claimed `(1, 1e-5)` is at least of the order `1e-4` (lower bounds from
  approximately `6e-5` to `4e-4` in the checks). The values of `0.4` to `1.0` in the checks need parallel raw gradients with norms far above `C`.

## Rules for a practitioner

These rules are advice, not theorems.
1. Before the clip, multiply a gradient only by public numbers or by numbers of the same record.
2. Use a token mean for each record, or a public divisor.
3. Take class weights from a public prevalence, or release the class counts once with noise and add the cost.

## Earlier work

* The principle that a loss which does not split into losses of single records breaks the clip argument: KNOWN (arXiv 2303.00654; arXiv 2512.03238
  lists the dependence between examples).
* The remark that the sensitivity bounds of DP-SGD are not valid for oversampled or overweighted inputs: arXiv 1905.12101. No formula was found
  in the passage that was read.
* A paper that uses the private class counts only in a DP release of the set of class labels, and pays for this release: arXiv 2612.01358,
  version 1.
* The formula `C (1 + Σ_j (1 - ρ_j))`, the token formulas, the class-weight formulas and the example: NOT FOUND in the inspected sources. The general
  formula FOLLOWS EASILY from the triangle inequality and the lemma for one record.
* The search is not complete.
-/

open Finset
open scoped ENNReal

namespace DPLean.WeightBeforeClip

/-! ## One old record -/

/-- The ratio `ρ = min(s/s', s'/s)` of two weights, written as `min s s' / max s s'`. -/
noncomputable def weightRatio (s s' : ℝ) : ℝ := min s s' / max s s'

/-- For positive weights, `weightRatio s s'` is `min (s/s') (s'/s)`. -/
theorem weightRatio_eq_min {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') :
    weightRatio s s' = min (s / s') (s' / s) := by
  rcases le_total s s' with h | h
  · rw [weightRatio, min_eq_left h, max_eq_right h, min_eq_left]
    exact ((div_le_one hs').2 h).trans ((one_le_div hs).2 h)
  · rw [weightRatio, min_eq_right h, max_eq_left h, min_eq_right]
    exact ((div_le_one hs).2 h).trans ((one_le_div hs').2 h)

theorem weightRatio_comm (s s' : ℝ) : weightRatio s s' = weightRatio s' s := by
  rw [weightRatio, weightRatio, min_comm, max_comm]

theorem weightRatio_of_le {s s' : ℝ} (h : s ≤ s') : weightRatio s s' = s / s' := by
  rw [weightRatio, min_eq_left h, max_eq_right h]

theorem weightRatio_self {s : ℝ} (hs : 0 < s) : weightRatio s s = 1 := by
  rw [weightRatio_of_le le_rfl, div_self hs.ne']

/-- A way to bound `1 - ρ`: compare each weight with the other one. -/
private theorem one_sub_ratio_le {a b X : ℝ} (hm : 0 < max a b) (h1 : a - b ≤ X * a) (h2 : b - a ≤ X * b) :
    1 - weightRatio a b ≤ X := by
  rcases le_total a b with h | h
  · rw [max_eq_right h] at hm
    rw [weightRatio_of_le h, one_sub_div hm.ne', div_le_iff₀ hm]
    exact h2
  · rw [max_eq_left h] at hm
    rw [weightRatio_comm, weightRatio_of_le h, one_sub_div hm.ne', div_le_iff₀ hm]
    exact h1

section Lemma

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem clip_neg' (C : ℝ) (v : E) : clip C (-v) = -clip C v := by simp [clip]

/-- Clipping a nonnegative multiple of a unit vector. -/
private theorem clip_smul_unit {t C : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C) {e : E} (he : ‖e‖ = 1) :
    clip C (t • e) = min t C • e := by
  have hn : ‖t • e‖ = t := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg ht]
  rcases le_or_gt t C with h | h
  · rw [clip_of_norm_le (hn.trans_le h), min_eq_left h]
  · have h0 : 0 < t := hC.trans_lt h
    rw [clip, hn, min_eq_right ((div_le_one h0).2 h.le), min_eq_right h.le, smul_smul, div_mul_cancel₀ _ h0.ne']

/-- The two cases of the proof, for `s ≤ s'` and `x = ‖h‖`. -/
private theorem min_sub_min_le {C s s' x : ℝ} (hC : 0 ≤ C) (hs : 0 ≤ s) (h : s ≤ s') (h' : 0 < s') (hx : 0 ≤ x) :
    min (s' * x) C - min (s * x) C ≤ C * (1 - s / s') := by
  have hr0 : 0 ≤ s / s' := div_nonneg hs h'.le
  have hr1 : s / s' ≤ 1 := (div_le_one h').2 h
  have e : s * x = s / s' * (s' * x) := by field_simp
  have hy : 0 ≤ s' * x := mul_nonneg h'.le hx
  rw [e]
  generalize s / s' = q at *
  generalize s' * x = y at *
  rcases le_total y C with hyC | hyC
  · rw [min_eq_left hyC, min_eq_left (by nlinarith)]
    nlinarith
  · rw [min_eq_right hyC]
    have : q * C ≤ min (q * y) C := le_min (by nlinarith) (by nlinarith)
    linarith

/-- **One old record: the upper bound.** The raw gradient `h` is the same in the two data sets. Only its weight changes, from `s` to
`s'`. Then the clipped vector moves by at most `C (1 - ρ)`. The weights can also be zero. -/
theorem norm_clip_smul_sub_le {C : ℝ} (hC : 0 ≤ C) {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') (h : E) :
    ‖clip C (s • h) - clip C (s' • h)‖ ≤ C * (1 - weightRatio s s') := by
  wlog hle : s ≤ s' generalizing s s'
  · rw [norm_sub_rev, weightRatio_comm]
    exact this hs' hs (le_of_not_ge hle)
  rw [weightRatio_of_le hle]
  rcases hs'.eq_or_lt with h0 | h0
  · have : s = 0 := le_antisymm (hle.trans h0.symm.le) hs
    simpa [this, ← h0] using hC
  rcases eq_or_ne h 0 with rfl | hne
  · have : s / s' ≤ 1 := (div_le_one h0).2 hle
    simpa using mul_nonneg hC (sub_nonneg.2 this)
  have hx : 0 < ‖h‖ := norm_pos_iff.2 hne
  have he : ‖(‖h‖⁻¹ • h)‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx.ne']
  have hh : ∀ t : ℝ, t • h = (t * ‖h‖) • (‖h‖⁻¹ • h) := fun t => by
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hx.ne', mul_one]
  rw [hh s, hh s', clip_smul_unit (by positivity) hC he, clip_smul_unit (by positivity) hC he, ← sub_smul,
    norm_smul, he, mul_one, norm_sub_rev, Real.norm_of_nonneg
      (sub_nonneg.2 (min_le_min_right _ (mul_le_mul_of_nonneg_right hle hx.le)))]
  exact min_sub_min_le hC hs hle h0 hx.le

/-- **One old record: equality.** The bound of `norm_clip_smul_sub_le` is attained at each `h` with `‖h‖ = C / max s s'`. -/
theorem norm_clip_smul_sub_eq {C : ℝ} (hC : 0 ≤ C) {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') (hm : 0 < max s s') {h : E}
    (hh : ‖h‖ = C / max s s') :
    ‖clip C (s • h) - clip C (s' • h)‖ = C * (1 - weightRatio s s') := by
  have hle : ∀ t : ℝ, 0 ≤ t → t ≤ max s s' → ‖t • h‖ ≤ C := fun t h0 h1 => by
    rw [norm_smul, Real.norm_of_nonneg h0, hh, ← mul_div_assoc, div_le_iff₀ hm]
    nlinarith
  rw [clip_of_norm_le (hle s hs (le_max_left _ _)), clip_of_norm_le (hle s' hs' (le_max_right _ _)), ← sub_smul, norm_smul,
    hh, Real.norm_eq_abs, weightRatio]
  have e : |s - s'| = max s s' - min s s' := (max_sub_min_eq_abs' s s').symm
  rw [e]
  field_simp

/-- A record that is clipped in both data sets does not move. -/
theorem clip_smul_eq_of_le {C : ℝ} (hC : 0 < C) {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') {h : E}
    (h1 : C ≤ s * ‖h‖) (h2 : C ≤ s' * ‖h‖) : clip C (s • h) = clip C (s' • h) := by
  have hx : 0 < ‖h‖ := pos_of_mul_pos_right (hC.trans_le h1) hs.le
  have key : ∀ t : ℝ, 0 < t → C ≤ t * ‖h‖ → clip C (t • h) = (C / ‖h‖) • h := fun t ht hc => by
    have hn : ‖t • h‖ = t * ‖h‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
    rw [clip, hn, min_eq_right ((div_le_one (mul_pos ht hx)).2 hc), smul_smul]
    congr 1
    field_simp
  rw [key s hs h1, key s' hs' h2]

/-- The raw gradient of the example with equality: its norm is `C / max s s'`, and its sign follows the direction of the weight change. -/
noncomputable def signedGradient (C s s' : ℝ) (e : E) : E := ((if s ≤ s' then 1 else -1) * (C / max s s')) • e

/-- Each old record of the example moves by `C (1 - ρ)` in the same direction `e`. -/
theorem clip_signedGradient_sub {C : ℝ} (hC : 0 ≤ C) {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') (hm : 0 < max s s') {e : E}
    (he : ‖e‖ = 1) :
    clip C (s' • signedGradient C s s' e) - clip C (s • signedGradient C s s' e) = (C * (1 - weightRatio s s')) • e := by
  have hn : ‖signedGradient C s s' e‖ = C / max s s' := by
    rw [signedGradient, norm_smul, he, mul_one, norm_mul, Real.norm_of_nonneg (div_nonneg hC hm.le)]
    split_ifs <;> simp
  have hle : ∀ t : ℝ, 0 ≤ t → t ≤ max s s' → ‖t • signedGradient C s s' e‖ ≤ C := fun t h0 h1 => by
    rw [norm_smul, Real.norm_of_nonneg h0, hn, ← mul_div_assoc, div_le_iff₀ hm]
    nlinarith
  rw [clip_of_norm_le (hle s hs (le_max_left _ _)), clip_of_norm_le (hle s' hs' (le_max_right _ _)), ← sub_smul,
    signedGradient, smul_smul]
  congr 1
  rcases le_or_gt s s' with h | h
  · rw [max_eq_right h] at hm
    rw [ite_eq_left h, weightRatio_of_le h, max_eq_right h]
    field_simp
  · rw [max_eq_left h.le] at hm
    rw [ite_eq_right (not_le.2 h), weightRatio_comm, weightRatio_of_le h.le, max_eq_left h.le]
    field_simp
    ring

/-! ## The sum over the old records -/

variable {ι : Type*}

private theorem norm_sum_old_le (S : Finset ι) {C : ℝ} (hC : 0 ≤ C) {s s' : ι → ℝ} (hs : ∀ j, 0 ≤ s j) (hs' : ∀ j, 0 ≤ s' j)
    (h : ι → E) :
    ‖∑ j ∈ S, (clip C (s' j • h j) - clip C (s j • h j))‖ ≤ C * ∑ j ∈ S, (1 - weightRatio (s j) (s' j)) := by
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_sub_rev]
  exact norm_clip_smul_sub_le hC (hs j) (hs' j) (h j)

private theorem sum_old_eq (S : Finset ι) {C : ℝ} (hC : 0 ≤ C) {s s' : ι → ℝ} (hs : ∀ j, 0 ≤ s j) (hs' : ∀ j, 0 ≤ s' j)
    (hm : ∀ j ∈ S, 0 < max (s j) (s' j)) {e : E} (he : ‖e‖ = 1) :
    ∑ j ∈ S, (clip C (s' j • signedGradient C (s j) (s' j) e) - clip C (s j • signedGradient C (s j) (s' j) e)) =
      (C * ∑ j ∈ S, (1 - weightRatio (s j) (s' j))) • e := by
  rw [mul_sum, sum_smul]
  exact sum_congr rfl fun j hj => clip_signedGradient_sub hC (hs j) (hs' j) (hm j hj) he

private theorem norm_smul_unit {t : ℝ} (ht : 0 ≤ t) {e : E} (he : ‖e‖ = 1) : ‖t • e‖ = t := by
  rw [norm_smul, he, mul_one, Real.norm_of_nonneg ht]

private theorem one_sub_ratio_nonneg {s s' : ℝ} (hs : 0 ≤ s) : 0 ≤ 1 - weightRatio s s' :=
  sub_nonneg.2 (div_le_one_of_le₀ min_le_max (hs.trans (le_max_left _ _)))

variable [Fintype ι]

/-- The clipped sum over the old records. The raw gradient `h j` is multiplied by the weight `s j` before the clip. -/
noncomputable def oldSum (C : ℝ) (s : ι → ℝ) (h : ι → E) : E := ∑ j, clip C (s j • h j)

private theorem oldSum_sub (C : ℝ) (s s' : ι → ℝ) (h : ι → E) :
    oldSum C s' h - oldSum C s h = ∑ j, (clip C (s' j • h j) - clip C (s j • h j)) := by
  rw [oldSum, oldSum, sum_sub_distrib]

/-- **One record is added: the upper bound.** The vector `u` is the weighted gradient of the added record. -/
theorem norm_add_sub_le {C : ℝ} (hC : 0 ≤ C) {s s' : ι → ℝ} (hs : ∀ j, 0 ≤ s j) (hs' : ∀ j, 0 ≤ s' j) (h : ι → E) (u : E) :
    ‖(oldSum C s' h + clip C u) - oldSum C s h‖ ≤ C * (1 + ∑ j, (1 - weightRatio (s j) (s' j))) := by
  rw [add_sub_right_comm, oldSum_sub]
  have h1 := norm_sum_old_le univ hC hs hs' h
  have h2 := norm_add_le (∑ j, (clip C (s' j • h j) - clip C (s j • h j))) (clip C u)
  have h3 := norm_clip_le hC u
  linarith

/-- **One record is replaced: the upper bound.** -/
theorem norm_replace_sub_le {C : ℝ} (hC : 0 ≤ C) {s s' : ι → ℝ} (hs : ∀ j, 0 ≤ s j) (hs' : ∀ j, 0 ≤ s' j) (h : ι → E)
    (u u' : E) :
    ‖(oldSum C s' h + clip C u') - (oldSum C s h + clip C u)‖ ≤ C * (2 + ∑ j, (1 - weightRatio (s j) (s' j))) := by
  rw [add_sub_add_comm, oldSum_sub]
  have h1 := norm_sum_old_le univ hC hs hs' h
  have h2 := norm_add_le (∑ j, (clip C (s' j • h j) - clip C (s j • h j))) (clip C u' - clip C u)
  have h3 := norm_clip_sub_clip_le_two hC u' u
  linarith

/-- **One record is added: the exact value.** The largest change of the clipped sum over all gradients is `C (1 + Σ_j (1 - ρ_j))`. -/
theorem isGreatest_add [Nontrivial E] {C : ℝ} (hC : 0 ≤ C) {s s' : ι → ℝ} (hs : ∀ j, 0 < s j) (hs' : ∀ j, 0 < s' j) :
    IsGreatest (Set.range fun p : (ι → E) × E => ‖(oldSum C s' p.1 + clip C p.2) - oldSum C s p.1‖)
      (C * (1 + ∑ j, (1 - weightRatio (s j) (s' j)))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    refine ⟨(fun j => signedGradient C (s j) (s' j) e, C • e), ?_⟩
    have h0 : 0 ≤ ∑ j, (1 - weightRatio (s j) (s' j)) := sum_nonneg fun j _ => one_sub_ratio_nonneg (hs j).le
    dsimp only
    rw [add_sub_right_comm, oldSum_sub, sum_old_eq univ hC (fun j => (hs j).le) (fun j => (hs' j).le)
      (fun j _ => lt_max_of_lt_left (hs j)) he, clip_smul_unit hC hC he, min_self, ← add_smul,
      norm_smul_unit (by positivity) he]
    ring
  · rintro _ ⟨p, rfl⟩
    exact norm_add_sub_le hC (fun j => (hs j).le) (fun j => (hs' j).le) p.1 p.2

/-- **One record is replaced: the exact value.** The largest change over all gradients is `C (2 + Σ_j (1 - ρ_j))`. -/
theorem isGreatest_replace [Nontrivial E] {C : ℝ} (hC : 0 ≤ C) {s s' : ι → ℝ} (hs : ∀ j, 0 < s j) (hs' : ∀ j, 0 < s' j) :
    IsGreatest (Set.range fun p : (ι → E) × E × E =>
        ‖(oldSum C s' p.1 + clip C p.2.2) - (oldSum C s p.1 + clip C p.2.1)‖)
      (C * (2 + ∑ j, (1 - weightRatio (s j) (s' j)))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    refine ⟨(fun j => signedGradient C (s j) (s' j) e, -(C • e), C • e), ?_⟩
    have h0 : 0 ≤ ∑ j, (1 - weightRatio (s j) (s' j)) := sum_nonneg fun j _ => one_sub_ratio_nonneg (hs j).le
    dsimp only
    rw [add_sub_add_comm, oldSum_sub, sum_old_eq univ hC (fun j => (hs j).le) (fun j => (hs' j).le)
      (fun j _ => lt_max_of_lt_left (hs j)) he, clip_neg', clip_smul_unit hC hC he, min_self, sub_neg_eq_add, ← add_smul,
      ← add_smul, norm_smul_unit (by positivity) he]
    ring
  · rintro _ ⟨p, rfl⟩
    exact norm_replace_sub_le hC (fun j => (hs j).le) (fun j => (hs' j).le) p.1 p.2.1 p.2.2

/-- **Equal weights.** If the added record does not change the weights of the old records (a mean per record, a public divisor), then
the clipped sum moves by at most `C`. -/
theorem norm_add_sub_le_of_eq {C : ℝ} (hC : 0 ≤ C) (s : ι → ℝ) (h : ι → E) (u : E) :
    ‖(oldSum C s h + clip C u) - oldSum C s h‖ ≤ C := by
  rw [add_sub_cancel_left]
  exact norm_clip_le hC u

/-! ## The loss is divided by the number of tokens of the batch -/

/-- The weight of each record of a batch: a factor `κ`, divided by the number of tokens of the batch. Here `t` has the token counts of the
old records, and `extra` is the number of tokens of the one record that is not old (`0` if this record is absent). -/
noncomputable def tokenWeight (κ : ℝ) (t : ι → ℝ) (extra : ℝ) : ℝ := κ / (∑ j, t j + extra)

private theorem card_mul_le {ℓ : ℝ} {t : ι → ℝ} (ht : ∀ j, ℓ ≤ t j) : (Fintype.card ι : ℝ) * ℓ ≤ ∑ j, t j := by
  simpa using card_nsmul_le_sum univ t ℓ fun j _ => ht j

private theorem le_card_mul {L : ℝ} {t : ι → ℝ} (ht : ∀ j, t j ≤ L) : ∑ j, t j ≤ (Fintype.card ι : ℝ) * L := by
  simpa using sum_le_card_nsmul univ t L fun j _ => ht j

private theorem token_sum_pos {ℓ : ℝ} (hℓ : 0 < ℓ) {t : ι → ℝ} (ht : ∀ j, ℓ ≤ t j) (j : ι) : 0 < ∑ j, t j :=
  sum_pos (fun j _ => hℓ.trans_le (ht j)) ⟨j, mem_univ j⟩

/-- Rule A, one old record: `1 - ρ ≤ L / (n ℓ + L)`. -/
private theorem ruleA_ratio {ℓ L κ m : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ) {t : ι → ℝ} (ht : ∀ j, ℓ ≤ t j) (hm : 0 < m)
    (hmL : m ≤ L) (j : ι) :
    1 - weightRatio (tokenWeight κ t 0) (tokenWeight κ t m) ≤ L / (Fintype.card ι * ℓ + L) := by
  have hN := token_sum_pos hℓ ht j
  have hn := card_mul_le ht
  have hn0 : 0 ≤ (Fintype.card ι : ℝ) * ℓ := by positivity
  rw [tokenWeight, tokenWeight, add_zero, weightRatio_comm, weightRatio_of_le (by gcongr; linarith)]
  generalize ∑ j, t j = N at *
  generalize (Fintype.card ι : ℝ) * ℓ = q at *
  have e : 1 - κ / (N + m) / (κ / N) = m / (N + m) := by
    have : N + m ≠ 0 := by positivity
    field_simp
    ring
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Rule B, one old record: `1 - ρ ≤ (L - ℓ) / (n ℓ + L)`. The weight can fall or rise; the proof has these two cases. -/
private theorem ruleB_ratio {ℓ L m : ℝ} (hℓ : 0 < ℓ) {t : ι → ℝ} (ht : ∀ j, ℓ ≤ t j) (ht' : ∀ j, t j ≤ L) (hm : ℓ ≤ m)
    (hmL : m ≤ L) (j : ι) :
    1 - weightRatio (tokenWeight (Fintype.card ι) t 0) (tokenWeight (Fintype.card ι + 1) t m) ≤
      (L - ℓ) / (Fintype.card ι * ℓ + L) := by
  have hN := token_sum_pos hℓ ht j
  have h1 := card_mul_le ht
  have h2 := le_card_mul ht'
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨j⟩
  rw [tokenWeight, tokenWeight, add_zero]
  generalize ∑ j, t j = N at *
  generalize (Fintype.card ι : ℝ) = n at *
  have hL : 0 < L := by linarith
  have hm0 : 0 < m := by linarith
  have hn0 : 0 < n := by linarith
  have hNm : 0 < N + m := by linarith
  have hq : 0 < n * ℓ + L := by positivity
  have hX : 1 - (L - ℓ) / (n * ℓ + L) = (n + 1) * ℓ / (n * ℓ + L) := by field_simp; ring
  refine one_sub_ratio_le (lt_max_of_lt_left (by positivity)) ?_ ?_
  · -- the weight falls
    suffices h : (n + 1) * ℓ / (n * ℓ + L) * (n / N) ≤ (n + 1) / (N + m) by rw [← hX] at h; linarith
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hNm]
    have h3 : n * ℓ * m ≤ N * L := mul_le_mul h1 hmL hm0.le hN.le
    nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ n + 1)]
  · -- the weight rises
    suffices h : (n + 1) * ℓ / (n * ℓ + L) * ((n + 1) / (N + m)) ≤ n / N by rw [← hX] at h; linarith
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hN]
    have h3 : n * (N + ℓ) * (n * ℓ + L) ≤ n * ((n * ℓ + L) * (N + m)) := by
      have : 0 ≤ n * (n * ℓ + L) * (m - ℓ) := by have := sub_nonneg.2 hm; positivity
      linarith
    have h4 : 0 ≤ ℓ * (n * L - N) := mul_nonneg hℓ.le (by linarith)
    have h5 : 0 ≤ N * (n * L - N) := mul_nonneg hN.le (by linarith)
    nlinarith [sq_nonneg (N - n * ℓ)]

/-- Replacement with a fixed number of records, one old record: `1 - ρ ≤ (L - ℓ) / (n ℓ + L)`. -/
private theorem replace_ratio {ℓ L κ m m' : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ) {t : ι → ℝ} (ht : ∀ j, ℓ ≤ t j) (hm : ℓ ≤ m)
    (hmL : m ≤ L) (hm' : ℓ ≤ m') (hmL' : m' ≤ L) (j : ι) :
    1 - weightRatio (tokenWeight κ t m) (tokenWeight κ t m') ≤ (L - ℓ) / (Fintype.card ι * ℓ + L) := by
  wlog hle : m ≤ m' generalizing m m'
  · rw [weightRatio_comm]
    exact this hm' hmL' hm hmL (le_of_not_ge hle)
  have hN := token_sum_pos hℓ ht j
  have hn := card_mul_le ht
  have hn0 : 0 ≤ (Fintype.card ι : ℝ) * ℓ := by positivity
  have hm0 : 0 < m := by linarith
  have hm0' : 0 < m' := by linarith
  rw [tokenWeight, tokenWeight, weightRatio_comm, weightRatio_of_le (by gcongr)]
  generalize ∑ j, t j = N at *
  generalize (Fintype.card ι : ℝ) * ℓ = q at *
  have e : 1 - κ / (N + m') / (κ / (N + m)) = (m' - m) / (N + m') := by
    have : N + m ≠ 0 := by positivity
    have : N + m' ≠ 0 := by positivity
    field_simp
    ring
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  have a1 : (m' - m) * (q + L) ≤ (m' - ℓ) * (q + L) := by gcongr; linarith
  have a2 : (L - ℓ) * (q + m') ≤ (L - ℓ) * (N + m') := by gcongr; linarith
  have a3 : (m' - ℓ) * (q + L) ≤ (L - ℓ) * (q + m') := by nlinarith
  linarith

private theorem sum_ratio_le {s s' : ℝ} {X : ℝ} (h : ι → 1 - weightRatio s s' ≤ X) :
    ∑ _j : ι, (1 - weightRatio s s') ≤ Fintype.card ι * X := by
  simpa using sum_le_card_nsmul univ _ X fun j _ => h j

/-- The possible changes of the clipped sum if one record with `m` tokens is added to `n = card ι` records. All token counts are in
`[ℓ, L]`. The factor is `κ` before and `κ'` after the addition. Rule A is `κ' = κ`. Rule B is `κ = n` and `κ' = n + 1`. The vector `u`
is the raw gradient of the added record. -/
def tokenAddMoves (ι E : Type*) [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] (C κ κ' ℓ L : ℝ) : Set ℝ :=
  {v | ∃ (t : ι → ℝ) (m : ℝ) (h : ι → E) (u : E), (∀ j, ℓ ≤ t j ∧ t j ≤ L) ∧ ℓ ≤ m ∧ m ≤ L ∧
    v = ‖(oldSum C (fun _ => tokenWeight κ' t m) h + clip C (tokenWeight κ' t m • u)) - oldSum C (fun _ => tokenWeight κ t 0) h‖}

/-- The possible changes of the clipped sum if one record with `m` tokens is replaced by a record with `m'` tokens. There are `n = card ι`
other records, so the batch has the fixed size `n + 1`. All token counts are in `[ℓ, L]`. -/
def tokenReplaceMoves (ι E : Type*) [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] (C κ ℓ L : ℝ) : Set ℝ :=
  {v | ∃ (t : ι → ℝ) (m m' : ℝ) (h : ι → E) (u u' : E), (∀ j, ℓ ≤ t j ∧ t j ≤ L) ∧ (ℓ ≤ m ∧ m ≤ L) ∧ (ℓ ≤ m' ∧ m' ≤ L) ∧
    v = ‖(oldSum C (fun _ => tokenWeight κ t m') h + clip C (tokenWeight κ t m' • u')) -
      (oldSum C (fun _ => tokenWeight κ t m) h + clip C (tokenWeight κ t m • u))‖}

private theorem tokenWeight_nonneg {κ ℓ m : ℝ} (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) {t : ι → ℝ} (ht : ∀ j, ℓ ≤ t j) (hm : 0 ≤ m) :
    0 ≤ tokenWeight κ t m :=
  div_nonneg hκ (add_nonneg (sum_nonneg fun j _ => hℓ.le.trans (ht j)) hm)

private theorem tokenWeight_const (κ ℓ m : ℝ) : tokenWeight κ (fun _ : ι => ℓ) m = κ / (Fintype.card ι * ℓ + m) := by
  simp [tokenWeight]

private theorem isGreatest_tokenAdd [Nontrivial E] {C κ κ' ℓ L X : ℝ} (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hκι : ι → 0 < κ) (hκ' : 0 < κ')
    (hℓ : 0 < ℓ) (hL : ℓ ≤ L)
    (hup : ∀ (t : ι → ℝ) (m : ℝ), (∀ j, ℓ ≤ t j ∧ t j ≤ L) → ℓ ≤ m → m ≤ L → ι →
      1 - weightRatio (tokenWeight κ t 0) (tokenWeight κ' t m) ≤ X)
    (heq : ι → 1 - weightRatio (tokenWeight κ (fun _ : ι => ℓ) 0) (tokenWeight κ' (fun _ : ι => ℓ) L) = X) :
    IsGreatest (tokenAddMoves ι E C κ κ' ℓ L) (C * (1 + Fintype.card ι * X)) := by
  have hL0 : 0 < L := hℓ.trans_le hL
  refine ⟨?_, ?_⟩
  · have hw' : 0 < tokenWeight κ' (fun _ : ι => ℓ) L := by rw [tokenWeight_const]; positivity
    obtain ⟨⟨h, u⟩, hhu⟩ := (isGreatest_add (E := E) (ι := ι) hC (s := fun _ => tokenWeight κ (fun _ : ι => ℓ) 0)
      (s' := fun _ => tokenWeight κ' (fun _ : ι => ℓ) L) (fun j => by
        have := hκι j
        have : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos_iff.2 ⟨j⟩
        rw [tokenWeight_const, add_zero]; positivity) fun _ => hw').1
    refine ⟨fun _ => ℓ, L, h, (tokenWeight κ' (fun _ : ι => ℓ) L)⁻¹ • u, fun _ => ⟨le_rfl, hL⟩, hL, le_rfl, ?_⟩
    dsimp only at hhu
    rw [smul_smul, mul_inv_cancel₀ hw'.ne', one_smul, hhu, sum_congr rfl fun j _ => heq j]
    simp
  · rintro _ ⟨t, m, h, u, ht, hm, hmL, rfl⟩
    refine (norm_add_sub_le hC (fun _ => tokenWeight_nonneg hκ hℓ (fun j => (ht j).1) le_rfl)
      (fun _ => tokenWeight_nonneg hκ'.le hℓ (fun j => (ht j).1) (hℓ.le.trans hm)) h _).trans ?_
    have := sum_ratio_le (ι := ι) fun j => hup t m ht hm hmL j
    gcongr

/-- **Rule A, one record is added: the exact value.** The weight is `κ / N` before and `κ / (N + m)` after the addition, for a public
constant `κ`. There are `n = card ι` old records, and each token count is in `[ℓ, L]`. Then the largest change of the clipped sum is
`C (1 + n L / (n ℓ + L))`. The example has `ℓ` tokens in each old record and `L` tokens in the added record. -/
theorem isGreatest_ruleA [Nontrivial E] {C κ ℓ L : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ) (hℓ : 0 < ℓ) (hL : ℓ ≤ L) :
    IsGreatest (tokenAddMoves ι E C κ κ ℓ L) (C * (1 + Fintype.card ι * L / (Fintype.card ι * ℓ + L))) := by
  have hL0 : 0 < L := hℓ.trans_le hL
  rw [mul_div_assoc]
  refine isGreatest_tokenAdd hC hκ.le (fun _ => hκ) hκ hℓ hL
    (fun t m ht hm hmL j => ruleA_ratio hℓ hκ (fun j => (ht j).1) (hℓ.trans_le hm) hmL j) fun j => ?_
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos_iff.2 ⟨j⟩
  rw [tokenWeight_const, tokenWeight_const, add_zero, weightRatio_comm, weightRatio_of_le (by gcongr; linarith)]
  field_simp
  ring

/-- **Rule B, one record is added: the exact value.** The weight is `n / N` before and `(n + 1) / (N + m)` after the addition, where
`n = card ι` is the number of old records. The largest change of the clipped sum is `C (1 + n (L - ℓ) / (n ℓ + L))`. -/
theorem isGreatest_ruleB [Nontrivial E] {C ℓ L : ℝ} (hC : 0 ≤ C) (hℓ : 0 < ℓ) (hL : ℓ ≤ L) :
    IsGreatest (tokenAddMoves ι E C (Fintype.card ι) (Fintype.card ι + 1) ℓ L)
      (C * (1 + Fintype.card ι * (L - ℓ) / (Fintype.card ι * ℓ + L))) := by
  have hL0 : 0 < L := hℓ.trans_le hL
  rw [mul_div_assoc]
  refine isGreatest_tokenAdd hC (Nat.cast_nonneg _) (fun j => by exact_mod_cast Fintype.card_pos_iff.2 ⟨j⟩) (by positivity) hℓ hL
    (fun t m ht hm hmL j => ruleB_ratio hℓ (fun j => (ht j).1) (fun j => (ht j).2) hm hmL j) fun j => ?_
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos_iff.2 ⟨j⟩
  have hle : ((Fintype.card ι : ℝ) + 1) / (Fintype.card ι * ℓ + L) ≤ Fintype.card ι / (Fintype.card ι * ℓ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [tokenWeight_const, tokenWeight_const, add_zero, weightRatio_comm, weightRatio_of_le hle]
  field_simp
  ring

/-- **One record is replaced, the batch size is fixed: the exact value.** The batch has `B = n + 1` records, `n = card ι`. The factor `κ`
is the same in the two data sets, so the statement is for rule A and for rule B. The largest change of the clipped sum is
`C (2 + n (L - ℓ) / (n ℓ + L))`. -/
theorem isGreatest_tokenReplace [Nontrivial E] {C κ ℓ L : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ) (hℓ : 0 < ℓ) (hL : ℓ ≤ L) :
    IsGreatest (tokenReplaceMoves ι E C κ ℓ L) (C * (2 + Fintype.card ι * (L - ℓ) / (Fintype.card ι * ℓ + L))) := by
  have hL0 : 0 < L := hℓ.trans_le hL
  refine ⟨?_, ?_⟩
  · have hw : 0 < tokenWeight κ (fun _ : ι => ℓ) ℓ := by rw [tokenWeight_const]; positivity
    have hw' : 0 < tokenWeight κ (fun _ : ι => ℓ) L := by rw [tokenWeight_const]; positivity
    obtain ⟨⟨h, u, u'⟩, hhu⟩ := (isGreatest_replace (E := E) (ι := ι) hC (s := fun _ => tokenWeight κ (fun _ : ι => ℓ) ℓ)
      (s' := fun _ => tokenWeight κ (fun _ : ι => ℓ) L) (fun _ => hw) fun _ => hw').1
    refine ⟨fun _ => ℓ, ℓ, L, h, (tokenWeight κ (fun _ : ι => ℓ) ℓ)⁻¹ • u, (tokenWeight κ (fun _ : ι => ℓ) L)⁻¹ • u',
      fun _ => ⟨le_rfl, hL⟩, ⟨le_rfl, hL⟩, ⟨hL, le_rfl⟩, ?_⟩
    dsimp only at hhu
    rw [smul_smul, smul_smul, mul_inv_cancel₀ hw'.ne', mul_inv_cancel₀ hw.ne', one_smul, one_smul, hhu]
    have hle : tokenWeight κ (fun _ : ι => ℓ) L ≤ tokenWeight κ (fun _ : ι => ℓ) ℓ := by
      rw [tokenWeight_const, tokenWeight_const]; gcongr
    rw [weightRatio_comm, weightRatio_of_le hle, tokenWeight_const, tokenWeight_const]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    field_simp
    ring
  · rintro _ ⟨t, m, m', h, u, u', ht, ⟨hm, hmL⟩, ⟨hm', hmL'⟩, rfl⟩
    refine (norm_replace_sub_le hC (fun _ => tokenWeight_nonneg hκ.le hℓ (fun j => (ht j).1) (hℓ.le.trans hm))
      (fun _ => tokenWeight_nonneg hκ.le hℓ (fun j => (ht j).1) (hℓ.le.trans hm')) h _ _).trans ?_
    have := sum_ratio_le (ι := ι) fun j => replace_ratio hℓ hκ (fun j => (ht j).1) hm hmL hm' hmL' j
    rw [mul_div_assoc]
    gcongr

end Lemma

/-! ### Values of the token formulas -/

/-- Rule A for equal lengths: the value is `(2 - 1/(n+1)) C`. -/
theorem ruleA_equal_lengths (C : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ) :
    C * (1 + n * ℓ / (n * ℓ + ℓ)) = (2 - 1 / (n + 1)) * C := by
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Rule B for equal lengths: the value is `C`. -/
theorem ruleB_equal_lengths (C ℓ : ℝ) (n : ℕ) : C * (1 + n * (ℓ - ℓ) / (n * ℓ + ℓ)) = C := by simp

/-- For each number `n` of old records the value of rule A is less than `C (1 + L/ℓ)`. -/
theorem ruleA_lt {C ℓ L : ℝ} (hC : 0 < C) (hℓ : 0 < ℓ) (hL : 0 < L) (n : ℕ) :
    C * (1 + n * L / (n * ℓ + L)) < C * (1 + L / ℓ) := by
  have : (n : ℝ) * L / (n * ℓ + L) < L / ℓ := by
    rw [div_lt_div_iff₀ (by positivity) hℓ]
    nlinarith [mul_pos hL hL]
  gcongr

/-- For each number `n` of old records the value of rule B is at most `C L/ℓ`. -/
theorem ruleB_le {C ℓ L : ℝ} (hC : 0 ≤ C) (hℓ : 0 < ℓ) (hL : ℓ ≤ L) (n : ℕ) :
    C * (1 + n * (L - ℓ) / (n * ℓ + L)) ≤ C * (L / ℓ) := by
  have hL0 : 0 < L := hℓ.trans_le hL
  have : (n : ℝ) * (L - ℓ) / (n * ℓ + L) ≤ (L - ℓ) / ℓ := by
    rw [div_le_div_iff₀ (by positivity) hℓ]
    nlinarith [mul_nonneg (sub_nonneg.2 hL) hL0.le]
  have e : L / ℓ = 1 + (L - ℓ) / ℓ := by field_simp; ring
  rw [e]
  gcongr

/-! ## Class weights -/

section ClassWeights

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The number of records with the label `c`, as a real number. -/
noncomputable def labelCount (y : ι → Bool) (c : Bool) : ℝ := (#{i | y i = c} : ℕ)

/-- The inverse class frequencies, normalised to the sum `1`, for two classes. The weight of the class `c` is the fraction of the records
of the *other* class (`l1Weight_eq`). -/
noncomputable def l1Weight (y : ι → Bool) (c : Bool) : ℝ := labelCount y (!c) / Fintype.card ι

/-- The balanced class weights `n / n_c`. -/
noncomputable def balancedWeight (y : ι → Bool) (c : Bool) : ℝ := Fintype.card ι / labelCount y c

/-- The sum of one full-batch step before the noise. A record is a pair of a label and a raw gradient. The rule `W` computes the weight of
each class from the labels of the data set. The weight multiplies the raw gradient *before* the clip. For a public weight, `W` ignores the
labels. -/
noncomputable def weightedStep (C : ℝ) (W : (ι → Bool) → Bool → ℝ) (D : ι → Bool × E) : E :=
  ∑ i, clip C (W (fun k => (D k).1) (D i).1 • (D i).2)

/-! ### Counting labels -/

private theorem labelCount_eq_sum (y : ι → Bool) (c : Bool) : labelCount y c = ∑ i, if y i = c then (1 : ℝ) else 0 := by
  rw [labelCount, sum_boole]

private theorem labelCount_nonneg (y : ι → Bool) (c : Bool) : 0 ≤ labelCount y c := Nat.cast_nonneg _

private theorem sum_label (y : ι → Bool) (f : Bool → ℝ) (c : Bool) :
    ∑ i, f (y i) = labelCount y c * f c + labelCount y (!c) * f (!c) := by
  rw [labelCount_eq_sum, labelCount_eq_sum, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases y i <;> cases c <;> simp

/-- The two class counts have the sum `n`. -/
theorem labelCount_add (y : ι → Bool) (c : Bool) : labelCount y c + labelCount y (!c) = Fintype.card ι := by
  have := sum_label y (fun _ => 1) c
  simp only [mul_one] at this
  rw [← this]
  simp

/-- `l1Weight` is the inverse frequency `1/π_c`, divided by the sum of the two inverse frequencies, where `π_c = n_c / n`. -/
theorem l1Weight_eq {y : ι → Bool} {c : Bool} (h : 0 < labelCount y c) (h' : 0 < labelCount y (!c)) :
    l1Weight y c = (1 / (labelCount y c / Fintype.card ι)) /
      (1 / (labelCount y c / Fintype.card ι) + 1 / (labelCount y (!c) / Fintype.card ι)) := by
  rw [l1Weight, ← labelCount_add y c]
  have : labelCount y c + labelCount y (!c) ≠ 0 := by positivity
  field_simp
  ring

private theorem l1Weight_nonneg (y : ι → Bool) (c : Bool) : 0 ≤ l1Weight y c :=
  div_nonneg (labelCount_nonneg _ _) (Nat.cast_nonneg _)

private theorem l1Weight_le_one (y : ι → Bool) (c : Bool) : l1Weight y c ≤ 1 :=
  div_le_one_of_le₀ (by linarith [labelCount_add y c, labelCount_nonneg y c]) (Nat.cast_nonneg _)

private theorem balancedWeight_nonneg (y : ι → Bool) (c : Bool) : 0 ≤ balancedWeight y c :=
  div_nonneg (Nat.cast_nonneg _) (labelCount_nonneg _ _)

variable [DecidableEq ι]

private theorem sum_label_erase (y : ι → Bool) (r : ι) (f : Bool → ℝ) :
    ∑ i ∈ univ.erase r, f (y i) = (labelCount y (y r) - 1) * f (y r) + labelCount y (!(y r)) * f (!(y r)) := by
  have h1 := sum_label y f (y r)
  rw [← add_sum_erase univ _ (mem_univ r)] at h1
  linarith

omit [DecidableEq ι] in
private theorem one_le_labelCount (y : ι → Bool) (r : ι) : 1 ≤ labelCount y (y r) := by
  have : 0 < #{i | y i = y r} := card_pos.2 ⟨r, by simp⟩
  rw [labelCount]
  exact_mod_cast this

/-- The label of one record changes: the old class loses one record. -/
theorem labelCount_update_self (y : ι → Bool) (r : ι) :
    labelCount (Function.update y r (!(y r))) (y r) = labelCount y (y r) - 1 := by
  rw [labelCount_eq_sum, labelCount_eq_sum, ← add_sum_erase univ _ (mem_univ r),
    ← add_sum_erase univ (fun i => if y i = y r then (1 : ℝ) else 0) (mem_univ r),
    sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]]
  simp

/-- The label of one record changes: the other class gains one record. -/
theorem labelCount_update_not (y : ι → Bool) (r : ι) :
    labelCount (Function.update y r (!(y r))) (!(y r)) = labelCount y (!(y r)) + 1 := by
  have h1 := labelCount_add (Function.update y r (!(y r))) (y r)
  have h2 := labelCount_add y (y r)
  rw [labelCount_update_self] at h1
  linarith

/-! ### One record is replaced, for each weight rule -/

private theorem labels_eq_update {κ F : Type*} [DecidableEq κ] {D D' : κ → Bool × F} {r : κ} (h : ∀ i, i ≠ r → D' i = D i) :
    (fun k => (D' k).1) = Function.update (fun k => (D k).1) r (D' r).1 := by
  funext k
  rcases eq_or_ne k r with rfl | hk
  · simp
  · simp [Function.update_of_ne hk, h k hk]

private theorem weightedStep_sub (C : ℝ) (W : (ι → Bool) → Bool → ℝ) {D D' : ι → Bool × E} {r : ι}
    (h : ∀ i, i ≠ r → D' i = D i) :
    weightedStep C W D' - weightedStep C W D =
      (clip C (W (fun k => (D' k).1) (D' r).1 • (D' r).2) - clip C (W (fun k => (D k).1) (D r).1 • (D r).2)) +
      ∑ i ∈ univ.erase r, (clip C (W (fun k => (D' k).1) (D i).1 • (D i).2) -
        clip C (W (fun k => (D k).1) (D i).1 • (D i).2)) := by
  rw [weightedStep, weightedStep, ← sum_sub_distrib, ← add_sum_erase univ _ (mem_univ r)]
  congr 1
  exact sum_congr rfl fun i hi => by rw [h i (ne_of_mem_erase hi)]

/-- **Each weight rule: the upper bound.** One record `r` is replaced. The other records change only their weights. -/
theorem norm_weightedStep_sub_le {C : ℝ} (hC : 0 ≤ C) {W : (ι → Bool) → Bool → ℝ} (hW : ∀ y c, 0 ≤ W y c)
    {D D' : ι → Bool × E} {r : ι} (h : ∀ i, i ≠ r → D' i = D i) :
    ‖weightedStep C W D' - weightedStep C W D‖ ≤ C * (2 + ∑ i ∈ univ.erase r,
      (1 - weightRatio (W (fun k => (D k).1) (D i).1) (W (fun k => (D' k).1) (D i).1))) := by
  rw [weightedStep_sub C W h]
  refine (norm_add_le _ _).trans ?_
  have h1 := norm_clip_sub_clip_le_two hC (W (fun k => (D' k).1) (D' r).1 • (D' r).2) (W (fun k => (D k).1) (D r).1 • (D r).2)
  have h2 := norm_sum_old_le (univ.erase r) hC (fun i => hW (fun k => (D k).1) (D i).1)
    (fun i => hW (fun k => (D' k).1) (D i).1) fun i => (D i).2
  linarith

/-- The possible changes of the step if the label of the record `r` changes from `y r` to the other class. The labels `y` are fixed.
All raw gradients are free, also the two raw gradients of the record `r`. -/
def labelChangeMoves (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (C : ℝ) (W : (ι → Bool) → Bool → ℝ) (y : ι → Bool)
    (r : ι) : Set ℝ :=
  {v | ∃ D D' : ι → Bool × E, (∀ i, (D i).1 = y i) ∧ (D' r).1 = !(y r) ∧ (∀ i, i ≠ r → D' i = D i) ∧
    v = ‖weightedStep C W D' - weightedStep C W D‖}

/-- **Each weight rule: the exact value for one changed label.** The weights that occur must be positive. -/
theorem isGreatest_labelChange [Nontrivial E] {C : ℝ} (hC : 0 ≤ C) {W : (ι → Bool) → Bool → ℝ} (hW : ∀ y c, 0 ≤ W y c)
    {y : ι → Bool} {r : ι} (hr : 0 < W y (y r)) (hr' : 0 < W (Function.update y r (!(y r))) (!(y r)))
    (hm : ∀ i, i ≠ r → 0 < max (W y (y i)) (W (Function.update y r (!(y r))) (y i))) :
    IsGreatest (labelChangeMoves E C W y r)
      (C * (2 + ∑ i ∈ univ.erase r, (1 - weightRatio (W y (y i)) (W (Function.update y r (!(y r))) (y i))))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    set y' := Function.update y r (!(y r)) with hy'
    let D : ι → Bool × E := fun i => (y i, if i = r then (W y (y r))⁻¹ • -(C • e) else signedGradient C (W y (y i)) (W y' (y i)) e)
    let D' : ι → Bool × E := Function.update D r (!(y r), (W y' (!(y r)))⁻¹ • (C • e))
    have hD : ∀ i, i ≠ r → D' i = D i := fun i hi => Function.update_of_ne hi _ _
    have hDr : D' r = (!(y r), (W y' (!(y r)))⁻¹ • (C • e)) := Function.update_self _ _ _
    refine ⟨D, D', fun _ => rfl, by rw [hDr], hD, ?_⟩
    have hl : (fun k => (D' k).1) = y' := by rw [labels_eq_update hD, hDr]
    have h0 : 0 ≤ ∑ i ∈ univ.erase r, (1 - weightRatio (W y (y i)) (W y' (y i))) :=
      sum_nonneg fun i _ => one_sub_ratio_nonneg (hW _ _)
    have hsum : ∑ i ∈ univ.erase r, (clip C (W y' (D i).1 • (D i).2) - clip C (W y (D i).1 • (D i).2)) =
        (C * ∑ i ∈ univ.erase r, (1 - weightRatio (W y (y i)) (W y' (y i)))) • e := by
      rw [← sum_old_eq (univ.erase r) hC (fun i => hW y (y i)) (fun i => hW y' (y i)) (fun i hi => hm i (ne_of_mem_erase hi)) he]
      exact sum_congr rfl fun i hi => by simp [D, ne_of_mem_erase hi]
    have hDr' : D r = (y r, (W y (y r))⁻¹ • -(C • e)) := by simp [D]
    rw [weightedStep_sub C W hD, hl, show (fun k => (D k).1) = y from rfl, hsum, hDr, hDr']
    dsimp only
    rw [smul_inv_smul₀ hr.ne', smul_inv_smul₀ hr'.ne', clip_neg',
      clip_smul_unit hC hC he, min_self, sub_neg_eq_add, ← add_smul, ← add_smul, norm_smul_unit (by positivity) he]
    ring
  · rintro _ ⟨D, D', hy, hr, hD, rfl⟩
    have h1 : (fun k => (D k).1) = y := funext hy
    have h2 : (fun k => (D' k).1) = Function.update y r (!(y r)) := by rw [labels_eq_update hD, h1, hr]
    refine (norm_weightedStep_sub_le hC hW hD).trans (le_of_eq ?_)
    rw [h1, h2]
    simp only [hy]

/-! ### Normalised inverse frequencies -/

private theorem l1_sum (y : ι → Bool) (r : ι) :
    ∑ i ∈ univ.erase r, (1 - weightRatio (l1Weight y (y i)) (l1Weight (Function.update y r (!(y r))) (y i))) =
      (labelCount y (y r) - 1) / (labelCount y (!(y r)) + 1) + labelCount y (!(y r)) / labelCount y (y r) := by
  rw [sum_label_erase y r fun c => 1 - weightRatio (l1Weight y c) (l1Weight (Function.update y r (!(y r))) c)]
  have ha := one_le_labelCount y r
  have hb := labelCount_nonneg y (!(y r))
  have hn : (0 : ℝ) < Fintype.card ι := by linarith [labelCount_add y (y r)]
  simp only [l1Weight, Bool.not_not, labelCount_update_self, labelCount_update_not]
  generalize labelCount y (y r) = a at *
  generalize labelCount y (!(y r)) = b at *
  generalize (Fintype.card ι : ℝ) = n at *
  have ha0 : 0 < a := by linarith
  rw [weightRatio_of_le (by gcongr; linarith), weightRatio_comm, weightRatio_of_le (by gcongr; linarith)]
  field_simp
  ring

/-- **Normalised inverse frequencies: the upper bound.** The record `r` changes its label (and its raw gradient, in each way). With
`a = labelCount y (y r)` records in its old class and `b` records in the other class, the step moves by at most
`C (2 + (a - 1)/(b + 1) + b/a)`. -/
theorem norm_l1Step_sub_le {C : ℝ} (hC : 0 ≤ C) {D D' : ι → Bool × E} {r : ι} (h : ∀ i, i ≠ r → D' i = D i)
    (hr : (D' r).1 = !(D r).1) :
    ‖weightedStep C l1Weight D' - weightedStep C l1Weight D‖ ≤
      C * (2 + (labelCount (fun k => (D k).1) (D r).1 - 1) / (labelCount (fun k => (D k).1) (!(D r).1) + 1) +
        labelCount (fun k => (D k).1) (!(D r).1) / labelCount (fun k => (D k).1) (D r).1) := by
  refine (norm_weightedStep_sub_le hC l1Weight_nonneg h).trans (le_of_eq ?_)
  rw [labels_eq_update h, hr, add_assoc, ← l1_sum (fun k => (D k).1) r]

/-- **Normalised inverse frequencies: the exact value.** For each label vector `y` with `a ≥ 2` records in the class of the record `r` and
`b ≥ 1` records in the other class, the largest change of the step for a change of the label of `r` is
`C (2 + (a - 1)/(b + 1) + b/a)`. -/
theorem isGreatest_l1 [Nontrivial E] {C : ℝ} (hC : 0 ≤ C) {y : ι → Bool} {r : ι} (ha : 2 ≤ labelCount y (y r))
    (hb : 1 ≤ labelCount y (!(y r))) :
    IsGreatest (labelChangeMoves E C l1Weight y r)
      (C * (2 + (labelCount y (y r) - 1) / (labelCount y (!(y r)) + 1) + labelCount y (!(y r)) / labelCount y (y r))) := by
  have hn : (0 : ℝ) < Fintype.card ι := by linarith [labelCount_add y (y r)]
  rw [add_assoc, ← l1_sum]
  refine isGreatest_labelChange hC l1Weight_nonneg (div_pos (by linarith) hn) ?_ fun i _ => lt_max_of_lt_left ?_
  · rw [l1Weight, Bool.not_not, labelCount_update_self]
    exact div_pos (by linarith) hn
  · refine div_pos ?_ hn
    rcases Bool.eq_or_eq_not (y i) (y r) with h | h <;> rw [h]
    · linarith
    · rw [Bool.not_not]; linarith

private theorem adj_iff {κ F : Type*} {D D' : κ → Bool × F} :
    (Grouping.record κ).Adj RecRel.replace D D' ↔ ∃ r, ∀ i, i ≠ r → D' i = D i :=
  ⟨fun ⟨r, _, h⟩ => ⟨r, fun i hi => (h i hi).symm⟩, fun ⟨r, h⟩ => ⟨r, fun _ => trivial, fun i hi => (h i hi).symm⟩⟩

/-- **No large raw gradient: the usual bound holds.** One record is replaced. If each raw gradient has a norm of at most `C`, then the step
with the normalised inverse frequencies moves by at most `2 C (n - 1)/n`, `n = card ι`. -/
theorem norm_l1Step_sub_le_of_norm_le {C : ℝ} (hC : 0 ≤ C) {D D' : ι → Bool × E}
    (hadj : (Grouping.record ι).Adj RecRel.replace D D') (hD : ∀ i, ‖(D i).2‖ ≤ C) (hD' : ∀ i, ‖(D' i).2‖ ≤ C) :
    ‖weightedStep C l1Weight D' - weightedStep C l1Weight D‖ ≤ 2 * C * ((Fintype.card ι - 1) / Fintype.card ι) := by
  obtain ⟨r, h⟩ := adj_iff.1 hadj
  have hs : ∀ (z : ι → Bool) (c : Bool) (g : E), ‖g‖ ≤ C → ‖l1Weight z c • g‖ ≤ l1Weight z c * C := fun z c g hg => by
    rw [norm_smul, Real.norm_of_nonneg (l1Weight_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left hg (l1Weight_nonneg _ _)
  have hc : ∀ (z : ι → Bool) (c : Bool) (g : E), ‖g‖ ≤ C → clip C (l1Weight z c • g) = l1Weight z c • g := fun z c g hg =>
    clip_of_norm_le ((hs z c g hg).trans (mul_le_of_le_one_left hC (l1Weight_le_one _ _)))
  rw [weightedStep_sub C l1Weight h, hc _ _ _ (hD r), hc _ _ _ (hD' r), labels_eq_update h]
  set y : ι → Bool := fun k => (D k).1 with hy
  have hyr : (D r).1 = y r := rfl
  have hold : ‖∑ i ∈ univ.erase r, (clip C (l1Weight (Function.update y r (D' r).1) (D i).1 • (D i).2) -
      clip C (l1Weight y (D i).1 • (D i).2))‖ ≤
      ∑ i ∈ univ.erase r, |l1Weight (Function.update y r (D' r).1) (y i) - l1Weight y (y i)| * C := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [hc _ _ _ (hD i), hc _ _ _ (hD i), ← sub_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hD i) (abs_nonneg _)
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add (hs _ _ _ (hD' r)) (hs _ _ _ (hD r)))) hold).trans ?_)
  rw [← sum_mul, hyr]
  have ha := one_le_labelCount y r
  have hb := labelCount_nonneg y (!(y r))
  have hab := labelCount_add y (y r)
  have hn : (0 : ℝ) < Fintype.card ι := by linarith
  rcases Bool.eq_or_eq_not (D' r).1 (y r) with h' | h'
  · rw [h', Function.update_eq_self]
    have : l1Weight y (y r) ≤ (Fintype.card ι - 1) / Fintype.card ι := by
      rw [l1Weight]; gcongr; linarith
    simp only [sub_self, abs_zero, sum_const_zero, zero_mul, add_zero]
    nlinarith
  · rw [h', sum_label_erase y r fun c => |l1Weight (Function.update y r (!(y r))) c - l1Weight y c|]
    simp only [l1Weight, Bool.not_not, labelCount_update_self, labelCount_update_not]
    rw [← sub_div, ← sub_div, add_sub_cancel_left, sub_sub_cancel_left, abs_of_pos (div_pos one_pos hn), neg_div, abs_neg,
      abs_of_pos (div_pos one_pos hn), ← hab]
    rw [← hab] at hn
    apply le_of_eq
    field_simp
    ring

/-- The order "clip, then weight": the weight multiplies the clipped gradient. -/
noncomputable def clipThenWeightStep (C : ℝ) (W : (ι → Bool) → Bool → ℝ) (D : ι → Bool × E) : E :=
  ∑ i, W (fun k => (D k).1) (D i).1 • clip C (D i).2

/-- **A repair for one full batch.** Clip each raw gradient, and then multiply it with the normalised inverse frequency. The sum has the
replace-one sensitivity `2 C (n - 1)/n`, also for weights from the private labels. -/
theorem sens_clipThenWeightStep {C : ℝ} (hC : 0 ≤ C) :
    Sens ((Grouping.record ι).Adj RecRel.replace) (2 * C * ((Fintype.card ι - 1) / Fintype.card ι))
      (clipThenWeightStep C l1Weight : (ι → Bool × E) → E) := by
  intro D D' hadj
  have key : ∀ D : ι → Bool × E, clipThenWeightStep C l1Weight D = weightedStep C l1Weight fun i => ((D i).1, clip C (D i).2) :=
    fun D => sum_congr rfl fun i _ => by
      refine (clip_of_norm_le ?_).symm
      rw [norm_smul, Real.norm_of_nonneg (l1Weight_nonneg _ _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (l1Weight_le_one _ _)).trans (norm_clip_le hC _)
  rw [dist_comm, dist_eq_norm, key, key]
  obtain ⟨r, h⟩ := adj_iff.1 hadj
  exact norm_l1Step_sub_le_of_norm_le hC (adj_iff.2 ⟨r, fun i hi => by rw [h i hi]⟩) (fun i => norm_clip_le hC _)
    fun i => norm_clip_le hC _

/-- **No constant repairs the bound.** If the other class has one record, the change can be `C (a + 3)/2` or more, where `a` is the
number of records in the class of `r`. -/
theorem exists_l1_change_ge [Nontrivial E] {C : ℝ} (hC : 0 ≤ C) {y : ι → Bool} {r : ι} (ha : 2 ≤ labelCount y (y r))
    (hb : labelCount y (!(y r)) = 1) :
    ∃ v ∈ labelChangeMoves E C l1Weight y r, C * ((labelCount y (y r) + 3) / 2) ≤ v := by
  refine ⟨_, (isGreatest_l1 (E := E) hC ha hb.ge).1, ?_⟩
  rw [hb]
  have : 0 ≤ 1 / labelCount y (y r) := by positivity
  gcongr
  linarith

/-- For each number `K` there is a number `n` of records and a replacement of one of them that moves the step by more than `K`. -/
theorem exists_l1_change_gt [Nontrivial E] {C : ℝ} (hC : 0 < C) (K : ℝ) :
    ∃ (n : ℕ) (D D' : Fin n → Bool × E), (Grouping.record (Fin n)).Adj RecRel.replace D D' ∧
      K < ‖weightedStep C l1Weight D' - weightedStep C l1Weight D‖ := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * K / C)
  let y : Fin (k + 3) → Bool := fun i => decide (i = 0)
  have hr : y 1 = false := by simp [y]
  have h1 : labelCount y true = 1 := by
    rw [labelCount_eq_sum]; simp [y]
  have h2 := labelCount_add y true
  rw [h1, Bool.not_true, Fintype.card_fin] at h2
  push_cast at h2
  obtain ⟨_, ⟨D, D', -, -, hD, rfl⟩, hv⟩ := exists_l1_change_ge (E := E) hC.le (y := y) (r := 1)
    (by rw [hr]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (by rw [hr]; exact h1)
  refine ⟨k + 3, D, D', adj_iff.2 ⟨1, hD⟩, lt_of_lt_of_le ?_ hv⟩
  rw [div_lt_iff₀ hC] at hk
  rw [hr]
  nlinarith

/-! ### Balanced weights and public weights -/

private theorem balanced_sum {y : ι → Bool} {r : ι} :
    ∑ i ∈ univ.erase r, (1 - weightRatio (balancedWeight y (y i)) (balancedWeight (Function.update y r (!(y r))) (y i))) =
      (labelCount y (y r) - 1) / labelCount y (y r) + labelCount y (!(y r)) / (labelCount y (!(y r)) + 1) := by
  rw [sum_label_erase y r fun c => 1 - weightRatio (balancedWeight y c) (balancedWeight (Function.update y r (!(y r))) c)]
  have ha := one_le_labelCount y r
  have hb := labelCount_nonneg y (!(y r))
  have hn : (0 : ℝ) < Fintype.card ι := by linarith [labelCount_add y (y r)]
  simp only [balancedWeight, labelCount_update_self, labelCount_update_not]
  generalize labelCount y (y r) = a at *
  generalize labelCount y (!(y r)) = b at *
  generalize (Fintype.card ι : ℝ) = n at *
  have ha0 : 0 < a := by linarith
  congr 1
  · rcases ha.eq_or_lt with h | h
    · simp [← h]
    · have h1 : 0 < a - 1 := by linarith
      rw [weightRatio_of_le (by gcongr; linarith)]
      field_simp
      ring
  · rcases hb.eq_or_lt with h | h
    · simp [← h]
    · rw [weightRatio_comm, weightRatio_of_le (by gcongr; linarith)]
      field_simp
      ring

/-- **Balanced weights: the upper bound.** The record `r` changes its label. The step moves by at most
`C (2 + (a - 1)/a + b/(b + 1))`. -/
theorem norm_balancedStep_sub_le {C : ℝ} (hC : 0 ≤ C) {D D' : ι → Bool × E} {r : ι} (h : ∀ i, i ≠ r → D' i = D i)
    (hr : (D' r).1 = !(D r).1) :
    ‖weightedStep C balancedWeight D' - weightedStep C balancedWeight D‖ ≤
      C * (2 + (labelCount (fun k => (D k).1) (D r).1 - 1) / labelCount (fun k => (D k).1) (D r).1 +
        labelCount (fun k => (D k).1) (!(D r).1) / (labelCount (fun k => (D k).1) (!(D r).1) + 1)) := by
  refine (norm_weightedStep_sub_le hC balancedWeight_nonneg h).trans (le_of_eq ?_)
  rw [labels_eq_update h, hr, add_assoc, ← balanced_sum (y := fun k => (D k).1) (r := r)]

/-- **Balanced weights: the exact value**, for `a ≥ 2` records in the class of `r` and `b ≥ 1` records in the other class. -/
theorem isGreatest_balanced [Nontrivial E] {C : ℝ} (hC : 0 ≤ C) {y : ι → Bool} {r : ι} (ha : 2 ≤ labelCount y (y r))
    (hb : 1 ≤ labelCount y (!(y r))) :
    IsGreatest (labelChangeMoves E C balancedWeight y r)
      (C * (2 + (labelCount y (y r) - 1) / labelCount y (y r) + labelCount y (!(y r)) / (labelCount y (!(y r)) + 1))) := by
  have hn : (0 : ℝ) < Fintype.card ι := by linarith [labelCount_add y (y r)]
  rw [add_assoc, ← balanced_sum]
  refine isGreatest_labelChange hC balancedWeight_nonneg (div_pos hn (by linarith)) ?_ fun i _ => lt_max_of_lt_left ?_
  · rw [balancedWeight, labelCount_update_not]
    exact div_pos hn (by linarith)
  · refine div_pos hn ?_
    rcases Bool.eq_or_eq_not (y i) (y r) with h | h <;> rw [h] <;> linarith

/-- The value for the balanced weights is less than `4 C`. -/
theorem balanced_lt_four {C a b : ℝ} (hC : 0 < C) (ha : 0 < a) (hb : 0 ≤ b) : C * (2 + (a - 1) / a + b / (b + 1)) < 4 * C := by
  have h1 : (a - 1) / a < 1 := (div_lt_one ha).2 (by linarith)
  have h2 : b / (b + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  nlinarith

/-- **The same weights in the two data sets.** If the replacement keeps the label of the record `r`, the step moves by at most `2 C`, for
each weight rule. -/
theorem norm_weightedStep_sub_le_of_label_eq {C : ℝ} (hC : 0 ≤ C) (W : (ι → Bool) → Bool → ℝ) {D D' : ι → Bool × E} {r : ι}
    (h : ∀ i, i ≠ r → D' i = D i) (hr : (D' r).1 = (D r).1) : ‖weightedStep C W D' - weightedStep C W D‖ ≤ 2 * C := by
  have hl : (fun k => (D' k).1) = fun k => (D k).1 := by
    rw [labels_eq_update h, hr]; exact Function.update_eq_self r (fun k => (D k).1)
  rw [weightedStep_sub C W h, hl]
  simp only [sub_self, sum_const_zero, add_zero]
  exact norm_clip_sub_clip_le_two hC _ _

/-- **Public weights.** If the weight `w c` of each class does not depend on the data, the replace-one sensitivity is `2 C`. -/
theorem sens_publicWeights {C : ℝ} (hC : 0 ≤ C) (w : Bool → ℝ) :
    Sens ((Grouping.record ι).Adj RecRel.replace) (2 * C) (weightedStep C fun _ => w : (ι → Bool × E) → E) := by
  intro D D' hadj
  obtain ⟨r, h⟩ := adj_iff.1 hadj
  rw [dist_comm, dist_eq_norm, weightedStep_sub C _ h]
  simp only [sub_self, sum_const_zero, add_zero]
  exact norm_clip_sub_clip_le_two hC _ _

/-! ### A record joins -/

/-- The data set with one more record `z`. -/
def joinRecord (z : Bool × E) (D : ι → Bool × E) : Option ι → Bool × E := fun o => o.elim z D

omit [DecidableEq ι] in
private theorem labelCount_option (y : Option ι → Bool) (c : Bool) :
    labelCount y c = (if y none = c then 1 else 0) + labelCount (fun i => y (some i)) c := by
  rw [labelCount_eq_sum, labelCount_eq_sum, Fintype.sum_option]

omit [DecidableEq ι] in
private theorem join_sum {y : ι → Bool} {d : Bool} {y' : Option ι → Bool} (h0 : y' none = d) (h1 : ∀ i, y' (some i) = y i)
    (hb : 1 ≤ labelCount y (!d)) :
    ∑ i, (1 - weightRatio (l1Weight y (y i)) (l1Weight y' (y i))) =
      labelCount y d / (Fintype.card ι + 1) + labelCount y (!d) ^ 2 / (Fintype.card ι * (labelCount y d + 1)) := by
  rw [sum_label y (fun c => 1 - weightRatio (l1Weight y c) (l1Weight y' c)) d]
  have ha := labelCount_nonneg y d
  have hab := labelCount_add y d
  have hn : (0 : ℝ) < Fintype.card ι := by linarith
  have e1 : labelCount y' d = labelCount y d + 1 := by rw [labelCount_option, h0]; simp [h1, add_comm]
  have e2 : labelCount y' (!d) = labelCount y (!d) := by rw [labelCount_option, h0]; simp [h1]
  simp only [l1Weight, Bool.not_not, e1, e2, Fintype.card_option, Nat.cast_add, Nat.cast_one]
  generalize labelCount y d = a at *
  generalize labelCount y (!d) = b at *
  generalize (Fintype.card ι : ℝ) = n at *
  have hb0 : 0 < b := by linarith
  have hle : a / n ≤ (a + 1) / (n + 1) := by
    rw [div_le_div_iff₀ hn (by linarith)]; nlinarith
  rw [weightRatio_of_le hle, weightRatio_comm (b / n), weightRatio_of_le (by gcongr; linarith)]
  congr 1
  · field_simp
    ring
  · field_simp
    subst hab
    ring

omit [DecidableEq ι] in
/-- **Normalised inverse frequencies, one record is added: the exact value.** The old labels `y` are fixed. A record of the class `d` joins.
There are `a = labelCount y d ≥ 1` old records of this class, `b ≥ 1` old records of the other class, and `n = a + b`. The largest change
over all gradients is `C (1 + a/(n + 1) + b²/(n (a + 1)))`. -/
theorem isGreatest_l1_join [Nontrivial E] {C : ℝ} (hC : 0 ≤ C) {y : ι → Bool} {d : Bool} (ha : 1 ≤ labelCount y d)
    (hb : 1 ≤ labelCount y (!d)) :
    IsGreatest {v | ∃ (D : ι → Bool × E) (u : E), (∀ i, (D i).1 = y i) ∧
        v = ‖weightedStep C l1Weight (joinRecord (d, u) D) - weightedStep C l1Weight D‖}
      (C * (1 + (labelCount y d / (Fintype.card ι + 1) +
        labelCount y (!d) ^ 2 / (Fintype.card ι * (labelCount y d + 1))))) := by
  have hab := labelCount_add y d
  have hn : (0 : ℝ) < Fintype.card ι := by linarith
  set y' : Option ι → Bool := fun o => o.elim d y with hy'
  have hpos : ∀ c, 1 ≤ labelCount y c := fun c => by
    rcases Bool.eq_or_eq_not c d with h | h <;> rw [h] <;> assumption
  have hs : ∀ i, 0 < l1Weight y (y i) := fun i => div_pos (one_pos.trans_le (hpos _)) hn
  have hs' : ∀ c, 0 < l1Weight y' c := fun c => by
    refine div_pos ?_ (by rw [Fintype.card_option]; positivity)
    rw [labelCount_option]
    have : 1 ≤ labelCount (fun i => y' (some i)) (!c) := hpos (!c)
    split_ifs <;> linarith
  have key : ∀ (D : ι → Bool × E) (u : E), (∀ i, (D i).1 = y i) →
      weightedStep C l1Weight (joinRecord (d, u) D) - weightedStep C l1Weight D =
      (oldSum C (fun i => l1Weight y' (y i)) (fun i => (D i).2) + clip C (l1Weight y' d • u)) -
        oldSum C (fun i => l1Weight y (y i)) fun i => (D i).2 := fun D u hD => by
    have h1 : (fun k => (D k).1) = y := funext hD
    have h2 : (fun k => (joinRecord (d, u) D k).1) = y' := by
      funext k; cases k <;> simp [joinRecord, hy', hD]
    rw [weightedStep, weightedStep, h1, h2, Fintype.sum_option, oldSum, oldSum, add_comm (clip C _)]
    simp [joinRecord, hD]
  have hg := isGreatest_add (E := E) hC hs fun i => hs' (y i)
  rw [join_sum (y := y) (y' := y') rfl (fun _ => rfl) hb] at hg
  refine ⟨?_, ?_⟩
  · obtain ⟨⟨h, u⟩, hhu⟩ := hg.1
    refine ⟨fun i => (y i, h i), (l1Weight y' d)⁻¹ • u, fun _ => rfl, ?_⟩
    rw [key _ _ fun _ => rfl, smul_inv_smul₀ (hs' d).ne']
    exact hhu.symm
  · rintro _ ⟨D, u, hD, rfl⟩
    rw [key D u hD]
    exact hg.2 ⟨(fun i => (D i).2, l1Weight y' d • u), rfl⟩

end ClassWeights

/-! ## The Gaussian step -/

section Gaussian

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **What stays valid: public weights.** One full-batch step with public class weights and one noise vector `N(0, σ² I)` is
`(2C/σ)`-GDP for replace-one adjacency. -/
theorem publicWeights_gdp {C σ : ℝ} (hC : 0 ≤ C) (hσ : 0 < σ) (w : Bool → ℝ) :
    DP ((Grouping.record ι).Adj RecRel.replace) (Curve.gdp (2 * C / σ))
      ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
        (weightedStep C fun _ => w : (ι → Bool × E) → E)) := by
  classical exact gaussian_mechanism_gdp_iso hσ (sens_publicWeights hC w)

/-- **Weights from the private labels: a lower bound for each data set size.** Let the data sets have `n = card ι` records. If there is a
label vector with `a ≥ 2` records in the class of `r` and `b ≥ 1` records in the other class, then each valid GDP parameter of the full-batch
step is at least `C (2 + (a - 1)/(b + 1) + b/a) / σ`. -/
theorem l1Step_gdp_lower [Nontrivial E] {C σ μ : ℝ} (hC : 0 < C) (hσ : 0 < σ) {y : ι → Bool} {r : ι}
    (ha : 2 ≤ labelCount y (y r)) (hb : 1 ≤ labelCount y (!(y r)))
    (h : DP ((Grouping.record ι).Adj RecRel.replace) (Curve.gdp μ)
      ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
        (weightedStep C l1Weight : (ι → Bool × E) → E))) :
    C * (2 + (labelCount y (y r) - 1) / (labelCount y (!(y r)) + 1) + labelCount y (!(y r)) / labelCount y (y r)) / σ ≤ μ := by
  classical
  obtain ⟨D, D', -, -, hD, hv⟩ := (isGreatest_l1 (E := E) hC.le ha hb).1
  have hpos : 0 < ‖weightedStep C l1Weight D' - weightedStep C l1Weight D‖ := by
    rw [← hv]
    have h1 : 0 ≤ (labelCount y (y r) - 1) / (labelCount y (!(y r)) + 1) := div_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ labelCount y (!(y r)) / labelCount y (y r) := div_nonneg (by linarith) (by linarith)
    exact mul_pos hC (by linarith)
  rw [hv, ← dist_eq_norm, dist_comm]
  rw [← dist_eq_norm, dist_comm] at hpos
  exact gaussian_mechanism_gdp_lower hσ (adj_iff.2 ⟨r, hD⟩) (dist_pos.1 hpos) h

end Gaussian

/-! ## The example with three records -/

section Example

/-- The gradient `(ŷ - y) x` of the logistic loss of one record with the feature `x`, for the model `θ`, in dimension 1. The label `true`
is `y = 1`. -/
noncomputable def logisticGrad (θ x : ℝ) (y : Bool) : ℝ := (Real.sigmoid (θ * x) - if y then 1 else 0) * x

/-- The sum of one full-batch step of weighted logistic regression. A record is a pair of a label and a feature. The weights are the
normalised inverse frequencies of the labels of the data set. -/
noncomputable def logisticStep {ι : Type*} [Fintype ι] (C θ : ℝ) (D : ι → Bool × ℝ) : ℝ :=
  weightedStep C l1Weight fun i => ((D i).1, logisticGrad θ (D i).2 (D i).1)

/-- Three records with the labels `0, 0, 1`. -/
def threeRecords (C : ℝ) : Fin 3 → Bool × ℝ := ![(false, 3 * C), (false, -6 * C), (true, 3 * C)]

/-- The same records, but the label of the second record is `1`. The features are the same. -/
def threeRecords' (C : ℝ) : Fin 3 → Bool × ℝ := ![(false, 3 * C), (true, -6 * C), (true, 3 * C)]

theorem threeRecords_adj (C : ℝ) : (Grouping.record (Fin 3)).Adj RecRel.replace (threeRecords C) (threeRecords' C) := by
  refine adj_iff.2 ⟨1, fun i hi => ?_⟩
  fin_cases i
  · rfl
  · exact absurd rfl hi
  · rfl

private theorem clip_real_of_le {C x : ℝ} (hC : 0 < C) (h : C ≤ x) : clip C x = C := by
  have hx : 0 < x := hC.trans_le h
  rw [clip, Real.norm_of_nonneg hx.le, min_eq_right ((div_le_one hx).2 h), smul_eq_mul, div_mul_cancel₀ _ hx.ne']

private theorem clip_real_of_le_neg {C x : ℝ} (hC : 0 < C) (h : x ≤ -C) : clip C x = -C := by
  rw [← neg_neg x, clip_neg', clip_real_of_le hC (by linarith)]

private theorem clip_real_of_abs {C x : ℝ} (h : |x| ≤ C) : clip C x = x := clip_of_norm_le h

/-- The first data set has the sum `-(3/2) C`. -/
theorem logisticStep_threeRecords {C : ℝ} (hC : 0 < C) : logisticStep C 0 (threeRecords C) = -(3 / 2 * C) := by
  have h1 : clip C (1 / 2 * C) = 1 / 2 * C := clip_real_of_abs (by rw [abs_of_pos (by positivity)]; linarith)
  have h2 : clip C (-C) = -C := clip_real_of_le_neg hC le_rfl
  have e1 : l1Weight (fun k => (threeRecords C k).1) false = 1 / 3 := by
    rw [l1Weight, labelCount_eq_sum, Fin.sum_univ_three]; simp [threeRecords]
  have e2 : l1Weight (fun k => (threeRecords C k).1) true = 2 / 3 := by
    rw [l1Weight, labelCount_eq_sum, Fin.sum_univ_three]; simp [threeRecords]; norm_num
  have hs : Real.sigmoid 0 = 1 / 2 := by rw [Real.sigmoid]; norm_num
  rw [logisticStep, weightedStep, Fin.sum_univ_three]
  dsimp only
  rw [show (threeRecords C 0).1 = false from rfl, show (threeRecords C 1).1 = false from rfl,
    show (threeRecords C 2).1 = true from rfl, e1, e2, show (threeRecords C 0).2 = 3 * C from rfl,
    show (threeRecords C 1).2 = -6 * C from rfl, show (threeRecords C 2).2 = 3 * C from rfl]
  simp only [logisticGrad, zero_mul, hs, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true]
  rw [show (1 / 3 : ℝ) * ((1 / 2 - 0) * (3 * C)) = 1 / 2 * C by ring, show (1 / 3 : ℝ) * ((1 / 2 - 0) * (-6 * C)) = -C by ring,
    show (2 / 3 : ℝ) * ((1 / 2 - 1) * (3 * C)) = -C by ring, h1, h2]
  ring

/-- The second data set has the sum `(3/2) C`. -/
theorem logisticStep_threeRecords' {C : ℝ} (hC : 0 < C) : logisticStep C 0 (threeRecords' C) = 3 / 2 * C := by
  have h1 : clip C (-(1 / 2 * C)) = -(1 / 2 * C) := clip_real_of_abs (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
  have h2 : clip C C = C := clip_real_of_le hC le_rfl
  have e1 : l1Weight (fun k => (threeRecords' C k).1) false = 2 / 3 := by
    rw [l1Weight, labelCount_eq_sum, Fin.sum_univ_three]; simp [threeRecords']; norm_num
  have e2 : l1Weight (fun k => (threeRecords' C k).1) true = 1 / 3 := by
    rw [l1Weight, labelCount_eq_sum, Fin.sum_univ_three]; simp [threeRecords']
  have hs : Real.sigmoid 0 = 1 / 2 := by rw [Real.sigmoid]; norm_num
  rw [logisticStep, weightedStep, Fin.sum_univ_three]
  dsimp only
  rw [show (threeRecords' C 0).1 = false from rfl, show (threeRecords' C 1).1 = true from rfl,
    show (threeRecords' C 2).1 = true from rfl, e1, e2, show (threeRecords' C 0).2 = 3 * C from rfl,
    show (threeRecords' C 1).2 = -6 * C from rfl, show (threeRecords' C 2).2 = 3 * C from rfl]
  simp only [logisticGrad, zero_mul, hs, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true]
  rw [show (2 / 3 : ℝ) * ((1 / 2 - 0) * (3 * C)) = C by ring, show (1 / 3 : ℝ) * ((1 / 2 - 1) * (-6 * C)) = C by ring,
    show (1 / 3 : ℝ) * ((1 / 2 - 1) * (3 * C)) = -(1 / 2 * C) by ring, h1, h2]
  ring

/-- **Three records: the sum moves by `3 C`, not by `2 C`.** -/
theorem dist_threeRecords {C : ℝ} (hC : 0 < C) :
    dist (logisticStep C 0 (threeRecords C)) (logisticStep C 0 (threeRecords' C)) = 3 * C := by
  rw [logisticStep_threeRecords hC, logisticStep_threeRecords' hC, Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
  ring

/-- **Three records: each valid GDP parameter is at least `3C/σ`.** One full-batch step of weighted logistic regression, with the start
model `0`, one feature, the weights from the private labels, and one noise value `N(0, σ²)`. -/
theorem logisticStep_gdp_lower {C σ μ : ℝ} (hC : 0 < C) (hσ : 0 < σ)
    (h : DP ((Grouping.record (Fin 3)).Adj RecRel.replace) (Curve.gdp μ)
      ((ShiftNoise.ofGDP (isoGaussian ℝ σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech (logisticStep C 0))) :
    3 * C / σ ≤ μ := by
  have hd := dist_threeRecords hC
  rw [← hd]
  exact gaussian_mechanism_gdp_lower hσ (threeRecords_adj C) (dist_pos.1 (by rw [hd]; positivity)) h

/-- **The guarantee for the sensitivity `2 C` fails.** For each `σ > 0`, the step of `logisticStep_gdp_lower` is not `(2C/σ)`-GDP. -/
theorem not_logisticStep_gdp {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ) :
    ¬ DP ((Grouping.record (Fin 3)).Adj RecRel.replace) (Curve.gdp (2 * C / σ))
      ((ShiftNoise.ofGDP (isoGaussian ℝ σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech (logisticStep C 0)) := fun h => by
  have := logisticStep_gdp_lower hC hσ h
  rw [div_le_div_iff_of_pos_right hσ] at this
  linarith

/-- **The `(ε, δ)` form.** Each valid `δ` at `ε` is at least the Gaussian value for the shift `3C/σ`. -/
theorem logisticStep_approx_lower {C σ ε : ℝ} {δ : ℝ≥0∞} (hC : 0 < C) (hσ : 0 < σ)
    (h : DP ((Grouping.record (Fin 3)).Adj RecRel.replace) (Curve.approx ε δ)
      ((ShiftNoise.ofGDP (isoGaussian ℝ σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech (logisticStep C 0))) :
    deltaGauss ε (3 * C / σ) ≤ δ := by
  have hd := dist_threeRecords hC
  rw [← hd]
  exact gaussian_mechanism_approx_lower hσ (threeRecords_adj C) (dist_pos.1 (by rw [hd]; positivity)) h

/-- For each `ε`, the step is not `(ε, δ)`-DP with the value `δ` that a sensitivity of `2 C` gives. -/
theorem not_logisticStep_approx {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ) (ε : ℝ) :
    ¬ DP ((Grouping.record (Fin 3)).Adj RecRel.replace) (Curve.approx ε (deltaGauss ε (2 * C / σ)))
      ((ShiftNoise.ofGDP (isoGaussian ℝ σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech (logisticStep C 0)) := fun h => by
  refine absurd (logisticStep_approx_lower hC hσ h) (not_le.2 (deltaGauss_strictMono ε (by positivity) ?_))
  gcongr
  norm_num

end Example

end DPLean.WeightBeforeClip
