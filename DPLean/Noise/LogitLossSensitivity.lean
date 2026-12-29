import DPLean.Literature.ReplaceSampling
import DPLean.Noise.TokenDependentNoise
import DPLean.Paper.Result2Tight
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Contrastive losses: the exact sensitivity of clipped similarity gradients, and one clip for the whole batch gradient

In a contrastive loss each record is compared with all records of the batch. So one record changes many terms of the batch gradient. This
file is about two printed statements on this problem.

## The printed statements

**Part A.** *Logit-DP*, arXiv 2310.03104, version 2 (ICLR 2025), Corollary 4.3 and Lemma 4.5. Each similarity gradient `g i j` is clipped to
the norm `B`. Then the batch gradient is the sum of the vectors `(p i j - 1{i = j}) • g i j` (equation (5) of the paper), where `p i j` is the
softmax probability of the column `j` in the row `i`. Corollary 4.3 bounds the sensitivity of this sum by `(G₁ + G₂ + (n - 1) L) B`, with the
three constants of Theorem 4.2. Lemma 4.5, equation (6), has cosine similarities without a temperature. It bounds `G₁ + G₂ + (n - 1) L` by
`2 (1 + (n - 2) e² / (e² + n - 1))`. The change is the removal of one record, from `n` to `n - 1` records. The definition `printedSens n τ B` is
the product of the last number with `B`, with `e^(2/τ)` in place of `e²`. So the temperature `τ = 1` gives the bound that follows from
Corollary 4.3 and Lemma 4.5 together.

*Result.* This combined inequality as printed fails for these parameters and this reading: each `n ≥ 2` and each `B > 0`, in the model with free
logits in `[-1/τ, 1/τ]` and free gradients of norm at most `B` (`exists_printedSens_lt`). In this reading two rows can have different
similarity vectors, as in the model of the paper (equation (1)). It also fails for cosine similarities of unit embeddings (see the limits;
not in Lean). The exact value is larger than the printed one by `2 B (pMax n τ - pMin n τ)` (`removeSens_sub_printedSens`). The
relative difference is at most `1 / (n - 1)` (`removeSens_le_printedSens_mul`). Algorithm 1 of the paper uses the constant
`(G₁ + G₂ + n L) B`, with `n L` in the place of `(n - 1) L`. With the values from the proof of Lemma 4.5 this is
`printedSens n 1 B + B * pMax n 1`. This is also less than `removeSens n 1 B` for each `n ≥ 2` and `B > 0` (`algorithmConstant_lt_removeSens`).
Algorithm 1 takes `G₁`, `G₂` and `L` as inputs. The file says nothing about other values of these inputs.

*The three parts* (a remark, not in Lean). The proof of Lemma 4.5 has the three values `2 (1 - p)`, `(n - 1) p` and `p` for one common logit
vector, and it takes the maximum of their sum. If each part has its own maximum, then the parts are `2 (1 - pMin)`, `(n - 1) pMax` and `pMax`,
and the formula of Corollary 4.3 gives `removeSens`. So this choice is sufficient. The second part is a sum over the `n - 1` rows that
stay. The printed condition (4) of Theorem 4.2 defines `G₂` with a sum over all `n` rows.

**Part B.** *Dp-CLIP*, arXiv 2306.08173, version 2, Proposition 3.1 (Proposition C.3 in the appendix). The algorithm draws a batch of `b` of
the `n` records, clips the gradient of the whole batch once to the norm `c`, and adds the noise `σ c N(0, I)`. The proposition says: let
`b < n / 10`. There are universal constants `C_ε, C_σ > 0` such that the algorithm with `T` steps is `(ε, δ)`-DP for each
`ε ≤ C_ε b² T / n²` and each `δ > 0`, if `σ ≥ C_σ √(T log (1/δ)) / (n ε)`.

*Result.* The inequality as printed fails for these parameters, for *each* pair of constants that do not depend on `n`, `b`, `ε`, `δ`: one step, `δ = 1/100`, `n = 11 b`,
`ε = C_ε / 121`, the smallest printed `σ`, and each sufficiently large batch size `b` (`dpClipOne_not_dp`, `not_exists_printed_constants`). The
example uses the contrastive loss of the image and text embeddings, with one model parameter. An additional factor `b`
(a known formula, see "Earlier work") is sufficient for one step: with `C_ε = 20` and with `4 √2 b` in the place of `C_σ`, one step is `(ε, δ)`-DP (`dpClipOne_dp`).

These parameters are not the parameters of the experiments of the paper. The paper says that Proposition 3.1 gives a guidance
for the parameters, and that the privacy accounting uses an RDP accountant. This file says nothing about these budgets.

## Part A: the results

`S` is the batch, `n` is its size, and `r` is the changed record. The logits satisfy `|z i j| ≤ 1/τ`. Then each softmax probability is between
`pMin n τ = 1 / (1 + (n - 1) e^(2/τ))` and `pMax n τ = e^(2/τ) / (e^(2/τ) + n - 1)` (`pMin_le_prob`, `prob_le_pMax`).

| Change of the batch | Largest change of the batch gradient | Theorem |
|---|---|---|
| the record `r` is removed; the other rows compute the softmax again | `removeSens = 2 B ((1 - pMin) + (n - 1) pMax)` | `isGreatest_remove` |
| the record `r` is replaced | `replaceSens = 2 B (2 (1 - pMin) + (n - 1) pMax)` | `isGreatest_replace` |

* `norm_batchGrad_sub_erase_le`, `norm_batchGrad_sub_replace_le`: the upper bounds, in each real normed space.
  `norm_clippedGrad_sub_le` has the same bounds for clipped vectors.
* `norm_batchGrad_sub_erase_corner`, `norm_batchGrad_sub_replace_corner`: both values are attained. The logits of the example are inner products
  of unit vectors, divided by `τ` (`cornerLogit_eq_inner`).
* `replaceSens_sub_removeSens`: a replacement costs `2 B (1 - pMin n τ)` more than a removal.
* `removeSens_le_uniform`: for all batch sizes, the two values are at most `2 B (1 + e^(2/τ))` and `2 B (2 + e^(2/τ))`.
* `hasDerivAt_rowLoss`: the coefficient `p i j - 1{i = j}` is the partial derivative of the loss of the row `i` for the logit `z i j`.

*Which value to use* (a remark, not in Lean). Let two data sets differ by the replacement of one record, and let the algorithm draw the same
set of indices of a fixed size for both. Then the two batches are equal if the changed index is not drawn, and they differ by one replacement
if it is drawn. In the second case `replaceSens` is the relevant value. The privacy of the mechanism with random batches needs its own analysis.

*Numerical values, not in Lean*, for `B = 1` and `τ = 1`:

| `n` | printed | removal | replacement |
|---|---|---|---|
| 2 | 2.0000 | 3.5232 | 5.2848 |
| 16 | 11.2408 | 11.8830 | 13.8651 |
| 1000 | 16.6549 | 16.6693 | 18.6691 |
| 10000 | 16.7657 | 16.7672 | 18.7671 |

For `n ≥ 1000` the removal value is less than 0.1 percent above the printed one, and the replacement value is about 12 percent above
it. For small `τ` the uniform bound `2 B (1 + e^(2/τ))` is very large. For `τ = 0.1` the removal value is about `2048` at `n = 1024` and about `20000`
at `n = 10000`.

*The proof.* Split the change into rows. The coefficients of the row `r` have the absolute sum `2 (1 - p r r)`. In another row `i`, let `p` and `q`
be the old and the new probability of the column `r` (`q = 0` for a removal). The column `r` pays at most `p + q`. The other columns change by the
total amount `|p - q|`. The sum is `2 max p q ≤ 2 pMax`. The largest values of the rows need conditions on different logits. So one example reaches
all of them.

*The reason for the difference.* The probability `p r r` is in the row `r`. The probability `p i r` is in another row. One can be `pMin` while the
other one is `pMax`. The printed bound has the value `pMax` in both places (`printedSens_eq`).

## Part B: the results

* `batchClipStep_eq_mix`: if the batch gradient depends only on the presence of the record `r`, then the output of one step is the mixture of
  two normal laws with the weights `1 - b/n` and `b/n`.
* `onceClipped_not_indist`: the laws `(10/11) N(0, σ² c²) + (1/11) N(± c, σ² c²)` with the printed `σ` are not `(ε, δ)`-close.
* `clipGrad_turn_in`, `clipGrad_turn_out`: the loss `clipLoss` gives these laws. All records have the same fixed embeddings, but the image
  embedding of one record turns with the speed `v` in the model parameter. A batch without this record has the gradient `0`. A batch with it has
  the gradient `v * turnGain κ τ b`, and `turnGain κ τ b > 0` for `b ≥ 2` and `κ, τ > 0` (`turnGain_pos`). The neighbour has the speed `-v`.
* `not_printedOneStep`, `not_exists_printed_constants`: the failure of the printed statement for one step, for all constants.
* `batchClipStep_indist`: a sufficient noise scale for one step, for *each* batch gradient with values in a finite-dimensional inner product
  space. `dpClipOne_dp` is the statement for the model after one step.

*The proof of the failure.* With the printed scale, `σ` goes to `0` for `b → ∞`, while `ε`, `δ` and the sampling rate `1/11` are constant. For
the event `x > c/2`, Chebyshev's inequality gives the probabilities at least `(1 - 4 σ²) / 11` and at most `4 σ²` (`halfspace_test`).

*The proof of the sufficient scale.* All possible clipped batch gradients have a distance of at most `2 c`. So all laws in the mixtures are close at
the larger budget `ε n / (2 b) ≤ 1`. The amplification theorem for the replacement of one record then gives `ε`.

*Remark* (not in Lean). A noise scale of the order `1 / n` is usual for the mean of `b` separately clipped gradients. Here the whole batch
gives one clipped vector. The distance of two such vectors is at most `2 c`, for each batch size. The example reaches `2 c` for each `b ≥ 2`. A
batch with one record has the contrastive loss `0`, so its gradient is `0`.

## Modelling choices

| Item | Printed | Here |
|---|---|---|
| A: logits | cosine similarities of the embeddings | arbitrary numbers in `[-1/τ, 1/τ]` |
| A: gradients | similarity gradients, clipped to `B` | arbitrary vectors with norm at most `B` |
| A: neighbours | batches of `n` and `n - 1` records | removal, and also replacement |
| A: scale of the logits | no temperature | the clipped vectors are the gradients of the logits; for clipped gradients of the similarities all values get the factor `1/τ` (not in Lean) |
| B: batch | `b` of the `n` records, uniform | the same: all sets of `b` records, without replacement |
| B: neighbours | one image-text pair is replaced | the same |
| B: loss | contrastive loss, rows and columns | `clipLoss`; `κ = 1` is the printed loss, and each `κ > 0` is permitted |
| B: observer | sees the last model | sees the model after one step; the start value and the learning rate are known |
| B: model | an image encoder and a text encoder, each with its own input | the claim is for all differentiable models with one parameter and with unit embeddings in a plane; both encoders can read the full record |
| B: `δ` | `δ > 0` | `0 < δ < 1` |
| B: constants | version 1: the constants come before `b`; version 2: "Choose `b < n/10`. There exists universal constants" | the constants come first and do not depend on `n`, `b`, `ε`, `δ` |

`PrintedOneStep` is not only a special case of the printed claim. It is narrower in some points: one step, one real parameter, a plane,
`δ < 1`. It is wider in other points: the two encoders have the same parameter, each encoder can read the full record, and each `κ > 0` is
permitted. The proof of `not_printedOneStep` does not need the wider points. It uses `κ = 1`, a constant text encoder, and an image encoder
with the only parameter. So the example is also an example for the printed claim, if the constants do not depend on `b`.

*The other reading.* If `C_σ` can depend on `b`, then the statement holds for one step in the model of this file (`dpClipOne_dp`, with
`C_ε = 20` and `C_σ = 4 √2 b`). The printed scale is also
of the correct order if the noise is added to the mean of `b` separately clipped gradients. Algorithm 1 of the paper does not do this.

The
comparison of the definitions with the two papers is a reading. It is not a Lean theorem.

## What stays valid

* Part A: the sensitivity bound holds with the constants `removeSens` and `replaceSens`. For large batches `removeSens` is near the printed constant
  (`removeSens_le_printedSens_mul`).
* Part B: one step of the algorithm of Dp-CLIP is private with a sufficient noise scale (`dpClipOne_dp`).

## Limits

* Part A: the values are attained with free logits and free gradients. The gradient of a smooth cosine similarity is zero at the similarities
  `1` and `-1`. So for such a similarity, `n ≥ 2` and `B > 0`, the values are least upper bounds and are not attained (not in Lean). This is for
  all smooth unit embeddings in the plane, with no bound on their derivatives: embeddings that turn fast in one parameter come as near to
  the values as we want. So the printed bound is also exceeded for cosine similarities, for each `n ≥ 2` (not in Lean). For one fixed family
  of encoders the largest change can be smaller.
* Part A, the reading with a valid printed bound: the column `r` has the same probability in each row, so `p r r = p i r` (not in Lean). This is
  true if all rows have the same similarity vector. The proof of Lemma 4.5 uses one vector for all rows.
* Part A has no statement about the noise or about a privacy budget.
* Part B: the results are for one step. The file does not say that the constant `4 √2 b` is optimal. The statement for `T` steps with the
  additional factor `b` is not in Lean. arXiv 2206.13033, Lemma 3.1, prints it for DP-SGD and DP-NSGD.
* Part B: the value `δ = 1/100` is not the reason of the failure. For `δ = 1/(2n)`, the value in the experiments of the paper, the printed `σ` also
  goes to `0` for `b → ∞` (not in Lean). Theorem 5.4 of the paper uses the same formula for `σ` with `b = ⌈ν n⌉`. This file has no statement
  about it.

## Earlier work

* Part A, the exact values for the two relations, and the difference to Lemma 4.5: NOT FOUND in the inspected sources.
* Part B, a report that the factor `b` is missing in Proposition 3.1: NOT FOUND in the inspected sources. The formula with the factor `b`: KNOWN.
  Lemma 3.1 of arXiv 2206.13033 prints `σ ≥ c₂ b √(T log (1/δ)) / (n ε)` for `T` steps, for `b < n / 10` and `ε < c₁ b² T / n²`. The lemma is for
  DP-SGD and DP-NSGD, which clip or normalize the gradient of each record. It does not name one clip for the whole batch. Its proof
  (Appendix E) is for the Gaussian mechanism with batches without replacement. The proof of Proposition C.3 of Dp-CLIP refers to a similar
  argument. That the norm of a batch gradient that is clipped once is at most `c` for each batch size: KNOWN (arXiv 2604.26467, version 2,
  Section II-B2). The bound `2 c` for the sensitivity of such a batch gradient: KNOWN (arXiv 2212.05796; the proof of Proposition C.3 of
  Dp-CLIP; arXiv 2604.26467; for one clipped group of a sum of groups also arXiv 2612.19012, Lemma S1).
* The amplification theorem for replacement (`Indist.mix_amplify_replace_same` of the library) and the classical Gaussian calibration
  (`noisyEmbedding_classical` of the library): KNOWN. `dpClipOne_dp` is a version of the known formula with an explicit constant for `T = 1`. It
  FOLLOWS EASILY from them.
* The search is not complete.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DPLean.LogitLoss

/-! ## Part A: clipped similarity gradients -/

section Contrastive

variable {ι : Type*} [DecidableEq ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The contrastive loss of the row `i` in the batch `S` for the logits `s`: minus the logarithm of the softmax probability of the own
column `i`. -/
noncomputable def rowLoss (S : Finset ι) (i : ι) (s : ι → ℝ) : ℝ :=
  -Real.log (Real.exp (s i) / ∑ k ∈ S, Real.exp (s k))

/-- The coefficient `p i j - 1{i = j}` of the logit `z i j`. Here `p i j` is the softmax probability of the column `j` in the row `i`, over
the batch `S`. -/
noncomputable def logitCoef (S : Finset ι) (z : ι → ι → ℝ) (i j : ι) : ℝ :=
  Real.exp (z i j) / ∑ k ∈ S, Real.exp (z i k) - if i = j then 1 else 0

/-- The batch gradient of Logit-DP before the noise: the sum of the clipped similarity gradients `g i j` with the coefficients
`p i j - 1{i = j}`. For a smaller batch the softmax probabilities are different. -/
noncomputable def batchGrad (S : Finset ι) (z : ι → ι → ℝ) (g : ι → ι → E) : E :=
  ∑ i ∈ S, ∑ j ∈ S, logitCoef S z i j • g i j

/-- The largest softmax probability for `n` logits in `[-1/τ, 1/τ]`. -/
noncomputable def pMax (n : ℕ) (τ : ℝ) : ℝ := Real.exp (2 / τ) / (Real.exp (2 / τ) + (n - 1))

/-- The smallest softmax probability for `n` logits in `[-1/τ, 1/τ]`. -/
noncomputable def pMin (n : ℕ) (τ : ℝ) : ℝ := 1 / (1 + (n - 1) * Real.exp (2 / τ))

/-- The exact sensitivity for the removal of one of `n` records (`isGreatest_remove`). -/
noncomputable def removeSens (n : ℕ) (τ B : ℝ) : ℝ := 2 * B * ((1 - pMin n τ) + (n - 1) * pMax n τ)

/-- The exact sensitivity for the replacement of one of `n` records (`isGreatest_replace`). -/
noncomputable def replaceSens (n : ℕ) (τ B : ℝ) : ℝ := 2 * B * (2 * (1 - pMin n τ) + (n - 1) * pMax n τ)

/-- The bound that follows from Corollary 4.3 and Lemma 4.5 of arXiv 2310.03104v2 together: `B` times the number (6), for `n` and `n - 1`
records. The paper has no temperature: this is `τ = 1`. -/
noncomputable def printedSens (n : ℕ) (τ B : ℝ) : ℝ := 2 * B * (1 + (n - 2) * pMax n τ)

/-- The coefficient is the partial derivative of the loss of the row `i` for the logit `z i j`. -/
theorem hasDerivAt_rowLoss (S : Finset ι) (z : ι → ι → ℝ) {i j : ι} (hj : j ∈ S) :
    HasDerivAt (fun t => rowLoss S i (Function.update (z i) j t)) (logitCoef S z i j) (z i j) := by
  have hpos : 0 < ∑ k ∈ S, Real.exp (z i k) := sum_pos (fun _ _ => Real.exp_pos _) ⟨j, hj⟩
  have hsum : ∀ t, ∑ k ∈ S, Real.exp (Function.update (z i) j t k) =
      Real.exp t + ∑ k ∈ S.erase j, Real.exp (z i k) := fun t => by
    rw [← add_sum_erase S _ hj, Function.update_self]
    congr 1
    exact sum_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]
  have hfun : (fun t => rowLoss S i (Function.update (z i) j t)) =
      fun t => Real.log (Real.exp t + ∑ k ∈ S.erase j, Real.exp (z i k)) - Function.update (z i) j t i := by
    funext t
    have h0 : 0 < Real.exp t + ∑ k ∈ S.erase j, Real.exp (z i k) :=
      add_pos_of_pos_of_nonneg (Real.exp_pos _) (sum_nonneg fun _ _ => (Real.exp_pos _).le)
    rw [rowLoss, hsum, Real.log_div (Real.exp_pos _).ne' h0.ne', Real.log_exp]
    ring
  have e0 : Real.exp (z i j) + ∑ k ∈ S.erase j, Real.exp (z i k) = ∑ k ∈ S, Real.exp (z i k) :=
    add_sum_erase S (fun k => Real.exp (z i k)) hj
  have h1 : HasDerivAt (fun t => Real.log (Real.exp t + ∑ k ∈ S.erase j, Real.exp (z i k)))
      (Real.exp (z i j) / ∑ k ∈ S, Real.exp (z i k)) (z i j) := by
    have := ((Real.hasDerivAt_exp (z i j)).add_const (∑ k ∈ S.erase j, Real.exp (z i k))).log
      (by rw [e0]; exact hpos.ne')
    rwa [e0] at this
  have h2 : HasDerivAt (fun t => Function.update (z i) j t i) (if i = j then 1 else 0) (z i j) := by
    by_cases h : i = j
    · subst h
      simpa using hasDerivAt_id' (z i i)
    · simpa [Function.update_of_ne h, h] using hasDerivAt_const (z i j) (z i i)
  rw [hfun]
  exact h1.sub h2

/-! ### Softmax probabilities -/

omit [DecidableEq ι] in
private theorem expo_le {τ : ℝ} {s : ι → ℝ} (hs : ∀ k, |s k| ≤ 1 / τ) (j k : ι) :
    Real.exp (s j) ≤ Real.exp (2 / τ) * Real.exp (s k) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 := (abs_le.1 (hs j)).2
  have h2 := (abs_le.1 (hs k)).1
  have : 2 / τ = 1 / τ + 1 / τ := by ring
  linarith

private theorem card_erase_cast {S : Finset ι} {r : ι} (hr : r ∈ S) : ((S.erase r).card : ℝ) = (S.card : ℝ) - 1 := by
  rw [card_erase_of_mem hr, Nat.cast_sub (card_pos.2 ⟨r, hr⟩), Nat.cast_one]

omit [DecidableEq ι] in
private theorem one_le_card {S : Finset ι} {r : ι} (hr : r ∈ S) : (1 : ℝ) ≤ S.card := by
  exact_mod_cast card_pos.2 ⟨r, hr⟩

/-- Each softmax probability is at most `pMax`. -/
theorem prob_le_pMax {S : Finset ι} {τ : ℝ} {s : ι → ℝ} (hs : ∀ k, |s k| ≤ 1 / τ) {j : ι} (hj : j ∈ S) :
    Real.exp (s j) / ∑ k ∈ S, Real.exp (s k) ≤ pMax S.card τ := by
  have hpos : 0 < ∑ k ∈ S, Real.exp (s k) := sum_pos (fun _ _ => Real.exp_pos _) ⟨j, hj⟩
  have hn := one_le_card hj
  have hE := Real.exp_pos (2 / τ)
  rw [pMax, div_le_div_iff₀ hpos (by linarith), ← add_sum_erase S _ hj]
  have h : ((S.card : ℝ) - 1) * Real.exp (s j) ≤ Real.exp (2 / τ) * ∑ k ∈ S.erase j, Real.exp (s k) := by
    rw [mul_sum, ← card_erase_cast hj, ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun k _ => expo_le hs j k
  linarith

/-- Each softmax probability is at least `pMin`. -/
theorem pMin_le_prob {S : Finset ι} {τ : ℝ} {s : ι → ℝ} (hs : ∀ k, |s k| ≤ 1 / τ) {j : ι} (hj : j ∈ S) :
    pMin S.card τ ≤ Real.exp (s j) / ∑ k ∈ S, Real.exp (s k) := by
  have hpos : 0 < ∑ k ∈ S, Real.exp (s k) := sum_pos (fun _ _ => Real.exp_pos _) ⟨j, hj⟩
  have hn := one_le_card hj
  have hE := Real.exp_pos (2 / τ)
  have h0 : 0 ≤ ((S.card : ℝ) - 1) * Real.exp (2 / τ) := mul_nonneg (by linarith) hE.le
  rw [pMin, div_le_div_iff₀ (by linarith) hpos, ← add_sum_erase S _ hj]
  have h : ∑ k ∈ S.erase j, Real.exp (s k) ≤ ((S.card : ℝ) - 1) * (Real.exp (2 / τ) * Real.exp (s j)) := by
    rw [← card_erase_cast hj, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun k _ => expo_le hs k j
  linarith

omit [DecidableEq ι] in
/-- The total change of the other columns in one row, if the exponential of the logit in the changed column goes from `x` to `y`. -/
private theorem sum_abs_sub {T : Finset ι} {w : ι → ℝ} (hw : ∀ k, 0 < w k) (hT : T.Nonempty) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) :
    ∑ j ∈ T, |w j / (x + ∑ k ∈ T, w k) - w j / (y + ∑ k ∈ T, w k)| =
      |x / (x + ∑ k ∈ T, w k) - y / (y + ∑ k ∈ T, w k)| := by
  have hW : 0 < ∑ k ∈ T, w k := sum_pos (fun k _ => hw k) hT
  set W := ∑ k ∈ T, w k with hWd
  have e : ∀ j ∈ T, |w j / (x + W) - w j / (y + W)| = w j * |1 / (x + W) - 1 / (y + W)| := fun j _ => by
    rw [← abs_of_pos (hw j), ← abs_mul, abs_of_pos (hw j)]
    congr 1
    ring
  rw [sum_congr rfl e, ← sum_mul, ← hWd, ← abs_of_pos hW, ← abs_mul, abs_of_pos hW, abs_sub_comm (x / _)]
  congr 1
  have h1 : x + W ≠ 0 := by positivity
  have h2 : y + W ≠ 0 := by positivity
  field_simp
  ring

/-! ### Splitting the batch gradient at one record -/

private theorem batchGrad_split {S : Finset ι} {r : ι} (hr : r ∈ S) (z : ι → ι → ℝ) (g : ι → ι → E) :
    batchGrad S z g = ∑ j ∈ S, logitCoef S z r j • g r j +
      ∑ i ∈ S.erase r, (logitCoef S z i r • g i r + ∑ j ∈ S.erase r, logitCoef S z i j • g i j) := by
  rw [batchGrad, ← add_sum_erase S _ hr]
  congr 1
  exact sum_congr rfl fun i _ => (add_sum_erase S _ hr).symm

/-- The row `r` pays at most `2 B (1 - pMin)`. -/
private theorem norm_row_le {S : Finset ι} {r : ι} (hr : r ∈ S) {τ B : ℝ} {z : ι → ι → ℝ} {g : ι → ι → E}
    (hB : 0 ≤ B) (hz : ∀ i j, |z i j| ≤ 1 / τ) (hg : ∀ i j, ‖g i j‖ ≤ B) :
    ‖∑ j ∈ S, logitCoef S z r j • g r j‖ ≤ 2 * B * (1 - pMin S.card τ) := by
  have hpos : 0 < ∑ k ∈ S, Real.exp (z r k) := sum_pos (fun _ _ => Real.exp_pos _) ⟨r, hr⟩
  have hle : Real.exp (z r r) / ∑ k ∈ S, Real.exp (z r k) ≤ 1 := by
    rw [div_le_one hpos]
    exact single_le_sum (f := fun k => Real.exp (z r k)) (fun _ _ => (Real.exp_pos _).le) hr
  have hsum : ∑ j ∈ S, |logitCoef S z r j| = 2 * (1 - Real.exp (z r r) / ∑ k ∈ S, Real.exp (z r k)) := by
    have h1 : ∑ j ∈ S.erase r, |logitCoef S z r j| = ∑ j ∈ S.erase r, Real.exp (z r j) / ∑ k ∈ S, Real.exp (z r k) :=
      sum_congr rfl fun j hj => by
        rw [logitCoef, ite_eq_right (ne_of_mem_erase hj).symm, sub_zero]
        exact abs_of_nonneg (div_nonneg (Real.exp_pos _).le hpos.le)
    have h2 : ∑ j ∈ S, Real.exp (z r j) / ∑ k ∈ S, Real.exp (z r k) = 1 := by rw [← sum_div, div_self hpos.ne']
    rw [← add_sum_erase S _ hr] at h2
    rw [← add_sum_erase S _ hr, h1, logitCoef, ite_eq_left rfl, abs_of_nonpos (by linarith)]
    linarith
  calc ‖∑ j ∈ S, logitCoef S z r j • g r j‖ ≤ ∑ j ∈ S, |logitCoef S z r j| * B := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hg r j) (abs_nonneg _)
    _ = 2 * B * (1 - Real.exp (z r r) / ∑ k ∈ S, Real.exp (z r k)) := by rw [← sum_mul, hsum]; ring
    _ ≤ 2 * B * (1 - pMin S.card τ) := by
        have := pMin_le_prob (hz r) hr
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

omit [DecidableEq ι] in
/-- Another row pays at most `2 B pMax`: the changed column pays `p + q`, and the other columns pay `|p - q|`. -/
private theorem norm_other_row_le {T : Finset ι} {w : ι → ℝ} (hw : ∀ k, 0 < w k) (hT : T.Nonempty) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) {A B : ℝ} (hB : 0 ≤ B) (hxA : x / (x + ∑ k ∈ T, w k) ≤ A)
    (hyA : y / (y + ∑ k ∈ T, w k) ≤ A) {u v : E} (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) {g : ι → E} (hg : ∀ j, ‖g j‖ ≤ B) :
    ‖(x / (x + ∑ k ∈ T, w k)) • u - (y / (y + ∑ k ∈ T, w k)) • v +
      ∑ j ∈ T, (w j / (x + ∑ k ∈ T, w k) - w j / (y + ∑ k ∈ T, w k)) • g j‖ ≤ 2 * B * A := by
  have hW : 0 < ∑ k ∈ T, w k := sum_pos (fun k _ => hw k) hT
  have h3 : ‖∑ j ∈ T, (w j / (x + ∑ k ∈ T, w k) - w j / (y + ∑ k ∈ T, w k)) • g j‖ ≤
      |x / (x + ∑ k ∈ T, w k) - y / (y + ∑ k ∈ T, w k)| * B := by
    rw [← sum_abs_sub hw hT hx hy, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hg j) (abs_nonneg _)
  set p := x / (x + ∑ k ∈ T, w k) with hp
  set q := y / (y + ∑ k ∈ T, w k) with hq
  have hp0 : 0 ≤ p := by positivity
  have hq0 : 0 ≤ q := by positivity
  have h1 : ‖p • u‖ ≤ p * B := by
    rw [norm_smul, Real.norm_of_nonneg hp0]; exact mul_le_mul_of_nonneg_left hu hp0
  have h2 : ‖q • v‖ ≤ q * B := by
    rw [norm_smul, Real.norm_of_nonneg hq0]; exact mul_le_mul_of_nonneg_left hv hq0
  have hmax : p + q + |p - q| ≤ 2 * A := by
    rcases abs_cases (p - q) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  calc _ ≤ ‖p • u - q • v‖ + _ := norm_add_le _ _
    _ ≤ (‖p • u‖ + ‖q • v‖) + _ := by gcongr; exact norm_sub_le _ _
    _ ≤ (p * B + q * B) + |p - q| * B := by gcongr
    _ = (p + q + |p - q|) * B := by ring
    _ ≤ (2 * A) * B := mul_le_mul_of_nonneg_right hmax hB
    _ = 2 * B * A := by ring

/-- The softmax denominator, split at the column `r`. -/
private theorem sum_split {S : Finset ι} {r : ι} (hr : r ∈ S) (s : ι → ℝ) :
    ∑ k ∈ S, Real.exp (s k) = Real.exp (s r) + ∑ k ∈ S.erase r, Real.exp (s k) :=
  (add_sum_erase S (fun k => Real.exp (s k)) hr).symm

/-- **Removal of one record, upper bound.** The batch `S.erase r` computes the softmax over the remaining records. -/
theorem norm_batchGrad_sub_erase_le {S : Finset ι} {r : ι} (hr : r ∈ S) {τ B : ℝ} {z : ι → ι → ℝ} {g : ι → ι → E}
    (hB : 0 ≤ B) (hz : ∀ i j, |z i j| ≤ 1 / τ) (hg : ∀ i j, ‖g i j‖ ≤ B) :
    ‖batchGrad S z g - batchGrad (S.erase r) z g‖ ≤ removeSens S.card τ B := by
  have hrow : ∀ i ∈ S.erase r, ‖(logitCoef S z i r • g i r + ∑ j ∈ S.erase r, logitCoef S z i j • g i j) -
      ∑ j ∈ S.erase r, logitCoef (S.erase r) z i j • g i j‖ ≤ 2 * B * pMax S.card τ := fun i hi => by
    have hir := ne_of_mem_erase hi
    have hp := prob_le_pMax (hz i) hr
    rw [sum_split hr] at hp
    have h0 : (0 : ℝ) / (0 + ∑ k ∈ S.erase r, Real.exp (z i k)) ≤ pMax S.card τ := by
      rw [zero_div]
      exact le_trans (by positivity) hp
    have key := norm_other_row_le (w := fun k => Real.exp (z i k)) (fun k => Real.exp_pos _) ⟨i, hi⟩
      (Real.exp_pos (z i r)).le le_rfl hB hp h0 (hg i r) (hg i r) (hg i)
    refine le_trans (le_of_eq ?_) key
    congr 1
    rw [zero_div, zero_smul, sub_zero, add_sub_assoc, ← sum_sub_distrib]
    congr 1
    · rw [logitCoef, ite_eq_right hir, sub_zero, sum_split hr]
    · refine sum_congr rfl fun j _ => ?_
      rw [← sub_smul, logitCoef, logitCoef, sum_split hr, zero_add, sub_sub_sub_cancel_right]
  have hsplit : batchGrad S z g - batchGrad (S.erase r) z g = ∑ j ∈ S, logitCoef S z r j • g r j +
      ∑ i ∈ S.erase r, ((logitCoef S z i r • g i r + ∑ j ∈ S.erase r, logitCoef S z i j • g i j) -
        ∑ j ∈ S.erase r, logitCoef (S.erase r) z i j • g i j) := by
    rw [batchGrad_split hr, sum_sub_distrib, add_sub_assoc]
    rfl
  rw [hsplit]
  calc _ ≤ ‖∑ j ∈ S, logitCoef S z r j • g r j‖ + _ := norm_add_le _ _
    _ ≤ 2 * B * (1 - pMin S.card τ) + ∑ i ∈ S.erase r, 2 * B * pMax S.card τ :=
        add_le_add (norm_row_le hr hB hz hg) ((norm_sum_le _ _).trans (sum_le_sum hrow))
    _ = removeSens S.card τ B := by
        rw [sum_const, nsmul_eq_mul, card_erase_cast hr, removeSens]; ring

/-- **Replacement of one record, upper bound.** The two batches have the same size. All logits and gradients in the row `r` and in the
column `r` can change. -/
theorem norm_batchGrad_sub_replace_le {S : Finset ι} {r : ι} (hr : r ∈ S) {τ B : ℝ} {z z' : ι → ι → ℝ}
    {g g' : ι → ι → E} (hB : 0 ≤ B) (hz : ∀ i j, |z i j| ≤ 1 / τ) (hz' : ∀ i j, |z' i j| ≤ 1 / τ)
    (hg : ∀ i j, ‖g i j‖ ≤ B) (hg' : ∀ i j, ‖g' i j‖ ≤ B)
    (hzz : ∀ i j, i ≠ r → j ≠ r → z' i j = z i j) (hgg : ∀ i j, i ≠ r → j ≠ r → g' i j = g i j) :
    ‖batchGrad S z g - batchGrad S z' g'‖ ≤ replaceSens S.card τ B := by
  have hrow : ∀ i ∈ S.erase r, ‖(logitCoef S z i r • g i r + ∑ j ∈ S.erase r, logitCoef S z i j • g i j) -
      (logitCoef S z' i r • g' i r + ∑ j ∈ S.erase r, logitCoef S z' i j • g' i j)‖ ≤ 2 * B * pMax S.card τ := fun i hi => by
    have hir := ne_of_mem_erase hi
    have hW : ∑ k ∈ S.erase r, Real.exp (z' i k) = ∑ k ∈ S.erase r, Real.exp (z i k) :=
      sum_congr rfl fun k hk => by rw [hzz i k hir (ne_of_mem_erase hk)]
    have hp := prob_le_pMax (hz i) hr
    have hq := prob_le_pMax (hz' i) hr
    rw [sum_split hr] at hp hq
    rw [hW] at hq
    have key := norm_other_row_le (w := fun k => Real.exp (z i k)) (fun k => Real.exp_pos _) ⟨i, hi⟩
      (Real.exp_pos (z i r)).le (Real.exp_pos (z' i r)).le hB hp hq (hg i r) (hg' i r) (hg i)
    refine le_trans (le_of_eq ?_) key
    congr 1
    rw [add_sub_add_comm, ← sum_sub_distrib]
    congr 1
    · rw [logitCoef, logitCoef, ite_eq_right hir, sub_zero, sub_zero, sum_split hr, sum_split hr, hW]
    · refine sum_congr rfl fun j hj => ?_
      have hjr := ne_of_mem_erase hj
      rw [hgg i j hir hjr, ← sub_smul, logitCoef, logitCoef, sum_split hr, sum_split hr, hW, hzz i j hir hjr,
        sub_sub_sub_cancel_right]
  rw [batchGrad_split hr, batchGrad_split hr, add_sub_add_comm]
  calc _ ≤ ‖∑ j ∈ S, logitCoef S z r j • g r j - ∑ j ∈ S, logitCoef S z' r j • g' r j‖ + _ := norm_add_le _ _
    _ ≤ (2 * B * (1 - pMin S.card τ) + 2 * B * (1 - pMin S.card τ)) + ∑ i ∈ S.erase r, 2 * B * pMax S.card τ :=
        add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_row_le hr hB hz hg) (norm_row_le hr hB hz' hg')))
          (by rw [← sum_sub_distrib]; exact (norm_sum_le _ _).trans (sum_le_sum hrow))
    _ = replaceSens S.card τ B := by
        rw [sum_const, nsmul_eq_mul, card_erase_cast hr, replaceSens]; ring

/-- The two upper bounds for clipped vectors. The vectors `h i j` and `h' i j` before the clipping are arbitrary. -/
theorem norm_clippedGrad_sub_le {S : Finset ι} {r : ι} (hr : r ∈ S) {τ B : ℝ} {z z' : ι → ι → ℝ} {h h' : ι → ι → E}
    (hB : 0 ≤ B) (hz : ∀ i j, |z i j| ≤ 1 / τ) (hz' : ∀ i j, |z' i j| ≤ 1 / τ)
    (hzz : ∀ i j, i ≠ r → j ≠ r → z' i j = z i j) (hhh : ∀ i j, i ≠ r → j ≠ r → h' i j = h i j) :
    ‖batchGrad S z (fun i j => clip B (h i j)) - batchGrad (S.erase r) z (fun i j => clip B (h i j))‖ ≤
        removeSens S.card τ B ∧
      ‖batchGrad S z (fun i j => clip B (h i j)) - batchGrad S z' (fun i j => clip B (h' i j))‖ ≤ replaceSens S.card τ B :=
  ⟨norm_batchGrad_sub_erase_le hr hB hz fun _ _ => norm_clip_le hB _,
    norm_batchGrad_sub_replace_le hr hB hz hz' (fun _ _ => norm_clip_le hB _) (fun _ _ => norm_clip_le hB _) hzz
      fun i j hi hj => by rw [hhh i j hi hj]⟩

/-! ### The extreme configuration -/

/-- The sign pattern of the extreme configuration: the product of the entries of two vectors with entries `±1`. -/
def cornerSign (r i j : ι) : ℝ := (if i = r then -1 else 1) * (if j = r then 1 else -1)

/-- The logits of the extreme configuration: `-1/τ` for the pair of the record `r` with itself and for each pair of two other records, and
`1/τ` in the rest of the row `r` and of the column `r`. -/
noncomputable def cornerLogit (τ : ℝ) (r i j : ι) : ℝ := cornerSign r i j / τ

private theorem cornerSign_self (r : ι) : cornerSign r r r = -1 := by simp [cornerSign]
private theorem cornerSign_row {r j : ι} (h : j ≠ r) : cornerSign r r j = 1 := by simp [cornerSign, h]
private theorem cornerSign_col {r i : ι} (h : i ≠ r) : cornerSign r i r = 1 := by simp [cornerSign, h]
private theorem cornerSign_other {r i j : ι} (hi : i ≠ r) (hj : j ≠ r) : cornerSign r i j = -1 := by
  simp [cornerSign, hi, hj]

theorem abs_cornerSign (r i j : ι) : |cornerSign r i j| = 1 := by
  unfold cornerSign
  split_ifs <;> simp

/-- The logits of the extreme configuration are inner products of unit vectors, divided by `τ`. -/
theorem cornerLogit_eq_inner (τ : ℝ) (r : ι) : ∃ x y : ι → ℝ, (∀ i, ‖x i‖ = 1) ∧ (∀ j, ‖y j‖ = 1) ∧
    ∀ i j, cornerLogit τ r i j = inner ℝ (x i) (y j) / τ := by
  refine ⟨fun i => if i = r then -1 else 1, fun j => if j = r then 1 else -1, fun i => ?_, fun j => ?_, fun i j => ?_⟩
  · dsimp only; split_ifs <;> simp
  · dsimp only; split_ifs <;> simp
  · rw [cornerLogit, cornerSign, RCLike.inner_apply, conj_trivial, mul_comm]

theorem abs_cornerLogit {τ : ℝ} (hτ : 0 < τ) (r i j : ι) : |cornerLogit τ r i j| = 1 / τ := by
  rw [cornerLogit, abs_div, abs_cornerSign, abs_of_pos hτ]

/-- In the extreme configuration, the own softmax probability of the record `r` is `pMin`. -/
private theorem corner_prob_self {S : Finset ι} {r : ι} (hr : r ∈ S) (τ : ℝ) :
    Real.exp (cornerLogit τ r r r) / ∑ k ∈ S, Real.exp (cornerLogit τ r r k) = pMin S.card τ := by
  have hn := one_le_card hr
  have h : ∑ k ∈ S.erase r, Real.exp (cornerLogit τ r r k) = ((S.card : ℝ) - 1) * Real.exp (1 / τ) := by
    rw [sum_congr rfl fun k hk => by rw [cornerLogit, cornerSign_row (ne_of_mem_erase hk)], sum_const, nsmul_eq_mul,
      card_erase_cast hr]
  have e : Real.exp (1 / τ) = Real.exp (2 / τ) * Real.exp (-1 / τ) := by rw [← Real.exp_add]; congr 1; ring
  have h0 : 0 ≤ ((S.card : ℝ) - 1) * Real.exp (2 / τ) := mul_nonneg (by linarith) (Real.exp_pos _).le
  have h1 := Real.exp_pos (-1 / τ)
  rw [sum_split hr, h, cornerLogit, cornerSign_self, e, pMin, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- In the extreme configuration, each other row gives the column `r` the probability `pMax`. -/
private theorem corner_prob_col {S : Finset ι} {r i : ι} (hr : r ∈ S) (hi : i ≠ r) (τ : ℝ) :
    Real.exp (cornerLogit τ r i r) / ∑ k ∈ S, Real.exp (cornerLogit τ r i k) = pMax S.card τ := by
  have hn := one_le_card hr
  have h : ∑ k ∈ S.erase r, Real.exp (cornerLogit τ r i k) = ((S.card : ℝ) - 1) * Real.exp (-1 / τ) := by
    rw [sum_congr rfl fun k hk => by rw [cornerLogit, cornerSign_other hi (ne_of_mem_erase hk)], sum_const,
      nsmul_eq_mul, card_erase_cast hr]
  have e : Real.exp (1 / τ) = Real.exp (2 / τ) * Real.exp (-1 / τ) := by rw [← Real.exp_add]; congr 1; ring
  have h0 : 0 ≤ (S.card : ℝ) - 1 := by linarith
  have h1 := Real.exp_pos (-1 / τ)
  have h2 := Real.exp_pos (2 / τ)
  rw [sum_split hr, h, cornerLogit, cornerSign_col hi, e, pMax, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The coefficients of each row have the sum `0`. -/
private theorem sum_coef {S : Finset ι} {i : ι} (hi : i ∈ S) (z : ι → ι → ℝ) : ∑ j ∈ S, logitCoef S z i j = 0 := by
  have hpos : 0 < ∑ k ∈ S, Real.exp (z i k) := sum_pos (fun _ _ => Real.exp_pos _) ⟨i, hi⟩
  simp only [logitCoef]
  rw [sum_sub_distrib, ← sum_div, div_self hpos.ne', sum_ite_eq S i, ite_eq_left hi, sub_self]

/-- The batch gradient for multiples of one vector. -/
private theorem batchGrad_smul (S : Finset ι) (z s : ι → ι → ℝ) (v : E) :
    batchGrad S z (fun i j => s i j • v) = (∑ i ∈ S, ∑ j ∈ S, logitCoef S z i j * s i j) • v := by
  simp only [batchGrad, sum_smul, mul_smul]

/-- The signed coefficients of the row `r`. -/
private theorem corner_row_self {S : Finset ι} {r : ι} (hr : r ∈ S) (τ : ℝ) :
    ∑ j ∈ S, logitCoef S (cornerLogit τ r) r j * cornerSign r r j = 2 * (1 - pMin S.card τ) := by
  have h := sum_coef hr (cornerLogit τ r)
  rw [← add_sum_erase S _ hr] at h
  have hs : logitCoef S (cornerLogit τ r) r r = pMin S.card τ - 1 := by
    rw [logitCoef, corner_prob_self hr, ite_eq_left rfl]
  rw [← add_sum_erase S _ hr, cornerSign_self,
    sum_congr rfl fun j hj => by rw [cornerSign_row (ne_of_mem_erase hj), mul_one]]
  rw [hs] at h ⊢
  linarith

/-- The coefficients of another row, split at the column `r`. -/
private theorem corner_row_other {S : Finset ι} {r i : ι} (hr : r ∈ S) (hi : i ∈ S.erase r) (τ : ℝ) :
    logitCoef S (cornerLogit τ r) i r = pMax S.card τ ∧
      ∑ j ∈ S.erase r, logitCoef S (cornerLogit τ r) i j * cornerSign r i j = pMax S.card τ := by
  have hir := ne_of_mem_erase hi
  have hs : logitCoef S (cornerLogit τ r) i r = pMax S.card τ := by
    rw [logitCoef, corner_prob_col hr hir, ite_eq_right hir, sub_zero]
  have h := sum_coef (mem_of_mem_erase hi) (cornerLogit τ r)
  rw [← add_sum_erase S _ hr, hs] at h
  refine ⟨hs, ?_⟩
  rw [sum_congr rfl fun j hj => by rw [cornerSign_other hir (ne_of_mem_erase hj), mul_neg_one], sum_neg_distrib]
  linarith

private theorem pMin_le_one {n : ℕ} (hn : 1 ≤ n) (τ : ℝ) : pMin n τ ≤ 1 := by
  have h : 0 ≤ ((n : ℝ) - 1) * Real.exp (2 / τ) :=
    mul_nonneg (sub_nonneg.2 (by exact_mod_cast hn)) (Real.exp_pos _).le
  rw [pMin, div_le_one (by linarith)]
  linarith

private theorem pMax_nonneg {n : ℕ} (hn : 1 ≤ n) (τ : ℝ) : 0 ≤ pMax n τ := by
  have h : 0 ≤ (n : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hn)
  have := Real.exp_pos (2 / τ)
  exact div_nonneg this.le (by linarith)

/-- The batch gradient of the extreme configuration, with the record `r`. -/
private theorem batchGrad_corner {S : Finset ι} {r : ι} (hr : r ∈ S) (τ : ℝ) (v : E) :
    batchGrad S (cornerLogit τ r) (fun i j => cornerSign r i j • v) =
      (2 * ((1 - pMin S.card τ) + ((S.card : ℝ) - 1) * pMax S.card τ)) • v := by
  rw [batchGrad_smul, ← add_sum_erase S _ hr, corner_row_self hr]
  congr 1
  rw [sum_congr rfl fun i hi => by
    rw [← add_sum_erase S _ hr, (corner_row_other hr hi τ).1, (corner_row_other hr hi τ).2,
      cornerSign_col (ne_of_mem_erase hi)], sum_const, nsmul_eq_mul, card_erase_cast hr]
  ring

/-- **Removal of one record: the value is attained**, for each vector `v`. All gradients are `v` or `-v`. -/
theorem norm_batchGrad_sub_erase_corner {S : Finset ι} {r : ι} (hr : r ∈ S) (τ : ℝ) (v : E) :
    ‖batchGrad S (cornerLogit τ r) (fun i j => cornerSign r i j • v) -
      batchGrad (S.erase r) (cornerLogit τ r) (fun i j => cornerSign r i j • v)‖ = removeSens S.card τ ‖v‖ := by
  have hn : 1 ≤ S.card := card_pos.2 ⟨r, hr⟩
  have h1 := pMin_le_one hn τ
  have h2 := pMax_nonneg hn τ
  have h3 := one_le_card hr
  have h0 : batchGrad (S.erase r) (cornerLogit τ r) (fun i j => cornerSign r i j • v) = 0 := by
    rw [batchGrad_smul, sum_eq_zero, zero_smul]
    intro i hi
    rw [sum_congr rfl fun j hj => by rw [cornerSign_other (ne_of_mem_erase hi) (ne_of_mem_erase hj), mul_neg_one],
      sum_neg_distrib, sum_coef hi, neg_zero]
  rw [h0, sub_zero, batchGrad_corner hr, norm_smul, Real.norm_of_nonneg
    (mul_nonneg zero_le_two (add_nonneg (by linarith) (mul_nonneg (by linarith) h2))), removeSens]
  ring

/-- The gradients of the neighbour in the extreme replacement: the sign changes in the row and in the column of `r`. -/
def cornerSignFlip (r i j : ι) : ℝ := if i = r ∨ j = r then -cornerSign r i j else cornerSign r i j

theorem abs_cornerSignFlip (r i j : ι) : |cornerSignFlip r i j| = 1 := by
  unfold cornerSignFlip
  split_ifs <;> simp [abs_cornerSign]

/-- **Replacement of one record: the value is attained**, for each vector `v`. The logits do not change. The gradients change their sign in
the row `r` and in the column `r`. -/
theorem norm_batchGrad_sub_replace_corner {S : Finset ι} {r : ι} (hr : r ∈ S) (τ : ℝ) (v : E) :
    ‖batchGrad S (cornerLogit τ r) (fun i j => cornerSign r i j • v) -
      batchGrad S (cornerLogit τ r) (fun i j => cornerSignFlip r i j • v)‖ = replaceSens S.card τ ‖v‖ := by
  have hn : 1 ≤ S.card := card_pos.2 ⟨r, hr⟩
  have h1 := pMin_le_one hn τ
  have h2 := pMax_nonneg hn τ
  have h3 := one_le_card hr
  have h0 : batchGrad S (cornerLogit τ r) (fun i j => cornerSignFlip r i j • v) = (-(2 * (1 - pMin S.card τ))) • v := by
    rw [batchGrad_smul, ← add_sum_erase S _ hr, sum_eq_zero (s := S.erase r), add_zero]
    · rw [← corner_row_self hr, ← sum_neg_distrib]
      congr 1
      exact sum_congr rfl fun j _ => by rw [cornerSignFlip, ite_eq_left (Or.inl rfl), mul_neg]
    · intro i hi
      have hir := ne_of_mem_erase hi
      rw [← add_sum_erase S _ hr, (corner_row_other hr hi τ).1, cornerSignFlip, ite_eq_left (Or.inr rfl),
        cornerSign_col hir, sum_congr rfl fun j hj => by
          rw [cornerSignFlip, ite_eq_right (not_or.2 ⟨hir, ne_of_mem_erase hj⟩)], (corner_row_other hr hi τ).2]
      ring
  rw [h0, batchGrad_corner hr, ← sub_smul, norm_smul, Real.norm_of_nonneg, replaceSens]
  · ring
  · have := mul_nonneg (sub_nonneg.2 h3) h2
    linarith

/-! ### The exact values -/

/-- **Removal, exact value.** `removeSens n τ B` is the largest change of the batch gradient, over all logits in `[-1/τ, 1/τ]` and all gradient
vectors with norm at most `B`. `n` is the size of the larger batch. -/
theorem isGreatest_remove [Nontrivial E] {S : Finset ι} {r : ι} (hr : r ∈ S) {τ B : ℝ} (hτ : 0 < τ) (hB : 0 ≤ B) :
    IsGreatest {x : ℝ | ∃ (z : ι → ι → ℝ) (g : ι → ι → E), (∀ i j, |z i j| ≤ 1 / τ) ∧ (∀ i j, ‖g i j‖ ≤ B) ∧
      x = ‖batchGrad S z g - batchGrad (S.erase r) z g‖} (removeSens S.card τ B) := by
  constructor
  · obtain ⟨v, hv⟩ := exists_norm_eq E hB
    refine ⟨cornerLogit τ r, fun i j => cornerSign r i j • v, fun i j => (abs_cornerLogit hτ r i j).le, fun i j => ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_cornerSign, one_mul, hv]
    · rw [norm_batchGrad_sub_erase_corner hr, hv]
  · rintro x ⟨z, g, hz, hg, rfl⟩
    exact norm_batchGrad_sub_erase_le hr hB hz hg

/-- **Replacement, exact value.** `replaceSens n τ B` is the largest change of the batch gradient for two batches of `n` records that agree
outside the record `r`. -/
theorem isGreatest_replace [Nontrivial E] {S : Finset ι} {r : ι} (hr : r ∈ S) {τ B : ℝ} (hτ : 0 < τ) (hB : 0 ≤ B) :
    IsGreatest {x : ℝ | ∃ (z z' : ι → ι → ℝ) (g g' : ι → ι → E),
      ((∀ i j, |z i j| ≤ 1 / τ) ∧ (∀ i j, |z' i j| ≤ 1 / τ) ∧ (∀ i j, ‖g i j‖ ≤ B) ∧ (∀ i j, ‖g' i j‖ ≤ B)) ∧
      (∀ i j, i ≠ r → j ≠ r → z' i j = z i j ∧ g' i j = g i j) ∧
      x = ‖batchGrad S z g - batchGrad S z' g'‖} (replaceSens S.card τ B) := by
  constructor
  · obtain ⟨v, hv⟩ := exists_norm_eq E hB
    refine ⟨cornerLogit τ r, cornerLogit τ r, fun i j => cornerSign r i j • v, fun i j => cornerSignFlip r i j • v,
      ⟨fun i j => (abs_cornerLogit hτ r i j).le, fun i j => (abs_cornerLogit hτ r i j).le, fun i j => ?_, fun i j => ?_⟩,
      fun i j hi hj => ⟨rfl, ?_⟩, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_cornerSign, one_mul, hv]
    · rw [norm_smul, Real.norm_eq_abs, abs_cornerSignFlip, one_mul, hv]
    · simp only [cornerSignFlip, ite_eq_right (not_or.2 ⟨hi, hj⟩)]
    · rw [norm_batchGrad_sub_replace_corner hr, hv]
  · rintro x ⟨z, z', g, g', ⟨hz, hz', hg, hg'⟩, h, rfl⟩
    exact norm_batchGrad_sub_replace_le hr hB hz hz' hg hg' (fun i j hi hj => (h i j hi hj).1)
      fun i j hi hj => (h i j hi hj).2

/-! ### The printed constant -/

/-- For at least two records, the smallest probability is below the largest one. -/
theorem pMin_lt_pMax {n : ℕ} (hn : 2 ≤ n) {τ : ℝ} (hτ : 0 < τ) : pMin n τ < pMax n τ := by
  have h : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hE : 1 < Real.exp (2 / τ) := Real.one_lt_exp_iff.2 (by positivity)
  have h0 : 0 < ((n : ℝ) - 1) * Real.exp (2 / τ) := by positivity
  rw [pMin, pMax, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos (by linarith : (0 : ℝ) < (n : ℝ) - 1) (by nlinarith : 0 < Real.exp (2 / τ) ^ 2 - 1)]

/-- The exact value minus the printed one. -/
theorem removeSens_sub_printedSens (n : ℕ) (τ B : ℝ) :
    removeSens n τ B - printedSens n τ B = 2 * B * (pMax n τ - pMin n τ) := by
  rw [removeSens, printedSens]; ring

/-- The printed bound is the formula of `removeSens` with `pMax` in the place of `pMin`. -/
theorem printedSens_eq (n : ℕ) (τ B : ℝ) : printedSens n τ B = 2 * B * ((1 - pMax n τ) + (n - 1) * pMax n τ) := by
  rw [printedSens]; ring

/-- The printed bound is strictly below the exact value, for each `n ≥ 2`. -/
theorem printedSens_lt_removeSens {n : ℕ} (hn : 2 ≤ n) {τ B : ℝ} (hτ : 0 < τ) (hB : 0 < B) :
    printedSens n τ B < removeSens n τ B := by
  have h := removeSens_sub_printedSens n τ B
  have h1 : 0 < 2 * B * (pMax n τ - pMin n τ) := mul_pos (by linarith) (sub_pos.2 (pMin_lt_pMax hn hτ))
  linarith

/-- The additional cost of a replacement. -/
theorem replaceSens_sub_removeSens (n : ℕ) (τ B : ℝ) :
    replaceSens n τ B - removeSens n τ B = 2 * B * (1 - pMin n τ) := by
  rw [removeSens, replaceSens]; ring

/-- **The inequality as printed fails** for each batch size `n ≥ 2`, each `τ > 0` and each `B > 0`. The paper has `τ = 1`. -/
theorem exists_printedSens_lt [Nontrivial E] {S : Finset ι} {r : ι} (hr : r ∈ S) (hS : 2 ≤ S.card) {τ B : ℝ} (hτ : 0 < τ)
    (hB : 0 < B) : ∃ (z : ι → ι → ℝ) (g : ι → ι → E), (∀ i j, |z i j| ≤ 1 / τ) ∧ (∀ i j, ‖g i j‖ ≤ B) ∧
      printedSens S.card τ B < ‖batchGrad S z g - batchGrad (S.erase r) z g‖ := by
  obtain ⟨z, g, hz, hg, h⟩ := (isGreatest_remove (E := E) hr hτ hB.le).1
  exact ⟨z, g, hz, hg, h ▸ printedSens_lt_removeSens hS hτ hB⟩

/-- The relative difference between the exact value and the printed one is at most `1 / (n - 1)`, for each temperature. -/
theorem removeSens_le_printedSens_mul {n : ℕ} (hn : 2 ≤ n) {τ B : ℝ} (hB : 0 ≤ B) :
    removeSens n τ B ≤ (1 + 1 / ((n : ℝ) - 1)) * printedSens n τ B := by
  have h : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hE := Real.exp_pos (2 / τ)
  have h1 : 0 ≤ pMin n τ := by rw [pMin]; positivity
  have h2 : pMax n τ ≤ 1 := by rw [pMax, div_le_one (by linarith)]; linarith
  have h3 : pMax n τ - pMin n τ ≤ 1 / ((n : ℝ) - 1) * (1 + ((n : ℝ) - 2) * pMax n τ) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ h]
    nlinarith [mul_nonneg h1 h.le]
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 2 * B)
  have h5 := removeSens_sub_printedSens n τ B
  have h6 : 1 / ((n : ℝ) - 1) * printedSens n τ B =
      2 * B * (1 / ((n : ℝ) - 1) * (1 + ((n : ℝ) - 2) * pMax n τ)) := by rw [printedSens]; ring
  linarith

/-- **The formula of Algorithm 1 of arXiv 2310.03104v2, with the values from the proof of Lemma 4.5, is also below the exact value.** The
algorithm uses `n L` in the place of `(n - 1) L`. The values `G₁`, `G₂`, `L` of the proof are for one common logit vector, and the largest value
of the sum adds `B * pMax n 1` to the printed bound. The theorem says nothing about other inputs `G₁`, `G₂`, `L` of the algorithm. -/
theorem algorithmConstant_lt_removeSens {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 0 < B) :
    printedSens n 1 B + B * pMax n 1 < removeSens n 1 B := by
  have h := removeSens_sub_printedSens n 1 B
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hE : 2 < Real.exp (2 / 1) := by have := Real.add_one_lt_exp (x := 2 / 1) (by norm_num); linarith
  have key : 2 * pMin n 1 < pMax n 1 := by
    rw [pMin, pMax, mul_one_div, div_lt_div_iff₀ (by nlinarith) (by linarith)]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < (n : ℝ) - 1) (by nlinarith : 0 < Real.exp (2 / 1) ^ 2 - 2 * Real.exp (2 / 1)),
      mul_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) - 2) (by linarith : (0 : ℝ) ≤ Real.exp (2 / 1) - 2)]
  nlinarith [mul_pos hB (sub_pos.2 key)]

/-- Bounds that do not depend on the batch size. -/
theorem removeSens_le_uniform {n : ℕ} (hn : 1 ≤ n) {τ B : ℝ} (hB : 0 ≤ B) :
    removeSens n τ B ≤ 2 * B * (1 + Real.exp (2 / τ)) ∧ replaceSens n τ B ≤ 2 * B * (2 + Real.exp (2 / τ)) := by
  have h : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hn)
  have hE := Real.exp_pos (2 / τ)
  have h1 : 0 ≤ pMin n τ := by rw [pMin]; positivity
  have h2 : ((n : ℝ) - 1) * pMax n τ ≤ Real.exp (2 / τ) := by
    rw [pMax, mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) (by linarith), mul_le_mul_of_nonneg_left (by linarith) (by linarith)⟩

end Contrastive

/-! ## Part B: one clip for the whole batch gradient

### Uniform mixtures and uniform batches -/

section Uniform

variable {Ω α : Type*} [MeasurableSpace Ω]

/-- The uniform mixture of the laws `μ S` for `S ∈ A`. -/
noncomputable def unifMix (A : Finset α) (μ : α → Measure Ω) : Measure Ω := (A.card : ℝ≥0∞)⁻¹ • ∑ S ∈ A, μ S

private theorem unifMix_apply (A : Finset α) (μ : α → Measure Ω) (U : Set Ω) :
    unifMix A μ U = (A.card : ℝ≥0∞)⁻¹ * ∑ S ∈ A, μ S U := by
  simp [unifMix, Measure.smul_apply, Measure.finsetSum_apply]

private theorem card_inv_mul {A : Finset α} (hA : A.Nonempty) : (A.card : ℝ≥0∞)⁻¹ * A.card = 1 :=
  ENNReal.inv_mul_cancel (by exact_mod_cast hA.card_ne_zero) (ENNReal.natCast_ne_top _)

private theorem unifMix_const {A : Finset α} (hA : A.Nonempty) {μ : α → Measure Ω} {ν : Measure Ω}
    (h : ∀ S ∈ A, μ S = ν) : unifMix A μ = ν := by
  ext U _
  rw [unifMix_apply, sum_congr rfl fun S hS => by rw [h S hS], sum_const, nsmul_eq_mul, ← mul_assoc, card_inv_mul hA,
    one_mul]

/-- If all pairs of components are `(ε, δ)`-close, then the two uniform mixtures are `(ε, δ)`-close. -/
private theorem indist_unifMix {β : Type*} {A : Finset α} {A' : Finset β} (hA : A.Nonempty) (hA' : A'.Nonempty) {ε : ℝ}
    {δ : ℝ≥0∞} {μ : α → Measure Ω} {ν : β → Measure Ω}
    (h : ∀ S ∈ A, ∀ S' ∈ A', Indist (Curve.approx ε δ) (μ S) (ν S')) :
    Indist (Curve.approx ε δ) (unifMix A μ) (unifMix A' ν) := by
  intro U hU
  have h1 : ∀ S' ∈ A', ν S' U ≤ ENNReal.ofReal (Real.exp ε) * unifMix A μ U + δ := fun S' hS' => by
    calc ν S' U = (A.card : ℝ≥0∞)⁻¹ * ∑ _S ∈ A, ν S' U := by
          rw [sum_const, nsmul_eq_mul, ← mul_assoc, card_inv_mul hA, one_mul]
      _ ≤ (A.card : ℝ≥0∞)⁻¹ * ∑ S ∈ A, (ENNReal.ofReal (Real.exp ε) * μ S U + δ) := by
          gcongr with S hS
          exact h S hS S' hS' hU
      _ = ENNReal.ofReal (Real.exp ε) * unifMix A μ U + δ := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_add, ← mul_assoc _ _ δ, card_inv_mul hA, one_mul,
            unifMix_apply, ← mul_sum]
          ring
  rw [Curve.approx_apply, unifMix_apply A' ν]
  calc (A'.card : ℝ≥0∞)⁻¹ * ∑ S' ∈ A', ν S' U
      ≤ (A'.card : ℝ≥0∞)⁻¹ * ∑ _S' ∈ A', (ENNReal.ofReal (Real.exp ε) * unifMix A μ U + δ) := by
        gcongr with S' hS'
        exact h1 S' hS'
    _ = _ := by rw [sum_const, nsmul_eq_mul, ← mul_assoc, card_inv_mul hA', one_mul]

/-- The number of batches of size `b` that do not contain the record `r`. -/
private theorem card_out {n b : ℕ} (r : Fin n) :
    (((univ : Finset (Fin n)).powersetCard b).filter fun S => r ∉ S).card = (n - 1).choose b := by
  have : ((univ : Finset (Fin n)).powersetCard b).filter (fun S => r ∉ S) = (univ.erase r).powersetCard b := by
    ext S
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, subset_erase]
    tauto
  rw [this, card_powersetCard, card_erase_of_mem (mem_univ r), card_univ, Fintype.card_fin]

/-- The two groups of batches: their sizes are the fractions `b / n` and `1 - b / n` of all batches. -/
private theorem card_in_out {n b : ℕ} (hbn : b < n) (r : Fin n) :
    ((((univ : Finset (Fin n)).powersetCard b).filter fun S => r ∉ S).card : ℝ) = (1 - (b : ℝ) / n) * n.choose b ∧
    ((((univ : Finset (Fin n)).powersetCard b).filter fun S => r ∈ S).card : ℝ) = (b : ℝ) / n * n.choose b := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le b).trans_lt hbn
  have h1 : ((((univ : Finset (Fin n)).powersetCard b).filter fun S => r ∉ S).card : ℝ) =
      (1 - (b : ℝ) / n) * n.choose b := by
    rw [card_out]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := Nat.choose_mul_succ_eq m b
    have h' : (m.choose b : ℝ) * ((m + 1 : ℕ) : ℝ) = ((m + 1).choose b : ℝ) * (((m + 1 : ℕ) : ℝ) - b) := by
      rw [← Nat.cast_sub hbn.le]; exact_mod_cast h
    rw [Nat.add_sub_cancel, one_sub_div hn.ne', div_mul_eq_mul_div, eq_div_iff hn.ne', h']
    ring
  refine ⟨h1, ?_⟩
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)).powersetCard b) (fun S => r ∈ S)
  rw [card_powersetCard, card_univ, Fintype.card_fin] at h2
  have h3 : ((((univ : Finset (Fin n)).powersetCard b).filter fun S => r ∈ S).card : ℝ) +
      ((((univ : Finset (Fin n)).powersetCard b).filter fun S => r ∉ S).card : ℝ) = n.choose b := by exact_mod_cast h2
  rw [h1] at h3
  linarith

private theorem out_nonempty {n b : ℕ} (hbn : b < n) (r : Fin n) :
    (((univ : Finset (Fin n)).powersetCard b).filter fun S => r ∉ S).Nonempty := by
  rw [← card_pos, card_out]
  exact Nat.choose_pos (by omega)

private theorem in_nonempty {n b : ℕ} (hb : 0 < b) (hbn : b < n) (r : Fin n) :
    (((univ : Finset (Fin n)).powersetCard b).filter fun S => r ∈ S).Nonempty := by
  have h := (card_in_out hbn r).2
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le b).trans_lt hbn
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hc : (0 : ℝ) < n.choose b := by exact_mod_cast Nat.choose_pos hbn.le
  have : (0 : ℝ) < (((univ : Finset (Fin n)).powersetCard b).filter fun S => r ∈ S).card := by rw [h]; positivity
  exact card_pos.1 (by exact_mod_cast this)

/-- A uniform batch of size `b` contains the record `r` with probability `b / n`. -/
private theorem unifMix_split {n b : ℕ} (hb : 0 < b) (hbn : b < n) (r : Fin n) (μ : Finset (Fin n) → Measure Ω) :
    unifMix ((univ : Finset (Fin n)).powersetCard b) μ = mix (ENNReal.ofReal ((b : ℝ) / n))
      (unifMix (((univ : Finset (Fin n)).powersetCard b).filter fun S => r ∉ S) μ)
      (unifMix (((univ : Finset (Fin n)).powersetCard b).filter fun S => r ∈ S) μ) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le b).trans_lt hbn
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hq1 : (b : ℝ) / n < 1 := by rw [div_lt_one hn]; exact_mod_cast hbn
  have hc : (0 : ℝ) < n.choose b := by exact_mod_cast Nat.choose_pos hbn.le
  obtain ⟨h1, h2⟩ := card_in_out hbn r
  have hcast : ∀ k : ℕ, 0 < (k : ℝ) → (k : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((k : ℝ)⁻¹) := fun k hk => by
    rw [ENNReal.ofReal_inv_of_pos hk, ENNReal.ofReal_natCast]
  have h1' := h1 ▸ mul_pos (sub_pos.2 hq1) hc
  have h2' := h2 ▸ mul_pos (div_pos hb' hn) hc
  ext U _
  rw [mix_apply, unifMix_apply, unifMix_apply, unifMix_apply, ← mul_assoc, ← mul_assoc, hcast _ h1', hcast _ h2',
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity), ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_mul (by positivity), h1, h2, card_powersetCard, card_univ, Fintype.card_fin, hcast _ hc]
  have e1 : (1 - (b : ℝ) / n) * ((1 - (b : ℝ) / n) * n.choose b)⁻¹ = (n.choose b : ℝ)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (sub_pos.2 hq1).ne', one_mul]
  have e2 : (b : ℝ) / n * ((b : ℝ) / n * n.choose b)⁻¹ = (n.choose b : ℝ)⁻¹ := by
    field_simp
  rw [e1, e2, ← mul_add, add_comm (∑ S ∈ _, μ S U)]
  congr 1
  exact (sum_filter_add_sum_filter_not _ (fun S => r ∈ S) fun S => μ S U).symm

end Uniform

/-! ### One step with one clip for the batch -/

section BatchClip

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The noisy batch gradient of one step. A batch `S` of exactly `b` of the `n` records is drawn uniformly (without replacement). `G S` is the
gradient of the whole batch. It is clipped *once* to the norm `c`. The noise is `σ c N(0, I)`. -/
noncomputable def batchClipStep {n : ℕ} (b : ℕ) (c σ : ℝ) (G : Finset (Fin n) → E) : Measure E :=
  unifMix ((univ : Finset (Fin n)).powersetCard b) fun S => noisyEmbedding (σ * c) (clip c (G S))

/-- The noise multiplier as printed in Proposition 3.1 of arXiv 2306.08173v2: `C_σ √(T log (1/δ)) / (n ε)`. The batch size is not in the
formula. -/
noncomputable def dpClipSigma (Cσ : ℝ) (n T : ℕ) (δ ε : ℝ) : ℝ := Cσ * √(T * Real.log (1 / δ)) / (n * ε)

omit [BorelSpace E] in
/-- The step is a mixture of two laws if the batch gradient depends only on the presence of the record `r`. -/
theorem batchClipStep_eq_mix {n b : ℕ} (hb : 0 < b) (hbn : b < n) (r : Fin n) {c σ : ℝ} {G : Finset (Fin n) → E} {v w : E}
    (hv : ∀ S, S.card = b → r ∈ S → G S = v) (hw : ∀ S, S.card = b → r ∉ S → G S = w) :
    batchClipStep b c σ G = mix (ENNReal.ofReal ((b : ℝ) / n)) (noisyEmbedding (σ * c) (clip c w))
      (noisyEmbedding (σ * c) (clip c v)) := by
  rw [batchClipStep, unifMix_split hb hbn r, unifMix_const (out_nonempty hbn r) (ν := noisyEmbedding (σ * c) (clip c w)),
    unifMix_const (in_nonempty hb hbn r) (ν := noisyEmbedding (σ * c) (clip c v))]
  · intro S hS
    simp only [mem_filter, mem_powersetCard] at hS
    rw [hv S hS.1.2 hS.2]
  · intro S hS
    simp only [mem_filter, mem_powersetCard] at hS
    rw [hw S hS.1.2 hS.2]

/-! ### Chebyshev -/

/-- On the real line `noisyEmbedding s m` is the normal law `N(m, s²)`. -/
private theorem noisyEmbedding_real (s m : ℝ) : noisyEmbedding s m = gaussianReal m (s ^ 2).toNNReal := by
  rw [noisyEmbedding, Paper.isoGaussian_real, gaussianReal_map_const_add, zero_add]

/-- Chebyshev's inequality for one normal law. -/
private theorem chebyshev (s m : ℝ) {t : ℝ} (ht : 0 < t) :
    noisyEmbedding s m {x : ℝ | t ≤ |x - m|} ≤ ENNReal.ofReal (s ^ 2 / t ^ 2) := by
  have h := meas_ge_le_variance_div_sq (μ := gaussianReal m (s ^ 2).toNNReal) (X := id) (memLp_id_gaussianReal 2) ht
  rw [variance_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg s)] at h
  simp only [id_eq, integral_id_gaussianReal] at h
  rwa [noisyEmbedding_real]

/-- **The test `x > c/2`.** The mixture of `N(0, σ² c²)` and `N(c, σ² c²)` with the weight `q` gives the event at least the probability
`q (1 - 4 σ²)`. The mixture with `N(-c, σ² c²)` gives it at most `4 σ²`. -/
theorem halfspace_test {c σ : ℝ} (hc : 0 < c) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ENNReal.ofReal (q * (1 - 4 * σ ^ 2)) ≤
        mix (ENNReal.ofReal q) (noisyEmbedding (σ * c) (0 : ℝ)) (noisyEmbedding (σ * c) c) {x | c / 2 < x} ∧
      mix (ENNReal.ofReal q) (noisyEmbedding (σ * c) (0 : ℝ)) (noisyEmbedding (σ * c) (-c)) {x | c / 2 < x} ≤
        ENNReal.ofReal (4 * σ ^ 2) := by
  have hA : MeasurableSet {x : ℝ | c / 2 < x} := measurableSet_lt measurable_const measurable_id
  have e : (σ * c) ^ 2 / (c / 2) ^ 2 = 4 * σ ^ 2 := by field_simp; ring
  have h0 : noisyEmbedding (σ * c) (0 : ℝ) {x | c / 2 < x} ≤ ENNReal.ofReal (4 * σ ^ 2) := by
    refine (measure_mono fun x hx => ?_).trans ((chebyshev (σ * c) 0 (half_pos hc)).trans_eq (by rw [e]))
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [sub_zero]; exact hx.le.trans (le_abs_self x)
  have h1 : noisyEmbedding (σ * c) (-c) {x | c / 2 < x} ≤ ENNReal.ofReal (4 * σ ^ 2) := by
    refine (measure_mono fun x hx => ?_).trans ((chebyshev (σ * c) (-c) (half_pos hc)).trans_eq (by rw [e]))
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact le_trans (by linarith) (le_abs_self _)
  have h2 : ENNReal.ofReal (1 - 4 * σ ^ 2) ≤ noisyEmbedding (σ * c) c {x | c / 2 < x} := by
    have h3 : noisyEmbedding (σ * c) c {x | c / 2 < x}ᶜ ≤ ENNReal.ofReal (4 * σ ^ 2) := by
      refine (measure_mono fun x hx => ?_).trans ((chebyshev (σ * c) c (half_pos hc)).trans_eq (by rw [e]))
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hx ⊢
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    have h4 := prob_compl_eq_one_sub (μ := noisyEmbedding (σ * c) c) hA.compl
    rw [compl_compl] at h4
    rw [h4, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
    exact tsub_le_tsub_left h3 1
  constructor
  · rw [mix_apply, ENNReal.ofReal_mul hq0]
    exact le_add_left (by gcongr)
  · rw [mix_apply]
    calc _ ≤ (1 - ENNReal.ofReal q) * ENNReal.ofReal (4 * σ ^ 2) + ENNReal.ofReal q * ENNReal.ofReal (4 * σ ^ 2) := by
          gcongr
      _ = ENNReal.ofReal (4 * σ ^ 2) := by
          rw [← add_mul, tsub_add_cancel_of_le (ENNReal.ofReal_le_one.2 hq1), one_mul]

/-- **The printed scale is not sufficient for the two mixtures.** For all constants `C_ε, C_σ > 0` and each sufficiently large batch size `b`,
let `n = 11 b`, `T = 1`, `δ = 1/100`, `ε = C_ε / 121`, and let `σ` be the printed multiplier. Then the laws
`(10/11) N(0, σ² c²) + (1/11) N(± c, σ² c²)` are not `(ε, δ)`-close. -/
theorem onceClipped_not_indist {Cε Cσ : ℝ} (hCε : 0 < Cε) (hCσ : 0 < Cσ) :
    ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ c : ℝ, 0 < c →
      ¬ Indist (Curve.approx (Cε / 121) (ENNReal.ofReal (1 / 100)))
        (mix (ENNReal.ofReal (1 / 11)) (noisyEmbedding (dpClipSigma Cσ (11 * b) 1 (1 / 100) (Cε / 121) * c) (0 : ℝ))
          (noisyEmbedding (dpClipSigma Cσ (11 * b) 1 (1 / 100) (Cε / 121) * c) (-c)))
        (mix (ENNReal.ofReal (1 / 11)) (noisyEmbedding (dpClipSigma Cσ (11 * b) 1 (1 / 100) (Cε / 121) * c) (0 : ℝ))
          (noisyEmbedding (dpClipSigma Cσ (11 * b) 1 (1 / 100) (Cε / 121) * c) c)) := by
  set K : ℝ := 11 * Cσ * √(Real.log 100) / Cε with hK
  set a : ℝ := Real.exp (Cε / 121) with ha
  have ha0 : 0 < a := Real.exp_pos _
  obtain ⟨m, hm⟩ := exists_nat_gt (50 * K ^ 2 * (1 / 11 + a))
  refine ⟨m + 1, fun b hb c hc h => ?_⟩
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (Nat.le_add_left 1 m).trans hb
  have hbm : 50 * K ^ 2 * (1 / 11 + a) < b := hm.trans_le (by exact_mod_cast (Nat.le_succ m).trans hb)
  have hσ : dpClipSigma Cσ (11 * b) 1 (1 / 100) (Cε / 121) = K / b := by
    rw [dpClipSigma, hK]
    push_cast
    rw [one_mul, one_div_one_div]
    field_simp
    ring
  rw [hσ] at h
  obtain ⟨h1, h2⟩ := halfspace_test (σ := K / b) hc (q := 1 / 11) (by norm_num) (by norm_num)
  have h3 := h1.trans (h (measurableSet_lt measurable_const measurable_id))
  rw [Curve.approx_apply] at h3
  have h4 : ENNReal.ofReal (1 / 11 * (1 - 4 * (K / b) ^ 2)) ≤
      ENNReal.ofReal (a * (4 * (K / b) ^ 2) + 1 / 100) := by
    rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_mul ha0.le]
    exact h3.trans (by gcongr)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  have h5 : 50 * (K / b) ^ 2 * (1 / 11 + a) < 1 := by
    rw [div_pow, mul_div_assoc', div_mul_eq_mul_div, div_lt_one (by positivity)]
    nlinarith
  nlinarith

end BatchClip


/-! ### The contrastive loss of image and text embeddings -/

section ClipLoss

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The contrastive loss of a batch `S` with the image embeddings `u i`, the text embeddings `w j` and the temperature `τ`: the mean over the
records of the row loss plus the column loss, times a factor `κ`. The factor `κ = 1` gives the loss (2) of arXiv 2306.08173v2.
The factor `κ = 1/2` gives the mean of the two directions. -/
noncomputable def clipLoss {ι : Type*} (κ τ : ℝ) (S : Finset ι) (u w : ι → V) : ℝ :=
  κ / S.card * ∑ i ∈ S, (rowLoss S i (fun j => inner ℝ (u i) (w j) / τ) + rowLoss S i (fun k => inner ℝ (u k) (w i) / τ))

/-- The batch gradient at the parameter `θ`, for a model with one real parameter. `f t x` is the image embedding and `h t x` is the text embedding
of the record `x`. The gradient reads only the records of the batch `S`. -/
noncomputable def clipGrad {X : Type*} {n : ℕ} (κ τ : ℝ) (f h : ℝ → X → V) (θ : ℝ) (D : Fin n → X) (S : Finset (Fin n)) : ℝ :=
  deriv (fun t => clipLoss κ τ S (fun i => f t (D i)) (fun i => h t (D i))) θ

/-- The law of the model after one step of Dp-CLIP: `θ₀ - η * (noisy clipped batch gradient)`. -/
noncomputable def dpClipOne {X : Type*} {n : ℕ} (κ τ : ℝ) (f h : ℝ → X → V) (θ₀ η : ℝ) (b : ℕ) (c σ : ℝ) (D : Fin n → X) :
    Measure ℝ :=
  (batchClipStep b c σ (clipGrad κ τ f h θ₀ D)).map fun y => θ₀ - η * y

/-- The loss if the similarity of the image `i` and the text `j` depends only on `i`. -/
private theorem clipLoss_of_const {ι : Type*} {S : Finset ι} (hS : S.Nonempty) (κ τ : ℝ) {u w : ι → V} {s : ι → ℝ}
    (hs : ∀ i j, inner ℝ (u i) (w j) = s i) :
    clipLoss κ τ S u w = κ / S.card * (S.card * Real.log S.card + S.card * Real.log (∑ k ∈ S, Real.exp (s k / τ)) -
      (∑ i ∈ S, s i) / τ) := by
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hpos : 0 < ∑ k ∈ S, Real.exp (s k / τ) := sum_pos (fun _ _ => Real.exp_pos _) hS
  have h1 : ∀ i, rowLoss S i (fun j => inner ℝ (u i) (w j) / τ) = Real.log S.card := fun i => by
    simp only [rowLoss, hs]
    rw [sum_const, nsmul_eq_mul, div_mul_cancel_right₀ (Real.exp_pos _).ne', Real.log_inv, neg_neg]
  have h2 : ∀ i, rowLoss S i (fun k => inner ℝ (u k) (w i) / τ) = Real.log (∑ k ∈ S, Real.exp (s k / τ)) - s i / τ := fun i => by
    simp only [rowLoss, hs]
    rw [Real.log_div (Real.exp_pos _).ne' hpos.ne', Real.log_exp, neg_sub]
  rw [clipLoss]
  congr 1
  simp only [h1, h2]
  rw [sum_add_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, sum_div]
  ring

/-- The image encoder of the example. The embedding is a unit vector in the plane. The record `none` has a fixed embedding. The embedding of the
record `some v` turns with the speed `v`. At `θ = θ₀` it is orthogonal to the text embeddings. -/
noncomputable def turnImage (θ₀ θ : ℝ) : Option ℝ → ℂ
  | none => 1
  | some v => ⟨-Real.sin (v * (θ - θ₀)), Real.cos (v * (θ - θ₀))⟩

/-- The text encoder of the example: all texts have the same fixed embedding. -/
def fixedText (_ : ℝ) (_ : Option ℝ) : ℂ := 1

/-- The data set of the example: the record `r` is `some v`, and all other records are `none`. -/
def turnData {n : ℕ} (r : Fin n) (v : ℝ) (i : Fin n) : Option ℝ := if i = r then some v else none

theorem norm_turnImage (θ₀ θ : ℝ) (x : Option ℝ) : ‖turnImage θ₀ θ x‖ = 1 := by
  cases x with
  | none => simp [turnImage]
  | some v =>
    rw [turnImage, Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
    nlinarith [Real.sin_sq_add_cos_sq (v * (θ - θ₀))]

theorem norm_fixedText (θ : ℝ) (x : Option ℝ) : ‖fixedText θ x‖ = 1 := by simp [fixedText]

theorem differentiable_turnImage (θ₀ : ℝ) (x : Option ℝ) : Differentiable ℝ fun θ => turnImage θ₀ θ x := by
  cases x with
  | none => exact differentiable_const _
  | some v =>
    have : (fun θ => turnImage θ₀ θ (some v)) = fun θ : ℝ =>
        ((-Real.sin (v * (θ - θ₀)) : ℝ) : ℂ) + ((Real.cos (v * (θ - θ₀)) : ℝ) : ℂ) * Complex.I := by
      funext θ
      rw [turnImage, Complex.mk_eq_add_mul_I]
    rw [this]
    have h1 : Differentiable ℝ fun θ : ℝ => -Real.sin (v * (θ - θ₀)) := by fun_prop
    have h2 : Differentiable ℝ fun θ : ℝ => Real.cos (v * (θ - θ₀)) := by fun_prop
    exact (Complex.ofRealCLM.differentiable.comp h1).add ((Complex.ofRealCLM.differentiable.comp h2).mul_const _)

theorem differentiable_fixedText (x : Option ℝ) : Differentiable ℝ fun θ => fixedText θ x := differentiable_const _

private theorem inner_turn (θ₀ θ : ℝ) (x y : Option ℝ) : inner ℝ (turnImage θ₀ θ x) (fixedText θ y) = (turnImage θ₀ θ x).re := by
  simp [fixedText, Complex.inner]

/-- The factor between the speed `v` and the batch gradient, for a batch of size `b`. -/
noncomputable def turnGain (κ τ : ℝ) (b : ℕ) : ℝ := κ / (b * τ) * (1 - b / (1 + (b - 1) * Real.exp (1 / τ)))

theorem turnGain_pos {κ τ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) {b : ℕ} (hb : 2 ≤ b) : 0 < turnGain κ τ b := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hE : 1 < Real.exp (1 / τ) := Real.one_lt_exp_iff.2 (by positivity)
  have h : (b : ℝ) < 1 + (b - 1) * Real.exp (1 / τ) := by nlinarith
  have h2 : (b : ℝ) / (1 + (b - 1) * Real.exp (1 / τ)) < 1 := (div_lt_one (by linarith)).2 h
  exact mul_pos (by positivity) (sub_pos.2 h2)

/-- A batch without the record `r` has gradient `0`. -/
theorem clipGrad_turn_out {n : ℕ} (κ τ θ₀ v : ℝ) {r : Fin n} {S : Finset (Fin n)} (hr : r ∉ S) :
    clipGrad κ τ (turnImage θ₀) fixedText θ₀ (turnData r v) S = 0 := by
  have h : (fun t => clipLoss κ τ S (fun i => turnImage θ₀ t (turnData r v i)) (fun i => fixedText t (turnData r v i))) =
      fun _ => clipLoss κ τ S (fun _ : Fin n => (1 : ℂ)) (fun _ => 1) := by
    funext t
    have hd : ∀ i ∈ S, turnImage θ₀ t (turnData r v i) = 1 := fun i hi => by
      rw [turnData, ite_eq_right (ne_of_mem_of_not_mem hi hr), turnImage]
    have he : ∑ k ∈ S, Real.exp (inner ℝ (turnImage θ₀ t (turnData r v k)) (1 : ℂ) / τ) =
        ∑ _k ∈ S, Real.exp (inner ℝ (1 : ℂ) (1 : ℂ) / τ) := sum_congr rfl fun k hk => by rw [hd k hk]
    simp only [clipLoss, rowLoss, fixedText]
    congr 1
    exact sum_congr rfl fun i hi => by rw [hd i hi, he]
  rw [clipGrad, h, deriv_const]

/-- A batch of size `b` with the record `r` has the gradient `v * turnGain κ τ b`. -/
theorem clipGrad_turn_in {n : ℕ} (κ τ θ₀ v : ℝ) {r : Fin n} {S : Finset (Fin n)} (hr : r ∈ S) :
    clipGrad κ τ (turnImage θ₀) fixedText θ₀ (turnData r v) S = v * turnGain κ τ S.card := by
  have hn := one_le_card hr
  have hE := Real.exp_pos (1 / τ)
  have h : (fun t => clipLoss κ τ S (fun i => turnImage θ₀ t (turnData r v i)) (fun i => fixedText t (turnData r v i))) =
      fun t => κ / S.card * (S.card * Real.log S.card + S.card *
        Real.log (Real.exp (-Real.sin (v * (t - θ₀)) / τ) + ((S.card : ℝ) - 1) * Real.exp (1 / τ)) -
          (-Real.sin (v * (t - θ₀)) + ((S.card : ℝ) - 1)) / τ) := by
    funext t
    have hs : ∀ k ∈ S.erase r, (turnImage θ₀ t (turnData r v k)).re = 1 := fun k hk => by
      rw [turnData, ite_eq_right (ne_of_mem_erase hk), turnImage, Complex.one_re]
    have hs0 : (turnImage θ₀ t (turnData r v r)).re = -Real.sin (v * (t - θ₀)) := by
      rw [turnData, ite_eq_left rfl, turnImage]
    rw [clipLoss_of_const ⟨r, hr⟩ κ τ (s := fun i => (turnImage θ₀ t (turnData r v i)).re) fun i j => inner_turn _ _ _ _,
      ← add_sum_erase S _ hr, ← add_sum_erase S _ hr, hs0, sum_congr rfl hs, sum_congr rfl fun k hk => by rw [hs k hk],
      sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_erase_cast hr, mul_one]
  have h1 : HasDerivAt (fun t => -Real.sin (v * (t - θ₀))) (-v) θ₀ := by
    exact (((hasDerivAt_id' θ₀).sub_const θ₀).const_mul v).sin.fun_neg.congr_deriv (by simp)
  have h2 : HasDerivAt (fun t => Real.exp (-Real.sin (v * (t - θ₀)) / τ) + ((S.card : ℝ) - 1) * Real.exp (1 / τ))
      (-v / τ) θ₀ := by
    have := (h1.div_const τ).exp.add_const (((S.card : ℝ) - 1) * Real.exp (1 / τ))
    simpa using this
  have hD : 0 < 1 + ((S.card : ℝ) - 1) * Real.exp (1 / τ) := by
    have : 0 ≤ ((S.card : ℝ) - 1) * Real.exp (1 / τ) := mul_nonneg (by linarith) hE.le
    linarith
  have h3 := h2.log (by simpa using hD.ne')
  have h4 := (((h3.const_mul (S.card : ℝ)).const_add ((S.card : ℝ) * Real.log S.card)).sub
    ((h1.add_const ((S.card : ℝ) - 1)).div_const τ)).const_mul (κ / S.card)
  rw [clipGrad, h]
  refine h4.deriv.trans ?_
  simp only [sub_self, mul_zero, Real.sin_zero, neg_zero, zero_div, Real.exp_zero]
  rw [turnGain]
  field_simp
  ring

private theorem clip_self_abs {c x : ℝ} (h : |x| = c) : clip c x = x := clip_of_norm_le (by rw [Real.norm_eq_abs, h])

/-- **The law of the noisy gradient in the example.** The speed `s c / turnGain κ τ b` with `s = 1` or `s = -1` gives the gradient `s c`. -/
theorem batchClipStep_turn {n b : ℕ} (hb : 2 ≤ b) (hbn : b < n) (r : Fin n) {κ τ c : ℝ} (hκ : 0 < κ) (hτ : 0 < τ)
    (hc : 0 < c) (θ₀ σ : ℝ) {s : ℝ} (hs : |s| = 1) :
    batchClipStep b c σ (clipGrad κ τ (turnImage θ₀) fixedText θ₀ (turnData r (s * c / turnGain κ τ b))) =
      mix (ENNReal.ofReal ((b : ℝ) / n)) (noisyEmbedding (σ * c) (0 : ℝ)) (noisyEmbedding (σ * c) (s * c)) := by
  have hg := turnGain_pos hκ hτ hb
  rw [batchClipStep_eq_mix (by omega) hbn r (v := s * c) (w := 0), clip_zero, clip_self_abs]
  · rw [abs_mul, hs, one_mul, abs_of_pos hc]
  · intro S hS hr
    rw [clipGrad_turn_in _ _ _ _ hr, hS, div_mul_cancel₀ _ hg.ne']
  · intro S _ hr
    exact clipGrad_turn_out _ _ _ _ hr

/-- **Proposition 3.1 of arXiv 2306.08173v2 for one step** (`T = 1`), for fixed constants `C_ε` and `C_σ`, and for models with one parameter and
unit embeddings in the plane. Both encoders can read the full record, and each `κ > 0` is permitted. The example of `dpClipOne_not_dp` with
`κ = 1` is a case of the printed statement: the text encoder is constant, and only the image encoder has the parameter.
The constants do not depend on `b`. The neighbours differ in one record. The observer sees the model
after the step. -/
def PrintedOneStep (Cε Cσ : ℝ) : Prop :=
  ∀ (n b : ℕ) (κ τ c σ ε δ θ₀ η : ℝ), 0 < b → 10 * b < n → 0 < κ → 0 < τ → 0 < c → 0 < η → 0 < ε → 0 < δ → δ < 1 →
    ε ≤ Cε * b ^ 2 * (1 : ℕ) / n ^ 2 → dpClipSigma Cσ n 1 δ ε ≤ σ →
    ∀ (X : Type) (f h : ℝ → X → ℂ), (∀ θ x, ‖f θ x‖ = 1) → (∀ θ x, ‖h θ x‖ = 1) →
      (∀ x, Differentiable ℝ fun θ => f θ x) → (∀ x, Differentiable ℝ fun θ => h θ x) →
      DP ((Grouping.record (Fin n)).Adj (α := fun _ => X) RecRel.replace) (Curve.approx ε (ENNReal.ofReal δ))
        (dpClipOne κ τ f h θ₀ η b c σ)

private theorem adj_turnData {n : ℕ} (r : Fin n) (v v' : ℝ) :
    (Grouping.record (Fin n)).Adj (α := fun _ => Option ℝ) RecRel.replace (turnData r v) (turnData r v') :=
  ⟨r, fun _ => trivial, fun i hi => by
    rw [Grouping.record_mem] at hi
    rw [turnData, turnData, ite_eq_right hi, ite_eq_right hi]⟩

/-- **The inequality as printed fails for each sufficiently large batch.** For all constants `C_ε, C_σ > 0` there is a `b₀` such that for each
`b ≥ b₀` the example violates `(ε, δ)`-DP with `n = 11 b`, `T = 1`, `δ = 1/100`, `ε = C_ε / 121` and the printed noise multiplier. The clip norm,
the temperature, the learning rate and the normalization of the loss are arbitrary. -/
theorem dpClipOne_not_dp {Cε Cσ : ℝ} (hCε : 0 < Cε) (hCσ : 0 < Cσ) :
    ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ κ τ c θ₀ η : ℝ, 0 < κ → 0 < τ → 0 < c → 0 < η →
      ¬ DP ((Grouping.record (Fin (11 * b))).Adj (α := fun _ => Option ℝ) RecRel.replace)
        (Curve.approx (Cε / 121) (ENNReal.ofReal (1 / 100)))
        (dpClipOne κ τ (turnImage θ₀) fixedText θ₀ η b c (dpClipSigma Cσ (11 * b) 1 (1 / 100) (Cε / 121))) := by
  obtain ⟨b₀, hb₀⟩ := onceClipped_not_indist hCε hCσ
  refine ⟨max b₀ 2, fun b hb κ τ c θ₀ η hκ hτ hc hη h => ?_⟩
  have hb2 : 2 ≤ b := (le_max_right _ _).trans hb
  have hbn : b < 11 * b := by omega
  set r : Fin (11 * b) := ⟨0, by omega⟩ with hr
  set σ := dpClipSigma Cσ (11 * b) 1 (1 / 100) (Cε / 121) with hσ
  refine hb₀ b ((le_max_left _ _).trans hb) c hc ?_
  have h1 := h (adj_turnData r (-1 * c / turnGain κ τ b) (1 * c / turnGain κ τ b))
  have hq : ((b : ℕ) : ℝ) / ((11 * b : ℕ) : ℝ) = 1 / 11 := by
    have : (b : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  have h2 := Indist.map h1 (f := fun y => (θ₀ - y) / η) (by fun_prop)
  have hback : ∀ μ : Measure ℝ, (μ.map fun y => θ₀ - η * y).map (fun y => (θ₀ - y) / η) = μ := fun μ => by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have : (fun y => (θ₀ - y) / η) ∘ (fun y => θ₀ - η * y) = id := by
      funext y
      simp only [Function.comp, id]
      field_simp
      ring
    rw [this, Measure.map_id]
  rw [dpClipOne, dpClipOne, hback, hback, batchClipStep_turn hb2 hbn r hκ hτ hc θ₀ σ (by norm_num),
    batchClipStep_turn hb2 hbn r hκ hτ hc θ₀ σ (by norm_num), hq, neg_one_mul, one_mul] at h2
  exact h2

/-- **The statement `PrintedOneStep` does not hold, for each pair of constants.** -/
theorem not_printedOneStep {Cε Cσ : ℝ} (hCε : 0 < Cε) (hCσ : 0 < Cσ) : ¬ PrintedOneStep Cε Cσ := by
  intro H
  obtain ⟨b₀, hb₀⟩ := dpClipOne_not_dp hCε hCσ
  set b := b₀ + 1
  have hb : (0 : ℝ) < b := by positivity
  refine hb₀ b (Nat.le_succ _) 1 1 1 0 1 one_pos one_pos one_pos one_pos ?_
  refine H (11 * b) b 1 1 1 _ (Cε / 121) (1 / 100) 0 1 (Nat.succ_pos _) (by omega) one_pos one_pos one_pos one_pos
    (by positivity) (by norm_num) (by norm_num) (le_of_eq ?_) le_rfl (Option ℝ) (turnImage 0) fixedText (norm_turnImage 0)
    norm_fixedText (differentiable_turnImage 0) differentiable_fixedText
  push_cast
  field_simp
  norm_num

/-- There are no universal constants for the printed statement with `T = 1`. -/
theorem not_exists_printed_constants : ¬ ∃ Cε Cσ : ℝ, 0 < Cε ∧ 0 < Cσ ∧ PrintedOneStep Cε Cσ := by
  rintro ⟨Cε, Cσ, h1, h2, h⟩
  exact not_printedOneStep h1 h2 h

end ClipLoss

/-! ### The scale with the batch size -/

section Repair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Two normal laws with means at a distance of at most `2 c` are `(ε, δ)`-close for each scale `s` above the classical one. -/
private theorem indist_of_sigma_le {c s δ ε : ℝ} (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hs : peclSigmaV2 c δ ε ≤ s) {m₁ m₂ : E} (hm : ‖m₁ - m₂‖ ≤ 2 * c) :
    Indist (Curve.approx ε (ENNReal.ofReal δ)) (noisyEmbedding s m₁) (noisyEmbedding s m₂) := by
  have hP := (peclSigma_pos hc hδ0 (hδ1.trans (by norm_num)) hε0).2
  have hs0 := hP.trans_le hs
  have hle : ε * peclSigmaV2 c δ ε / s ≤ ε := by
    rw [div_le_iff₀ hs0]; exact mul_le_mul_of_nonneg_left hs hε0.le
  have e : peclSigmaV2 c δ (ε * peclSigmaV2 c δ ε / s) = s := by
    have h1 : 2 * c * √(2 * Real.log (1.25 / δ)) = peclSigmaV2 c δ ε * ε := by rw [peclSigmaV2]; field_simp
    rw [peclSigmaV2, h1]
    field_simp
  have h := noisyEmbedding_classical hc hδ0 hδ1 (div_pos (mul_pos hε0 hP) hs0) (hle.trans hε1) hm
  rw [e] at h
  exact h.mono (Curve.approx_mono hle le_rfl)

/-- **A sufficient scale for the noisy batch gradient.** Let `10 b ≤ n`, `ε ≤ 2 b / n` and `σ ≥ 4 √2 b √(log (1/δ)) / (n ε)`. This is the printed
formula with the additional factor `b`. If two batch gradients `G` and `G'` agree on all batches without the record `r`, then the two noisy batch
gradients are `(ε, δ)`-close. For `δ ≥ 1` the statement is trivial. -/
theorem batchClipStep_indist {n b : ℕ} (hb : 0 < b) (hbn : 10 * b ≤ n) {c σ ε δ : ℝ} (hc : 0 < c) (hε0 : 0 < ε)
    (hε : ε ≤ 2 * (b / n)) (hδ0 : 0 < δ) (hσ : dpClipSigma (4 * √2 * b) n 1 δ ε ≤ σ) (r : Fin n)
    {G G' : Finset (Fin n) → E} (hG : ∀ S, r ∉ S → G S = G' S) :
    Indist (Curve.approx ε (ENNReal.ofReal δ)) (batchClipStep b c σ G) (batchClipStep b c σ G') := by
  have hbn' : b < n := by omega
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn : (0 : ℝ) < n := by exact_mod_cast hb.trans hbn'
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (b : ℝ) / n := ⟨_, rfl⟩
  have hq0 : 0 < q := hq ▸ div_pos hb' hn
  have hq1 : q ≤ 1 / 10 := by
    rw [hq, div_le_iff₀ hn]
    have : (10 : ℝ) * b ≤ n := by exact_mod_cast hbn
    linarith
  rw [← hq] at hε
  have hε₀ : 0 < ε / (2 * q) := by positivity
  have hε₁ : ε / (2 * q) ≤ 1 := by rw [div_le_one (by positivity)]; exact hε
  have pair : ∀ m₁ m₂ : E, ‖m₁‖ ≤ c → ‖m₂‖ ≤ c →
      Indist (Curve.approx (ε / (2 * q)) (ENNReal.ofReal (δ / q))) (noisyEmbedding (σ * c) m₁)
        (noisyEmbedding (σ * c) m₂) := fun m₁ m₂ h₁ h₂ => by
    rcases lt_or_ge (δ / q) 1 with hlt | hge
    · refine indist_of_sigma_le hc (by positivity) hlt hε₀ hε₁ ?_ ((norm_sub_le _ _).trans (by linarith))
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hσ hc.le)
      have hlog : Real.log (1.25 / (δ / q)) ≤ Real.log (1 / δ) := by
        refine Real.log_le_log (by positivity) ?_
        rw [div_div_eq_mul_div]
        gcongr
        linarith
      have hsq : √(2 * Real.log (1.25 / (δ / q))) ≤ √2 * √(Real.log (1 / δ)) := by
        rw [← Real.sqrt_mul zero_le_two]
        exact Real.sqrt_le_sqrt (by linarith)
      calc peclSigmaV2 c (δ / q) (ε / (2 * q)) = 4 * q * c / ε * √(2 * Real.log (1.25 / (δ / q))) := by
            rw [peclSigmaV2]; field_simp; ring
        _ ≤ 4 * q * c / ε * (√2 * √(Real.log (1 / δ))) := by gcongr
        _ = dpClipSigma (4 * √2 * b) n 1 δ ε * c := by
            rw [dpClipSigma, hq, Nat.cast_one, one_mul]; field_simp
    · intro U _
      rw [Curve.approx_apply]
      exact prob_le_one.trans (le_add_left (ENNReal.one_le_ofReal.2 hge))
  have hG' : unifMix (((univ : Finset (Fin n)).powersetCard b).filter fun S => r ∉ S)
      (fun S => noisyEmbedding (σ * c) (clip c (G S))) =
        unifMix (((univ : Finset (Fin n)).powersetCard b).filter fun S => r ∉ S)
          (fun S => noisyEmbedding (σ * c) (clip c (G' S))) := by
    rw [unifMix, unifMix, sum_congr rfl fun S hS => by rw [hG S (mem_filter.1 hS).2]]
  rw [batchClipStep, batchClipStep, unifMix_split hb hbn' r, unifMix_split hb hbn' r, hG', ← hq]
  have key := Indist.mix_amplify_replace_same hε₀.le hq0.le (hq1.trans (by norm_num))
    (indist_unifMix (out_nonempty hbn' r) (in_nonempty hb hbn' r) fun S _ S' _ =>
      pair (clip c (G' S)) (clip c (G' S')) (norm_clip_le hc.le _) (norm_clip_le hc.le _))
    (indist_unifMix (in_nonempty hb hbn' r) (in_nonempty hb hbn' r) fun S _ S' _ =>
      pair (clip c (G S)) (clip c (G' S')) (norm_clip_le hc.le _) (norm_clip_le hc.le _))
  refine key.mono (Curve.approx_mono ?_ ?_)
  · refine (log_amplify_le_mul hε₀.le hq0.le).trans ?_
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := ε / (2 * q)) (by rw [abs_of_pos hε₀]; exact hε₁)
    have h2 := (abs_le.1 h1).2
    have h3 : (ε / (2 * q)) ^ 2 ≤ ε / (2 * q) := by nlinarith
    calc q * (Real.exp (ε / (2 * q)) - 1) ≤ q * (2 * (ε / (2 * q))) :=
          mul_le_mul_of_nonneg_left (by linarith) hq0.le
      _ = ε := by field_simp
  · rw [← ENNReal.ofReal_mul hq0.le, mul_div_cancel₀ _ hq0.ne']

/-- The batch gradient depends only on the records of the batch. -/
private theorem clipGrad_congr {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ} (κ τ : ℝ)
    (f h : ℝ → X → V) (θ : ℝ) {D D' : Fin n → X} {S : Finset (Fin n)} (hD : ∀ i ∈ S, D i = D' i) :
    clipGrad κ τ f h θ D S = clipGrad κ τ f h θ D' S := by
  have e : (fun t => clipLoss κ τ S (fun i => f t (D i)) (fun i => h t (D i))) =
      fun t => clipLoss κ τ S (fun i => f t (D' i)) (fun i => h t (D' i)) := by
    funext t
    simp only [clipLoss, rowLoss]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [hD i hi, sum_congr rfl fun k hk => by rw [hD k hk],
      sum_congr (f := fun k => Real.exp (inner ℝ (f t (D k)) (h t (D' i)) / τ)) rfl fun k hk => by rw [hD k hk]]
  rw [clipGrad, clipGrad, e]

/-- **A sufficient scale for one step of Dp-CLIP.** The condition on `ε` is the printed one with `C_ε = 20`. The condition on `σ` is the printed one with
`4 √2 b` in the place of the constant `C_σ`. The statement holds for each model with one parameter. -/
theorem dpClipOne_dp {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n b : ℕ} (hb : 0 < b)
    (hbn : 10 * b ≤ n) {c σ ε δ : ℝ} (hc : 0 < c) (hε0 : 0 < ε) (hε : ε ≤ 20 * b ^ 2 * (1 : ℕ) / n ^ 2) (hδ0 : 0 < δ)
    (hσ : dpClipSigma (4 * √2 * b) n 1 δ ε ≤ σ) (κ τ : ℝ) (f h : ℝ → X → V) (θ₀ η : ℝ) :
    DP ((Grouping.record (Fin n)).Adj (α := fun _ => X) RecRel.replace) (Curve.approx ε (ENNReal.ofReal δ))
      (dpClipOne κ τ f h θ₀ η b c σ) := by
  rintro D D' ⟨r, -, hD⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hbn' : (10 : ℝ) * b ≤ n := by exact_mod_cast hbn
  have hε' : ε ≤ 2 * ((b : ℝ) / n) := by
    refine hε.trans ?_
    rw [Nat.cast_one, mul_one, mul_div_assoc', div_le_div_iff₀ (by positivity) hn]
    have : 0 ≤ (b : ℝ) * n * (n - 10 * b) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  refine Indist.map (batchClipStep_indist hb hbn hc hε0 hε' hδ0 hσ r fun S hS => ?_) (by fun_prop)
  exact clipGrad_congr κ τ f h θ₀ fun i hi => hD i fun hir => hS (by rw [Grouping.record_mem] at hir; exact hir ▸ hi)

end Repair

end DPLean.LogitLoss
