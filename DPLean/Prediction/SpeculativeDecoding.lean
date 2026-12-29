import DPLean.Selection.AdaptiveTruncation
import DPLean.Selection.BoxNoDominatingPair

/-!
# Speculative decoding: what the accept pattern and a rejected draft token reveal

## The setting

A target model has the law `p` for the next token. This law depends on private data. A public draft model has the law `q`. Both laws are
on one finite vocabulary. Speculative decoding draws a draft token `x` from `q` and accepts it with probability `min(1, p x / q x)`. If
the draft is rejected, it draws the output `y` from `(p - q)₊ / Z` with `Z = ∑ (p - q)₊`. (`runLaw`, `acceptProb`, `replaceLaw`.)

This is the step of Leviathan, Kalman and Matias, *Fast Inference from Transformers via Speculative Decoding* (arXiv 2211.17192v2, Section 2.3
and Algorithm 1), and of Chen et al., *Accelerating Large Language Model Decoding with Speculative Sampling* (arXiv 2302.01318v1,
Algorithm 2 and Theorem 1; there `q` is the target law and `p` is the draft law).

For neighbouring data sets the target laws are `p` and `p'`, with `p x ≤ e^ε₀ p' x` and `p' x ≤ e^ε₀ p x` for each token `x` (`RatioAdj`;
both probabilities can be `0`). So one output token alone satisfies pure `ε₀`-DP. An observer can see more than the output token:

* **View A** (`bitView`): the output token and the accept bit.
* **View B** (`draftView`): the output token, the accept bit, and also the rejected draft token.

In some systems the size or the time of network packets gives information about the accept bits. A server that runs the draft model can see
the rejected token. (These two sentences are about systems. They are not in Lean. Here the observer sees the stated outcomes exactly.)

*Only the text is released.* For one token the text has the law `p` (`tokenLaw_eq`), so the pure guarantee `ε₀` does not change. For `T ≥ 2`
tokens this file has no theorem about the text alone. If each target law depends only on the data and on the text before it, basic
composition gives `T ε₀` (not in this file). But the adaptive model of this file also permits a target law that depends on an earlier accept
bit. Then the text can show a hidden bit. Numerical (not in Lean), two symbols `0, 1` and `e^ε₀ = 2`: the first laws are `p = (2/3, 1/3)` and
`p' = q = (1/3, 2/3)`. The second target law is the same for both data sets: all mass at `0` after an accepted draft, all mass at `1` after a
rejected draft. Then the second token is `1` with probability `1/3` for `p` and with probability `0` for `p'`. So the text alone has no
finite pure parameter.

An observer of encrypted packets can get information about the accept bits without the text. (The length of the tokens can be one more side
channel. It is not in this file.) For one token, the bit alone has the same worst-case value as view A (`isGreatest_acceptBit`).

This file is about the algorithm above. It does not test a printed privacy inequality of a paper.

### Modelling choices

| Choice | In this file | Comment |
|---|---|---|
| Draft length | One draft token, then one test | A deployed sampler drafts a block. See the note below the table. |
| Acceptance and replacement | `min(1, p / q)` and `(p - q)₊ / Z` | The rule of the two papers. For `Z = 0` a rejection has probability `0`. |
| Draft model | Public: the same `q` for both data sets | Necessary. See the note below the table. |
| Neighbouring data | `p x ≤ e^ε₀ p' x` and `p' x ≤ e^ε₀ p x` for each `x` | The guarantee of the target model for one token, after each history. |
| Zero probabilities | Permitted | Positive laws: `exists_bitView_eq_pos`, and `isLUB_draftView_pos` for `ε ≥ ε₀`. |
| `T` tokens | `T` is fixed. After each history there is a new pair and a new `q` | The history contains all that the observer sees. |
| Arithmetic | Real numbers | No rounding and no pseudorandom generator. |

*Blocks.* A deployed sampler drafts a block of tokens, and it returns one additional token from `p` if it accepts the complete block. Blocks
are not in Lean. `isGreatest_draftView_adaptive_plain` permits steps without a draft, but it does not require them.

*Private draft.* The bounds for views A and B assume the same draft law `q` for both data sets. A draft model that reads the same private
prompt or the same private retrieved text as the target model can violate this. Then the accept bit alone can reveal the data completely,
also for `p = p'` (`private_draft_reveals`). The law of one output token is still `p` (`tokenLaw_eq` holds for each draft law).

## The results

*The algorithm.*

* `tokenLaw_eq`: the output token has the law `p`, for each draft law `q`.
* `bitView_true`, `bitView_false`: view A has the masses `min(p, q)` (accepted) and `(p - q)₊` (rejected).
* `draftView_inl`, `draftView_inr`: view B has the masses `min(p, q)(x)` and `(q - p)₊(x) (p - q)₊(y) / Z`.

Two tokens in the vocabulary are sufficient for the exact values of view A and for the exact view A parameter of the repair. Four tokens are
sufficient for the complete curve of view B. Three tokens are sufficient for `0 ≤ ε ≤ ε*` (`exists_draftView_ge_three` with
`draftView_le_max`; `ε*` is defined below). The upper bounds hold for each finite vocabulary.

*View A.*

* `bitView_le_gap`: for all laws `p, p', q` and each `ε ≥ 0`, the hockey-stick divergence is at most `∑ (p - p')₊`. `bitView_eq_gap`:
  equality for `q = p'`.
* `isGreatest_bitView`: for at least two tokens and each `ε ≥ 0`, the largest value over all admissible laws is `tanh (ε₀ / 2)`. The value
  does not depend on `ε`. So for `ε₀ > 0` view A has no finite pure parameter. `exists_bitView_eq_pos`: positive laws attain the value.
  `isGreatest_acceptBit`: the accept bit alone has the same largest value.
* `isGreatest_bitView_adaptive`: for `T` adaptive tokens and each `ε ≥ 0` the largest value is `1 - (1 - tanh (ε₀ / 2))^T`.

*View B, one token.* Let `V = draftCost ε₀ = 2 tanh (ε₀ / 2) / (1 + √(1 - e^(-ε₀)))` and
`W(ε) = tanh (ε₀ / 2) + (1 - e^(ε - ε₀)) / (e^ε₀ + 1)`.

* `isGreatest_draftView_all`: for at least four tokens and **each** `ε ≥ 0`, the largest value over all admissible laws is `max(V, W(ε))`.
  `draftView_le_max` and `draftView_le_draftCost` are the upper bounds, for each finite vocabulary.
* So the complete curve is known. With `r = √(1 - e^(-ε₀))` it is `W(ε)` for `0 ≤ ε ≤ ε*` and the constant `V` for `ε ≥ ε*`, with
  `ε* = ε₀ + log ((1 + 2 r) / (1 + r)²)` (`draftCost_le_iff`).
* `isGreatest_draftView_zero`: at `ε = 0` the value is `1 - e^(-ε₀)`. Three tokens are sufficient here.
* `isGreatest_draftView`: for each `ε ≥ ε₀` the value is `V`. `isLUB_draftView_pos`: for positive laws `V` is the least upper bound.
* `tanh_lt_draftCost`: for `ε₀ > 0`, `tanh (ε₀ / 2) < V < 2 tanh (ε₀ / 2)`. `tendsto_draftCost_div_tanh`: the ratio tends to `2` for
  `ε₀ → 0`.

*View B, `T` adaptive tokens.*

* `isGreatest_draftView_adaptive`: for each `ε ≥ T ε₀` the largest value is `1 - (1 - V)^T`.
* `isGreatest_draftView_adaptive_plain`: the same value if each step can be a tested draft or a plain token from `p`, by free choice. The
  proof of the lower bound tests a draft at every step. If some steps must be plain, this value is only an upper bound.

*A repair.* Accept the draft with probability `β min(1, p / q)`, `0 ≤ β < 1`, and draw the replacement from
`(p - β min(p, q)) / (1 - β ∑ min(p, q))`.

* `repair_tokenLaw_eq`: the output token has the law `p`. `repair_accept_prob`: a draft is accepted with probability `β (1 - Z)`.
* `repairBitView_le`, `isLeast_repairCost`: view A satisfies pure DP, and the smallest parameter for all admissible laws is
  `log ((e^ε₀ - β) / (1 - β))`.
* `repairDraftView_le_sharp` gives pure DP for view B of one step on every finite vocabulary. For `ε₀ ≥ 0` and `0 ≤ β < 1`, put
  `E = e^ε₀` and `t = tanh (ε₀ / 2)`. The parameter is `repairDraftCost β ε₀ = log ((E - β)² / (E (1 - β)²) · (1 + β t / (1 - β)))`.
  For at least four tokens, `isLeast_repairDraftCost` proves it is the least parameter over all neighbouring target laws and common
  public draft laws. It is at most the parameter `log ((E - β)³ / (E² (1 - β)³))` of `repairDraftView_le` (`repairDraftCost_le`).
* `dampedDraftView_not_pure`: the rule that accepts with probability `min(1, β p / q)` is different. If the rejected draft token is
  visible, it has no finite pure parameter for all admissible laws, for at least two tokens, `ε₀ > 0` and `0 < β < 1`. For view A it has the
  same pure bound as the repair (`damped_bitView_le`), and it accepts at least as often (`repair_accept_le_damped`). So the repair is for view B.

*Numbers (numerical, rounded).*

| `ε₀` | View A, each `ε ≥ 0` | View B, `ε = 0` | View B, `ε ≥ ε*` | `ε*` |
|---|---|---|---|---|
| `0.1` | `0.0500` | `0.0952` | `0.0764` | `0.0428` |
| `1` | `0.4621` | `0.6321` | `0.5149` | `0.7816` |
| `2` | `0.7616` | `0.8647` | `0.7893` | `1.7358` |

For `ε₀ = 1` view B has the values `0.5975` at `ε = 0.3` and `0.5318` at `ε = 0.7`. For `ε₀ = 0.1`, `T = 10` and `ε ≥ 1` the values are
`0.4010` (view A) and `0.5481` (view B). For the repair with `ε₀ = 0.1` and `β = 0.5` the view A parameter is `0.1909` (numerical).
For view B with at least four tokens the least parameter is about `0.3306`, compared with `0.3727` from `repairDraftView_le` (both numerical).
For two or three tokens and these values of ε₀ and β the least parameter is smaller (numerical).

## The proof

*View A.* Each token has an accepted term and a rejected term. A case distinction on the order of `p`, `p'` and `q` shows that their sum is
at most `(p - p')₊`. The total variation distance of two neighbouring laws is at most `tanh (ε₀ / 2)` (`gap_le_tanh`).

*View B, upper bounds.* The proofs treat `Z = 0` and `Z' = 0` directly, where `Z, Z'` are the two rejection probabilities. Below, `Z, Z' > 0`.

*View B, upper bound for `ε ≥ ε₀`.* The accepted runs do not contribute. Let `E = e^ε₀`,
`c = E - 1`, `t = tanh (ε₀ / 2)` and `l = min(E Z / Z', E)`. Let `a = ∑ ((q - p)₊ - (q - p')₊)₊` and `b = ∑ ((p - q)₊ - l (p' - q)₊)₊`.
(1) The divergence is at most `a + b - a b / Z`. (2) `a ≤ t`. (3) `b ≤ t`. (4) `a + b ≤ c (1 - Z)`. (5) The largest value of (1) under
these conditions is at most `V`. `E`, `t` and `V` are rational functions of `r = √(1 - e^(-ε₀))`, and the difference in step (5) is a
nonnegative multiple of a square.

*View B, upper bound for `0 ≤ ε < ε₀`.* Let `L = e^ε`, let `G` be the accepted part of the divergence, `g = c G / (E - L)`,
`d = a + Z' - Z`, and `b(l) = ∑ ((p - q)₊ - l (p' - q)₊)₊`. The divergence is at most `G + a + b(l) - a b(l) / Z` for each `l ≥ 0` with
`l Z' ≤ L Z`. The ratio bounds of the tokens and a sum over the tokens give: `a ≤ t`, `g ≤ d` and `a + E g ≤ c (1 - Z)`;
`b(l) + d ≤ t` for `l ≥ 1`; `(l - 1) (a + b(l) + E g - c (1 - Z)) ≤ (E - l) (t - b(l) - d)` for `1 ≤ l ≤ E`; and
`b(l) ≤ l b(1) + (1 - l) Z` for `0 ≤ l ≤ 1`. There are three cases.
(i) `Z' ≥ Z`, with `l = Z / Z' ≤ 1` and the last condition, and (ii) `(L / E) Z ≤ Z' ≤ Z`, with `l = L Z / Z'`: a combination of the
conditions with nonnegative multipliers gives the bound `W(ε)`. (iii) `Z' ≤ (L / E) Z`, with `l = E`: the bound and `W` are affine in `L`
for fixed `a`, `b(E)`, `g` and `Z`, so it is sufficient to look at `ε = 0` and at the crossing point `ε*`. After `ε*` the bound does not increase.

*View B, lower bounds.* With `D = 2 - r²` the example for `V` is `p = (1 - r, 1, r (1 - r), 0) / D`,
`p' = (1 / (1 + r), 1 - r², r / (1 + r), 0) / D` and `q = (1 / (1 + r), 1 - r², 0, r / (1 + r)) / D`. Three rejected runs have the total mass `V`
for `p` and the mass `0` for `p'` (`exists_draftView_ge`). The example for `W(ε)` has three tokens: `p = (1, 1, E - 1) / (E + 1)`,
`p' = (E, 1 / E, 1 - 1 / E) / (E + 1)` and `q = (E, 1, 0) / (E + 1)` (`exists_draftView_ge_three`).

*`T` tokens.* The theorem `isGreatest_adaptiveValues` of `DPLean.Selection.AdaptiveTruncation` gives the exact values.

## Limits

* The values are a worst case over all admissible laws. They are not a statement about one given pair of models or about typical text.
* For `T ≥ 2` tokens in view B the theorem of this file assumes `ε ≥ T ε₀`. The weaker condition `ε ≥ ε₀` is not sufficient: for `T = 2` and
  `ε = ε₀ = 1` the largest value is about `0.7706`, and `1 - (1 - V)²` is about `0.7647` (numerical values of the formula of
  `TwoPairs.isGreatest_two_tokens`). Three later files have more. `DPLean.Prediction.SpeculativeManyTokens`: the value `1 - (1 - V)^T` for `T ≥ 3` and
  `ε ≥ (T-2) ε₀ + ε*`, and from a smaller level that is defined by recursion. `DPLean.Prediction.SpeculativeAccount`:
  the value `1 - (1 - V)^T` for each `ε ≥ T ε*`, and an upper bound for each `T` and each real `ε`. `DPLean.Prediction.SpeculativeTwoPairs`:
  the exact value for `T = 2` and each `ε ≥ ε*`. **Open:** the exact value for `T = 2` and `0 ≤ ε < ε*`, and the complete curve for `T ≥ 3`
  and `0 ≤ ε < T ε*`.
* For fewer than four tokens in the vocabulary, `max(V, W(ε))` is an upper bound in view B. Two hand arguments (not in Lean) give the exact
  one-token values. For two tokens view B is view A, because the output after a rejection is always the other token. So the value is
  `tanh (ε₀ / 2)` for each `ε ≥ 0`. For three tokens the value is `max(tanh (ε₀ / 2), W(ε))` for each `ε ≥ 0`. Reason: the rejected runs of one
  target law have only one possible draft or only one possible output. So the rejected part of the divergence is at most `∑ (p - p')₊`. This
  gives at most `tanh (ε₀ / 2)` at `ε = ε₀`. The value at `ε = 0` is at most `1 - e^(-ε₀)`, and the divergence is convex in `e^ε`.
* `isLUB_draftView_pos` does not say whether positive laws attain `V`. For `ε ≥ ε₀ > 0` they do not (hand argument, not in Lean): equality
  needs equality in step (4) at each token, and then the bound in step (1) is strict for positive laws.
* In view B of the repair, the rejection probabilities differ by at most `β t` and each is at least `1 - β`. This gives the factor
  `1 + β t / (1 - β)` for the normalisers. The lower bound uses four tokens. It cancels the square of a positive token mass
  in the inequality for a rejected run and takes the limit as that mass tends to zero.
  For `ε₀ > 0` and `0 < β < 1`, no triple attains the full likelihood ratio on a run of positive mass (hand argument, not in Lean).
  An accepted run has ratio at most `E`. Equality in the normaliser bound on a rejected run would require `p = q`. Then the draft
  factor is at most `1`, strictly below `(E - β) / (E (1 - β))`.
* A smaller `β` does not increase the stated privacy parameters or the acceptance probability `β (1 - Z)`. The parameters decrease strictly for
  `ε₀ > 0`, and the acceptance probability for `Z < 1`. The file has no theorem about the speed.

## Earlier work

* The algorithm is KNOWN: arXiv 2211.17192v2 and arXiv 2302.01318v1, see "The setting". So is the fact that the output has the law `p`.
* That the accept pattern of speculative decoding leaks information is KNOWN. arXiv 2411.01076 describes that packet sizes show the
  accept pattern, with attacks and padding, and without differential privacy. arXiv 2410.17175 uses the time of the packets.
  arXiv 2612.26615 uses acceptance counters that the server returns, with a private draft source.
* arXiv 2610.38126v1 (28 October 2026) compares with a **public reference** instead of neighbouring data sets. Proposition 3.1: a private
  draft can reveal the private data in the rejected drafts, although the answer does not depend on them. Proposition 3.2: for a public draft
  and a private target law that is different from the draft law, the joint view of draft and answer has an infinite Rényi divergence from
  the reference (the run with the target law equal to the draft law), and an additive bound with total variation distances stays valid. This joint view is our view B, and the case `q = p'` of `bitView_eq_gap` is the same
  computation. The paper has no exact value for neighbouring laws.
* The acceptance test `min(1, β p / q)` with its residual law, for `0 < β < 1` and laws `p, q` with a common token, is the rule of k-Seq for one
  draft with `ρ = 1 / β` (arXiv 2310.15141v2, Algorithm 2 and formula (5)). Algorithm 2 prints the range `1 ≤ ρ ≤ k` for `k` drafts, and
  Theorem 1 permits each `ρ ≥ ρ*`, with `ρ* = 1` for one draft. There it is a tool for speed with several drafts. The lenience of
  arXiv 2211.17192v2, Appendix A.5, and the typical acceptance of Medusa (arXiv 2401.10774v3, Section 2.3.1) are different: they permit a
  change of the output law.
* The bound `gap_le_tanh` is KNOWN: it is the total variation bound of arXiv 1407.1338v3 (Theorem 6 and Corollary 11) for a channel with the
  two rows `p, p'`, and binary randomized response attains it. So the one-token value of view A is PARTLY KNOWN: it follows easily from this
  bound, `bitView_le_gap` and the case `q = p'` above.
* The upper bound `1 - (1 - δ)^T` for `T` adaptive tokens follows easily from arXiv 1311.0776v4, Theorem 3.3 (with `i = 0`); see
  `DPLean.Selection.AdaptiveTruncation`.
* The curve of view B for neighbouring laws, and the privacy bounds of the repair, with the least parameter of view B: NOT FOUND in the
  sources that we examined (29 December 2026). The upper bound for view B of the repair FOLLOWS EASILY from the three factors in
  "Limits". The least parameter is a small exact answer.
-/

open Finset Filter Topology

namespace DPLean

namespace SpecDecoding

/-! ### The algorithm -/

section Model

variable {Ω : Type*} [Fintype Ω]

/-- One step of a draft-and-verify sampler, as the law of its complete run. Draw a draft token `x` from `q`. Accept it with probability
`a x`: this run is `Sum.inl x`. If the draft is rejected, draw the replacement `y` from `r`: this run is `Sum.inr (x, y)`. -/
def runLaw (q a r : Ω → ℝ) : Ω ⊕ Ω × Ω → ℝ
  | .inl x => q x * a x
  | .inr (x, y) => q x * (1 - a x) * r y

/-- The output token of a run. -/
def outToken : Ω ⊕ Ω × Ω → Ω
  | .inl x => x
  | .inr (_, y) => y

/-- The output token and the accept bit of a run. The rejected draft token is deleted. -/
def hideDraft : Ω ⊕ Ω × Ω → Ω × Bool
  | .inl x => (x, true)
  | .inr (_, y) => (y, false)

/-- The law of `f z` if `z` has the law `P`. -/
def pushLaw {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) (P : α → ℝ) (b : β) : ℝ := ∑ z with f z = b, P z

/-- The acceptance probability of speculative decoding, `min(1, p x / q x)`. (For `q x = 0` the token `x` is never a draft.) -/
noncomputable def acceptProb (p q : Ω → ℝ) (x : Ω) : ℝ := min 1 (p x / q x)

/-- The mass `Z = ∑ (p - q)₊`. For two laws it is the probability of a rejection. -/
noncomputable def gap (p q : Ω → ℝ) : ℝ := ∑ x, max (p x - q x) 0

/-- The replacement law `(p - q)₊ / Z`. For `Z = 0` a rejection has probability `0`. -/
noncomputable def replaceLaw (p q : Ω → ℝ) (y : Ω) : ℝ := max (p y - q y) 0 / gap p q

/-- **View B**: the law of the complete run of speculative decoding with the target law `p` and the public draft law `q`. The observer
sees the output token, the accept bit, and also the rejected draft token. -/
noncomputable def draftView (p q : Ω → ℝ) : Ω ⊕ Ω × Ω → ℝ := runLaw q (acceptProb p q) (replaceLaw p q)

variable [DecidableEq Ω]

/-- **View A**: the law of the output token and the accept bit. -/
noncomputable def bitView (p q : Ω → ℝ) : Ω × Bool → ℝ := pushLaw hideDraft (draftView p q)

/-- The law of the output token alone. -/
noncomputable def tokenLaw (p q : Ω → ℝ) : Ω → ℝ := pushLaw outToken (draftView p q)

/-! ### The masses of a general draft-and-verify step -/

theorem pushLaw_hideDraft_true (q a r : Ω → ℝ) (y : Ω) : pushLaw hideDraft (runLaw q a r) (y, true) = q y * a y := by
  rw [pushLaw, sum_filter, Fintype.sum_sum_type]
  simp [hideDraft, runLaw]

theorem pushLaw_hideDraft_false (q a r : Ω → ℝ) (y : Ω) :
    pushLaw hideDraft (runLaw q a r) (y, false) = (∑ x, q x * (1 - a x)) * r y := by
  rw [pushLaw, sum_filter, Fintype.sum_sum_type]
  simp [Fintype.sum_prod_type, hideDraft, runLaw, sum_mul]

theorem pushLaw_outToken (q a r : Ω → ℝ) (y : Ω) :
    pushLaw outToken (runLaw q a r) y = q y * a y + (∑ x, q x * (1 - a x)) * r y := by
  rw [pushLaw, sum_filter, Fintype.sum_sum_type]
  change ∑ x, (if x = y then q x * a x else 0) + ∑ z : Ω × Ω, (if z.2 = y then q z.1 * (1 - a z.1) * r z.2 else 0) = _
  simp [Fintype.sum_prod_type, sum_mul]

/-- The output token is a function of view A. -/
theorem pushLaw_fst_bit (q a r : Ω → ℝ) :
    pushLaw Prod.fst (pushLaw hideDraft (runLaw q a r)) = pushLaw outToken (runLaw q a r) := by
  funext y
  rw [pushLaw_outToken, pushLaw, sum_filter, Fintype.sum_prod_type]
  simp [pushLaw_hideDraft_true, pushLaw_hideDraft_false, sum_add_distrib]

omit [DecidableEq Ω] in
/-- The complete run has total mass one if `q` is a law, and `r` is a law or a rejection has probability zero. -/
theorem sum_runLaw {q a r : Ω → ℝ} (hq : ∑ x, q x = 1) (h : ∑ y, r y = 1 ∨ ∑ x, q x * (1 - a x) = 0) :
    ∑ z, runLaw q a r z = 1 := by
  have h1 : ∑ x, q x * a x + ∑ x, q x * (1 - a x) = 1 := by
    rw [← sum_add_distrib]
    exact (sum_congr rfl fun x _ => by ring).trans hq
  have h2 : ∑ z, runLaw q a r z = ∑ x, q x * a x + (∑ x, q x * (1 - a x)) * ∑ y, r y := by
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, runLaw, sum_mul_sum]
  rw [h2]
  rcases h with h | h
  · rw [h, mul_one, h1]
  · rw [h, zero_mul, add_zero, ← h1, h, add_zero]

omit [DecidableEq Ω] in
theorem isFinLaw_runLaw {q a r : Ω → ℝ} (hq : IsFinLaw q) (ha : ∀ x, 0 ≤ q x * a x) (ha' : ∀ x, 0 ≤ q x * (1 - a x))
    (hr : ∀ y, 0 ≤ r y) (h : ∑ y, r y = 1 ∨ ∑ x, q x * (1 - a x) = 0) : IsFinLaw (runLaw q a r) := by
  refine ⟨?_, sum_runLaw hq.2 h⟩
  rintro (x | ⟨x, y⟩)
  · exact ha x
  · exact mul_nonneg (ha' x) (hr y)

/-- The image of a law is a law. -/
theorem isFinLaw_pushLaw {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (f : α → β) {P : α → ℝ} (hP : IsFinLaw P) :
    IsFinLaw (pushLaw f P) :=
  ⟨fun _ => sum_nonneg fun z _ => hP.1 z, by rw [← hP.2]; exact sum_fiberwise univ f P⟩

/-! ### The masses of speculative decoding -/

omit [Fintype Ω] [DecidableEq Ω] in
theorem mul_acceptProb {p q : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (x : Ω) :
    q x * acceptProb p q x = min (p x) (q x) := by
  rcases (hq x).eq_or_lt with h | h
  · rw [← h, zero_mul, min_eq_right (hp x)]
  · rw [acceptProb, mul_min_of_nonneg _ _ h.le, mul_one, mul_div_cancel₀ _ h.ne', min_comm]

omit [Fintype Ω] [DecidableEq Ω] in
theorem mul_one_sub_acceptProb {p q : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (x : Ω) :
    q x * (1 - acceptProb p q x) = max (q x - p x) 0 := by
  rw [mul_sub, mul_one, mul_acceptProb hp hq]
  rcases le_total (p x) (q x) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
  · rw [min_eq_right h, max_eq_right (by linarith), sub_self]

omit [DecidableEq Ω] in
theorem gap_nonneg (p q : Ω → ℝ) : 0 ≤ gap p q := sum_nonneg fun _ _ => le_max_right _ _

omit [DecidableEq Ω] in
/-- For two laws, `∑ (q - p)₊ = ∑ (p - q)₊`. -/
theorem gap_comm {p q : Ω → ℝ} (hp : IsFinLaw p) (hq : IsFinLaw q) : gap q p = gap p q := by
  have h : ∀ x, max (q x - p x) 0 = max (p x - q x) 0 + (q x - p x) := fun x => by
    rcases le_total (p x) (q x) with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  simp only [gap, h]
  rw [sum_add_distrib, sum_sub_distrib, hp.2, hq.2, sub_self, add_zero]

omit [DecidableEq Ω] in
/-- The probability that the draft is rejected is `Z`. -/
theorem sum_reject {p q : Ω → ℝ} (hp : IsFinLaw p) (hq : IsFinLaw q) : ∑ x, q x * (1 - acceptProb p q x) = gap p q := by
  rw [← gap_comm hp hq]
  exact sum_congr rfl fun x _ => mul_one_sub_acceptProb hp.1 hq.1 x

omit [DecidableEq Ω] in
/-- The probability that the draft is accepted is `1 - Z`. -/
theorem sum_min {p q : Ω → ℝ} (hp : IsFinLaw p) : ∑ x, min (p x) (q x) = 1 - gap p q := by
  have h : ∀ x, min (p x) (q x) = p x - max (p x - q x) 0 := fun x => by
    rcases le_total (p x) (q x) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  simp only [h, gap]
  rw [sum_sub_distrib, hp.2]

omit [DecidableEq Ω] in
theorem gap_mul_replaceLaw (p q : Ω → ℝ) (y : Ω) : gap p q * replaceLaw p q y = max (p y - q y) 0 := by
  by_cases h : gap p q = 0
  · rw [h, zero_mul]
    exact ((sum_eq_zero_iff_of_nonneg fun x _ => le_max_right (p x - q x) 0).1 h y (mem_univ y)).symm
  · rw [replaceLaw, mul_div_cancel₀ _ h]

omit [DecidableEq Ω] in
/-- **View B, accepted draft**: the mass is `min(p, q)`. -/
theorem draftView_inl {p q : Ω → ℝ} (hp : IsFinLaw p) (hq : IsFinLaw q) (x : Ω) :
    draftView p q (.inl x) = min (p x) (q x) := mul_acceptProb hp.1 hq.1 x

omit [DecidableEq Ω] in
/-- **View B, rejected draft**: the mass of the draft `x` and the replacement `y` is `(q - p)₊(x) (p - q)₊(y) / Z`. -/
theorem draftView_inr {p q : Ω → ℝ} (hp : IsFinLaw p) (hq : IsFinLaw q) (x y : Ω) :
    draftView p q (.inr (x, y)) = max (q x - p x) 0 * max (p y - q y) 0 / gap p q := by
  change q x * (1 - acceptProb p q x) * replaceLaw p q y = _
  rw [mul_one_sub_acceptProb hp.1 hq.1, replaceLaw, mul_div_assoc]

/-- **View A, accepted draft**: the mass is `min(p, q)`. -/
theorem bitView_true {p q : Ω → ℝ} (hp : IsFinLaw p) (hq : IsFinLaw q) (y : Ω) : bitView p q (y, true) = min (p y) (q y) := by
  rw [bitView, draftView, pushLaw_hideDraft_true, mul_acceptProb hp.1 hq.1]

/-- **View A, rejected draft**: the mass is `(p - q)₊`. -/
theorem bitView_false {p q : Ω → ℝ} (hp : IsFinLaw p) (hq : IsFinLaw q) (y : Ω) :
    bitView p q (y, false) = max (p y - q y) 0 := by
  rw [bitView, draftView, pushLaw_hideDraft_false, sum_reject hp hq, gap_mul_replaceLaw]

/-- **The sampler is correct.** The output token of speculative decoding has the target law `p`, for each draft law `q`. -/
theorem tokenLaw_eq {p q : Ω → ℝ} (hp : IsFinLaw p) (hq : IsFinLaw q) : tokenLaw p q = p := by
  funext y
  rw [tokenLaw, draftView, pushLaw_outToken, sum_reject hp hq, gap_mul_replaceLaw, mul_acceptProb hp.1 hq.1]
  rcases le_total (p y) (q y) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), add_zero]
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

omit [DecidableEq Ω] in
theorem isFinLaw_draftView {p q : Ω → ℝ} (hp : IsFinLaw p) (hq : IsFinLaw q) : IsFinLaw (draftView p q) := by
  refine isFinLaw_runLaw hq (fun x => ?_) (fun x => ?_) (fun y => div_nonneg (le_max_right _ _) (gap_nonneg p q)) ?_
  · rw [mul_acceptProb hp.1 hq.1]
    exact le_min (hp.1 x) (hq.1 x)
  · rw [mul_one_sub_acceptProb hp.1 hq.1]
    exact le_max_right _ _
  · rw [sum_reject hp hq]
    by_cases h : gap p q = 0
    · exact Or.inr h
    · left
      simp only [replaceLaw]
      rw [← sum_div]
      exact div_self h

theorem isFinLaw_bitView {p q : Ω → ℝ} (hp : IsFinLaw p) (hq : IsFinLaw q) : IsFinLaw (bitView p q) :=
  isFinLaw_pushLaw _ (isFinLaw_draftView hp hq)

end Model

theorem tanh_half (x : ℝ) : Real.tanh (x / 2) = (Real.exp x - 1) / (Real.exp x + 1) := by
  have h1 : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by rw [← Real.exp_add]; congr 1; ring
  have h2 := Real.exp_pos (x / 2)
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, h1]
  field_simp

/-- One token of view A, for a multiplier `e ≥ 1`. -/
private theorem bit_term_le {p p' q e : ℝ} (hp' : 0 ≤ p') (hq : 0 ≤ q) (he : 1 ≤ e) :
    max (min p q - e * min p' q) 0 + max (max (p - q) 0 - e * max (p' - q) 0) 0 ≤ max (p - p') 0 := by
  have h1 : min p' q ≤ e * min p' q := le_mul_of_one_le_left (le_min hp' hq) he
  have h2 : max (p' - q) 0 ≤ e * max (p' - q) 0 := le_mul_of_one_le_left (le_max_right _ _) he
  calc _ ≤ max (min p q - min p' q) 0 + max (max (p - q) 0 - max (p' - q) 0) 0 := by gcongr
    _ ≤ _ := by
      clear h1 h2
      rcases le_total p q with h | h <;> rcases le_total p' q with h' | h' <;> rcases le_total p p' with h'' | h'' <;>
        simp only [max_def, min_def] <;> split_ifs <;> linarith

private theorem reject_term_le {A A' B B' l : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hA' : 0 ≤ A') (hB' : 0 ≤ B') (hl : 0 ≤ l) :
    max (A * B - l * (A' * B')) 0 ≤ A * B - (A - max (A - A') 0) * (B - max (B - l * B') 0) := by
  have e1 : A - max (A - A') 0 = min A A' := by
    rcases le_total A A' with h | h
    · rw [min_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  have e2 : B - max (B - l * B') 0 = min B (l * B') := by
    rcases le_total B (l * B') with h | h
    · rw [min_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  have hlB := mul_nonneg hl hB'
  have h0 : 0 ≤ min B (l * B') := le_min hB hlB
  have h1 : min A A' * min B (l * B') ≤ A' * (l * B') := mul_le_mul (min_le_right _ _) (min_le_right _ _) h0 hA'
  have h2 : min A A' * min B (l * B') ≤ A * B := mul_le_mul (min_le_left _ _) (min_le_left _ _) h0 hA
  rw [e1, e2]
  exact max_le (by linarith) (by linarith)

/-- Step (4), case `Z' ≤ Z`. -/
private theorem step_four_a {p p' q E : ℝ} (hE : 1 ≤ E) (hp : 0 ≤ p) (hp' : 0 ≤ p') (hq : 0 ≤ q) (h1 : p ≤ E * p') (h2 : p' ≤ E * p) :
    max (max (q - p) 0 - max (q - p') 0) 0 + max (max (p - q) 0 - E * max (p' - q) 0) 0 ≤ (E - 1) * min p q := by
  have a1 := mul_nonneg (sub_nonneg.2 hE) hp
  have a2 := mul_nonneg (sub_nonneg.2 hE) hq
  have a3 := mul_nonneg (sub_nonneg.2 hE) hp'
  rcases le_total p q with h | h <;> rcases le_total p' q with h' | h'
  · rw [min_eq_left h, max_eq_left (sub_nonneg.2 h), max_eq_left (sub_nonneg.2 h'), max_eq_right (sub_nonpos.2 h),
      max_eq_right (sub_nonpos.2 h'), mul_zero, sub_zero, max_self, add_zero]
    exact max_le (by linarith) (by linarith)
  · rw [min_eq_left h, max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h'), max_eq_right (sub_nonpos.2 h),
      max_eq_left (sub_nonneg.2 h'), max_eq_right (b := (0 : ℝ)) (a := 0 - E * (p' - q))
        (by nlinarith [mul_nonneg (zero_le_one.trans hE) (sub_nonneg.2 h')]), add_zero]
    exact max_le (by linarith) (by linarith)
  · rw [min_eq_right h, max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h'), max_eq_left (sub_nonneg.2 h),
      max_eq_right (sub_nonpos.2 h'), max_eq_right (b := (0 : ℝ)) (a := 0 - (q - p')) (by linarith), zero_add, mul_zero, sub_zero]
    have := mul_le_mul_of_nonneg_left h' (zero_le_one.trans hE)
    exact max_le (by linarith) (by linarith)
  · rw [min_eq_right h, max_eq_right (sub_nonpos.2 h), max_eq_right (sub_nonpos.2 h'), max_eq_left (sub_nonneg.2 h),
      max_eq_left (sub_nonneg.2 h'), sub_zero, max_self, zero_add]
    exact max_le (by linarith) (by linarith)

/-- Step (4), case `Z < Z'`. -/
private theorem step_four_b {p p' q E l : ℝ} (hE : 1 ≤ E) (hl : 0 ≤ l) (hlE : l ≤ E) (hp : 0 ≤ p) (hp' : 0 ≤ p') (hq : 0 ≤ q)
    (h1 : p ≤ E * p') :
    max (max (q - p) 0 - max (q - p') 0) 0 + max (max (p - q) 0 - l * max (p' - q) 0) 0 ≤
      (E - 1) * min p q + (E - l) * max (p' - q) 0 - E * (min p q - min p' q) := by
  have a1 := mul_nonneg (sub_nonneg.2 hE) hp
  have a2 := mul_nonneg (sub_nonneg.2 hE) hq
  have a3 := mul_nonneg (sub_nonneg.2 hE) hp'
  rcases le_total p q with h | h <;> rcases le_total p' q with h' | h'
  · rw [min_eq_left h, min_eq_left h', max_eq_left (sub_nonneg.2 h), max_eq_left (sub_nonneg.2 h'),
      max_eq_right (sub_nonpos.2 h), max_eq_right (sub_nonpos.2 h'), mul_zero, sub_zero, max_self, add_zero]
    exact max_le (by linarith) (by linarith)
  · have b1 := mul_nonneg hl (sub_nonneg.2 h')
    have b2 := mul_nonneg (sub_nonneg.2 hlE) (sub_nonneg.2 h')
    rw [min_eq_left h, min_eq_right h', max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h'),
      max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h'),
      max_eq_right (b := (0 : ℝ)) (a := 0 - l * (p' - q)) (by linarith), add_zero]
    exact max_le (by linarith) (by linarith)
  · have b1 := mul_nonneg (zero_le_one.trans hE) hp'
    rw [min_eq_right h, min_eq_left h', max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h'),
      max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h'),
      max_eq_right (b := (0 : ℝ)) (a := 0 - (q - p')) (by linarith), zero_add, mul_zero, sub_zero]
    exact max_le (by linarith) (by linarith)
  · have b2 := mul_nonneg (sub_nonneg.2 hlE) (sub_nonneg.2 h')
    rw [min_eq_right h, min_eq_right h', max_eq_right (sub_nonpos.2 h), max_eq_right (sub_nonpos.2 h'),
      max_eq_left (sub_nonneg.2 h), max_eq_left (sub_nonneg.2 h'), sub_zero, max_self, zero_add]
    exact max_le (by linarith) (by linarith)

/-- Step (5), in the parameter `r = √(1 - e^(-ε₀))`. -/
private theorem step_five {r Z a b : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hZ : 0 < Z) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hat : a ≤ r ^ 2 / (2 - r ^ 2)) (hbt : b ≤ r ^ 2 / (2 - r ^ 2)) (hab : a + b ≤ (1 / (1 - r ^ 2) - 1) * (1 - Z)) :
    Z * (a + b) - a * b ≤ 2 * r ^ 2 / ((2 - r ^ 2) * (1 + r)) * Z := by
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hD : 0 < 2 - r ^ 2 := by linarith
  have hC : 0 < 1 - r ^ 2 := by linarith
  have ht0 : 0 ≤ r ^ 2 / (2 - r ^ 2) := by positivity
  have hVt : r ^ 2 / (2 - r ^ 2) ≤ 2 * r ^ 2 / ((2 - r ^ 2) * (1 + r)) := by
    rw [div_le_div_iff₀ hD (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg r) hD.le) (sub_nonneg.2 hr1.le)]
  have hVZ := mul_le_mul_of_nonneg_right hVt hZ.le
  have hid : ∀ Z, 2 * r ^ 2 / ((2 - r ^ 2) * (1 + r)) * Z -
      ((Z - r ^ 2 / (2 - r ^ 2)) * ((1 / (1 - r ^ 2) - 1) * (1 - Z)) + (r ^ 2 / (2 - r ^ 2)) ^ 2) =
      (r ^ 2 / (1 - r ^ 2)) * (Z - r / (2 - r ^ 2)) ^ 2 := fun Z => by
    have h1 : 1 + r ≠ 0 := by positivity
    have h2 : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
    have h3 : 1 - r ≠ 0 := by linarith
    rw [h2]
    field_simp
    ring
  set t := r ^ 2 / (2 - r ^ 2)
  have hprod : t * (a + b - t) ≤ a * b := by nlinarith [mul_nonneg (sub_nonneg.2 hat) (sub_nonneg.2 hbt)]
  rcases le_total (a + b) t with hS | hS
  · nlinarith [mul_nonneg ha hb, mul_le_mul_of_nonneg_left hS hZ.le]
  rcases le_total Z t with hZt | hZt
  · nlinarith [mul_nonneg (sub_nonneg.2 hZt) (sub_nonneg.2 hS)]
  · have h1 := mul_le_mul_of_nonneg_left hab (sub_nonneg.2 hZt)
    have h2 : 0 ≤ (r ^ 2 / (1 - r ^ 2)) * (Z - r / (2 - r ^ 2)) ^ 2 := by positivity
    rw [← hid Z] at h2
    nlinarith

/-! ### View B below `ε₀`: the conditions of one token and the scalar steps -/

/-- The accepted part of one token for `1 ≤ L < E` and `κ = (E - 1) / (E - L)`. It is zero, or `p' < q` and two linear bounds hold. -/
private theorem accepted_facts {p p' q E L κ : ℝ} (hL : 1 ≤ L) (hLE : L < E) (hκ : κ * (E - L) = E - 1) (hq : 0 ≤ q)
    (h1 : p ≤ E * p') :
    0 ≤ κ * max (min p q - L * min p' q) 0 ∧ (κ * max (min p q - L * min p' q) 0 = 0 ∨
      p' < q ∧ κ * max (min p q - L * min p' q) 0 ≤ min p q - p' ∧
        E * (κ * max (min p q - L * min p' q) 0) ≤ (E - 1) * min p q) := by
  have hEL : 0 < E - L := by linarith
  have hκ0 : 0 ≤ κ := nonneg_of_mul_nonneg_left (b := E - L) (by linarith) hEL
  refine ⟨mul_nonneg hκ0 (le_max_right _ _), ?_⟩
  rcases le_or_gt (min p q - L * min p' q) 0 with h | h
  · left
    rw [max_eq_right h, mul_zero]
  · right
    have hpq : p' < q := by
      by_contra hc
      push Not at hc
      rw [min_eq_right hc] at h
      nlinarith [min_le_right p q]
    rw [max_eq_left h.le, min_eq_left hpq.le]
    have hm : min p q ≤ E * p' := (min_le_left _ _).trans h1
    refine ⟨hpq, ?_, ?_⟩
    · refine le_of_mul_le_mul_right ?_ hEL
      linear_combination (min p q - L * p') * hκ + mul_nonneg (sub_nonneg.2 hL) (sub_nonneg.2 hm)
    · refine le_of_mul_le_mul_right ?_ hEL
      linear_combination E * (min p q - L * p') * hκ +
        mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ E - 1) (by linarith : (0 : ℝ) ≤ L)) (sub_nonneg.2 hm)

/-- The conditions of one token for `1 ≤ L < E`. Here `g` is the scaled accepted part. -/
private theorem token_facts {p p' q E L κ : ℝ} (hL : 1 ≤ L) (hLE : L < E) (hκ : κ * (E - L) = E - 1) (hp : 0 ≤ p) (hp' : 0 ≤ p')
    (hq : 0 ≤ q) (h1 : p ≤ E * p') (h2 : p' ≤ E * p) :
    κ * max (min p q - L * min p' q) 0 ≤ max (max (q - p') 0 - max (q - p) 0) 0 ∧
    max (max (q - p) 0 - max (q - p') 0) 0 + E * (κ * max (min p q - L * min p' q) 0) ≤ (E - 1) * min p q ∧
    ∀ l, 1 ≤ l → max (max (p - q) 0 - l * max (p' - q) 0) 0 + max (max (q - p') 0 - max (q - p) 0) 0 ≤ max (p - p') 0 ∧
      (l ≤ E → (l - 1) * (max (max (q - p) 0 - max (q - p') 0) 0 + max (max (p - q) 0 - l * max (p' - q) 0) 0 +
        E * (κ * max (min p q - L * min p' q) 0) - (E - 1) * min p q) ≤
        (E - l) * (max (p - p') 0 - max (max (p - q) 0 - l * max (p' - q) 0) 0 - max (max (q - p') 0 - max (q - p) 0) 0)) := by
  obtain ⟨hg0, hg⟩ := accepted_facts hL hLE hκ hq h1
  generalize κ * max (min p q - L * min p' q) 0 = g at *
  have hc : 0 ≤ E - 1 := by linarith
  have a1 := mul_nonneg hc hp
  have a2 := mul_nonneg hc hq
  have a3 := mul_nonneg hc hp'
  rcases le_total p q with h | h <;> rcases le_total p' q with h' | h'
  · -- `p, p' ≤ q`
    rw [min_eq_left h] at *
    rw [max_eq_left (sub_nonneg.2 h), max_eq_left (sub_nonneg.2 h'), max_eq_right (sub_nonpos.2 h), max_eq_right (sub_nonpos.2 h')]
    have e1 : q - p' - (q - p) = p - p' := by ring
    have e2 : q - p - (q - p') = p' - p := by ring
    rw [e1, e2]
    have hv : ∀ l : ℝ, max (0 - l * 0) 0 = (0 : ℝ) := fun l => by simp
    simp only [hv]
    have k1 : g ≤ max (p - p') 0 := by
      rcases hg with hg | hg
      · rw [hg]; exact le_max_right _ _
      · exact hg.2.1.trans (le_max_left _ _)
    have k2 : max (p' - p) 0 + E * g ≤ (E - 1) * p := by
      rcases hg with hg | ⟨-, hg1, hg2⟩
      · rw [hg, mul_zero, add_zero]
        exact max_le (by linarith) a1
      · rw [max_eq_right (by linarith), zero_add]
        exact hg2
    refine ⟨k1, k2, fun l hl => ⟨by linarith, fun hlE => ?_⟩⟩
    have := mul_nonneg (sub_nonneg.2 hl) (sub_nonneg.2 k2)
    linear_combination this
  · -- `p ≤ q ≤ p'`
    have hg' : g = 0 := hg.resolve_right fun hg => absurd hg.1 (not_lt.2 h')
    rw [min_eq_left h] at *
    rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h'), max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h'),
      max_eq_right (a := p - p') (by linarith), max_eq_right (a := 0 - (q - p)) (by linarith), max_eq_left (a := q - p - 0) (by linarith),
      hg']
    have hv : ∀ l : ℝ, 1 ≤ l → max (0 - l * (p' - q)) 0 = 0 := fun l hl =>
      max_eq_right (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l) (sub_nonneg.2 h')])
    refine ⟨le_rfl, by linarith, fun l hl => ⟨by rw [hv l hl]; simp, fun hlE => ?_⟩⟩
    rw [hv l hl]
    have := mul_nonneg (sub_nonneg.2 hl) (by linarith : (0 : ℝ) ≤ (E - 1) * p - (q - p))
    linear_combination this
  · -- `p' ≤ q ≤ p`
    rw [min_eq_right h] at *
    rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h'), max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h'),
      max_eq_left (a := p - p') (by linarith), max_eq_right (a := 0 - (q - p')) (by linarith), max_eq_left (a := q - p' - 0) (by linarith)]
    have hv : ∀ l : ℝ, max (p - q - l * 0) 0 = p - q := fun l => by
      rw [mul_zero, sub_zero]; exact max_eq_left (sub_nonneg.2 h)
    simp only [hv]
    have k1 : g ≤ q - p' ∧ E * g ≤ (E - 1) * q := by
      rcases hg with hg | ⟨-, hg1, hg2⟩
      · rw [hg]; exact ⟨by linarith, by linarith⟩
      · exact ⟨hg1, hg2⟩
    refine ⟨by linarith, by linarith, fun l hl => ⟨by linarith, fun hlE => ?_⟩⟩
    have k2 : 0 ≤ E * q - E * g - p := by nlinarith [mul_le_mul_of_nonneg_left k1.1 (by linarith : (0 : ℝ) ≤ E)]
    linear_combination mul_nonneg (sub_nonneg.2 hl) k2
  · -- `q ≤ p, p'`
    have hg' : g = 0 := hg.resolve_right fun hg => absurd hg.1 (not_lt.2 h')
    rw [min_eq_right h] at *
    rw [max_eq_right (sub_nonpos.2 h), max_eq_right (sub_nonpos.2 h'), max_eq_left (sub_nonneg.2 h), max_eq_left (sub_nonneg.2 h'),
      sub_self, max_self, hg']
    have hv : ∀ l : ℝ, 1 ≤ l → max (p - q - l * (p' - q)) 0 ≤ max (p - p') 0 := fun l hl =>
      max_le_max (by nlinarith [mul_nonneg (sub_nonneg.2 hl) (sub_nonneg.2 h')]) le_rfl
    refine ⟨le_rfl, by linarith, fun l hl => ⟨by linarith [hv l hl], fun hlE => ?_⟩⟩
    have hP := le_max_left (p - p') 0
    have hP0 := le_max_right (p - p') 0
    generalize max (p - p') 0 = P at *
    have hl' := sub_nonneg.2 hl
    have hlE' := sub_nonneg.2 hlE
    rcases max_cases (p - q - l * (p' - q)) 0 with ⟨hm, -⟩ | ⟨hm, -⟩ <;> rw [hm]
    · linear_combination mul_nonneg hlE' (sub_nonneg.2 hP) + mul_nonneg hl' (sub_nonneg.2 h1)
    · linear_combination mul_nonneg hlE' hP0 + mul_nonneg hl' a2

/-- The scalar step for `Z' ≥ Z`. Here `Z' = ρ Z`, `1 - φ` is the part of `Z` that the rejected runs can lose, and `ω` is the
parameter with `e^ε = e^ε₀ (1 - (e^ε₀ - 1) ω)`. -/
private theorem scalar_large {E t ω ρ φ Z b g : ℝ} (hE : 1 < E) (ht : t * (E + 1) = E - 1) (hω : 0 ≤ ω) (hωE : E * ω ≤ 1)
    (hρ : 1 ≤ ρ) (hφ : 0 ≤ φ) (hφ1 : φ ≤ 1) (hZ : 0 ≤ Z) (hb : 0 ≤ b) (h2 : b + ρ * (1 - φ) * Z ≤ t)
    (h3 : g ≤ ρ * (1 - φ) * Z) (h5 : (E - ρ * φ) * Z + E * g ≤ E - 1) :
    E * ω * g + (1 - φ) * Z + φ * b ≤ t * (1 + ω) := by
  have hE0 : 0 < E := by linarith
  have ht0 : 0 ≤ t := by
    by_contra hc
    push Not at hc
    nlinarith
  have hφ' : 0 ≤ 1 - φ := by linarith
  have hD : 0 ≤ ρ * (1 - φ) * Z := by positivity
  rcases le_total E ρ with hc | hc
  · -- `ρ ≥ E`
    have k1 : (1 - φ) * Z * E ≤ ρ * (1 - φ) * Z := by nlinarith [mul_nonneg hφ' hZ]
    set D := ρ * (1 - φ) * Z
    have k2 : E * ω * g ≤ E * ω * D := mul_le_mul_of_nonneg_left h3 (by positivity)
    have k3 : φ * b ≤ φ * (t - D) := mul_le_mul_of_nonneg_left (by linarith) hφ
    have hDt : D ≤ t := by linarith
    have k4 : E * (E * ω * D + φ * (t - D)) + D ≤ E * (t * (1 + ω)) := by
      have m1 : 0 ≤ (1 - φ) * (E * (t - D)) := by have := sub_nonneg.2 hDt; positivity
      have m2 : 0 ≤ (1 - E * ω) * ((E - 1) * D) := mul_nonneg (by linarith) (mul_nonneg (by linarith) hD)
      have m3 : 0 ≤ E * ω * (t - D) := by have := sub_nonneg.2 hDt; positivity
      nlinarith
    have k5 : E * (E * ω * g + (1 - φ) * Z + φ * b) ≤ E * (t * (1 + ω)) := by nlinarith
    exact le_of_mul_le_mul_left k5 hE0
  rcases le_total φ (1 - E * ω) with hw | hw
  · have m1 : 0 ≤ (1 - E * ω - φ) * b := mul_nonneg (by linarith) hb
    have m2 := mul_nonneg (sub_nonneg.2 hωE) (sub_nonneg.2 h2)
    have m5 := mul_nonneg hω (sub_nonneg.2 h5)
    have mZ : 0 ≤ ((ρ - 1) * (1 - φ - E * ω) + ω * ρ * φ * (E - 1)) * Z := by
      refine mul_nonneg (add_nonneg (mul_nonneg (by linarith) (by linarith)) ?_) hZ
      exact mul_nonneg (by positivity) (by linarith)
    linear_combination m1 + m2 + m5 + mZ - ω * ht
  · obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ * (E + 1) = φ - 1 + E * ω := ⟨(φ - 1 + E * ω) / (E + 1), div_mul_cancel₀ _ (by linarith)⟩
    have hξ0 : 0 ≤ ξ := by
      by_contra hc'
      push Not at hc'
      nlinarith
    have hξω : ξ ≤ ω := by
      by_contra hc'
      push Not at hc'
      nlinarith
    have m2 := mul_nonneg hφ (sub_nonneg.2 h2)
    have m3 := mul_nonneg (mul_nonneg hE0.le hξ0) (sub_nonneg.2 h3)
    have m5 := mul_nonneg (sub_nonneg.2 hξω) (sub_nonneg.2 h5)
    have hz : 0 ≤ (φ - E * ξ) * (ρ * (1 - φ)) + (ω - ξ) * (E - ρ * φ) - (1 - φ) := by
      have n1 : 0 ≤ (1 - φ) * ((E * ρ - 1) * (1 - E * ω)) :=
        mul_nonneg hφ' (mul_nonneg (by nlinarith) (by linarith))
      have n2 : 0 ≤ ω * φ * (E - ρ) := mul_nonneg (by positivity) (by linarith)
      have n3 : ((φ - E * ξ) * (ρ * (1 - φ)) + (ω - ξ) * (E - ρ * φ) - (1 - φ)) * (E + 1) =
          (1 - φ) * ((E * ρ - 1) * (1 - E * ω)) + ω * φ * (E - ρ) := by
        linear_combination (-(E * ρ * (1 - φ)) - (E - ρ * φ)) * hξ
      have n4 : 0 ≤ ((φ - E * ξ) * (ρ * (1 - φ)) + (ω - ξ) * (E - ρ * φ) - (1 - φ)) * (E + 1) := by rw [n3]; linarith
      exact nonneg_of_mul_nonneg_left n4 (by linarith)
    have mZ := mul_nonneg hz hZ
    linear_combination m2 + m3 + m5 + mZ - (ω - ξ) * ht - t * hξ

/-- The scalar step for `(e^ε / e^ε₀) Z ≤ Z' ≤ Z`. Here `Z' = ρ Z` and `a = θ Z`. -/
private theorem scalar_middle {E t ω ρ θ l Z b g : ℝ} (hE : 1 < E) (ht : t * (E + 1) = E - 1) (hω : 0 ≤ ω) (hωE : E * ω ≤ 1)
    (hρ0 : 0 < ρ) (hρ : ρ ≤ 1) (hρω : 1 - ρ ≤ ω * (E - 1)) (hl : l * ρ = E * (1 - ω * (E - 1))) (hθ1 : θ ≤ 1)
    (hd : 1 - ρ ≤ θ) (hZ : 0 ≤ Z) (h1 : θ * Z ≤ t) (h2 : b + (θ + ρ - 1) * Z ≤ t) (h3 : g ≤ (θ + ρ - 1) * Z)
    (h4 : (l - 1) * (θ * Z + b + E * g - (E - 1) * (1 - Z)) ≤ (E - l) * (t - b - (θ + ρ - 1) * Z))
    (h5 : θ * Z + E * g ≤ (E - 1) * (1 - Z)) :
    E * ω * g + θ * Z + (1 - θ) * b ≤ t * (1 + ω) := by
  have hE0 : 0 < E := by linarith
  have hc : 0 < E - 1 := by linarith
  have hθ0 : 0 ≤ θ := by linarith
  have hθ' : 0 ≤ 1 - θ := by linarith
  have hEω : 0 ≤ 1 - E * ω := by linarith
  rcases le_total (E * ω) θ with hw | hw
  · have m1 := mul_nonneg (sub_nonneg.2 hw) (sub_nonneg.2 h1)
    have m2 := mul_nonneg hθ' (sub_nonneg.2 h2)
    have m5 := mul_nonneg hω (sub_nonneg.2 h5)
    have mZ := mul_nonneg (mul_nonneg hθ' (sub_nonneg.2 hρω)) hZ
    linear_combination m1 + m2 + m5 + mZ - ω * ht
  -- a general combination of the conditions
  have cert : ∀ y ξ x : ℝ, 0 ≤ ξ → 0 ≤ x → x * (l - 1) = y → x * (E - 1) ≤ 1 - θ → ξ * (E + 1) = E * ω - θ - y → y + ξ ≤ ω →
      0 ≤ (θ + ρ - 1) * (1 - θ - E * ξ - y) + (ω - ξ) * (θ + (E - 1)) - θ →
      E * ω * g + θ * Z + (1 - θ) * b ≤ t * (1 + ω) := by
    intro y ξ x hξ hx hxy hxc hξy hyω hz
    have m2 := mul_nonneg (sub_nonneg.2 hxc) (sub_nonneg.2 h2)
    have m3 := mul_nonneg (mul_nonneg hE0.le hξ) (sub_nonneg.2 h3)
    have m4 := mul_nonneg hx (sub_nonneg.2 h4)
    have m5 := mul_nonneg (sub_nonneg.2 hyω) (sub_nonneg.2 h5)
    have mZ := mul_nonneg hz hZ
    subst hxy
    linear_combination m2 + m3 + m4 + m5 + mZ - (ω - ξ) * ht - t * hξy
  have hl1 : (E - 1) * (1 - E * ω) ≤ l - 1 := by
    have : E * (1 - ω * (E - 1)) ≤ l := by
      by_contra hc'
      push Not at hc'
      have n0 : 0 < E * (1 - ω * (E - 1)) := by nlinarith
      nlinarith
    linarith
  have hl0 : 0 ≤ l - 1 := le_trans (mul_nonneg hc.le hEω) hl1
  obtain ⟨y, hy⟩ : ∃ y, y * (E - 1) = (1 - θ) * (l - 1) := ⟨(1 - θ) * (l - 1) / (E - 1), div_mul_cancel₀ _ hc.ne'⟩
  by_cases hC : y ≤ E * ω - θ ∧ E * y ≤ ω + θ
  · -- the multiplier of the condition `h4` is as large as possible
    obtain ⟨hC1, hC2⟩ := hC
    obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ * (E + 1) = E * ω - θ - y := ⟨(E * ω - θ - y) / (E + 1), div_mul_cancel₀ _ (by linarith)⟩
    have hξ0 : 0 ≤ ξ := nonneg_of_mul_nonneg_left (b := E + 1) (by linarith) (by linarith)
    have hyω : 0 ≤ ω - (y + ξ) := by
      refine nonneg_of_mul_nonneg_left (b := E + 1) ?_ (by linarith)
      have : (ω - (y + ξ)) * (E + 1) = ω + θ - E * y := by linear_combination -hξ
      linarith
    refine cert y ξ ((1 - θ) / (E - 1)) hξ0 (by positivity) ?_ ?_ hξ (by linarith) ?_
    · rw [div_mul_eq_mul_div, div_eq_iff hc.ne', hy]
    · rw [div_mul_cancel₀ _ hc.ne']
    · refine nonneg_of_mul_nonneg_left (b := E + 1) ?_ (by linarith)
      have e1 : ((θ + ρ - 1) * (1 - θ - E * ξ - y) + (ω - ξ) * (θ + (E - 1)) - θ) * (E + 1) =
          (E - 1) * ω + (E - 1) * θ * (1 - (E + 1) * ω) - (1 - ρ) * (1 + E * (1 - E * ω) - θ) + y * (E - ρ) := by
        linear_combination (-(E * (θ + ρ - 1)) - (θ + (E - 1))) * hξ
      have hy0 : 0 ≤ y := nonneg_of_mul_nonneg_left (b := E - 1) (by rw [hy]; exact mul_nonneg hθ' hl0) hc
      have e2 : (1 - θ) * ((E - 1) * (1 - E * ω)) ≤ y * (E - ρ) := by
        calc _ ≤ (1 - θ) * (l - 1) := mul_le_mul_of_nonneg_left hl1 hθ'
          _ = y * (E - 1) := hy.symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hy0
      have e3 : (1 - ρ) * (1 + E * (1 - E * ω) - θ) ≤ ω * (E - 1) * (1 + E * (1 - E * ω) - θ) :=
        mul_le_mul_of_nonneg_right hρω (by nlinarith [mul_nonneg hE0.le hEω])
      have e4 : 0 ≤ (E - 1) * (1 - E * ω) ^ 2 := by positivity
      rw [e1]
      linear_combination e2 + e3 + e4
  rcases le_total (ω * (E - 1)) θ with hB | hB
  · -- the condition `h3` is not necessary
    have hy2 : E * ω - θ ≤ y := by
      by_contra hc'
      push Not at hc'
      refine hC ⟨hc'.le, ?_⟩
      nlinarith [mul_lt_mul_of_pos_left hc' hE0, mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℝ) ≤ E + 1)]
    rcases hl0.eq_or_lt with h0 | h0
    · have : y = 0 := by
        have : y * (E - 1) = 0 := by rw [hy, ← h0, mul_zero]
        exact (mul_eq_zero.1 this).resolve_right hc.ne'
      exact absurd ⟨by rw [this]; linarith, by rw [this]; linarith⟩ hC
    refine cert (E * ω - θ) 0 ((E * ω - θ) / (l - 1)) le_rfl (div_nonneg (by linarith) hl0) (div_mul_cancel₀ _ h0.ne') ?_ (by ring)
      (by linarith) ?_
    · rw [div_mul_eq_mul_div, div_le_iff₀ h0, ← hy]
      exact mul_le_mul_of_nonneg_right hy2 hc.le
    · have n1 := mul_nonneg hEω (sub_nonneg.2 hρω)
      have n2 := mul_nonneg (mul_nonneg hω hc.le) (sub_nonneg.2 hw)
      linear_combination n1 + n2
  · -- the condition `h5` is not necessary
    obtain ⟨y', hy'⟩ : ∃ y', E * y' = ω + θ := ⟨(ω + θ) / E, mul_div_cancel₀ _ hE0.ne'⟩
    have hy'0 : 0 ≤ y' := nonneg_of_mul_nonneg_right (a := E) (by linarith) hE0
    have hy'ω : y' ≤ ω := le_of_mul_le_mul_left (a := E) (by linarith) hE0
    have hy'2 : y' ≤ y := by
      by_contra hc'
      push Not at hc'
      have n1 := mul_lt_mul_of_pos_left hc' hE0
      refine hC ⟨?_, by linarith⟩
      nlinarith
    rcases hl0.eq_or_lt with h0 | h0
    · have : y = 0 := by
        have : y * (E - 1) = 0 := by rw [hy, ← h0, mul_zero]
        exact (mul_eq_zero.1 this).resolve_right hc.ne'
      exact absurd ⟨by rw [this]; linarith, by rw [this]; linarith⟩ hC
    refine cert y' (ω - y') (y' / (l - 1)) (by linarith) (div_nonneg hy'0 hl0) (div_mul_cancel₀ _ h0.ne') ?_ ?_ (by linarith) ?_
    · rw [div_mul_eq_mul_div, div_le_iff₀ h0, ← hy]
      exact mul_le_mul_of_nonneg_right hy'2 hc.le
    · linear_combination -hy'
    · have n1 : 0 ≤ (θ + ρ - 1) * (1 - θ - E * (ω - y') - y') := mul_nonneg (by linarith) (by linarith)
      have n2 : 0 ≤ E * (y' * (θ + (E - 1)) - θ) := by
        have : E * (y' * (θ + (E - 1)) - θ) = ω * θ + (ω * (E - 1) - θ) + θ ^ 2 := by
          linear_combination (θ + (E - 1)) * hy'
        rw [this]
        have := sub_nonneg.2 hB
        positivity
      have n3 := nonneg_of_mul_nonneg_right n2 hE0
      linear_combination n1 + n3

/-- The scalar step for `Z' ≤ (e^ε / e^ε₀) Z` at the crossing point: `4 e^ε₀ k = (1 + k)²`. -/
private theorem scalar_cross {E t k θ Z b g : ℝ} (hE : 1 < E) (ht : t * (E + 1) = E - 1) (hk : 0 < k) (hk1 : k ≤ 1)
    (hkE : 4 * (E * k) = (1 + k) ^ 2) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hZ : 0 ≤ Z) (hb : 0 ≤ b) (hg : 0 ≤ g) (h1 : θ * Z ≤ t)
    (h3 : b + g ≤ t) (h4 : θ * Z + b + E * g ≤ (E - 1) * (1 - Z)) :
    E * k * g + θ * Z + (1 - θ) * b ≤ t * (1 + k) := by
  have hE0 : 0 < E := by linarith
  have hc : 0 < E - 1 := by linarith
  have ht0 : 0 < t := by
    by_contra hc'
    push Not at hc'
    nlinarith
  have hEk : E * k ≤ 1 := by nlinarith
  rcases le_total (1 - θ) k with hx | hx
  · have m4 := mul_nonneg hk.le (sub_nonneg.2 h4)
    have m1 := mul_nonneg (sub_nonneg.2 hEk) (sub_nonneg.2 h1)
    have mb := mul_nonneg (sub_nonneg.2 hx) hb
    have mZ := mul_nonneg (mul_nonneg (mul_nonneg hk.le hc.le) (sub_nonneg.2 hθ1)) hZ
    linear_combination m4 + m1 + mb + mZ - k * ht
  have hθk : θ ≤ 1 - k := by linarith
  rcases hθ.eq_or_lt with h0 | h0
  · subst h0
    have : E * k * g ≤ g := mul_le_of_le_one_left hg hEk
    nlinarith
  rcases le_total ((1 - θ) * (E - 1)) (θ ^ 2) with hy | hy
  · -- `θ F ≤ θ t (1 + k)`
    have m4 := mul_nonneg (mul_nonneg h0.le (sub_nonneg.2 hθ1)) (sub_nonneg.2 h4)
    have mg := mul_nonneg (mul_nonneg h0.le (mul_nonneg hE0.le (sub_nonneg.2 hx))) hg
    have m1 := mul_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 h1)
    have hsq : 0 ≤ E * (1 - θ) ^ 2 - (1 + k) * (1 - θ) + k := by
      have : 4 * E * (E * (1 - θ) ^ 2 - (1 + k) * (1 - θ) + k) = (2 * E * (1 - θ) - (1 + k)) ^ 2 := by linear_combination hkE
      have h2 : 0 ≤ 4 * E * (E * (1 - θ) ^ 2 - (1 + k) * (1 - θ) + k) := by rw [this]; positivity
      exact nonneg_of_mul_nonneg_right h2 (by linarith)
    have ms := mul_nonneg ht0.le hsq
    have key : θ * (E * k * g + θ * Z + (1 - θ) * b) ≤ θ * (t * (1 + k)) := by
      linear_combination m4 + mg + m1 + ms - θ * (1 - θ) * ht
    exact le_of_mul_le_mul_left key h0
  · -- `(c + θ) F ≤ (c + θ) t (1 + k)`
    have hs : 0 < E - 1 + θ := by linarith
    have m4 := mul_nonneg h0.le (sub_nonneg.2 h4)
    have m3 := mul_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 h3)
    have hkc : 4 * (k * (E - 1)) = (1 - k) ^ 2 := by linear_combination hkE
    have hsq : 0 ≤ θ ^ 2 - (1 - k) * θ + k * (E - 1) := by nlinarith [sq_nonneg (2 * θ - (1 - k))]
    have ms := mul_nonneg ht0.le hsq
    have hcoef : 0 ≤ (E - 1 + θ) * (1 - E * k) - θ ^ 2 := by
      have hk' : 0 ≤ 1 - k := by linarith
      have n1 : (1 - k) * θ ≤ (E - 1) * (3 + k) := by
        have n2 : k * ((1 - k) * θ) ≤ k * ((E - 1) * (3 + k)) := by
          have n3 : (1 - k) * θ ≤ (1 - k) * (1 - k) := mul_le_mul_of_nonneg_left hθk hk'
          have n4 := mul_le_mul_of_nonneg_left n3 hk.le
          nlinarith [mul_nonneg (sq_nonneg (1 - k)) hk', mul_nonneg (sq_nonneg (1 - k)) hk.le]
        exact le_of_mul_le_mul_left n2 hk
      have n5 : 4 * (1 - E * k) = (1 - k) * (3 + k) := by linear_combination -hkE
      have n6 := mul_nonneg hk' (sub_nonneg.2 n1)
      have n7 := mul_nonneg h0.le (sub_nonneg.2 hθk)
      nlinarith
    have mg := mul_nonneg hcoef hg
    have key : (E - 1 + θ) * (E * k * g + θ * Z + (1 - θ) * b) ≤ (E - 1 + θ) * (t * (1 + k)) := by
      linear_combination m4 + m3 + ms + mg - θ * ht
    exact le_of_mul_le_mul_left key hs

/-- The scalar step for `Z' ≤ (e^ε / e^ε₀) Z` and `ε = 0`. -/
private theorem scalar_zero {E t θ Z b g : ℝ} (hE : 1 < E) (ht : t * (E + 1) = E - 1) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hZ : 0 ≤ Z)
    (hb : 0 ≤ b) (hbZ : b ≤ Z) (h4 : θ * Z + b + E * g ≤ (E - 1) * (1 - Z)) :
    E * (g + θ * Z + (1 - θ) * b) ≤ t * (E + 1) := by
  rw [ht]
  rcases le_total (E * (1 - θ)) 1 with h | h
  · linear_combination h4 + mul_nonneg (sub_nonneg.2 h) hb + mul_nonneg (mul_nonneg (sub_nonneg.2 hE.le) (sub_nonneg.2 hθ1)) hZ
  · linear_combination h4 + mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hbZ) + mul_nonneg hθ hZ

/-- The scalar step for `Z' ≤ (e^ε / e^ε₀) Z`: the bound is the larger one of the two values. The left side is affine in `ω`. -/
private theorem scalar_small {E t ω k θ Z b g : ℝ} (hE : 1 < E) (ht : t * (E + 1) = E - 1) (hωE : E * ω ≤ 1)
    (hk : 0 < k) (hk1 : k ≤ 1) (hkE : 4 * (E * k) = (1 + k) ^ 2) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hZ : 0 ≤ Z) (hb : 0 ≤ b) (hbZ : b ≤ Z)
    (hg : 0 ≤ g) (h1 : θ * Z ≤ t) (h3 : b + g ≤ t) (h4 : θ * Z + b + E * g ≤ (E - 1) * (1 - Z)) :
    E * ω * g + θ * Z + (1 - θ) * b ≤ max (t * (1 + k)) (t * (1 + ω)) := by
  have hE0 : 0 < E := by linarith
  have hx := scalar_cross hE ht hk hk1 hkE hθ hθ1 hZ hb hg h1 h3 h4
  rcases le_total ω k with h | h
  · refine le_trans ?_ (le_max_left _ _)
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hE0.le) hg
    linarith
  · refine le_trans ?_ (le_max_right _ _)
    have h0 := scalar_zero hE ht hθ hθ1 hZ hb hbZ h4
    rcases h.eq_or_lt with h' | h'
    · rw [← h']; exact hx
    · have hd : 0 < 1 - E * k := by nlinarith
      have m1 := mul_nonneg (sub_nonneg.2 hωE) (sub_nonneg.2 hx)
      have m2 := mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h0)
      have key : (1 - E * k) * (E * ω * g + θ * Z + (1 - θ) * b) ≤ (1 - E * k) * (t * (1 + ω)) := by
        linear_combination m1 + m2
      exact le_of_mul_le_mul_left key hd

/-- The three cases for the ratio `Z' / Z`, from the conditions of the sums. -/
private theorem combine {E L t ω k Z Z' a D g R : ℝ} {b : ℝ → ℝ} (hL : 1 ≤ L) (hLE : L < E) (ht : t * (E + 1) = E - 1)
    (hω : 0 ≤ ω) (hωL : E * ω * (E - 1) = E - L) (hk : 0 < k) (hk1 : k ≤ 1) (hkE : 4 * (E * k) = (1 + k) ^ 2) (hZ : 0 < Z)
    (hZ' : 0 < Z') (ha0 : 0 ≤ a) (haZ : a ≤ Z) (f1 : a ≤ t) (hD0 : 0 ≤ D) (hD : D = a + Z' - Z) (hg : 0 ≤ g) (f3 : g ≤ D)
    (f5 : a + E * g ≤ (E - 1) * (1 - Z)) (hb0 : ∀ l, 0 ≤ b l) (hbZ : ∀ l, 0 ≤ l → b l ≤ Z)
    (hb1 : ∀ l, 0 ≤ l → l ≤ 1 → b l ≤ l * b 1 + (1 - l) * Z) (f2 : ∀ l, 1 ≤ l → b l + D ≤ t)
    (f4 : ∀ l, 1 ≤ l → l ≤ E → (l - 1) * (a + b l + E * g - (E - 1) * (1 - Z)) ≤ (E - l) * (t - b l - D))
    (hR : ∀ l, 0 ≤ l → l * Z' ≤ L * Z → R * Z ≤ Z * (a + b l) - a * b l) :
    E * ω * g + R ≤ max (t * (1 + k)) (t * (1 + ω)) := by
  have hE : 1 < E := by linarith
  have hE0 : 0 < E := by linarith
  have hc : 0 < E - 1 := by linarith
  have hωE : E * ω ≤ 1 := le_of_mul_le_mul_right (by linarith) hc
  obtain ⟨θ, rfl⟩ : ∃ θ, a = θ * Z := ⟨a / Z, (div_mul_cancel₀ _ hZ.ne').symm⟩
  obtain ⟨ρ, rfl⟩ : ∃ ρ, Z' = ρ * Z := ⟨Z' / Z, (div_mul_cancel₀ _ hZ.ne').symm⟩
  have hθ0 : 0 ≤ θ := nonneg_of_mul_nonneg_left ha0 hZ
  have hθ1 : θ ≤ 1 := le_of_mul_le_mul_right (by linarith) hZ
  have hρ0 : 0 < ρ := pos_of_mul_pos_left hZ' hZ.le
  have hD' : D = (θ + ρ - 1) * Z := by rw [hD]; ring
  have hR' : ∀ l, 0 ≤ l → l * ρ ≤ L → R ≤ θ * Z + (1 - θ) * b l := fun l hl hlL => by
    refine le_of_mul_le_mul_right ((hR l hl ?_).trans_eq (by ring)) hZ
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hlL hZ.le
  subst hD'
  rcases le_total 1 ρ with h1 | h1
  · -- `Z' ≥ Z`
    refine le_trans ?_ (le_max_right _ _)
    have hρ' : ρ⁻¹ * ρ = 1 := inv_mul_cancel₀ hρ0.ne'
    have hl0 : 0 ≤ ρ⁻¹ := by positivity
    have hl1 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    have hφ : ρ * ((1 - θ) * ρ⁻¹) = 1 - θ := by linear_combination (1 - θ) * hρ'
    have h0 := hR' ρ⁻¹ hl0 (by rw [hρ']; exact hL)
    have h2 := mul_le_mul_of_nonneg_left (hb1 _ hl0 hl1) (sub_nonneg.2 hθ1)
    have e1 : ρ * (1 - (1 - θ) * ρ⁻¹) * Z = (θ + ρ - 1) * Z := by linear_combination (-Z) * hφ
    have := scalar_large (φ := (1 - θ) * ρ⁻¹) (b := b 1) (g := g) hE ht hω hωE h1 (mul_nonneg (sub_nonneg.2 hθ1) hl0)
      ((mul_le_of_le_one_right (sub_nonneg.2 hθ1) hl1).trans (by linarith)) hZ.le (hb0 1) (by rw [e1]; exact f2 1 le_rfl) (by rw [e1]; exact f3)
      (by rw [hφ]; linarith)
    linarith
  rcases le_total L (E * ρ) with h2 | h2
  · -- `(L / E) Z ≤ Z' ≤ Z`
    refine le_trans ?_ (le_max_right _ _)
    have hl : L / ρ * ρ = L := div_mul_cancel₀ _ hρ0.ne'
    have hl1 : 1 ≤ L / ρ := by rw [le_div_iff₀ hρ0]; linarith
    have hlE : L / ρ ≤ E := by rwa [div_le_iff₀ hρ0]
    have h0 := hR' (L / ρ) (by linarith) hl.le
    have := scalar_middle (l := L / ρ) (b := b (L / ρ)) (g := g) hE ht hω hωE hρ0 h1
      (le_of_mul_le_mul_left (a := E) (by linarith) hE0) (by rw [hl]; linear_combination hωL) hθ1
      (by linarith [nonneg_of_mul_nonneg_left hD0 hZ]) hZ.le f1 (f2 _ hl1) f3 (f4 _ hl1 hlE) f5
    linarith
  · -- `Z' ≤ (L / E) Z`
    have h0 := hR' E hE0.le h2
    have h4 := f4 E hE.le le_rfl
    rw [sub_self, zero_mul] at h4
    have := scalar_small (θ := θ) (b := b E) (g := g) hE ht hωE hk hk1 hkE hθ0 hθ1 hZ.le (hb0 E) (hbZ E hE0.le) hg f1
      (by linarith [f2 E hE.le]) (by linarith [nonpos_of_mul_nonpos_right h4 hc])
    linarith

/-! ### Neighbouring laws -/

section Views

variable {Ω : Type*} [Fintype Ω]

/-- The guarantee of the target model for one token: the two next-token laws of neighbouring data have ratios in
`[e^(-ε₀), e^ε₀]`. (Both probabilities can be `0`.) -/
def RatioAdj (ε₀ : ℝ) (p p' : Ω → ℝ) : Prop := ∀ x, p x ≤ Real.exp ε₀ * p' x ∧ p' x ≤ Real.exp ε₀ * p x

omit [Fintype Ω] in
theorem RatioAdj.symm {ε₀ : ℝ} {p p' : Ω → ℝ} (h : RatioAdj ε₀ p p') : RatioAdj ε₀ p' p := fun x => ⟨(h x).2, (h x).1⟩

/-- The total variation distance of two neighbouring laws is at most `tanh (ε₀ / 2)`. -/
theorem gap_le_tanh {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) {p p' : Ω → ℝ} (hp : IsFinLaw p) (hp' : IsFinLaw p') (h : RatioAdj ε₀ p p') :
    gap p p' ≤ Real.tanh (ε₀ / 2) := by
  rw [tanh_half]
  rcases hε₀.eq_or_lt with rfl | hε
  · have h0 : gap p p' = 0 := sum_eq_zero fun x _ => max_eq_right (by have := (h x).1; rw [Real.exp_zero] at this; linarith)
    simp [h0]
  · have hE : 1 < Real.exp ε₀ := Real.one_lt_exp_iff.2 hε
    have h1 := finHockeyStick_le_of_ratio hE hp.2 hp'.2 (fun x => (h x).1) (fun x => (h x).2) 1
    have h2 : finHockeyStick 1 p p' = gap p p' := by simp [finHockeyStick, gap]
    have h3 : Real.exp ε₀ / (Real.exp ε₀ + 1) - 1 * (1 / (Real.exp ε₀ + 1)) = (Real.exp ε₀ - 1) / (Real.exp ε₀ + 1) := by ring
    have h4 : 1 / (Real.exp ε₀ + 1) - 1 * (Real.exp ε₀ / (Real.exp ε₀ + 1)) = -((Real.exp ε₀ - 1) / (Real.exp ε₀ + 1)) := by ring
    have h5 : 0 ≤ (Real.exp ε₀ - 1) / (Real.exp ε₀ + 1) := div_nonneg (by linarith) (by linarith)
    rw [h2, h3, h4, max_eq_left h5, max_eq_right (by linarith), add_zero] at h1
    exact h1

/-! ### View A: the output token and the accept bit -/

/-- **View A.** For all laws `p, p', q` and each `ε ≥ 0`, the hockey-stick divergence of the two views is at most `∑ (p - p')₊`, the total
variation distance of the two target laws. -/
theorem bitView_le_gap [DecidableEq Ω] {p p' q : Ω → ℝ} (hp : IsFinLaw p) (hp' : IsFinLaw p') (hq : IsFinLaw q) {ε : ℝ}
    (hε : 0 ≤ ε) : finHockeyStick (Real.exp ε) (bitView p q) (bitView p' q) ≤ ∑ x, max (p x - p' x) 0 := by
  rw [finHockeyStick, Fintype.sum_prod_type]
  refine sum_le_sum fun x _ => ?_
  rw [Fintype.sum_bool, bitView_true hp hq, bitView_true hp' hq, bitView_false hp hq, bitView_false hp' hq]
  exact bit_term_le (hp'.1 x) (hq.1 x) (Real.one_le_exp hε)

/-- **Equality in view A** if the public draft law is `q = p'`: the divergence is `∑ (p - p')₊` for each `ε ≥ 0`. -/
theorem bitView_eq_gap [DecidableEq Ω] {p p' : Ω → ℝ} (hp : IsFinLaw p) (hp' : IsFinLaw p') {ε : ℝ} (hε : 0 ≤ ε) :
    finHockeyStick (Real.exp ε) (bitView p p') (bitView p' p') = ∑ x, max (p x - p' x) 0 := by
  rw [finHockeyStick, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  have h1 : min (p x) (p' x) ≤ Real.exp ε * p' x :=
    (min_le_right _ _).trans (le_mul_of_one_le_left (hp'.1 x) (Real.one_le_exp hε))
  rw [Fintype.sum_bool, bitView_true hp hp', bitView_true hp' hp', bitView_false hp hp', bitView_false hp' hp', min_self, sub_self,
    max_self, mul_zero, sub_zero, max_eq_right (by linarith), zero_add, max_eq_left (le_max_right _ _)]

/-! ### View B: the rejected draft token is visible -/

/-- The cost of a visible rejected draft token: `V = 2 tanh (ε₀ / 2) / (1 + √(1 - e^(-ε₀)))`. -/
noncomputable def draftCost (ε₀ : ℝ) : ℝ := 2 * Real.tanh (ε₀ / 2) / (1 + √(1 - Real.exp (-ε₀)))

/-- `e^ε₀`, `tanh (ε₀ / 2)` and `draftCost ε₀` are rational functions of `r = √(1 - e^(-ε₀))`. -/
private theorem r_facts {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ r = √(1 - Real.exp (-ε₀)) ∧
    Real.exp ε₀ = 1 / (1 - r ^ 2) ∧ Real.tanh (ε₀ / 2) = r ^ 2 / (2 - r ^ 2) ∧
    draftCost ε₀ = 2 * r ^ 2 / ((2 - r ^ 2) * (1 + r)) := by
  have h1 : Real.exp (-ε₀) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 := Real.exp_pos (-ε₀)
  have hr0 := Real.sqrt_nonneg (1 - Real.exp (-ε₀))
  have hsq : √(1 - Real.exp (-ε₀)) ^ 2 = 1 - Real.exp (-ε₀) := Real.sq_sqrt (by linarith)
  have hr1 : √(1 - Real.exp (-ε₀)) < 1 := by nlinarith
  have hE : Real.exp ε₀ = 1 / (1 - √(1 - Real.exp (-ε₀)) ^ 2) := by
    rw [hsq, sub_sub_cancel, Real.exp_neg, one_div, inv_inv]
  have hr2 : √(1 - Real.exp (-ε₀)) ^ 2 < 1 := by rw [hsq]; linarith
  have ht : Real.tanh (ε₀ / 2) = √(1 - Real.exp (-ε₀)) ^ 2 / (2 - √(1 - Real.exp (-ε₀)) ^ 2) := by
    rw [tanh_half, hE]
    have h3 : 1 - √(1 - Real.exp (-ε₀)) ^ 2 ≠ 0 := by linarith
    have h4 : 2 - √(1 - Real.exp (-ε₀)) ^ 2 ≠ 0 := by linarith
    have h5 : 1 / (1 - √(1 - Real.exp (-ε₀)) ^ 2) + 1 = (2 - √(1 - Real.exp (-ε₀)) ^ 2) / (1 - √(1 - Real.exp (-ε₀)) ^ 2) := by
      field_simp
      ring
    rw [h5]
    field_simp
    ring
  refine ⟨_, hr0, hr1, rfl, hE, ht, ?_⟩
  rw [draftCost, ht, mul_div_assoc', div_div]

/-- Step (1): the rejected part of the divergence for the multiplier `e`, with `l ≤ e Z / Z'`. -/
private theorem reject_sum_le {p p' q : Ω → ℝ} (hp : IsFinLaw p) (hq : IsFinLaw q) (hZ : 0 < gap p q) (hZ' : 0 < gap p' q) {e l : ℝ}
    (hl0 : 0 ≤ l) (hl : l * gap p' q ≤ e * gap p q) :
    (∑ x, ∑ y, max (max (q x - p x) 0 * max (p y - q y) 0 / gap p q -
      e * (max (q x - p' x) 0 * max (p' y - q y) 0 / gap p' q)) 0) * gap p q ≤
      gap p q * (∑ x, max (max (q x - p x) 0 - max (q x - p' x) 0) 0 + ∑ y, max (max (p y - q y) 0 - l * max (p' y - q y) 0) 0) -
        (∑ x, max (max (q x - p x) 0 - max (q x - p' x) 0) 0) * ∑ y, max (max (p y - q y) 0 - l * max (p' y - q y) 0) 0 := by
  have hZs : ∑ x, max (q x - p x) 0 = gap p q := gap_comm hp hq
  set Z := gap p q with hZdef
  set Z' := gap p' q
  have hterm : ∀ x y, max (max (q x - p x) 0 * max (p y - q y) 0 / Z -
      e * (max (q x - p' x) 0 * max (p' y - q y) 0 / Z')) 0 * Z ≤
      max (q x - p x) 0 * max (p y - q y) 0 - (max (q x - p x) 0 - max (max (q x - p x) 0 - max (q x - p' x) 0) 0) *
        (max (p y - q y) 0 - max (max (p y - q y) 0 - l * max (p' y - q y) 0) 0) := fun x y => by
    refine le_trans ?_ (reject_term_le (le_max_right (q x - p x) 0) (le_max_right (p y - q y) 0) (le_max_right (q x - p' x) 0)
      (le_max_right (p' y - q y) 0) hl0)
    rw [max_mul_of_nonneg _ _ hZ.le, zero_mul, sub_mul, div_mul_cancel₀ _ hZ.ne']
    refine max_le_max (sub_le_sub_left ?_ _) le_rfl
    set W := max (q x - p' x) 0 * max (p' y - q y) 0
    have hW : 0 ≤ W := mul_nonneg (le_max_right _ _) (le_max_right _ _)
    calc l * W = l * Z' * (W / Z') := by field_simp
      _ ≤ e * Z * (W / Z') := by gcongr
      _ = e * (W / Z') * Z := by ring
  rw [sum_mul]
  calc _ ≤ ∑ x, ∑ y, (max (q x - p x) 0 * max (p y - q y) 0 -
          (max (q x - p x) 0 - max (max (q x - p x) 0 - max (q x - p' x) 0) 0) *
            (max (p y - q y) 0 - max (max (p y - q y) 0 - l * max (p' y - q y) 0) 0)) := by
        refine sum_le_sum fun x _ => ?_
        rw [sum_mul]
        exact sum_le_sum fun y _ => hterm x y
    _ = Z * Z - (Z - ∑ x, max (max (q x - p x) 0 - max (q x - p' x) 0) 0) *
          (Z - ∑ y, max (max (p y - q y) 0 - l * max (p' y - q y) 0) 0) := by
        simp only [sum_sub_distrib]
        rw [← sum_mul_sum, ← sum_mul_sum, sum_sub_distrib, sum_sub_distrib, hZs]
        rfl
    _ = _ := by ring

/-- Steps (1) to (5) for two positive rejection masses. -/
private theorem draft_reject_le {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) {p p' q : Ω → ℝ} (hp : IsFinLaw p) (hp' : IsFinLaw p') (hq : IsFinLaw q)
    (h : RatioAdj ε₀ p p') (hZ : 0 < gap p q) (hZ' : 0 < gap p' q) {e : ℝ} (he : Real.exp ε₀ ≤ e) :
    ∑ x, ∑ y, max (max (q x - p x) 0 * max (p y - q y) 0 / gap p q -
      e * (max (q x - p' x) 0 * max (p' y - q y) 0 / gap p' q)) 0 ≤ draftCost ε₀ := by
  have hE : 1 ≤ Real.exp ε₀ := Real.one_le_exp hε₀
  obtain ⟨r, hr0, hr1, -, hEr, htr, hVr⟩ := r_facts hε₀
  have hTV := gap_le_tanh hε₀ hp hp' h
  have hTV' := gap_le_tanh hε₀ hp' hp h.symm
  have hZs : ∑ x, max (q x - p x) 0 = gap p q := gap_comm hp hq
  set E := Real.exp ε₀
  set Z := gap p q with hZdef
  set Z' := gap p' q with hZ'def
  -- the multiplier `l = min (E Z / Z') E`
  obtain ⟨l, hl0, hlE, hlk, hl⟩ : ∃ l, 0 ≤ l ∧ l ≤ E ∧ l * Z' ≤ E * Z ∧ (Z' ≤ Z ∧ l = E ∨ Z ≤ Z' ∧ l * Z' = E * Z) := by
    have hE0 : 0 < E := by linarith
    rcases le_total Z' Z with hc | hc
    · exact ⟨E, hE0.le, le_rfl, by gcongr, Or.inl ⟨hc, rfl⟩⟩
    · refine ⟨E * Z / Z', by positivity, ?_, (div_mul_cancel₀ _ hZ'.ne').le, Or.inr ⟨hc, div_mul_cancel₀ _ hZ'.ne'⟩⟩
      rw [div_le_iff₀ hZ']
      gcongr
  set u : Ω → ℝ := fun x => max (max (q x - p x) 0 - max (q x - p' x) 0) 0 with hu
  set v : Ω → ℝ := fun y => max (max (p y - q y) 0 - l * max (p' y - q y) 0) 0 with hv
  have hu0 : ∀ x, 0 ≤ u x := fun x => le_max_right _ _
  have hv0 : ∀ x, 0 ≤ v x := fun x => le_max_right _ _
  -- step (1)
  have h1 := reject_sum_le hp hq hZ hZ' hl0 (e := e) (hlk.trans (by gcongr))
  -- step (2)
  have h2 : ∑ x, u x ≤ r ^ 2 / (2 - r ^ 2) := by
    rw [← htr]
    refine le_trans (sum_le_sum fun x _ => ?_) hTV'
    simp only [hu, max_def]
    split_ifs <;> linarith
  -- step (3)
  have h3 : ∑ y, v y ≤ r ^ 2 / (2 - r ^ 2) := by
    rw [← htr]
    by_cases hl1 : 1 ≤ l
    · refine le_trans (sum_le_sum fun x _ => ?_) hTV
      have h0 : max (p' x - q x) 0 ≤ l * max (p' x - q x) 0 := le_mul_of_one_le_left (le_max_right _ _) hl1
      refine le_trans (max_le_max (sub_le_sub_left h0 _) le_rfl) ?_
      simp only [max_def]
      split_ifs <;> linarith
    · push Not at hl1
      have hlZ : l * Z' = E * Z := by
        rcases hl with hl | hl
        · linarith [hl.2]
        · exact hl.2
      have h0 : ∀ y, v y ≤ max (p' y - p y) 0 + (max (p y - q y) 0 - max (p' y - q y) 0) + (1 - l) * max (p' y - q y) 0 := fun y => by
        have h5 := mul_nonneg (sub_nonneg.2 hl1.le) (le_max_right (p' y - q y) 0)
        refine max_le ?_ ?_
        · linarith [le_max_right (p' y - p y) 0]
        · have h6 : max (p' y - q y) 0 - max (p y - q y) 0 ≤ max (p' y - p y) 0 := by
            simp only [max_def]
            split_ifs <;> linarith
          linarith
      calc ∑ y, v y ≤ _ := sum_le_sum fun y _ => h0 y
        _ = gap p' p + (Z - Z') + (1 - l) * Z' := by
          rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum]
          rfl
        _ = gap p' p - (E - 1) * Z := by linear_combination -hlZ
        _ ≤ gap p' p := by linarith [mul_nonneg (sub_nonneg.2 hE) hZ.le]
        _ ≤ _ := hTV'
  -- step (4)
  have h4 : ∑ x, u x + ∑ y, v y ≤ (1 / (1 - r ^ 2) - 1) * (1 - Z) := by
    rw [← hEr, ← sum_add_distrib, ← sum_min (q := q) hp]
    rcases hl with ⟨-, hl⟩ | ⟨-, hlZ⟩
    · rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      simp only [hu, hv, hl]
      exact step_four_a hE (hp.1 x) (hp'.1 x) (hq.1 x) (h x).1 (h x).2
    · refine (sum_le_sum fun x _ => step_four_b hE hl0 hlE (hp.1 x) (hp'.1 x) (hq.1 x) (h x).1).trans_eq ?_
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_min hp, sum_min hp']
      change (E - 1) * (1 - Z) + (E - l) * Z' - E * (1 - Z - (1 - Z')) = _
      linear_combination -hlZ
  -- step (5)
  have h5 := step_five hr0 hr1 hZ (sum_nonneg fun x _ => hu0 x) (sum_nonneg fun x _ => hv0 x) h2 h3 h4
  rw [← hVr] at h5
  exact le_of_mul_le_mul_right (h1.trans h5) hZ

theorem tanh_le_draftCost {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) : Real.tanh (ε₀ / 2) ≤ draftCost ε₀ := by
  obtain ⟨r, hr0, hr1, -, -, htr, hVr⟩ := r_facts hε₀
  rw [htr, hVr]
  have hD : 0 < 2 - r ^ 2 := by nlinarith
  rw [div_le_div_iff₀ hD (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg r) hD.le) (sub_nonneg.2 hr1.le)]

theorem draftCost_nonneg {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) : 0 ≤ draftCost ε₀ := by
  obtain ⟨r, hr0, hr1, -, -, -, hVr⟩ := r_facts hε₀
  have hD : 0 < 2 - r ^ 2 := by nlinarith
  rw [hVr]
  positivity

/-- **View B, the upper bound.** For all neighbouring laws, each draft law, each finite vocabulary and each `ε ≥ ε₀ ≥ 0`, the
hockey-stick divergence of the two complete runs is at most `draftCost ε₀`. -/
theorem draftView_le_draftCost {ε₀ ε : ℝ} (hε₀ : 0 ≤ ε₀) (hε : ε₀ ≤ ε) {p p' q : Ω → ℝ} (hp : IsFinLaw p) (hp' : IsFinLaw p')
    (hq : IsFinLaw q) (h : RatioAdj ε₀ p p') :
    finHockeyStick (Real.exp ε) (draftView p q) (draftView p' q) ≤ draftCost ε₀ := by
  have he : Real.exp ε₀ ≤ Real.exp ε := Real.exp_le_exp.2 hε
  -- the accepted part does not contribute
  have hacc : ∑ x, max (draftView p q (.inl x) - Real.exp ε * draftView p' q (.inl x)) 0 = 0 := by
    refine sum_eq_zero fun x _ => max_eq_right ?_
    rw [draftView_inl hp hq, draftView_inl hp' hq, sub_nonpos, mul_min_of_nonneg _ _ (Real.exp_pos ε).le]
    refine min_le_min ((h x).1.trans ?_) (le_mul_of_one_le_left (hq.1 x) (Real.one_le_exp (hε₀.trans hε)))
    exact mul_le_mul_of_nonneg_right he (hp'.1 x)
  rw [finHockeyStick, Fintype.sum_sum_type, hacc, zero_add, Fintype.sum_prod_type]
  simp only [draftView_inr hp hq, draftView_inr hp' hq]
  rcases (gap_nonneg p q).eq_or_lt with hZ | hZ
  · -- no rejection for `p`
    refine le_trans (le_of_eq (sum_eq_zero fun x _ => sum_eq_zero fun y _ => max_eq_right ?_)) (draftCost_nonneg hε₀)
    rw [← hZ, div_zero, zero_sub, neg_nonpos]
    have := gap_nonneg p' q
    have h1 := le_max_right (q x - p' x) 0
    have h2 := le_max_right (p' y - q y) 0
    positivity
  rcases (gap_nonneg p' q).eq_or_lt with hZ' | hZ'
  · -- no rejection for `p'`: the divergence is the rejection mass of `p`
    have h0 : ∀ x, p' x ≤ q x := fun x => by
      have := (sum_eq_zero_iff_of_nonneg fun x _ => le_max_right (p' x - q x) 0).1 hZ'.symm x (mem_univ x)
      linarith [le_max_left (p' x - q x) 0]
    have h1 : ∀ x y, max (max (q x - p x) 0 * max (p y - q y) 0 / gap p q -
        Real.exp ε * (max (q x - p' x) 0 * max (p' y - q y) 0 / gap p' q)) 0 =
        max (q x - p x) 0 * max (p y - q y) 0 / gap p q := fun x y => by
      rw [← hZ', div_zero, mul_zero, sub_zero]
      exact max_eq_left (div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) hZ.le)
    simp only [h1, ← sum_div]
    rw [← sum_mul_sum]
    change gap q p * gap p q / gap p q ≤ _
    rw [mul_div_cancel_right₀ _ hZ.ne', gap_comm hp hq]
    refine le_trans (sum_le_sum fun x _ => max_le_max (sub_le_sub_left (h0 x) _) le_rfl) ?_
    exact (gap_le_tanh hε₀ hp hp' h).trans (tanh_le_draftCost hε₀)
  · exact draft_reject_le hε₀ hp hp' hq h hZ hZ' he

/-- **View B below `ε₀`, the upper bound.** For all neighbouring laws, each draft law, each finite vocabulary and `0 ≤ ε ≤ ε₀`, the
hockey-stick divergence of the two complete runs is at most the larger one of `draftCost ε₀` and
`tanh (ε₀ / 2) + (1 - e^(ε - ε₀)) / (e^ε₀ + 1)`. -/
theorem draftView_le_max {ε₀ ε : ℝ} (hε : 0 ≤ ε) (hεε : ε ≤ ε₀) {p p' q : Ω → ℝ} (hp : IsFinLaw p) (hp' : IsFinLaw p')
    (hq : IsFinLaw q) (h : RatioAdj ε₀ p p') :
    finHockeyStick (Real.exp ε) (draftView p q) (draftView p' q) ≤
      max (draftCost ε₀) (Real.tanh (ε₀ / 2) + (1 - Real.exp (ε - ε₀)) / (Real.exp ε₀ + 1)) := by
  have hε₀ : 0 ≤ ε₀ := hε.trans hεε
  rcases hεε.eq_or_lt with rfl | hlt
  · exact (draftView_le_draftCost hε₀ le_rfl hp hp' hq h).trans (le_max_left _ _)
  have hTV : ∑ x, max (p x - p' x) 0 ≤ Real.tanh (ε₀ / 2) := gap_le_tanh hε₀ hp hp' h
  have hTV' := gap_le_tanh hε₀ hp' hp h.symm
  have hVt := tanh_le_draftCost hε₀
  have hZA : ∑ x, max (q x - p x) 0 = gap p q := gap_comm hp hq
  have hZA' : ∑ x, max (q x - p' x) 0 = gap p' q := gap_comm hp' hq
  have hZ0 := gap_nonneg p q
  have hZ0' := gap_nonneg p' q
  have hmin := sum_min (q := q) hp
  have hL : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hLE : Real.exp ε < Real.exp ε₀ := Real.exp_lt_exp.2 hlt
  have hdiv : Real.exp (ε - ε₀) = Real.exp ε / Real.exp ε₀ := Real.exp_sub _ _
  have ht := tanh_half ε₀
  obtain ⟨r, hr0, hr1, -, hEr, htr, hVr⟩ := r_facts hε₀
  rw [finHockeyStick, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [draftView_inl hp hq, draftView_inl hp' hq, draftView_inr hp hq, draftView_inr hp' hq]
  have hratio : ∀ x, p x ≤ Real.exp ε₀ * p' x ∧ p' x ≤ Real.exp ε₀ * p x := h
  have hrej := fun (hZ : 0 < gap p q) (hZ' : 0 < gap p' q) l (hl0 : 0 ≤ l) (hl : l * gap p' q ≤ Real.exp ε * gap p q) =>
    reject_sum_le hp hq hZ hZ' hl0 hl
  rw [hdiv]
  generalize Real.exp ε₀ = E at *
  generalize Real.exp ε = L at *
  generalize Real.tanh (ε₀ / 2) = t at *
  have hE : 1 < E := by linarith
  have hE0 : 0 < E := by linarith
  have hc : 0 < E - 1 := by linarith
  have hEL : 0 < E - L := by linarith
  have ht' : t * (E + 1) = E - 1 := by rw [ht, div_mul_cancel₀ _ (by linarith)]
  -- the parameters `ω`, `κ` and `k`
  obtain ⟨ω, hω⟩ : ∃ ω, E * ω * (E - 1) = E - L := ⟨(E - L) / (E * (E - 1)), by field_simp⟩
  have hω0 : 0 < ω := by
    by_contra hc'
    push Not at hc'
    nlinarith [mul_nonneg hE0.le hc.le]
  have hωE : E * ω ≤ 1 := le_of_mul_le_mul_right (by linarith) hc
  have hW : t + (1 - L / E) / (E + 1) = t * (1 + ω) := by
    rw [ht]
    have hE1 : 0 < E + 1 := by linarith
    field_simp
    linear_combination -hω
  obtain ⟨k, hk0, hk1, hkE, hV⟩ : ∃ k, 0 < k ∧ k ≤ 1 ∧ 4 * (E * k) = (1 + k) ^ 2 ∧ draftCost ε₀ = t * (1 + k) := by
    have h1r : 0 < 1 + r := by linarith
    have h2r : 0 < 1 - r := by linarith
    have h3r : 0 < 1 - r ^ 2 := by nlinarith
    have h4r : 0 < 2 - r ^ 2 := by linarith
    refine ⟨(1 - r) / (1 + r), by positivity, by rw [div_le_one h1r]; linarith, ?_, ?_⟩
    · rw [hEr, show 1 - r ^ 2 = (1 - r) * (1 + r) by ring]
      field_simp
      ring
    · rw [hVr, htr]
      field_simp
      ring
  rw [hW, hV]
  rw [hV] at hVt
  have hκ : (E * ω)⁻¹ * (E - L) = E - 1 := by rw [← hω]; field_simp
  -- the sums
  have hG : ∑ x, max (min (p x) (q x) - L * min (p' x) (q x)) 0 =
      E * ω * ∑ x, (E * ω)⁻¹ * max (min (p x) (q x) - L * min (p' x) (q x)) 0 := by
    rw [← mul_sum, mul_inv_cancel_left₀ (by positivity)]
  have hκ0 : 0 ≤ (E * ω)⁻¹ := by positivity
  generalize (E * ω)⁻¹ = κ at *
  have htok := fun x => token_facts hL hLE hκ (hp.1 x) (hp'.1 x) (hq.1 x) (hratio x).1 (hratio x).2
  have hg0 : 0 ≤ ∑ x, κ * max (min (p x) (q x) - L * min (p' x) (q x)) 0 :=
    sum_nonneg fun x _ => mul_nonneg hκ0 (le_max_right _ _)
  have f3 := sum_le_sum fun x (_ : x ∈ univ) => (htok x).1
  have f5 := sum_le_sum fun x (_ : x ∈ univ) => (htok x).2.1
  have f2 := fun l hl => sum_le_sum fun x (_ : x ∈ univ) => ((htok x).2.2 l hl).1
  have f4 := fun l hl hlE => sum_le_sum fun x (_ : x ∈ univ) => ((htok x).2.2 l hl).2 hlE
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hmin] at f2 f3 f4 f5
  rw [← mul_sum] at hg0 hG
  rw [hG]
  have hD : ∑ x, max (max (q x - p' x) 0 - max (q x - p x) 0) 0 =
      ∑ x, max (max (q x - p x) 0 - max (q x - p' x) 0) 0 + gap p' q - gap p q := by
    rw [← hZA, ← hZA', ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rcases le_total (max (q x - p x) 0) (max (q x - p' x) 0) with h1 | h1
    · rw [max_eq_left (sub_nonneg.2 h1), max_eq_right (sub_nonpos.2 h1)]; ring
    · rw [max_eq_right (sub_nonpos.2 h1), max_eq_left (sub_nonneg.2 h1)]; ring
  have hD0 : 0 ≤ ∑ x, max (max (q x - p' x) 0 - max (q x - p x) 0) 0 := sum_nonneg fun x _ => le_max_right _ _
  have ha0 : 0 ≤ ∑ x, max (max (q x - p x) 0 - max (q x - p' x) 0) 0 := sum_nonneg fun x _ => le_max_right _ _
  have haZ : ∑ x, max (max (q x - p x) 0 - max (q x - p' x) 0) 0 ≤ gap p q := by
    rw [← hZA]
    exact sum_le_sum fun x _ => max_le (sub_le_self _ (le_max_right _ _)) (le_max_right _ _)
  have f1 : ∑ x, max (max (q x - p x) 0 - max (q x - p' x) 0) 0 ≤ t := by
    refine le_trans (sum_le_sum fun x _ => ?_) hTV'
    simp only [max_def]
    split_ifs <;> linarith
  have hb0 : ∀ l, 0 ≤ ∑ x, max (max (p x - q x) 0 - l * max (p' x - q x) 0) 0 := fun l => sum_nonneg fun x _ => le_max_right _ _
  have hbZ : ∀ l, 0 ≤ l → ∑ x, max (max (p x - q x) 0 - l * max (p' x - q x) 0) 0 ≤ gap p q := fun l hl =>
    sum_le_sum fun x _ => max_le (sub_le_self _ (mul_nonneg hl (le_max_right _ _))) (le_max_right _ _)
  have hb1 : ∀ l, 0 ≤ l → l ≤ 1 → ∑ x, max (max (p x - q x) 0 - l * max (p' x - q x) 0) 0 ≤
      l * ∑ x, max (max (p x - q x) 0 - 1 * max (p' x - q x) 0) 0 + (1 - l) * gap p q := fun l hl hl1 => by
    rw [gap, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => max_le ?_ ?_
    · nlinarith [mul_le_mul_of_nonneg_left (le_max_left (max (p x - q x) 0 - 1 * max (p' x - q x) 0) 0) hl]
    · exact add_nonneg (mul_nonneg hl (le_max_right _ _)) (mul_nonneg (by linarith) (le_max_right _ _))
  set a := ∑ x, max (max (q x - p x) 0 - max (q x - p' x) 0) 0
  set D := ∑ x, max (max (q x - p' x) 0 - max (q x - p x) 0) 0
  set g := κ * ∑ x, max (min (p x) (q x) - L * min (p' x) (q x)) 0
  rcases hZ0.eq_or_lt with hZ | hZ
  · -- no rejection for `p`
    have hR : ∑ x, ∑ y, max (max (q x - p x) 0 * max (p y - q y) 0 / gap p q -
        L * (max (q x - p' x) 0 * max (p' y - q y) 0 / gap p' q)) 0 = 0 := by
      refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => max_eq_right ?_
      rw [← hZ, div_zero, zero_sub, neg_nonpos]
      have h1 := le_max_right (q x - p' x) 0
      have h2 := le_max_right (p' y - q y) 0
      positivity
    rw [hR, add_zero]
    refine le_trans ?_ ((hVt.trans (le_max_left _ _)))
    exact (mul_le_of_le_one_left hg0 hωE).trans (by linarith [f2 1 le_rfl, hb0 1])
  rcases hZ0'.eq_or_lt with hZ' | hZ'
  · -- no rejection for `p'`
    have hg' : g ≤ 0 := by linarith
    have hR : ∑ x, ∑ y, max (max (q x - p x) 0 * max (p y - q y) 0 / gap p q -
        L * (max (q x - p' x) 0 * max (p' y - q y) 0 / gap p' q)) 0 = gap p q := by
      have h1 : ∀ x y, max (max (q x - p x) 0 * max (p y - q y) 0 / gap p q -
          L * (max (q x - p' x) 0 * max (p' y - q y) 0 / gap p' q)) 0 =
          max (q x - p x) 0 * max (p y - q y) 0 / gap p q := fun x y => by
        rw [← hZ', div_zero, mul_zero, sub_zero]
        exact max_eq_left (div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) hZ.le)
      simp only [h1, ← sum_div]
      rw [← sum_mul_sum, hZA]
      exact mul_div_cancel_right₀ _ hZ.ne'
    rw [hR]
    refine le_trans ?_ ((hVt.trans (le_max_left _ _)))
    have : E * ω * g ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hg'
    linarith
  have hsub : ∀ l, 1 ≤ l → l ≤ E → (l - 1) * (a + ∑ x, max (max (p x - q x) 0 - l * max (p' x - q x) 0) 0 + E * g -
      (E - 1) * (1 - gap p q)) ≤ (E - l) * (t - ∑ x, max (max (p x - q x) 0 - l * max (p' x - q x) 0) 0 - D) := fun l hl hlE =>
    (f4 l hl hlE).trans (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 hlE))
  exact combine (b := fun l => ∑ x, max (max (p x - q x) 0 - l * max (p' x - q x) 0) 0) hL hLE ht' hω0.le hω hk0 hk1 hkE hZ hZ' ha0 haZ
    f1 hD0 hD hg0 f3 f5 hb0 hbZ hb1 (fun l hl => (f2 l hl).trans hTV) hsub (hrej hZ hZ')

end Views

/-! ### Examples on a larger vocabulary -/

section Extend

variable {κ Ω : Type*} {f : κ → Ω}

private theorem ext_apply (hf : Function.Injective f) (g : κ → ℝ) (i : κ) : Function.extend f g 0 (f i) = g i := hf.extend_apply _ _ _

private theorem ext_zero (g : κ → ℝ) {x : Ω} (hx : x ∉ Set.range f) : Function.extend f g 0 x = 0 :=
  Function.extend_apply' _ _ _ hx

private theorem isFinLaw_ext [Fintype κ] [Fintype Ω] (hf : Function.Injective f) {g : κ → ℝ} (hg : IsFinLaw g) : IsFinLaw (Function.extend f g 0) := by
  refine ⟨fun x => ?_, ?_⟩
  · by_cases hx : x ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hx
      rw [ext_apply hf]
      exact hg.1 i
    · rw [ext_zero g hx]
  · rw [← hg.2]
    exact (Fintype.sum_of_injective f hf _ _ (fun x hx => ext_zero g hx) fun i => (ext_apply hf g i).symm).symm

private theorem ratioAdj_ext (hf : Function.Injective f) {ε₀ : ℝ} {g g' : κ → ℝ} (h : RatioAdj ε₀ g g') :
    RatioAdj ε₀ (Function.extend f g 0) (Function.extend f g' 0) := fun x => by
  by_cases hx : x ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hx
    rw [ext_apply hf, ext_apply hf]
    exact h i
  · rw [ext_zero g hx, ext_zero g' hx, mul_zero]
    exact ⟨le_rfl, le_rfl⟩

private theorem gap_ext [Fintype κ] [Fintype Ω] (hf : Function.Injective f) (g g' : κ → ℝ) :
    gap (Function.extend f g 0) (Function.extend f g' 0) = gap g g' := by
  refine (Fintype.sum_of_injective f hf _ _ (fun x hx => ?_) fun i => ?_).symm
  · rw [ext_zero g hx, ext_zero g' hx, sub_zero, max_self]
  · rw [ext_apply hf, ext_apply hf]

private theorem isFinLaw_four {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (h : a + b + c + d = 1) :
    IsFinLaw ![a, b, c, d] := by
  refine ⟨fun i => ?_, by rw [Fin.sum_univ_four]; exact h⟩
  fin_cases i
  exacts [ha, hb, hc, hd]

end Extend

/-! ### The exact values -/

section Exact

variable (Ω : Type*) [Fintype Ω]

/-- All ordered pairs of laws of view A: neighbouring target laws `p, p'` and one public draft law `q`. -/
def bitPairs [DecidableEq Ω] (ε₀ : ℝ) : Set ((Ω × Bool → ℝ) × (Ω × Bool → ℝ)) :=
  {c | ∃ p p' q : Ω → ℝ, IsFinLaw p ∧ IsFinLaw p' ∧ IsFinLaw q ∧ RatioAdj ε₀ p p' ∧ c = (bitView p q, bitView p' q)}

/-- All ordered pairs of laws of view B: neighbouring target laws `p, p'` and one public draft law `q`. -/
def draftPairs (ε₀ : ℝ) : Set ((Ω ⊕ Ω × Ω → ℝ) × (Ω ⊕ Ω × Ω → ℝ)) :=
  {c | ∃ p p' q : Ω → ℝ, IsFinLaw p ∧ IsFinLaw p' ∧ IsFinLaw q ∧ RatioAdj ε₀ p p' ∧ c = (draftView p q, draftView p' q)}

variable {Ω}

/-- The law with the mass `a` at the token `x` and equal masses at the other tokens. -/
private theorem isFinLaw_spike [DecidableEq Ω] (hΩ : 2 ≤ Fintype.card Ω) (x : Ω) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    IsFinLaw (fun i => if i = x then a else (1 - a) / ((Fintype.card Ω : ℝ) - 1)) ∧
      ∀ i, 0 < if i = x then a else (1 - a) / ((Fintype.card Ω : ℝ) - 1) := by
  have hn : (0 : ℝ) < (Fintype.card Ω : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card Ω := by exact_mod_cast hΩ
    linarith
  have hpos : ∀ i, 0 < if i = x then a else (1 - a) / ((Fintype.card Ω : ℝ) - 1) := fun i => by
    split_ifs
    · exact ha
    · exact div_pos (by linarith) hn
  refine ⟨⟨fun i => (hpos i).le, ?_⟩, hpos⟩
  rw [← add_sum_erase _ _ (mem_univ x), ite_eq_left rfl, sum_congr rfl fun i hi => ite_eq_right (ne_of_mem_erase hi), sum_const,
    card_erase_of_mem (mem_univ x), card_univ, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one, mul_div_cancel₀ _ hn.ne']
  ring

/-- Two positive neighbouring laws with the masses `E / (E + 1)` and `1 / (E + 1)` at one token, `E = e^ε₀`. -/
private theorem exists_two_tokens (hΩ : 2 ≤ Fintype.card Ω) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) :
    ∃ (p p' : Ω → ℝ) (x : Ω), IsFinLaw p ∧ IsFinLaw p' ∧ (∀ i, 0 < p i) ∧ (∀ i, 0 < p' i) ∧ RatioAdj ε₀ p p' ∧
      p x = Real.exp ε₀ / (Real.exp ε₀ + 1) ∧ p' x = 1 / (Real.exp ε₀ + 1) := by
  classical
  obtain ⟨x⟩ : Nonempty Ω := Fintype.card_pos_iff.1 (by omega)
  have hE : 1 ≤ Real.exp ε₀ := Real.one_le_exp hε₀
  have hE1 : 0 < Real.exp ε₀ + 1 := by linarith
  have hn : (0 : ℝ) < (Fintype.card Ω : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card Ω := by exact_mod_cast hΩ
    linarith
  have c1 : 1 - Real.exp ε₀ / (Real.exp ε₀ + 1) = 1 / (Real.exp ε₀ + 1) := by field_simp; ring
  have c2 : 1 - 1 / (Real.exp ε₀ + 1) = Real.exp ε₀ * (1 / (Real.exp ε₀ + 1)) := by field_simp; ring
  have c3 : Real.exp ε₀ / (Real.exp ε₀ + 1) = Real.exp ε₀ * (1 / (Real.exp ε₀ + 1)) := by ring
  have hs : 0 < 1 / (Real.exp ε₀ + 1) := by positivity
  obtain ⟨l1, l1'⟩ := isFinLaw_spike hΩ x (a := Real.exp ε₀ / (Real.exp ε₀ + 1)) (by positivity) (by linarith)
  obtain ⟨l2, l2'⟩ := isFinLaw_spike hΩ x (a := 1 / (Real.exp ε₀ + 1)) hs (by linarith [mul_pos (Real.exp_pos ε₀) hs])
  -- one law is `E` times the other one at each token
  have key : ∀ a b : ℝ, 0 < a → b = Real.exp ε₀ * a → a ≤ Real.exp ε₀ * b ∧ b ≤ Real.exp ε₀ * a := fun a b ha hb => by
    have h1 : a ≤ b := hb ▸ le_mul_of_one_le_left ha.le hE
    exact ⟨h1.trans (le_mul_of_one_le_left (ha.le.trans h1) hE), hb.le⟩
  refine ⟨_, _, x, l1, l2, l1', l2', fun i => ?_, ite_eq_left rfl, ite_eq_left rfl⟩
  by_cases hi : i = x
  · simp only [ite_eq_left hi]
    exact (key _ _ hs c3).symm
  · simp only [ite_eq_right hi]
    rw [c1, c2]
    exact key _ _ (div_pos hs hn) (mul_div_assoc _ _ _)

/-- Some pair of view A has an outcome of mass `tanh (ε₀ / 2)` for `p` and of mass `0` for `p'`. -/
private theorem exists_bitPair [DecidableEq Ω] (hΩ : 2 ≤ Fintype.card Ω) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) :
    ∃ c ∈ bitPairs Ω ε₀, ∃ A : Finset (Ω × Bool), ∑ i ∈ A, c.1 i = Real.tanh (ε₀ / 2) ∧ ∑ i ∈ A, c.2 i = 0 := by
  obtain ⟨p, p', x, hp, hp', -, -, h, hx, hx'⟩ := exists_two_tokens hΩ hε₀
  refine ⟨_, ⟨p, p', p', hp, hp', hp', h, rfl⟩, {(x, false)}, ?_, ?_⟩
  · have hE : 1 ≤ Real.exp ε₀ := Real.one_le_exp hε₀
    rw [sum_singleton]
    change bitView p p' (x, false) = _
    rw [bitView_false hp hp', hx, hx', ← sub_div, tanh_half]
    exact max_eq_left (div_nonneg (by linarith) (by linarith))
  · rw [sum_singleton]
    change bitView p' p' (x, false) = _
    rw [bitView_false hp' hp', sub_self, max_self]

/-- The four-token example. Its laws are rational in `r = √(1 - e^(-ε₀))`: with `D = 2 - r²`,
`p = (1 - r, 1, r (1 - r), 0) / D`, `p' = (1 / (1 + r), 1 - r², r / (1 + r), 0) / D`, `q = (1 / (1 + r), 1 - r², 0, r / (1 + r)) / D`.
The three runs "draft 1, output 2", "draft 1, output 3" and "draft 4, output 2" have the total mass `V` for `p` and `0` for `p'`. -/
private theorem exists_four_tokens (hΩ : 4 ≤ Fintype.card Ω) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) :
    ∃ p p' q : Ω → ℝ, IsFinLaw p ∧ IsFinLaw p' ∧ IsFinLaw q ∧ RatioAdj ε₀ p p' ∧
      (0 < ε₀ → 0 < gap p q ∧ 0 < gap p' q) ∧ ∃ A : Finset (Ω ⊕ Ω × Ω),
        ∑ i ∈ A, draftView p q i = draftCost ε₀ ∧ ∑ i ∈ A, draftView p' q i = 0 := by
  classical
  obtain ⟨f⟩ : Nonempty (Fin 4 ↪ Ω) := Function.Embedding.nonempty_of_card_le (by simpa using hΩ)
  have hf := f.injective
  obtain ⟨r, hr0, hr1, hrdef, hE, -, hV⟩ := r_facts hε₀
  have h1r : 0 < 1 - r := by linarith
  have h1r' : 0 < 1 + r := by linarith
  have hC : 0 < 1 - r ^ 2 := by nlinarith
  have hD : 0 < 2 - r ^ 2 := by linarith
  set P : Fin 4 → ℝ := ![(1 - r) / (2 - r ^ 2), 1 / (2 - r ^ 2), r * (1 - r) / (2 - r ^ 2), 0]
  set P' : Fin 4 → ℝ := ![1 / ((1 + r) * (2 - r ^ 2)), (1 - r ^ 2) / (2 - r ^ 2), r / ((1 + r) * (2 - r ^ 2)), 0]
  set Q : Fin 4 → ℝ := ![1 / ((1 + r) * (2 - r ^ 2)), (1 - r ^ 2) / (2 - r ^ 2), 0, r / ((1 + r) * (2 - r ^ 2))]
  have lP : IsFinLaw P := isFinLaw_four (by positivity) (by positivity) (by positivity) le_rfl (by field_simp; ring)
  have lP' : IsFinLaw P' := isFinLaw_four (by positivity) (by positivity) (by positivity) le_rfl (by field_simp; ring)
  have lQ : IsFinLaw Q := isFinLaw_four (by positivity) (by positivity) le_rfl (by positivity) (by field_simp; ring)
  -- the laws are neighbours
  have hadj : RatioAdj ε₀ P P' := by
    have hEC : Real.exp ε₀ * (1 - r ^ 2) = 1 := by rw [hE, one_div_mul_cancel hC.ne']
    have hE1 : 1 ≤ Real.exp ε₀ := Real.one_le_exp hε₀
    have e0 : 1 / ((1 + r) * (2 - r ^ 2)) = Real.exp ε₀ * ((1 - r) / (2 - r ^ 2)) := by
      rw [hE]
      have : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
      rw [this]
      field_simp
    have e1 : 1 / (2 - r ^ 2) = Real.exp ε₀ * ((1 - r ^ 2) / (2 - r ^ 2)) := by rw [mul_div_assoc', hEC]
    have e2 : r / ((1 + r) * (2 - r ^ 2)) = Real.exp ε₀ * (r * (1 - r) / (2 - r ^ 2)) := by
      rw [← mul_one_div r, e0]; ring
    have key : ∀ a b : ℝ, 0 ≤ a → b = Real.exp ε₀ * a → a ≤ Real.exp ε₀ * b ∧ b ≤ Real.exp ε₀ * a := fun a b ha hb => by
      have h1 : a ≤ b := hb ▸ le_mul_of_one_le_left ha hE1
      exact ⟨h1.trans (le_mul_of_one_le_left (ha.trans h1) hE1), hb.le⟩
    have n0 : 0 ≤ (1 - r) / (2 - r ^ 2) := by positivity
    have n1 : 0 ≤ (1 - r ^ 2) / (2 - r ^ 2) := by positivity
    have n2 : 0 ≤ r * (1 - r) / (2 - r ^ 2) := by positivity
    intro i
    fin_cases i
    · exact key _ _ n0 e0
    · exact (key _ _ n1 e1).symm
    · exact key _ _ n2 e2
    · change (0 : ℝ) ≤ Real.exp ε₀ * 0 ∧ (0 : ℝ) ≤ Real.exp ε₀ * 0
      simp
  -- the positive parts
  have d0 : Q 0 - P 0 = r ^ 2 / ((1 + r) * (2 - r ^ 2)) := by
    change 1 / ((1 + r) * (2 - r ^ 2)) - (1 - r) / (2 - r ^ 2) = _
    field_simp
    ring
  have d0' : 0 ≤ r ^ 2 / ((1 + r) * (2 - r ^ 2)) := by positivity
  have a0 : max (Q 0 - P 0) 0 = r ^ 2 / ((1 + r) * (2 - r ^ 2)) := by rw [d0, max_eq_left d0']
  have a3 : max (Q 3 - P 3) 0 = r / ((1 + r) * (2 - r ^ 2)) := by
    change max (r / ((1 + r) * (2 - r ^ 2)) - 0) 0 = _
    rw [sub_zero]
    exact max_eq_left (by positivity)
  have b0 : max (P 0 - Q 0) 0 = 0 := max_eq_right (by linarith)
  have b1 : max (P 1 - Q 1) 0 = r ^ 2 / (2 - r ^ 2) := by
    have : P 1 - Q 1 = r ^ 2 / (2 - r ^ 2) := by
      change 1 / (2 - r ^ 2) - (1 - r ^ 2) / (2 - r ^ 2) = _
      ring
    rw [this]
    exact max_eq_left (by positivity)
  have b2 : max (P 2 - Q 2) 0 = r * (1 - r) / (2 - r ^ 2) := by
    change max (r * (1 - r) / (2 - r ^ 2) - 0) 0 = _
    rw [sub_zero]
    exact max_eq_left (by positivity)
  have b3 : max (P 3 - Q 3) 0 = 0 := by
    refine max_eq_right ?_
    change 0 - r / ((1 + r) * (2 - r ^ 2)) ≤ 0
    rw [zero_sub, neg_nonpos]
    positivity
  have hZ : gap P Q = r / (2 - r ^ 2) := by
    rw [gap, Fin.sum_univ_four, b0, b1, b2, b3]
    ring
  -- the event
  have lp := isFinLaw_ext hf lP
  have lp' := isFinLaw_ext hf lP'
  have lq := isFinLaw_ext hf lQ
  refine ⟨_, _, _, lp, lp', lq, ratioAdj_ext hf hadj, fun hε => ?_, {.inr (f 0, f 1), .inr (f 0, f 2), .inr (f 3, f 1)}, ?_, ?_⟩
  · have hr : 0 < r := by
      rw [hrdef]
      exact Real.sqrt_pos.2 (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith)))
    rw [gap_ext hf, gap_ext hf, hZ]
    refine ⟨by positivity, lt_of_lt_of_le ?_ (single_le_sum (fun i _ => le_max_right (P' i - Q i) 0) (mem_univ 2))⟩
    change 0 < max (r / ((1 + r) * (2 - r ^ 2)) - 0) 0
    rw [sub_zero]
    exact lt_max_of_lt_left (by positivity)
  · rw [sum_insert (by simp), sum_insert (by simp), sum_singleton]
    rw [draftView_inr lp lq, draftView_inr lp lq, draftView_inr lp lq, gap_ext hf]
    simp only [ext_apply hf]
    rw [a0, a3, b1, b2, hZ, hV]
    rcases hr0.eq_or_lt with h0 | h0
    · simp [← h0]
    · field_simp
      ring
  · rw [sum_insert (by simp), sum_insert (by simp), sum_singleton]
    rw [draftView_inr lp' lq, draftView_inr lp' lq, draftView_inr lp' lq]
    simp only [ext_apply hf]
    have c0 : Q 0 - P' 0 = 0 := sub_self _
    have c1 : P' 1 - Q 1 = 0 := sub_self _
    rw [c0, c1]
    simp

private theorem exists_draftPair (hΩ : 4 ≤ Fintype.card Ω) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) :
    ∃ c ∈ draftPairs Ω ε₀, ∃ A : Finset (Ω ⊕ Ω × Ω), ∑ i ∈ A, c.1 i = draftCost ε₀ ∧ ∑ i ∈ A, c.2 i = 0 := by
  obtain ⟨p, p', q, hp, hp', hq, h, -, A, hA, hA'⟩ := exists_four_tokens hΩ hε₀
  exact ⟨_, ⟨p, p', q, hp, hp', hq, h, rfl⟩, A, hA, hA'⟩

/-- **View A, one token, the exact value.** For at least two tokens and each `ε ≥ 0`, the largest hockey-stick divergence over all
neighbouring target laws and all public draft laws is `tanh (ε₀ / 2)`. It does not depend on `ε`. -/
theorem isGreatest_bitView [DecidableEq Ω] (hΩ : 2 ≤ Fintype.card Ω) {ε₀ ε : ℝ} (hε₀ : 0 ≤ ε₀) (hε : 0 ≤ ε) :
    IsGreatest {x | ∃ p p' q : Ω → ℝ, IsFinLaw p ∧ IsFinLaw p' ∧ IsFinLaw q ∧ RatioAdj ε₀ p p' ∧
      x = finHockeyStick (Real.exp ε) (bitView p q) (bitView p' q)} (Real.tanh (ε₀ / 2)) := by
  have hub : ∀ p p' q : Ω → ℝ, IsFinLaw p → IsFinLaw p' → IsFinLaw q → RatioAdj ε₀ p p' →
      finHockeyStick (Real.exp ε) (bitView p q) (bitView p' q) ≤ Real.tanh (ε₀ / 2) := fun p p' q hp hp' hq h =>
    (bitView_le_gap hp hp' hq hε).trans (gap_le_tanh hε₀ hp hp' h)
  constructor
  · obtain ⟨_, ⟨p, p', q, hp, hp', hq, h, rfl⟩, A, hA, hA'⟩ := exists_bitPair hΩ hε₀
    refine ⟨p, p', q, hp, hp', hq, h, le_antisymm ?_ (hub p p' q hp hp' hq h)⟩
    have h1 := le_finHockeyStick (Real.exp ε) (bitView p q) (bitView p' q) A
    dsimp only at hA hA'
    rwa [hA, hA', mul_zero, sub_zero] at h1
  · rintro _ ⟨p, p', q, hp, hp', hq, h, rfl⟩
    exact hub p p' q hp hp' hq h

/-- **The accept bit alone.** For at least two tokens and each `ε ≥ 0`, the largest hockey-stick divergence of the two laws of the accept bit
is also `tanh (ε₀ / 2)`. So the bit alone, without the output token, has the full cost of view A. -/
theorem isGreatest_acceptBit [DecidableEq Ω] (hΩ : 2 ≤ Fintype.card Ω) {ε₀ ε : ℝ} (hε₀ : 0 ≤ ε₀) (hε : 0 ≤ ε) :
    IsGreatest {x | ∃ p p' q : Ω → ℝ, IsFinLaw p ∧ IsFinLaw p' ∧ IsFinLaw q ∧ RatioAdj ε₀ p p' ∧
      x = finHockeyStick (Real.exp ε) (pushLaw Prod.snd (bitView p q)) (pushLaw Prod.snd (bitView p' q))} (Real.tanh (ε₀ / 2)) := by
  have hbit : ∀ (P : Ω × Bool → ℝ) (b : Bool), pushLaw Prod.snd P b = ∑ y, P (y, b) := fun P b => by
    rw [pushLaw, sum_filter, Fintype.sum_prod_type]
    exact sum_congr rfl fun y _ => by simp
  have hub : ∀ p p' q : Ω → ℝ, IsFinLaw p → IsFinLaw p' → IsFinLaw q → RatioAdj ε₀ p p' →
      finHockeyStick (Real.exp ε) (pushLaw Prod.snd (bitView p q)) (pushLaw Prod.snd (bitView p' q)) ≤ Real.tanh (ε₀ / 2) :=
    fun p p' q hp hp' hq h => by
    refine le_trans ?_ ((bitView_le_gap hp hp' hq hε).trans (gap_le_tanh hε₀ hp hp' h))
    rw [finHockeyStick, finHockeyStick, Fintype.sum_prod_type_right]
    refine sum_le_sum fun b _ => ?_
    rw [hbit, hbit, mul_sum, ← sum_sub_distrib]
    exact max_le (sum_le_sum fun y _ => le_max_left _ _) (sum_nonneg fun y _ => le_max_right _ _)
  constructor
  · obtain ⟨p, p', x, hp, hp', -, -, h, hx, hx'⟩ := exists_two_tokens hΩ hε₀
    refine ⟨p, p', p', hp, hp', hp', h, le_antisymm ?_ (hub p p' p' hp hp' hp' h)⟩
    have h1 := le_finHockeyStick (Real.exp ε) (pushLaw Prod.snd (bitView p p')) (pushLaw Prod.snd (bitView p' p')) {false}
    rw [sum_singleton, sum_singleton, hbit, hbit] at h1
    simp only [bitView_false hp hp', bitView_false hp' hp', sub_self, max_self, sum_const_zero, mul_zero, sub_zero] at h1
    refine le_trans ?_ ((single_le_sum (fun i _ => le_max_right (p i - p' i) 0) (mem_univ x)).trans h1)
    rw [hx, hx', ← sub_div, tanh_half]
    exact le_max_left _ _
  · rintro _ ⟨p, p', q, hp, hp', hq, h, rfl⟩
    exact hub p p' q hp hp' hq h

/-- **The draft law must be public.** If the draft law depends on the private data, the accept bit can reveal the data completely, also for
equal target laws: here the draft is always accepted for `q` and never accepted for `q'`. -/
theorem private_draft_reveals : ∃ p q q' : Fin 2 → ℝ, IsFinLaw p ∧ IsFinLaw q ∧ IsFinLaw q' ∧
    ∑ y, bitView p q (y, true) = 1 ∧ ∑ y, bitView p q' (y, true) = 0 := by
  have l1 : IsFinLaw (![1, 0] : Fin 2 → ℝ) := ⟨fun i => by fin_cases i <;> simp, by simp⟩
  have l2 : IsFinLaw (![0, 1] : Fin 2 → ℝ) := ⟨fun i => by fin_cases i <;> simp, by simp⟩
  refine ⟨![1, 0], ![1, 0], ![0, 1], l1, l1, l2, ?_, ?_⟩
  · simp [bitView_true l1 l1]
  · simp [bitView_true l1 l2]

/-- **View B, one token, the exact value.** For at least four tokens and each `ε ≥ ε₀ ≥ 0`, the largest hockey-stick divergence over all
neighbouring target laws and all public draft laws is `draftCost ε₀ = 2 tanh (ε₀ / 2) / (1 + √(1 - e^(-ε₀)))`. -/
theorem isGreatest_draftView (hΩ : 4 ≤ Fintype.card Ω) {ε₀ ε : ℝ} (hε₀ : 0 ≤ ε₀) (hε : ε₀ ≤ ε) :
    IsGreatest {x | ∃ p p' q : Ω → ℝ, IsFinLaw p ∧ IsFinLaw p' ∧ IsFinLaw q ∧ RatioAdj ε₀ p p' ∧
      x = finHockeyStick (Real.exp ε) (draftView p q) (draftView p' q)}
      (2 * Real.tanh (ε₀ / 2) / (1 + √(1 - Real.exp (-ε₀)))) := by
  change IsGreatest _ (draftCost ε₀)
  constructor
  · obtain ⟨_, ⟨p, p', q, hp, hp', hq, h, rfl⟩, A, hA, hA'⟩ := exists_draftPair hΩ hε₀
    refine ⟨p, p', q, hp, hp', hq, h, le_antisymm ?_ (draftView_le_draftCost hε₀ hε hp hp' hq h)⟩
    have h1 := le_finHockeyStick (Real.exp ε) (draftView p q) (draftView p' q) A
    dsimp only at hA hA'
    rwa [hA, hA', mul_zero, sub_zero] at h1
  · rintro _ ⟨p, p', q, hp, hp', hq, h, rfl⟩
    exact draftView_le_draftCost hε₀ hε hp hp' hq h

/-- **View B, the lower bound for every real `ε`.** For at least four tokens some pair of neighbouring laws and some draft law give a
divergence of at least `draftCost ε₀`, also for `ε < ε₀`. -/
theorem exists_draftView_ge (hΩ : 4 ≤ Fintype.card Ω) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) :
    ∃ p p' q : Ω → ℝ, IsFinLaw p ∧ IsFinLaw p' ∧ IsFinLaw q ∧ RatioAdj ε₀ p p' ∧
      ∀ ε : ℝ, draftCost ε₀ ≤ finHockeyStick (Real.exp ε) (draftView p q) (draftView p' q) := by
  obtain ⟨p, p', q, hp, hp', hq, h, -, A, hA, hA'⟩ := exists_four_tokens hΩ hε₀
  refine ⟨p, p', q, hp, hp', hq, h, fun ε => ?_⟩
  have h1 := le_finHockeyStick (Real.exp ε) (draftView p q) (draftView p' q) A
  rwa [hA, hA', mul_zero, sub_zero] at h1

/-- **View B, a second lower bound for every real `ε`.** For at least three tokens some pair of neighbouring laws and some draft law give a
divergence of at least `tanh (ε₀ / 2) + (1 - e^(ε - ε₀)) / (e^ε₀ + 1)`. With `E = e^ε₀` the laws are `p = (1, 1, E - 1) / (E + 1)`,
`p' = (E, 1 / E, 1 - 1 / E) / (E + 1)` and `q = (E, 1, 0) / (E + 1)`. The laws do not depend on `ε`. -/
theorem exists_draftView_ge_three (hΩ : 3 ≤ Fintype.card Ω) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) :
    ∃ p p' q : Ω → ℝ, IsFinLaw p ∧ IsFinLaw p' ∧ IsFinLaw q ∧ RatioAdj ε₀ p p' ∧
      ∀ ε : ℝ, Real.tanh (ε₀ / 2) + (1 - Real.exp (ε - ε₀)) / (Real.exp ε₀ + 1) ≤
        finHockeyStick (Real.exp ε) (draftView p q) (draftView p' q) := by
  classical
  obtain ⟨f⟩ : Nonempty (Fin 3 ↪ Ω) := Function.Embedding.nonempty_of_card_le (by simpa using hΩ)
  have hf := f.injective
  have hE : 1 ≤ Real.exp ε₀ := Real.one_le_exp hε₀
  have hdiv : ∀ ε, Real.exp (ε - ε₀) = Real.exp ε / Real.exp ε₀ := fun ε => Real.exp_sub _ _
  simp only [tanh_half, hdiv]
  generalize hEE : Real.exp ε₀ = E at *
  have hE0 : 0 < E := by linarith
  have hE1 : 0 < E + 1 := by linarith
  have hEm : 0 ≤ E - 1 := by linarith
  set P : Fin 3 → ℝ := ![1 / (E + 1), 1 / (E + 1), (E - 1) / (E + 1)]
  set P' : Fin 3 → ℝ := ![E / (E + 1), 1 / (E * (E + 1)), (E - 1) / (E * (E + 1))]
  set Q : Fin 3 → ℝ := ![E / (E + 1), 1 / (E + 1), 0]
  have three : ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 → IsFinLaw ![a, b, c] := fun {a b c} ha hb hc h => by
    refine ⟨fun i => ?_, by simpa [Fin.sum_univ_three] using h⟩
    fin_cases i
    exacts [ha, hb, hc]
  have lP : IsFinLaw P := three (by positivity) (by positivity) (by positivity) (by field_simp; ring)
  have lP' : IsFinLaw P' := three (by positivity) (by positivity) (by positivity) (by field_simp; ring)
  have lQ : IsFinLaw Q := three (by positivity) (by positivity) le_rfl (by field_simp; ring)
  have hadj : RatioAdj ε₀ P P' := by
    have key : ∀ a b : ℝ, 0 ≤ a → b = E * a → a ≤ E * b ∧ b ≤ E * a := fun a b ha hb => by
      have h1 : a ≤ b := hb ▸ le_mul_of_one_le_left ha hE
      exact ⟨h1.trans (le_mul_of_one_le_left (ha.trans h1) hE), hb.le⟩
    intro i
    rw [hEE]
    fin_cases i
    · exact key (1 / (E + 1)) (E / (E + 1)) (by positivity) (mul_one_div _ _).symm
    · exact (key (1 / (E * (E + 1))) (1 / (E + 1)) (by positivity) (by field_simp)).symm
    · exact (key ((E - 1) / (E * (E + 1))) ((E - 1) / (E + 1)) (by positivity) (by field_simp)).symm
  have lp := isFinLaw_ext hf lP
  have lp' := isFinLaw_ext hf lP'
  have lq := isFinLaw_ext hf lQ
  refine ⟨_, _, _, lp, lp', lq, ratioAdj_ext hf hadj, fun ε => ?_⟩
  refine le_trans (le_of_eq ?_) (le_finHockeyStick (Real.exp ε) _ _ {.inl (f 1), .inr (f 0, f 2)})
  have v1 : min (P 1) (Q 1) = 1 / (E + 1) := min_self _
  have v2 : min (P' 1) (Q 1) = 1 / (E * (E + 1)) :=
    min_eq_left (one_div_le_one_div_of_le hE1 (le_mul_of_one_le_left hE1.le hE))
  have v3 : max (Q 0 - P 0) 0 = (E - 1) / (E + 1) := by
    have : Q 0 - P 0 = (E - 1) / (E + 1) := by change E / (E + 1) - 1 / (E + 1) = _; ring
    rw [this, max_eq_left (by positivity)]
  have v4 : max (P 2 - Q 2) 0 = (E - 1) / (E + 1) := by
    have : P 2 - Q 2 = (E - 1) / (E + 1) := sub_zero _
    rw [this, max_eq_left (by positivity)]
  have v5 : max (Q 0 - P' 0) 0 = 0 := by rw [show Q 0 - P' 0 = 0 from sub_self _, max_self]
  have v6 : max (P 0 - Q 0) 0 = 0 := by
    refine max_eq_right ?_
    change 1 / (E + 1) - E / (E + 1) ≤ 0
    rw [← sub_div]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hE1.le
  have v7 : max (P 1 - Q 1) 0 = 0 := by rw [show P 1 - Q 1 = 0 from sub_self _, max_self]
  have hZ : gap P Q = (E - 1) / (E + 1) := by rw [gap, Fin.sum_univ_three, v4, v6, v7]; ring
  rw [sum_pair (by simp), sum_pair (by simp), draftView_inl lp lq, draftView_inl lp' lq, draftView_inr lp lq, draftView_inr lp' lq,
    gap_ext hf]
  simp only [ext_apply hf]
  rw [v1, v2, v3, v4, v5, hZ, mul_self_div_self]
  field_simp
  ring

/-- **View B, one token, the exact value for each `ε ≥ 0`.** For at least four tokens the largest hockey-stick divergence over all
neighbouring target laws and all public draft laws is the larger one of `draftCost ε₀` and
`tanh (ε₀ / 2) + (1 - e^(ε - ε₀)) / (e^ε₀ + 1)`. For `ε ≥ ε₀` it is `draftCost ε₀`. -/
theorem isGreatest_draftView_all (hΩ : 4 ≤ Fintype.card Ω) {ε₀ ε : ℝ} (hε₀ : 0 ≤ ε₀) (hε : 0 ≤ ε) :
    IsGreatest {x | ∃ p p' q : Ω → ℝ, IsFinLaw p ∧ IsFinLaw p' ∧ IsFinLaw q ∧ RatioAdj ε₀ p p' ∧
      x = finHockeyStick (Real.exp ε) (draftView p q) (draftView p' q)}
      (max (2 * Real.tanh (ε₀ / 2) / (1 + √(1 - Real.exp (-ε₀))))
        (Real.tanh (ε₀ / 2) + (1 - Real.exp (ε - ε₀)) / (Real.exp ε₀ + 1))) := by
  change IsGreatest _ (max (draftCost ε₀) _)
  have hub : ∀ p p' q : Ω → ℝ, IsFinLaw p → IsFinLaw p' → IsFinLaw q → RatioAdj ε₀ p p' →
      finHockeyStick (Real.exp ε) (draftView p q) (draftView p' q) ≤
        max (draftCost ε₀) (Real.tanh (ε₀ / 2) + (1 - Real.exp (ε - ε₀)) / (Real.exp ε₀ + 1)) := fun p p' q hp hp' hq h => by
    rcases le_total ε ε₀ with h1 | h1
    · exact draftView_le_max hε h1 hp hp' hq h
    · exact (draftView_le_draftCost hε₀ h1 hp hp' hq h).trans (le_max_left _ _)
  constructor
  · rcases le_total (Real.tanh (ε₀ / 2) + (1 - Real.exp (ε - ε₀)) / (Real.exp ε₀ + 1)) (draftCost ε₀) with h1 | h1
    · obtain ⟨p, p', q, hp, hp', hq, h, hge⟩ := exists_draftView_ge hΩ hε₀
      refine ⟨p, p', q, hp, hp', hq, h, le_antisymm ?_ (hub p p' q hp hp' hq h)⟩
      rw [max_eq_left h1]
      exact hge ε
    · obtain ⟨p, p', q, hp, hp', hq, h, hge⟩ := exists_draftView_ge_three (Ω := Ω) (by omega) hε₀
      refine ⟨p, p', q, hp, hp', hq, h, le_antisymm ?_ (hub p p' q hp hp' hq h)⟩
      rw [max_eq_right h1]
      exact hge ε
  · rintro _ ⟨p, p', q, hp, hp', hq, h, rfl⟩
    exact hub p p' q hp hp' hq h

/-- **The crossing point.** With `r = √(1 - e^(-ε₀))`, the second term of `isGreatest_draftView_all` is the larger one if and only if
`e^(ε - ε₀) ≤ (1 + 2 r) / (1 + r)²`. -/
theorem draftCost_le_iff {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (ε : ℝ) :
    draftCost ε₀ ≤ Real.tanh (ε₀ / 2) + (1 - Real.exp (ε - ε₀)) / (Real.exp ε₀ + 1) ↔
      Real.exp (ε - ε₀) ≤ (1 + 2 * √(1 - Real.exp (-ε₀))) / (1 + √(1 - Real.exp (-ε₀))) ^ 2 := by
  obtain ⟨r, hr0, hr1, hr, hE, ht, hV⟩ := r_facts hε₀
  rw [← hr, hV, ht, hE]
  have h1 : 0 < 1 + r := by linarith
  have h2 : 0 < 1 - r ^ 2 := by nlinarith
  have h3 : 0 < 2 - r ^ 2 := by linarith
  have e1 : r ^ 2 / (2 - r ^ 2) + (1 - Real.exp (ε - ε₀)) / (1 / (1 - r ^ 2) + 1) - 2 * r ^ 2 / ((2 - r ^ 2) * (1 + r)) =
      (1 - r ^ 2) / (2 - r ^ 2) * ((1 + 2 * r) / (1 + r) ^ 2 - Real.exp (ε - ε₀)) := by
    have h4 : 1 / (1 - r ^ 2) + 1 = (2 - r ^ 2) / (1 - r ^ 2) := by field_simp; ring
    rw [h4]
    field_simp
    ring
  rw [← sub_nonneg, e1, ← sub_nonneg (b := Real.exp (ε - ε₀)), mul_nonneg_iff_of_pos_left (div_pos h2 h3)]

/-- **View B, total variation distance.** For at least three tokens the largest total variation distance (`ε = 0`) of the two complete runs
is `1 - e^(-ε₀)`. -/
theorem isGreatest_draftView_zero (hΩ : 3 ≤ Fintype.card Ω) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) :
    IsGreatest {x | ∃ p p' q : Ω → ℝ, IsFinLaw p ∧ IsFinLaw p' ∧ IsFinLaw q ∧ RatioAdj ε₀ p p' ∧
      x = finHockeyStick 1 (draftView p q) (draftView p' q)} (1 - Real.exp (-ε₀)) := by
  have hW : Real.tanh (ε₀ / 2) + (1 - Real.exp (0 - ε₀)) / (Real.exp ε₀ + 1) = 1 - Real.exp (-ε₀) := by
    have := Real.exp_pos ε₀
    rw [zero_sub, tanh_half, Real.exp_neg]
    field_simp
  have hV : draftCost ε₀ ≤ 1 - Real.exp (-ε₀) := by
    rw [← hW, draftCost_le_iff hε₀]
    obtain ⟨r, hr0, hr1, hr, hE, -, -⟩ := r_facts hε₀
    have h2 : 0 < 1 - r ^ 2 := by nlinarith
    rw [← hr, zero_sub, Real.exp_neg, hE, one_div, inv_inv, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (pow_nonneg hr0 3) hr0, pow_nonneg hr0 3]
  have hub : ∀ p p' q : Ω → ℝ, IsFinLaw p → IsFinLaw p' → IsFinLaw q → RatioAdj ε₀ p p' →
      finHockeyStick 1 (draftView p q) (draftView p' q) ≤ 1 - Real.exp (-ε₀) := fun p p' q hp hp' hq h => by
    have h1 := draftView_le_max le_rfl hε₀ hp hp' hq h
    rwa [Real.exp_zero, hW, max_eq_right hV] at h1
  constructor
  · obtain ⟨p, p', q, hp, hp', hq, h, hge⟩ := exists_draftView_ge_three hΩ hε₀
    refine ⟨p, p', q, hp, hp', hq, h, le_antisymm ?_ (hub p p' q hp hp' hq h)⟩
    have h1 := hge 0
    rwa [Real.exp_zero, hW] at h1
  · rintro _ ⟨p, p', q, hp, hp', hq, h, rfl⟩
    exact hub p p' q hp hp' hq h

/-! ### Laws with full support -/

/-- The value of view A is attained by laws with full support: for each vocabulary with at least two tokens there are positive
neighbouring laws `p, p'` and a positive draft law (`q = p'`) with the divergence `tanh (ε₀ / 2)` for each `ε ≥ 0`. -/
theorem exists_bitView_eq_pos [DecidableEq Ω] (hΩ : 2 ≤ Fintype.card Ω) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) :
    ∃ p p' : Ω → ℝ, IsFinLaw p ∧ IsFinLaw p' ∧ (∀ i, 0 < p i) ∧ (∀ i, 0 < p' i) ∧ RatioAdj ε₀ p p' ∧
      ∀ ε : ℝ, 0 ≤ ε → finHockeyStick (Real.exp ε) (bitView p p') (bitView p' p') = Real.tanh (ε₀ / 2) := by
  obtain ⟨p, p', x, hp, hp', hpos, hpos', h, hx, hx'⟩ := exists_two_tokens hΩ hε₀
  refine ⟨p, p', hp, hp', hpos, hpos', h, fun ε hε => ?_⟩
  rw [bitView_eq_gap hp hp' hε]
  refine le_antisymm (gap_le_tanh hε₀ hp hp' h) ?_
  have h1 := single_le_sum (fun i _ => le_max_right (p i - p' i) 0) (mem_univ x)
  refine le_trans ?_ h1
  rw [hx, hx', ← sub_div, tanh_half]
  exact le_max_left _ _

/-- The mixture of `p` with the uniform law. -/
private noncomputable def blur (p : Ω → ℝ) (t : ℝ) (x : Ω) : ℝ := (1 - t) * p x + t * (Fintype.card Ω : ℝ)⁻¹

private theorem blur_pos [Nonempty Ω] {p : Ω → ℝ} (hp : IsFinLaw p) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    IsFinLaw (blur p t) ∧ ∀ i, 0 < blur p t i := by
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hpos : ∀ i, 0 < blur p t i := fun i =>
    add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hp.1 i)) (mul_pos ht (inv_pos.2 hn))
  refine ⟨⟨fun i => (hpos i).le, ?_⟩, hpos⟩
  simp only [blur]
  rw [sum_add_distrib, ← mul_sum, hp.2, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

private theorem continuous_blur (p : Ω → ℝ) (x : Ω) : Continuous fun t => blur p t x := by
  unfold blur
  fun_prop

private theorem ratioAdj_blur {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) {p p' : Ω → ℝ} (h : RatioAdj ε₀ p p') {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    RatioAdj ε₀ (blur p t) (blur p' t) := by
  have key : ∀ a b : ℝ, a ≤ Real.exp ε₀ * b →
      (1 - t) * a + t * (Fintype.card Ω : ℝ)⁻¹ ≤ Real.exp ε₀ * ((1 - t) * b + t * (Fintype.card Ω : ℝ)⁻¹) := fun a b hab => by
    have h1 := mul_le_mul_of_nonneg_left hab (sub_nonneg.2 ht1.le)
    have h2 : t * (Fintype.card Ω : ℝ)⁻¹ ≤ Real.exp ε₀ * (t * (Fintype.card Ω : ℝ)⁻¹) :=
      le_mul_of_one_le_left (by positivity) (Real.one_le_exp hε₀)
    linarith
  exact fun x => ⟨key _ _ (h x).1, key _ _ (h x).2⟩

/-- **View B with full support.** If all laws must be positive, `draftCost ε₀` is still the least upper bound. (The four-token example has
zeros. The theorem does not say whether positive laws attain the value; see "Limits" at the top of the file.) -/
theorem isLUB_draftView_pos (hΩ : 4 ≤ Fintype.card Ω) {ε₀ ε : ℝ} (hε₀ : 0 ≤ ε₀) (hε : ε₀ ≤ ε) :
    IsLUB {x | ∃ p p' q : Ω → ℝ, IsFinLaw p ∧ IsFinLaw p' ∧ IsFinLaw q ∧ (∀ i, 0 < p i) ∧ (∀ i, 0 < p' i) ∧ (∀ i, 0 < q i) ∧
      RatioAdj ε₀ p p' ∧ x = finHockeyStick (Real.exp ε) (draftView p q) (draftView p' q)} (draftCost ε₀) := by
  have : Nonempty Ω := Fintype.card_pos_iff.1 (by omega)
  refine ⟨?_, fun u hu => ?_⟩
  · rintro _ ⟨p, p', q, hp, hp', hq, -, -, -, h, rfl⟩
    exact draftView_le_draftCost hε₀ hε hp hp' hq h
  obtain ⟨p, p', q, hp, hp', hq, h, hgap, A, hA, hA'⟩ := exists_four_tokens hΩ hε₀
  have hmem : ∀ t : ℝ, 0 < t → t < 1 →
      finHockeyStick (Real.exp ε) (draftView (blur p t) (blur q t)) (draftView (blur p' t) (blur q t)) ≤ u := fun t ht ht1 => by
    obtain ⟨l1, l1'⟩ := blur_pos hp ht ht1
    obtain ⟨l2, l2'⟩ := blur_pos hp' ht ht1
    obtain ⟨l3, l3'⟩ := blur_pos hq ht ht1
    exact hu ⟨_, _, _, l1, l2, l3, l1', l2', l3', ratioAdj_blur hε₀ h ht ht1, rfl⟩
  rcases hε₀.eq_or_lt with rfl | hpos
  · have h0 : draftCost 0 = 0 := by simp [draftCost]
    rw [h0]
    exact (sum_nonneg fun _ _ => le_max_right _ _).trans (hmem (1 / 2) (by norm_num) (by norm_num))
  obtain ⟨hZ, hZ'⟩ := hgap hpos
  -- the masses are continuous in the mixing weight
  set m : (Ω → ℝ) → ℝ → Ω ⊕ Ω × Ω → ℝ := fun a t => Sum.elim (fun x => min (blur a t x) (blur q t x)) fun z =>
    max (blur q t z.1 - blur a t z.1) 0 * max (blur a t z.2 - blur q t z.2) 0 / gap (blur a t) (blur q t) with hm
  have hview : ∀ {a : Ω → ℝ} {t : ℝ}, IsFinLaw (blur a t) → IsFinLaw (blur q t) → draftView (blur a t) (blur q t) = m a t := by
    intro a t ha hq'
    funext z
    rcases z with x | ⟨x, y⟩
    · exact draftView_inl ha hq' x
    · exact draftView_inr ha hq' x y
  have hb0 : ∀ a : Ω → ℝ, blur a 0 = a := fun a => by
    funext x
    simp [blur]
  have hcont : ∀ {a : Ω → ℝ}, 0 < gap a q → ∀ z, ContinuousAt (fun t => m a t z) 0 := by
    intro a ha z
    have c1 := continuous_blur a
    have c2 := continuous_blur q
    rcases z with x | ⟨x, y⟩
    · exact ((c1 x).min (c2 x)).continuousAt
    · refine ContinuousAt.div (Continuous.continuousAt ?_) (Continuous.continuousAt ?_) ?_
      · exact (((c2 x).sub (c1 x)).max continuous_const).mul (((c1 y).sub (c2 y)).max continuous_const)
      · exact continuous_finsetSum _ fun x _ => ((c1 x).sub (c2 x)).max continuous_const
      · rw [hb0, hb0]
        exact ha.ne'
  have hlim : ContinuousAt (fun t => finHockeyStick (Real.exp ε) (m p t) (m p' t)) 0 :=
    tendsto_finsetSum _ fun z _ => ((hcont hZ z).sub ((hcont hZ' z).const_mul _)).max continuousAt_const
  have h1 : finHockeyStick (Real.exp ε) (m p 0) (m p' 0) ≤ u := by
    refine le_of_tendsto (hlim.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have l1 := (blur_pos hp ht.1 ht.2).1
    have l2 := (blur_pos hp' ht.1 ht.2).1
    have l3 := (blur_pos hq ht.1 ht.2).1
    rw [← hview l1 l3, ← hview l2 l3]
    exact hmem t ht.1 ht.2
  rw [← hview (by rwa [hb0]) (by rwa [hb0]), ← hview (by rwa [hb0]) (by rwa [hb0]), hb0, hb0, hb0] at h1
  refine le_trans ?_ h1
  have h2 := le_finHockeyStick (Real.exp ε) (draftView p q) (draftView p' q) A
  rwa [hA, hA', mul_zero, sub_zero] at h2

/-! ### Comparison of the two values -/

theorem draftCost_lt_one {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) : draftCost ε₀ < 1 := by
  obtain ⟨r, hr0, hr1, -, -, -, hV⟩ := r_facts hε₀
  have hD : 0 < 2 - r ^ 2 := by nlinarith
  rw [hV, div_lt_one (by positivity)]
  nlinarith [mul_nonneg hr0 (sub_nonneg.2 hr1.le), mul_nonneg (sq_nonneg r) (sub_nonneg.2 hr1.le)]

/-- For `ε₀ > 0`, a visible rejected draft costs strictly more than the accept bit, and less than two times as much. -/
theorem tanh_lt_draftCost {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    Real.tanh (ε₀ / 2) < draftCost ε₀ ∧ draftCost ε₀ < 2 * Real.tanh (ε₀ / 2) := by
  have ht : 0 < Real.tanh (ε₀ / 2) := by
    rw [tanh_half]
    exact div_pos (sub_pos.2 (Real.one_lt_exp_iff.2 hε₀)) (by positivity)
  have h1 : Real.exp (-ε₀) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hs : 0 < √(1 - Real.exp (-ε₀)) := Real.sqrt_pos.2 (by linarith)
  have hs1 : √(1 - Real.exp (-ε₀)) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith [Real.exp_pos (-ε₀)]
  unfold draftCost
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

/-- For small `ε₀` the visible draft token costs two times as much as the accept bit: the ratio of the two values tends to `2`. -/
theorem tendsto_draftCost_div_tanh : Tendsto (fun ε₀ => draftCost ε₀ / Real.tanh (ε₀ / 2)) (𝓝[>] 0) (𝓝 2) := by
  have h : ContinuousAt (fun ε₀ : ℝ => 2 / (1 + √(1 - Real.exp (-ε₀)))) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
  have h2 : Tendsto (fun ε₀ : ℝ => 2 / (1 + √(1 - Real.exp (-ε₀)))) (𝓝[>] 0) (𝓝 2) := by
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have ht : Real.tanh (x / 2) ≠ 0 := by
    rw [tanh_half]
    exact (div_pos (sub_pos.2 (Real.one_lt_exp_iff.2 hx)) (by positivity)).ne'
  rw [draftCost]
  field_simp

/-! ### The guarantees in the language of the library -/

open MeasureTheory in
/-- View A is `(0, tanh (ε₀ / 2))`-DP. The direction is arbitrary, because `RatioAdj` is symmetric. -/
theorem bitView_indist [DecidableEq Ω] [MeasurableSpace (Ω × Bool)] [MeasurableSingletonClass (Ω × Bool)] {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    {p p' q : Ω → ℝ} (hp : IsFinLaw p) (hp' : IsFinLaw p') (hq : IsFinLaw q) (h : RatioAdj ε₀ p p') :
    Indist (Curve.approx 0 (ENNReal.ofReal (Real.tanh (ε₀ / 2)))) (PrintedLabelDP.itemLaw (bitView p' q))
      (PrintedLabelDP.itemLaw (bitView p q)) := by
  rw [← hockeyStick_le_iff, hockeyStick_itemLaw 0 (isFinLaw_bitView hp hq).1 (isFinLaw_bitView hp' hq).1]
  exact ENNReal.ofReal_le_ofReal ((bitView_le_gap hp hp' hq le_rfl).trans (gap_le_tanh hε₀ hp hp' h))

open MeasureTheory in
/-- View B is `(ε₀, draftCost ε₀)`-DP. The direction is arbitrary, because `RatioAdj` is symmetric. -/
theorem draftView_indist [MeasurableSpace (Ω ⊕ Ω × Ω)] [MeasurableSingletonClass (Ω ⊕ Ω × Ω)] {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    {p p' q : Ω → ℝ} (hp : IsFinLaw p) (hp' : IsFinLaw p') (hq : IsFinLaw q) (h : RatioAdj ε₀ p p') :
    Indist (Curve.approx ε₀ (ENNReal.ofReal (draftCost ε₀))) (PrintedLabelDP.itemLaw (draftView p' q))
      (PrintedLabelDP.itemLaw (draftView p q)) := by
  rw [← hockeyStick_le_iff, hockeyStick_itemLaw ε₀ (isFinLaw_draftView hp hq).1 (isFinLaw_draftView hp' hq).1]
  exact ENNReal.ofReal_le_ofReal (draftView_le_draftCost hε₀ le_rfl hp hp' hq h)

/-! ### `T` adaptive tokens -/

theorem isFinLaw_of_mem_bitPairs [DecidableEq Ω] {ε₀ : ℝ} {c : (Ω × Bool → ℝ) × (Ω × Bool → ℝ)} (hc : c ∈ bitPairs Ω ε₀) :
    IsFinLaw c.1 ∧ IsFinLaw c.2 := by
  obtain ⟨p, p', q, hp, hp', hq, -, rfl⟩ := hc
  exact ⟨isFinLaw_bitView hp hq, isFinLaw_bitView hp' hq⟩

theorem isFinLaw_of_mem_draftPairs {ε₀ : ℝ} {c : (Ω ⊕ Ω × Ω → ℝ) × (Ω ⊕ Ω × Ω → ℝ)} (hc : c ∈ draftPairs Ω ε₀) :
    IsFinLaw c.1 ∧ IsFinLaw c.2 := by
  obtain ⟨p, p', q, hp, hp', hq, -, rfl⟩ := hc
  exact ⟨isFinLaw_draftView hp hq, isFinLaw_draftView hp' hq⟩

/-- **View A, `T` adaptive tokens, the exact value.** After each history the target laws are a new neighbouring pair, and the draft law
is a new public law. The observer sees `T` output tokens and `T` accept bits. For each `ε ≥ 0` the largest value `P(S) - e^ε P'(S)` is
`1 - (1 - tanh (ε₀ / 2))^T`. -/
theorem isGreatest_bitView_adaptive [DecidableEq Ω] (hΩ : 2 ≤ Fintype.card Ω) {ε₀ ε : ℝ} (hε₀ : 0 ≤ ε₀) (hε : 0 ≤ ε) (T : ℕ) :
    IsGreatest (adaptiveValues (bitPairs Ω ε₀) T ε) (1 - (1 - Real.tanh (ε₀ / 2)) ^ T) := by
  refine isGreatest_adaptiveValues (ε₀ := 0) (Real.tanh_lt_one _).le (fun c hc => isFinLaw_of_mem_bitPairs hc) ?_
    (exists_bitPair hΩ hε₀) (by simpa using hε)
  rintro _ ⟨p, p', q, hp, hp', hq, h, rfl⟩ S
  exact (le_finHockeyStick _ _ _ S).trans ((bitView_le_gap hp hp' hq le_rfl).trans (gap_le_tanh hε₀ hp hp' h))

/-- **View B, `T` adaptive tokens, the exact value.** The observer also sees each rejected draft token. For each `ε ≥ T ε₀` the largest
value `P(S) - e^ε P'(S)` is `1 - (1 - draftCost ε₀)^T`. -/
theorem isGreatest_draftView_adaptive [DecidableEq Ω] (hΩ : 4 ≤ Fintype.card Ω) {ε₀ ε : ℝ} (hε₀ : 0 ≤ ε₀) (T : ℕ)
    (hε : T * ε₀ ≤ ε) : IsGreatest (adaptiveValues (draftPairs Ω ε₀) T ε) (1 - (1 - draftCost ε₀) ^ T) := by
  refine isGreatest_adaptiveValues (ε₀ := ε₀) (draftCost_lt_one hε₀).le (fun c hc => isFinLaw_of_mem_draftPairs hc) ?_
    (exists_draftPair hΩ hε₀) hε
  rintro _ ⟨p, p', q, hp, hp', hq, h, rfl⟩ S
  exact (le_finHockeyStick _ _ _ S).trans (draftView_le_draftCost hε₀ le_rfl hp hp' hq h)

/-- All ordered pairs of laws of a plain token from the target model, without a draft. A plain token is coded as an accepted token. -/
def plainPairs (Ω : Type*) [Fintype Ω] (ε₀ : ℝ) : Set ((Ω ⊕ Ω × Ω → ℝ) × (Ω ⊕ Ω × Ω → ℝ)) :=
  {c | ∃ p p' : Ω → ℝ, IsFinLaw p ∧ IsFinLaw p' ∧ RatioAdj ε₀ p p' ∧ c = (Sum.elim p 0, Sum.elim p' 0)}

/-- **View B with plain tokens.** After each history the next step can be a tested draft token or a plain token from the target law, by free
choice. For each `ε ≥ T ε₀` the largest value for `T` tokens is still `1 - (1 - draftCost ε₀)^T`. The lower bound tests a draft at every
step. -/
theorem isGreatest_draftView_adaptive_plain [DecidableEq Ω] (hΩ : 4 ≤ Fintype.card Ω) {ε₀ ε : ℝ} (hε₀ : 0 ≤ ε₀) (T : ℕ)
    (hε : T * ε₀ ≤ ε) : IsGreatest (adaptiveValues (draftPairs Ω ε₀ ∪ plainPairs Ω ε₀) T ε) (1 - (1 - draftCost ε₀) ^ T) := by
  obtain ⟨c0, hc0, hA⟩ := exists_draftPair hΩ hε₀
  have hlaw : ∀ {p : Ω → ℝ}, IsFinLaw p → IsFinLaw (Sum.elim p 0 : Ω ⊕ Ω × Ω → ℝ) := fun {p} hp => by
    refine ⟨?_, by simp [Fintype.sum_sum_type, hp.2]⟩
    rintro (x | x)
    · exact hp.1 x
    · exact le_rfl
  refine isGreatest_adaptiveValues (ε₀ := ε₀) (draftCost_lt_one hε₀).le ?_ ?_ ⟨c0, Or.inl hc0, hA⟩ hε
  · rintro c (hc | ⟨p, p', hp, hp', -, rfl⟩)
    · exact isFinLaw_of_mem_draftPairs hc
    · exact ⟨hlaw hp, hlaw hp'⟩
  · rintro c (⟨p, p', q, hp, hp', hq, h, rfl⟩ | ⟨p, p', -, -, h, rfl⟩) S
    · exact (le_finHockeyStick _ _ _ S).trans (draftView_le_draftCost hε₀ le_rfl hp hp' hq h)
    · refine le_trans ?_ (draftCost_nonneg hε₀)
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_nonpos ?_
      rintro (x | x) -
      · simpa using (h x).1
      · simp

end Exact

/-! ### The repair: a constant factor on the acceptance probability -/

section Repair

variable {Ω : Type*} [Fintype Ω]

/-- The replacement law of the repair, `(p - β min(p, q)) / (1 - β ∑ min(p, q))`. -/
noncomputable def repairReplace (β : ℝ) (p q : Ω → ℝ) (y : Ω) : ℝ :=
  (p y - β * min (p y) (q y)) / (1 - β * ∑ x, min (p x) (q x))

/-- The complete run of the repair: accept the draft with probability `β min(1, p / q)`, and draw the replacement from
`repairReplace β p q`. -/
noncomputable def repairDraftView (β : ℝ) (p q : Ω → ℝ) : Ω ⊕ Ω × Ω → ℝ :=
  runLaw q (fun x => β * acceptProb p q x) (repairReplace β p q)

/-- View A of the repair: the output token and the accept bit. -/
noncomputable def repairBitView [DecidableEq Ω] (β : ℝ) (p q : Ω → ℝ) : Ω × Bool → ℝ := pushLaw hideDraft (repairDraftView β p q)

variable {β : ℝ} {p p' q : Ω → ℝ}

private theorem sum_min_mem (hp : IsFinLaw p) (hq : IsFinLaw q) : 0 ≤ ∑ x, min (p x) (q x) ∧ ∑ x, min (p x) (q x) ≤ 1 := by
  refine ⟨sum_nonneg fun x _ => le_min (hp.1 x) (hq.1 x), ?_⟩
  rw [← hp.2]
  exact sum_le_sum fun x _ => min_le_left _ _

private theorem norm_pos (hβ : 0 ≤ β) (hβ1 : β < 1) (hp : IsFinLaw p) (hq : IsFinLaw q) : 0 < 1 - β * ∑ x, min (p x) (q x) := by
  have := mul_le_mul_of_nonneg_left (sum_min_mem hp hq).2 hβ
  linarith

omit [Fintype Ω] in
private theorem mul_repairAccept (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (x : Ω) :
    q x * (β * acceptProb p q x) = β * min (p x) (q x) := by rw [mul_left_comm, mul_acceptProb hp hq]

private theorem sum_repairReject (hp : IsFinLaw p) (hq : IsFinLaw q) :
    ∑ x, q x * (1 - β * acceptProb p q x) = 1 - β * ∑ x, min (p x) (q x) := by
  simp only [mul_sub, mul_one, mul_repairAccept hp.1 hq.1]
  rw [sum_sub_distrib, hq.2, ← mul_sum]

/-- The repair, accepted draft: the mass is `β min(p, q)`. -/
theorem repairDraftView_inl (hp : IsFinLaw p) (hq : IsFinLaw q) (x : Ω) :
    repairDraftView β p q (.inl x) = β * min (p x) (q x) := mul_repairAccept hp.1 hq.1 x

/-- The repair, rejected draft: the mass is `(q - β min(p, q))(x) (p - β min(p, q))(y) / (1 - β ∑ min(p, q))`. -/
theorem repairDraftView_inr (hp : IsFinLaw p) (hq : IsFinLaw q) (x y : Ω) : repairDraftView β p q (.inr (x, y)) =
    (q x - β * min (p x) (q x)) * ((p y - β * min (p y) (q y)) / (1 - β * ∑ x, min (p x) (q x))) := by
  change q x * (1 - β * acceptProb p q x) * repairReplace β p q y = _
  rw [mul_sub, mul_one, mul_repairAccept hp.1 hq.1, repairReplace]

theorem repairBitView_true [DecidableEq Ω] (hp : IsFinLaw p) (hq : IsFinLaw q) (y : Ω) :
    repairBitView β p q (y, true) = β * min (p y) (q y) := by
  rw [repairBitView, repairDraftView, pushLaw_hideDraft_true, mul_repairAccept hp.1 hq.1]

theorem repairBitView_false [DecidableEq Ω] (hβ : 0 ≤ β) (hβ1 : β < 1) (hp : IsFinLaw p) (hq : IsFinLaw q) (y : Ω) :
    repairBitView β p q (y, false) = p y - β * min (p y) (q y) := by
  rw [repairBitView, repairDraftView, pushLaw_hideDraft_false, sum_repairReject hp hq, repairReplace,
    mul_div_cancel₀ _ (norm_pos hβ hβ1 hp hq).ne']

/-- **The repair is a correct sampler.** Its output token has the target law `p`. -/
theorem repair_tokenLaw_eq [DecidableEq Ω] (hβ : 0 ≤ β) (hβ1 : β < 1) (hp : IsFinLaw p) (hq : IsFinLaw q) :
    pushLaw outToken (repairDraftView β p q) = p := by
  funext y
  rw [repairDraftView, pushLaw_outToken, sum_repairReject hp hq, repairReplace, mul_div_cancel₀ _ (norm_pos hβ hβ1 hp hq).ne',
    mul_repairAccept hp.1 hq.1]
  ring

theorem isFinLaw_repairDraftView (hβ : 0 ≤ β) (hβ1 : β < 1) (hp : IsFinLaw p) (hq : IsFinLaw q) :
    IsFinLaw (repairDraftView β p q) := by
  have hN := norm_pos hβ hβ1 hp hq
  have h1 : ∀ x, β * min (p x) (q x) ≤ min (p x) (q x) := fun x =>
    mul_le_of_le_one_left (le_min (hp.1 x) (hq.1 x)) hβ1.le
  refine isFinLaw_runLaw hq (fun x => ?_) (fun x => ?_) (fun y => ?_) (Or.inl ?_)
  · rw [mul_repairAccept hp.1 hq.1]
    exact mul_nonneg hβ (le_min (hp.1 x) (hq.1 x))
  · rw [mul_sub, mul_one, mul_repairAccept hp.1 hq.1, sub_nonneg]
    exact (h1 x).trans (min_le_right _ _)
  · exact div_nonneg (sub_nonneg.2 ((h1 y).trans (min_le_left _ _))) hN.le
  · simp only [repairReplace]
    rw [← sum_div, sum_sub_distrib, hp.2, ← mul_sum]
    exact div_self hN.ne'

/-- The repair accepts a draft with probability `β (1 - Z)`. The standard rule accepts with probability `1 - Z` (`sum_min`). -/
theorem repair_accept_prob [DecidableEq Ω] (hp : IsFinLaw p) (hq : IsFinLaw q) :
    ∑ y, repairBitView β p q (y, true) = β * (1 - gap p q) := by
  simp only [repairBitView_true hp hq]
  rw [← mul_sum, sum_min hp]

/-- The pure parameter of view A of the repair: `log ((e^ε₀ - β) / (1 - β))`. -/
noncomputable def repairCost (β ε₀ : ℝ) : ℝ := Real.log ((Real.exp ε₀ - β) / (1 - β))

private theorem exp_repairCost (hβ1 : β < 1) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) :
    Real.exp (repairCost β ε₀) = (Real.exp ε₀ - β) / (1 - β) :=
  Real.exp_log (div_pos (by linarith [Real.one_le_exp hε₀]) (by linarith))

/-- The residual mass of the repair changes by at most the factor `(E - β) / (1 - β)`. -/
private theorem residual_le {a a' b E : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) (hE : 1 ≤ E) (ha' : 0 ≤ a') (h : a ≤ E * a') :
    (a - β * min a b) * (1 - β) ≤ (E - β) * (a' - β * min a' b) := by
  have h1 : 0 ≤ 1 - β := by linarith
  have h2 : 0 ≤ E - β := by linarith
  have h3 := mul_nonneg hβ (sub_nonneg.2 hE)
  rcases le_total a b with hab | hab
  · calc (a - β * min a b) * (1 - β) = (1 - β) * ((1 - β) * a) := by rw [min_eq_left hab]; ring
      _ ≤ (1 - β) * ((1 - β) * (E * a')) := by gcongr
      _ ≤ (1 - β) * ((E - β) * a') := by nlinarith [mul_nonneg (mul_nonneg h1 h3) ha']
      _ = (E - β) * (a' - β * a') := by ring
      _ ≤ _ := by gcongr; exact min_le_left _ _
  rw [min_eq_right hab]
  rcases le_total b a' with hb | hb
  · rw [min_eq_right hb]
    nlinarith [mul_nonneg h3 (sub_nonneg.2 hb), mul_le_mul_of_nonneg_right h h1]
  · calc (a - β * b) * (1 - β) ≤ (E * a' - β * a') * (1 - β) := by gcongr
      _ = _ := by rw [min_eq_left hb]; ring

private theorem factor_le (hβ1 : β < 1) (hβ : 0 ≤ β) {E : ℝ} (hE : 1 ≤ E) : E ≤ (E - β) / (1 - β) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg hβ (sub_nonneg.2 hE)]

/-- **View A of the repair is pure DP.** The probability of each outcome for `p` is at most `(e^ε₀ - β) / (1 - β)` times its probability
for `p'`. -/
theorem repairBitView_le [DecidableEq Ω] {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hβ : 0 ≤ β) (hβ1 : β < 1) (hp : IsFinLaw p)
    (hp' : IsFinLaw p') (hq : IsFinLaw q) (h : RatioAdj ε₀ p p') (z : Ω × Bool) :
    repairBitView β p q z ≤ Real.exp (repairCost β ε₀) * repairBitView β p' q z := by
  have hE : 1 ≤ Real.exp ε₀ := Real.one_le_exp hε₀
  rw [exp_repairCost hβ1 hε₀]
  obtain ⟨y, b⟩ := z
  cases b
  · rw [repairBitView_false hβ hβ1 hp hq, repairBitView_false hβ hβ1 hp' hq, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    exact residual_le hβ hβ1 hE (hp'.1 y) (h y).1
  · rw [repairBitView_true hp hq, repairBitView_true hp' hq, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hβ
    have h0 : 0 ≤ min (p' y) (q y) := le_min (hp'.1 y) (hq.1 y)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (factor_le hβ1 hβ hE) h0)
    rw [mul_min_of_nonneg _ _ (by linarith)]
    exact min_le_min (h y).1 (le_mul_of_one_le_left (hq.1 y) hE)

/-- **The exact pure parameter of view A of the repair.** For at least two tokens, `log ((e^ε₀ - β) / (1 - β))` is the smallest `κ` such
that view A of the repair is `κ`-DP for all neighbouring target laws and all public draft laws. -/
theorem isLeast_repairCost [DecidableEq Ω] (hΩ : 2 ≤ Fintype.card Ω) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hβ : 0 ≤ β) (hβ1 : β < 1) :
    IsLeast {κ : ℝ | ∀ p p' q : Ω → ℝ, IsFinLaw p → IsFinLaw p' → IsFinLaw q → RatioAdj ε₀ p p' →
      ∀ z, repairBitView β p q z ≤ Real.exp κ * repairBitView β p' q z} (Real.log ((Real.exp ε₀ - β) / (1 - β))) := by
  refine ⟨fun p p' q hp hp' hq h z => repairBitView_le hε₀ hβ hβ1 hp hp' hq h z, fun κ hκ => ?_⟩
  obtain ⟨p, p', x, hp, hp', -, -, h, hx, hx'⟩ := exists_two_tokens hΩ hε₀
  have hE : 1 ≤ Real.exp ε₀ := Real.one_le_exp hε₀
  have hE1 : 0 < Real.exp ε₀ + 1 := by linarith
  have h1 := hκ p p' p' hp hp' hp' h (x, false)
  have h2 : min (p x) (p' x) = p' x := by
    rw [hx, hx']
    exact min_eq_right (by gcongr)
  rw [repairBitView_false hβ hβ1 hp hp', repairBitView_false hβ hβ1 hp' hp', h2, min_self, hx, hx'] at h1
  rw [Real.log_le_iff_le_exp (div_pos (by linarith) (by linarith)), div_le_iff₀ (by linarith)]
  have h3 := mul_le_mul_of_nonneg_right h1 hE1.le
  have e1 : (Real.exp ε₀ / (Real.exp ε₀ + 1) - β * (1 / (Real.exp ε₀ + 1))) * (Real.exp ε₀ + 1) = Real.exp ε₀ - β := by
    field_simp
  have e2 : Real.exp κ * (1 / (Real.exp ε₀ + 1) - β * (1 / (Real.exp ε₀ + 1))) * (Real.exp ε₀ + 1) = Real.exp κ * (1 - β) := by
    field_simp
  rwa [e1, e2] at h3

/-- The draft factor and the normaliser change by at most the factor `(E - β) / (E (1 - β))`. -/
private theorem draft_factor_le {m m' b E : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) (hE : 1 ≤ E) (hm' : m' ≤ b) (h : m' ≤ E * m) :
    b - β * m ≤ (E - β) / (E * (1 - β)) * (b - β * m') := by
  have h1 : 0 < 1 - β := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hβ (sub_nonneg.2 hE)) (sub_nonneg.2 hm'), mul_le_mul_of_nonneg_left h (mul_nonneg hβ h1.le)]

/-- **View B of the repair is also pure DP.** If the observer also sees the rejected draft token, the probability of each run for `p` is at
most `(e^ε₀ - β)³ / (e^(2 ε₀) (1 - β)³)` times its probability for `p'`. This factor is sufficient.
`repairDraftView_le_sharp` has a factor that is at most this one (`repairDraftCost_le`), and strictly smaller for `ε₀ > 0` and
`0 < β < 1` (hand argument, not in Lean). -/
theorem repairDraftView_le {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hβ : 0 ≤ β) (hβ1 : β < 1) (hp : IsFinLaw p) (hp' : IsFinLaw p')
    (hq : IsFinLaw q) (h : RatioAdj ε₀ p p') (z : Ω ⊕ Ω × Ω) :
    repairDraftView β p q z ≤
      (Real.exp ε₀ - β) ^ 3 / (Real.exp ε₀ ^ 2 * (1 - β) ^ 3) * repairDraftView β p' q z := by
  have hE : 1 ≤ Real.exp ε₀ := Real.one_le_exp hε₀
  set E := Real.exp ε₀
  have h1 : 0 < 1 - β := by linarith
  have h2 : 0 < E - β := by linarith
  have hE0 : 0 < E := by linarith
  -- the three factors
  set k := (E - β) / (E * (1 - β)) with hk
  have hk0 : 0 < k := by positivity
  have hkE : E ≤ (E - β) / (1 - β) := factor_le hβ1 hβ hE
  have hk1 : 1 ≤ k := by
    rw [hk, ← div_div, div_right_comm, le_div_iff₀ hE0, one_mul]
    exact hkE
  have hK : (E - β) ^ 3 / (E ^ 2 * (1 - β) ^ 3) = k * ((E - β) / (1 - β) * k) := by
    rw [hk]
    field_simp
  have hmin : ∀ {a a' : Ω → ℝ}, IsFinLaw a' → RatioAdj ε₀ a a' → ∀ x, min (a x) (q x) ≤ E * min (a' x) (q x) := fun _ hr x => by
    rw [mul_min_of_nonneg _ _ hE0.le]
    exact min_le_min (hr x).1 (le_mul_of_one_le_left (hq.1 x) hE)
  rw [hK]
  rcases z with x | ⟨x, y⟩
  · rw [repairDraftView_inl hp hq, repairDraftView_inl hp' hq, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hβ
    refine (hmin hp' h x).trans (mul_le_mul_of_nonneg_right ?_ (le_min (hp'.1 x) (hq.1 x)))
    calc E ≤ (E - β) / (1 - β) := hkE
      _ = 1 * ((E - β) / (1 - β) * 1) := by ring
      _ ≤ _ := by gcongr
  · rw [repairDraftView_inr hp hq, repairDraftView_inr hp' hq]
    have hN := norm_pos hβ hβ1 hp hq
    have hN' := norm_pos hβ hβ1 hp' hq
    have hr : ∀ {a : Ω → ℝ}, IsFinLaw a → ∀ x, 0 ≤ a x - β * min (a x) (q x) ∧ 0 ≤ q x - β * min (a x) (q x) := fun ha x => by
      have h3 := mul_le_of_le_one_left (le_min (ha.1 x) (hq.1 x)) hβ1.le
      exact ⟨sub_nonneg.2 (h3.trans (min_le_left _ _)), sub_nonneg.2 (h3.trans (min_le_right _ _))⟩
    -- the draft, the replacement and the normaliser
    have a1 := draft_factor_le hβ hβ1 hE (min_le_right (p' x) (q x)) (hmin hp h.symm x)
    have a2 : p y - β * min (p y) (q y) ≤ (E - β) / (1 - β) * (p' y - β * min (p' y) (q y)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h1]
      exact residual_le hβ hβ1 hE (hp'.1 y) (h y).1
    have a3 : 1 - β * ∑ x, min (p' x) (q x) ≤ k * (1 - β * ∑ x, min (p x) (q x)) := by
      refine draft_factor_le hβ hβ1 hE (sum_min_mem hp hq).2 ?_
      rw [mul_sum]
      exact sum_le_sum fun x _ => hmin hp' h x
    have a4 : 1 / (1 - β * ∑ x, min (p x) (q x)) ≤ k * (1 / (1 - β * ∑ x, min (p' x) (q x))) := by
      rw [mul_one_div, div_le_div_iff₀ hN hN', one_mul]
      exact a3
    have b1 := (hr hp' x).2
    have b2 := (hr hp' y).1
    have b3 := (hr hp y).1
    calc _ = (q x - β * min (p x) (q x)) * ((p y - β * min (p y) (q y)) * (1 / (1 - β * ∑ x, min (p x) (q x)))) := by
          rw [mul_one_div]
      _ ≤ k * (q x - β * min (p' x) (q x)) * ((E - β) / (1 - β) * (p' y - β * min (p' y) (q y)) *
          (k * (1 / (1 - β * ∑ x, min (p' x) (q x))))) := by
          refine mul_le_mul a1 (mul_le_mul a2 a4 (by positivity) ?_) (mul_nonneg b3 (by positivity)) ?_
          · exact mul_nonneg (by positivity) b2
          · exact mul_nonneg hk0.le b1
      _ = _ := by ring

/-- The pure parameter of view B of the repair. It is least for vocabularies with at least four tokens. -/
noncomputable def repairDraftCost (β ε₀ : ℝ) : ℝ :=
  Real.log ((Real.exp ε₀ - β) ^ 2 / (Real.exp ε₀ * (1 - β) ^ 2) * (1 + β * Real.tanh (ε₀ / 2) / (1 - β)))

private theorem repair_normaliser_le {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hp : IsFinLaw p) (hp' : IsFinLaw p') (h : RatioAdj ε₀ p p') (q : Ω → ℝ) :
    1 - β * ∑ x, min (p' x) (q x) ≤ (1 + β * Real.tanh (ε₀ / 2) / (1 - β)) * (1 - β * ∑ x, min (p x) (q x)) := by
  have tri : gap p' q ≤ gap p' p + gap p q := by
    simp only [gap]
    rw [← sum_add_distrib]
    exact sum_le_sum fun x _ => max_le (by linarith [le_max_left (p' x - p x) 0, le_max_left (p x - q x) 0])
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  have ht := gap_le_tanh hε₀ hp' hp h.symm
  have ht0 := (gap_nonneg p' p).trans ht
  have h1 := sub_pos.mpr hβ1
  have hs : 0 ≤ β * Real.tanh (ε₀ / 2) / (1 - β) := by positivity
  rw [sum_min hp, sum_min hp']
  nlinarith [div_mul_cancel₀ (β * Real.tanh (ε₀ / 2)) h1.ne',
    mul_le_mul_of_nonneg_left (tri.trans (add_le_add_left ht _)) hβ, mul_nonneg hs (mul_nonneg hβ (gap_nonneg p q))]

private theorem exp_repairDraftCost {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hβ : 0 ≤ β) (hβ1 : β < 1) :
    Real.exp (repairDraftCost β ε₀) =
      (Real.exp ε₀ - β) ^ 2 / (Real.exp ε₀ * (1 - β) ^ 2) * (1 + β * Real.tanh (ε₀ / 2) / (1 - β)) := by
  have hE := Real.one_le_exp hε₀
  have h1 := sub_pos.mpr hβ1
  have h2 := sub_pos.mpr (hβ1.trans_le hE)
  rw [repairDraftCost, tanh_half]
  have := sub_nonneg.mpr hE
  exact Real.exp_log (by positivity)

/-- View B of the repair satisfies pure DP with parameter `repairDraftCost β ε₀` on every finite vocabulary. -/
theorem repairDraftView_le_sharp {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hp : IsFinLaw p) (hp' : IsFinLaw p') (hq : IsFinLaw q) (h : RatioAdj ε₀ p p') (z : Ω ⊕ Ω × Ω) :
    repairDraftView β p q z ≤ Real.exp (repairDraftCost β ε₀) * repairDraftView β p' q z := by
  classical
  have hA (y : Ω) (b : Bool) := repairBitView_le hε₀ hβ hβ1 hp hp' hq h (y, b)
  simp only [exp_repairCost hβ1 hε₀] at hA
  rw [exp_repairDraftCost hε₀ hβ hβ1]
  set E := Real.exp ε₀
  set k := (E - β) / (E * (1 - β))
  set s := 1 + β * Real.tanh (ε₀ / 2) / (1 - β)
  have hE : 1 ≤ E := Real.one_le_exp hε₀
  have h1 := sub_pos.mpr hβ1
  have h2 := sub_pos.mpr (hβ1.trans_le hE)
  have hF : (E - β) ^ 2 / (E * (1 - β) ^ 2) = k * ((E - β) / (1 - β)) := by
    unfold k
    rw [div_mul_div_comm, sq, sq, mul_assoc]
  rw [hF]
  rcases z with x | ⟨x, y⟩
  · have ha := hA x true
    rw [repairBitView_true hp hq, repairBitView_true hp' hq] at ha
    rw [repairDraftView_inl hp hq, repairDraftView_inl hp' hq]
    have hk : 1 ≤ k := by
      unfold k
      rw [one_le_div (by positivity)]
      nlinarith [mul_nonneg hβ (sub_nonneg.mpr hE)]
    have ht := (gap_nonneg p p').trans (gap_le_tanh hε₀ hp hp' h)
    have hs : 1 ≤ s := le_add_of_nonneg_right (by positivity)
    refine ha.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hβ (le_min (hp'.1 x) (hq.1 x))))
    exact (le_mul_of_one_le_left (by positivity) hk).trans (le_mul_of_one_le_right (by positivity) hs)
  · have hr := hA y false
    rw [repairBitView_false hβ hβ1 hp hq, repairBitView_false hβ hβ1 hp' hq] at hr
    have hm : min (p' x) (q x) ≤ E * min (p x) (q x) := by
      rw [mul_min_of_nonneg _ _ (by positivity)]
      exact min_le_min (h x).2 (le_mul_of_one_le_left (hq.1 x) hE)
    have hd := draft_factor_le hβ hβ1 hE (min_le_right _ _) hm
    have hn := repair_normaliser_le hε₀ hβ hβ1 hp hp' h q
    have hN := norm_pos hβ hβ1 hp hq
    have hN' := norm_pos hβ hβ1 hp' hq
    have hd0 : 0 ≤ q x - β * min (p x) (q x) :=
      sub_nonneg.mpr ((mul_le_of_le_one_left (le_min (hp.1 x) (hq.1 x)) hβ1.le).trans (min_le_right _ _))
    have hr0 : 0 ≤ p y - β * min (p y) (q y) :=
      sub_nonneg.mpr ((mul_le_of_le_one_left (le_min (hp.1 y) (hq.1 y)) hβ1.le).trans (min_le_left _ _))
    rw [repairDraftView_inr hp hq, repairDraftView_inr hp' hq, ← mul_div_assoc, ← mul_div_assoc (q x - _),
      ← mul_div_assoc (_ * s), div_le_div_iff₀ hN hN']
    refine (mul_le_mul (mul_le_mul hd hr hr0 (hd0.trans hd)) hn hN'.le (mul_nonneg (hd0.trans hd) (hr0.trans hr))).trans_eq ?_
    unfold k s E
    ring

private theorem repairDraft_four (hΩ : 4 ≤ Fintype.card Ω) {ε₀ K : ℝ} (hε₀ : 0 ≤ ε₀) (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hK : ∀ p p' q : Ω → ℝ, IsFinLaw p → IsFinLaw p' → IsFinLaw q → RatioAdj ε₀ p p' →
      ∀ z, repairDraftView β p q z ≤ K * repairDraftView β p' q z) (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (Real.exp ε₀ - β) ^ 2 * (1 - β + β * Real.tanh (ε₀ / 2) * (1 - u)) ≤
      K * (Real.exp ε₀ * (1 - β) ^ 2 * (1 - β + β * Real.tanh (ε₀ / 2) * u)) := by
  obtain ⟨f⟩ : Nonempty (Fin 4 ↪ Ω) := Function.Embedding.nonempty_of_card_le (by simpa using hΩ)
  have hf := f.injective
  set E := Real.exp ε₀
  have hE : 1 ≤ E := Real.one_le_exp hε₀
  set a := u / (E + 1)
  set b := (1 - u) / (E + 1)
  have ha : 0 < a := div_pos hu.1 (by positivity)
  have hb : 0 < b := div_pos (sub_pos.mpr hu.2) (by positivity)
  have haE := le_mul_of_one_le_left ha.le hE
  have hbE := le_mul_of_one_le_left hb.le hE
  have total : a + E * a + b + E * b = 1 := by
    unfold a b
    field_simp
    ring
  let P := ![a, E * a, b, E * b]
  let P' := ![E * a, a, E * b, b]
  let Q := ![E * a, a, b, E * b]
  have lP : IsFinLaw P := isFinLaw_four ha.le (by positivity) hb.le (by positivity) total
  have lP' : IsFinLaw P' := isFinLaw_four (by positivity) ha.le (by positivity) hb.le (by linarith)
  have lQ : IsFinLaw Q := isFinLaw_four (by positivity) ha.le hb.le (by positivity) (by linarith)
  have hadj : RatioAdj ε₀ P P' := by
    have pair (x : ℝ) (hx : 0 < x) : x ≤ E * (E * x) ∧ E * x ≤ E * x :=
      ⟨(le_mul_of_one_le_left hx.le hE).trans (le_mul_of_one_le_left (by positivity) hE), le_rfl⟩
    intro i
    fin_cases i
    exacts [pair a ha, (pair a ha).symm, pair b hb, (pair b hb).symm]
  have gP : gap P Q = Real.tanh (ε₀ / 2) * u := by
    simp [gap, Fin.sum_univ_four, P, Q, max_eq_right (sub_nonpos.mpr haE), max_eq_left (sub_nonneg.mpr haE)]
    rw [tanh_half]
    unfold a E
    ring
  have gP' : gap P' Q = Real.tanh (ε₀ / 2) * (1 - u) := by
    simp [gap, Fin.sum_univ_four, P', Q, max_eq_right (sub_nonpos.mpr hbE), max_eq_left (sub_nonneg.mpr hbE)]
    rw [tanh_half]
    unfold b E
    ring
  have lp := isFinLaw_ext hf lP
  have lp' := isFinLaw_ext hf lP'
  have lq := isFinLaw_ext hf lQ
  have hz := hK _ _ _ lp lp' lq (ratioAdj_ext hf hadj) (.inr (f 0, f 1))
  rw [repairDraftView_inr lp lq, repairDraftView_inr lp' lq, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff₀ (norm_pos hβ hβ1 lp lq) (norm_pos hβ hβ1 lp' lq), sum_min lp, sum_min lp', gap_ext hf, gap_ext hf,
    gP, gP'] at hz
  simp only [ext_apply hf] at hz
  change (E * a - β * min a (E * a)) * (E * a - β * min (E * a) a) * _ ≤
    K * ((E * a - β * min (E * a) (E * a)) * (a - β * min a a)) * _ at hz
  rw [min_eq_left haE, min_eq_right haE, min_self, min_self] at hz
  apply (mul_le_mul_iff_left₀ (pow_pos ha 2)).mp
  convert! hz using 1 <;> ring

private theorem repairDraft_limit {E β t K : ℝ} (hE : 0 < E) (hβ1 : β < 1)
    (H : ∀ u ∈ Set.Ioo (0 : ℝ) 1, (E - β) ^ 2 * (1 - β + β * t * (1 - u)) ≤ K * (E * (1 - β) ^ 2 * (1 - β + β * t * u))) :
    (E - β) ^ 2 / (E * (1 - β) ^ 2) * (1 + β * t / (1 - β)) ≤ K := by
  have c1 : Continuous fun u : ℝ => (E - β) ^ 2 * (1 - β + β * t * (1 - u)) := by fun_prop
  have c2 : Continuous fun u : ℝ => K * (E * (1 - β) ^ 2 * (1 - β + β * t * u)) := by fun_prop
  have h := le_of_tendsto_of_tendsto ((c1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    ((c2.tendsto 0).mono_left nhdsWithin_le_nhds) (eventually_of_mem (Ioo_mem_nhdsGT one_pos) H)
  have h1 := sub_pos.mpr hβ1
  rw [one_add_div h1.ne', div_mul_div_comm, div_le_iff₀ (by positivity)]
  simpa using h

/-- For at least four tokens, `repairDraftCost β ε₀` is the least pure parameter for view B of the repair
over all neighbouring target laws and common public draft laws. The lower bound uses a limit of rejected runs. -/
theorem isLeast_repairDraftCost (hΩ : 4 ≤ Fintype.card Ω) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hβ : 0 ≤ β) (hβ1 : β < 1) :
    IsLeast {κ : ℝ | ∀ p p' q : Ω → ℝ, IsFinLaw p → IsFinLaw p' → IsFinLaw q → RatioAdj ε₀ p p' →
      ∀ z, repairDraftView β p q z ≤ Real.exp κ * repairDraftView β p' q z} (repairDraftCost β ε₀) := by
  refine ⟨fun _ _ _ hp hp' hq h z => repairDraftView_le_sharp hε₀ hβ hβ1 hp hp' hq h z, fun κ hκ => ?_⟩
  rw [← Real.exp_le_exp, exp_repairDraftCost hε₀ hβ hβ1]
  exact repairDraft_limit (Real.exp_pos ε₀) hβ1 (repairDraft_four hΩ hε₀ hβ hβ1 hκ)

/-- The view B parameter of the repair is at most the sufficient parameter of `repairDraftView_le`. -/
theorem repairDraftCost_le {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hβ : 0 ≤ β) (hβ1 : β < 1) :
    repairDraftCost β ε₀ ≤ Real.log ((Real.exp ε₀ - β) ^ 3 / (Real.exp ε₀ ^ 2 * (1 - β) ^ 3)) := by
  rw [repairDraftCost, tanh_half]
  set E := Real.exp ε₀
  have hE : 1 ≤ E := Real.one_le_exp hε₀
  have h1 := sub_pos.mpr hβ1
  have h2 := sub_pos.mpr (hβ1.trans_le hE)
  have ht := sub_nonneg.mpr hE
  apply Real.log_le_log (by positivity)
  calc
    _ ≤ (E - β) ^ 2 / (E * (1 - β) ^ 2) * (1 + β * ((E - 1) / E) / (1 - β)) := by
      gcongr
      exact le_add_of_nonneg_right zero_le_one
    _ = _ := by field_simp; ring

/-! ### Another damped rule -/

/-- The complete run of the rule that accepts the draft with probability `min(1, β p / q)` and draws the replacement from the normalised
residual `(p - min(β p, q)) / (1 - ∑ min(β p, q))`. -/
noncomputable def dampedDraftView (β : ℝ) (p q : Ω → ℝ) : Ω ⊕ Ω × Ω → ℝ :=
  runLaw q (acceptProb (fun x => β * p x) q) fun y => (p y - min (β * p y) (q y)) / (1 - ∑ x, min (β * p x) (q x))

private theorem damped_norm_pos (hβ1 : β < 1) (hp : IsFinLaw p) : 0 < 1 - ∑ x, min (β * p x) (q x) := by
  have h : ∑ x, min (β * p x) (q x) ≤ ∑ x, β * p x := sum_le_sum fun x _ => min_le_left _ _
  rw [← mul_sum, hp.2, mul_one] at h
  linarith

private theorem sum_dampedReject (hβ : 0 ≤ β) (hp : IsFinLaw p) (hq : IsFinLaw q) :
    ∑ x, q x * (1 - acceptProb (fun x => β * p x) q x) = 1 - ∑ x, min (β * p x) (q x) := by
  simp only [mul_sub, mul_one, mul_acceptProb (fun x => mul_nonneg hβ (hp.1 x)) hq.1]
  rw [sum_sub_distrib, hq.2]

/-- The rule `min(1, β p / q)` is a correct sampler. -/
theorem damped_tokenLaw_eq [DecidableEq Ω] (hβ : 0 ≤ β) (hβ1 : β < 1) (hp : IsFinLaw p) (hq : IsFinLaw q) :
    pushLaw outToken (dampedDraftView β p q) = p := by
  funext y
  rw [dampedDraftView, pushLaw_outToken, sum_dampedReject hβ hp hq, mul_div_cancel₀ _ (damped_norm_pos hβ1 hp).ne',
    mul_acceptProb (fun x => mul_nonneg hβ (hp.1 x)) hq.1]
  ring

/-- **The rule `min(1, β p / q)` has no finite pure parameter if the rejected draft token is visible.** For `ε₀ > 0`, `0 < β < 1` and at
least two tokens, some neighbouring pair and some public draft law give a run with probability `0` for `p` and a positive probability
for `p'`. -/
theorem dampedDraftView_not_pure (hΩ : 2 ≤ Fintype.card Ω) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ p p' q : Ω → ℝ, IsFinLaw p ∧ IsFinLaw p' ∧ IsFinLaw q ∧ RatioAdj ε₀ p p' ∧
      ∃ z, dampedDraftView β p q z = 0 ∧ 0 < dampedDraftView β p' q z := by
  classical
  obtain ⟨p, p', x, hp, hp', -, hpos', h, hx, hx'⟩ := exists_two_tokens hΩ hε₀.le
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) x
  have hlt : p' x < p x := by
    have := Real.one_lt_exp_iff.2 hε₀
    rw [hx, hx']
    gcongr
  -- the draft law `β p` plus the mass `1 - β` at another token
  have hq : IsFinLaw fun i => β * p i + if i = w then 1 - β else 0 := by
    refine ⟨fun i => add_nonneg (mul_nonneg hβ.le (hp.1 i)) ?_, ?_⟩
    · split_ifs <;> linarith
    · rw [sum_add_distrib, ← mul_sum, hp.2, sum_ite_eq' univ w, ite_eq_left (mem_univ w)]
      ring
  refine ⟨p, p', _, hp, hp', hq, h, .inr (x, x), ?_, ?_⟩
  · change _ * (1 - _) * _ = 0
    rw [mul_sub, mul_acceptProb (fun x => mul_nonneg hβ.le (hp.1 x)) hq.1]
    simp [hw.symm]
  · change 0 < _ * (1 - _) * _
    rw [mul_sub, mul_acceptProb (fun x => mul_nonneg hβ.le (hp'.1 x)) hq.1]
    have h1 := mul_lt_mul_of_pos_left hlt hβ
    refine mul_pos ?_ (div_pos ?_ (damped_norm_pos hβ1 hp'))
    · simp only [ite_eq_right hw.symm, add_zero, mul_one]
      rw [min_eq_left h1.le]
      linarith
    · have h2 := mul_pos (sub_pos.2 hβ1) (hpos' x)
      have h3 := min_le_left (β * p' x) (β * p x + if x = w then 1 - β else 0)
      linarith

/-- View A of the rule `min(1, β p / q)` has the same pure bound as view A of the repair. -/
theorem damped_bitView_le [DecidableEq Ω] {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hβ : 0 ≤ β) (hβ1 : β < 1) (hp : IsFinLaw p)
    (hp' : IsFinLaw p') (hq : IsFinLaw q) (h : RatioAdj ε₀ p p') (z : Ω × Bool) :
    pushLaw hideDraft (dampedDraftView β p q) z ≤ Real.exp (repairCost β ε₀) * pushLaw hideDraft (dampedDraftView β p' q) z := by
  have hE : 1 ≤ Real.exp ε₀ := Real.one_le_exp hε₀
  have hK := factor_le hβ1 hβ hE
  have h1 : 0 < 1 - β := by linarith
  rw [exp_repairCost hβ1 hε₀]
  obtain ⟨y, b⟩ := z
  have hy := (h y).1
  have hy0 := hp'.1 y
  have hq0 := hq.1 y
  cases b
  · rw [dampedDraftView, dampedDraftView, pushLaw_hideDraft_false, pushLaw_hideDraft_false, sum_dampedReject hβ hp hq,
      sum_dampedReject hβ hp' hq, mul_div_cancel₀ _ (damped_norm_pos hβ1 hp).ne', mul_div_cancel₀ _ (damped_norm_pos hβ1 hp').ne',
      div_mul_eq_mul_div, le_div_iff₀ h1]
    have g0 := mul_nonneg hβ (sub_nonneg.2 hE)
    have g1 := mul_le_mul_of_nonneg_right hy h1.le
    rcases le_total (β * p' y) (q y) with hc' | hc'
    · rw [min_eq_left hc']
      have g2 := mul_nonneg g0 hy0
      rcases le_total (β * p y) (q y) with hc | hc
      · rw [min_eq_left hc]
        nlinarith [mul_le_mul_of_nonneg_right g1 h1.le, mul_nonneg g2 h1.le]
      · rw [min_eq_right hc]
        nlinarith [mul_le_mul_of_nonneg_right hc' h1.le]
    · rw [min_eq_right hc']
      have g3 : p y - min (β * p y) (q y) ≤ Real.exp ε₀ * p' y - q y := by
        rcases le_total (β * p y) (q y) with hc | hc
        · rw [min_eq_left hc]
          nlinarith [mul_nonneg g0 hy0]
        · rw [min_eq_right hc]; linarith
      nlinarith [mul_le_mul_of_nonneg_right g3 h1.le, mul_nonneg (sub_nonneg.2 hE) (sub_nonneg.2 hc')]
  · rw [dampedDraftView, dampedDraftView, pushLaw_hideDraft_true, pushLaw_hideDraft_true,
      mul_acceptProb (fun x => mul_nonneg hβ (hp.1 x)) hq.1, mul_acceptProb (fun x => mul_nonneg hβ (hp'.1 x)) hq.1]
    have h0 : 0 ≤ min (β * p' y) (q y) := le_min (mul_nonneg hβ hy0) hq0
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hK h0)
    rw [mul_min_of_nonneg _ _ (by linarith), mul_left_comm]
    exact min_le_min (mul_le_mul_of_nonneg_left hy hβ) (le_mul_of_one_le_left hq0 hE)

/-- The rule `min(1, β p / q)` accepts a draft with a probability that is at least the one of the repair (`repair_accept_prob`). -/
theorem repair_accept_le_damped (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hq : IsFinLaw q) :
    β * ∑ x, min (p x) (q x) ≤ ∑ x, min (β * p x) (q x) := by
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_min_of_nonneg _ _ hβ]
  exact min_le_min le_rfl (mul_le_of_le_one_left (hq.1 x) hβ1)

end Repair

end SpecDecoding

end DPLean
