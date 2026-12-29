import DPLean.Prediction.SpeculativeDecoding

/-!
# Speculative decoding with visible rejected drafts: an account for each number of tokens and each `ε`

## The setting

This is view B of `DPLean.Prediction.SpeculativeDecoding`. A target model has the law `p` or `p'` for the next token, with
`p x ≤ e^ε₀ p' x` and `p' x ≤ e^ε₀ p x` for each token `x` (`RatioAdj`; both can be `0`). A public draft model has the law `q`.
The observer sees the output token, the accept bit and the rejected draft token. There are `T` tokens. After each history the adversary
chooses a new neighbouring pair and a new draft law (`adaptiveValues (draftPairs Ω ε₀) T ε`). That file has the exact one-token curve for `ε ≥ 0`, and for `T` tokens the exact value only for
`ε ≥ T ε₀`.

| Choice | In this file |
|---|---|
| Draft length | One draft token for each step. Blocks of drafts are not in Lean. |
| Draft model | Public: the same `q` for both data sets, after each history |
| Neighbouring data | The two inequalities of `RatioAdj` for the two target laws, after each history. The relation is symmetric. |
| Number of tokens | `T` is fixed |
| Arithmetic | Real numbers |

*Notation.* `E = e^ε₀`, `r = √(1 - 1 / E)`, `V = draftCost ε₀ = 2 tanh (ε₀ / 2) / (1 + r)`,
`W(ε) = tanh (ε₀ / 2) + (1 - e^(ε - ε₀)) / (E + 1)`, `s = starLevel ε₀ = E (1 + 2 r) / (1 + r)²`, `ε* = log s` and
`m = starMass ε₀ = 1 / (E (E + 1))`.

**The star pair** is one pair of laws on five points: `starP = (V, s m, (E - 1) m, m, 0)` and `starQ = (0, m, (E - 1) m, s m, V)`.

## The results

The results about the star pair laws and about view B assume `ε₀ ≥ 0`. `starLevel_lt_exp` assumes `ε₀ > 0`. The general step
`transcript_dominated` has no `ε₀`.

*Each finite vocabulary (no condition on the number of tokens in it).*

* `isFinLaw_starP`, `isFinLaw_starQ`: the star pair consists of two probability laws.
* `star_dominates`: **one token, all weights `x, y ≥ 0`.** For each admissible pair `(P, P')` of view B,
  `∑ (x P - y P')₊` is at most `∑ (x starP - y starQ)₊`. This contains the levels below `1`.
* `star_hockeyStick`: for each `ε ≥ 0` the curve of the star pair is `max(V, W(ε))`. By `isGreatest_draftView_all` this is the largest
  one-token value for a vocabulary of at least four tokens. So for one token and `ε ≥ 0` the account loses nothing there.
* `starAccount_mem_upperBounds`: **each `T`, each real `ε`.** The hockey-stick divergence of the `T`-fold products of the star pair is an
  upper bound of all values of `T` adaptive tokens.
* `starAccount_eq`: for each `T` and `e^ε ≥ s^T` this bound is `1 - (1 - V)^T`.
* `transcript_dominated`: the composition step for a general class of pairs on a finite set, with a finite dominating pair.

*A vocabulary of at least four tokens.*

* `isGreatest_adaptive_of_starLevel`, `isGreatest_adaptive_of_log`: for each `T` and each `ε` with `e^ε ≥ s^T`, that is `ε ≥ T ε*`, the
  largest value is exactly `1 - (1 - V)^T`. By `starLevel_lt_exp`, `ε* < ε₀` for `ε₀ > 0`. So for `T ≥ 1` the range is larger than the
  range `ε ≥ T ε₀` of `isGreatest_draftView_adaptive`.
* `exists_draftView_adaptive_ge`: for each `T` and **every** real `ε` some adaptive choice has a value of at least `1 - (1 - V)^T`.

*Meaning.* Let the vocabulary have at least four tokens. Suppose that only the ratio bound `ε₀` for each token is known, and that the
rejected drafts are visible. Then a guarantee for `T` tokens that is valid for all admissible laws needs `δ ≥ 1 - (1 - V)^T`, for every `ε`.
A larger `ε` does not make this `δ` smaller. From `ε = T ε*` on, this `δ` is also sufficient. One given pair of models can have a smaller
privacy loss.

*Numbers (numerical, rounded).*

| `ε₀` | `T` | `T ε*` | `T ε₀` | `1 - (1 - V)^T` | the account at `ε = 0` |
|---|---|---|---|---|---|
| `0.1` | `10` | `0.4281` | `1` | `0.5481` | `0.5717` |
| `0.3` | `5` | `0.8959` | `1.5` | `0.6668` | `0.7163` |
| `1` | `3` | `2.3449` | `3` | `0.8858` | `0.9315` |

## The proof

*One token.* For `0 ≤ x ≤ y` only the points `0` and `1` of the star pair contribute, and the sum is `x V + m (x s - y)₊` (`star_curve`;
this uses `s ≥ 1`). For `x > 0` and `y = x e^ε` this is `x max(V, W(ε))`, because `W(ε) - V = m (s - e^ε)`. This is the one-token upper
bound of the library (`draftView_le_max` for `ε ≤ ε₀`, `draftView_le_draftCost` for `ε ≥ ε₀`). For `x > y` exchange the two laws: the
relation of the target laws is symmetric, and `starQ` is `starP` in the reverse order.

*`T` tokens, upper bound.* Induction on `T`, for all weights `x, y ≥ 0`. Split off the first token `i`. The induction hypothesis with the
weights `x P(i)` and `y Q(i)` gives a sum over the words `w` of `T - 1` star points. Exchange the two sums. For each `w` use the
one-token bound with the weights `x ∏ starP` and `y ∏ starQ`. These weights can have each ratio, so the levels below `1` are necessary in
this proof.

*The value for `e^ε ≥ s^T`.* At each star point except the point `0`, `starP ≤ s starQ`. So a word without the point `0` contributes `0`.
A word with the point `0` has the `starQ`-mass `0`, and these words have the total `starP`-mass `1 - (1 - V)^T`.

*Lower bound.* Use at each step one pair of the library with one-token value at least `V` for every real `ε` (`exists_draftView_ge`). At a
large `ε` this shows that the event of `P'`-mass `0` has `P`-mass at least `V`. The event "some token is in this set" gives the value.

## Limits

* For `T ≥ 2` and `ε < T ε*` the account is only an upper bound in this file. For `T = 2` and `ε ≥ ε*` the exact value is in
  `DPLean.Prediction.SpeculativeTwoPairs`; for `ε₀ = ε = 1` it is `0.7706`, and the account is `0.7848` (numerical, rounded).
* Numerical (not in Lean), on the grid `ε₀ = 0.1, 0.2, …, 2`, `T = 2, …, 7` and `ε = j ε* / 20` with `0 ≤ j ≤ 20 T`: the account is at most
  `0.026` above the value of an adaptive strategy. After each history the strategy takes the best of four pairs: the three-token example, the
  four-token example, and the two examples in the reverse order. The grid does not prove a bound for all parameters.
* For fewer than four tokens in the vocabulary the file has only the upper bound.
* `T ε*` is sufficient for the value `1 - (1 - V)^T`. It is not always the smallest such level. Numerical, for `ε₀ = 1` and `T = 2`: the
  formula of `TwoPairs.isGreatest_two_tokens` has this value from `ε = 1.2015` on, and `2 ε* = 1.5633`. This also gives some smaller levels
  for `T ≥ 3`, by basic composition with the one-token bound (hand argument, not in Lean).
  `DPLean.Prediction.SpeculativeManyTokens` proves smaller levels for `T ≥ 3`. The complete curve for `T ≥ 3` is open.
* The values are over all admissible laws. They are not a statement about one given pair of models or about typical text.

## Earlier work

* Composition of dominating pairs for adaptive steps is KNOWN: arXiv 2106.08567v3, Theorem 10. `transcript_dominated` is a version for finite
  sums. That a dominating pair exists for a known curve is also KNOWN there (Proposition 8 and Lemma 9).
* The star pair follows easily from the one-token curve of `DPLean.Prediction.SpeculativeDecoding`. For `ε₀ > 0`, apply Algorithm 1 of
  arXiv 2207.04380v1 (see Lemma 3.2 there) to this curve with the levels `0, 1 / s, 1, s, ∞`. The result is the star pair. The range
  `ε ≥ T ε*` follows easily from the largest finite likelihood ratio `s` of the star pair, and the lower bound from `exists_draftView_ge`.
* Side channels of speculative decoding are KNOWN: arXiv 2411.01076 (packet sizes, attacks and padding, without differential privacy).
  arXiv 2610.38126 compares the joint view of draft and answer with a public reference, not with a neighbouring data set. More sources are in
  `DPLean.Prediction.SpeculativeDecoding`.
* Bounds for the privacy cost of the visible run time of a rejection sampler are KNOWN (arXiv 2108.00965v2, Theorem 10; Corollary 11 adds
  the sampled answer). There the observer sees the number of iterations, not the rejected proposals.
* We did not find this application to speculative decoding in the sources that we examined (29 December 2026).
-/

open Finset

namespace DPLean

namespace SpecAccount

open SpecDecoding

/-! ### The star pair -/

/-- The crossing level `s = e^ε* = e^ε₀ (1 + 2 r) / (1 + r)²` with `r = √(1 - e^(-ε₀))`. After the level `s` the one-token curve of
view B is constant (`draftCost_le_iff`). -/
noncomputable def starLevel (ε₀ : ℝ) : ℝ :=
  Real.exp ε₀ * ((1 + 2 * √(1 - Real.exp (-ε₀))) / (1 + √(1 - Real.exp (-ε₀))) ^ 2)

/-- The unit of mass `m = 1 / (e^ε₀ (e^ε₀ + 1))` of the star pair. -/
noncomputable def starMass (ε₀ : ℝ) : ℝ := 1 / (Real.exp ε₀ * (Real.exp ε₀ + 1))

/-- The left law of the star pair: `(V, s m, (E - 1) m, m, 0)` with `V = draftCost ε₀` and `E = e^ε₀`. -/
noncomputable def starP (ε₀ : ℝ) : Fin 5 → ℝ :=
  ![draftCost ε₀, starLevel ε₀ * starMass ε₀, (Real.exp ε₀ - 1) * starMass ε₀, starMass ε₀, 0]

/-- The right law of the star pair: `(0, m, (E - 1) m, s m, V)`. It is the left law in the reverse order. -/
noncomputable def starQ (ε₀ : ℝ) : Fin 5 → ℝ :=
  ![0, starMass ε₀, (Real.exp ε₀ - 1) * starMass ε₀, starLevel ε₀ * starMass ε₀, draftCost ε₀]

variable {ε₀ : ℝ}

theorem starMass_pos (ε₀ : ℝ) : 0 < starMass ε₀ := by
  have := Real.exp_pos ε₀
  unfold starMass
  positivity

/-- `1 ≤ s`. -/
theorem one_le_starLevel (hε₀ : 0 ≤ ε₀) : 1 ≤ starLevel ε₀ := by
  have h1 : Real.exp (-ε₀) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 := Real.exp_pos (-ε₀)
  have hsq : √(1 - Real.exp (-ε₀)) ^ 2 = 1 - Real.exp (-ε₀) := Real.sq_sqrt (by linarith)
  have hr0 := Real.sqrt_nonneg (1 - Real.exp (-ε₀))
  have hE : Real.exp ε₀ * Real.exp (-ε₀) = 1 := by rw [← Real.exp_add]; simp
  unfold starLevel
  generalize √(1 - Real.exp (-ε₀)) = r at *
  have h3 : Real.exp (-ε₀) = 1 - r ^ 2 := by linarith
  rw [h3] at hE h2
  have hEp := Real.exp_pos ε₀
  rw [mul_div_assoc', le_div_iff₀ (by positivity), one_mul]
  have h4 : (1 - r ^ 2) * (1 + r) ^ 2 ≤ 1 + 2 * r := by nlinarith [pow_nonneg hr0 3, pow_nonneg hr0 4]
  calc (1 + r) ^ 2 = Real.exp ε₀ * ((1 - r ^ 2) * (1 + r) ^ 2) := by rw [← mul_assoc, hE, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 hEp.le

/-- `s < e^ε₀` for `ε₀ > 0`. So the crossing point `ε* = log s` is smaller than `ε₀`. -/
theorem starLevel_lt_exp (hε₀ : 0 < ε₀) : starLevel ε₀ < Real.exp ε₀ := by
  have hr : 0 < √(1 - Real.exp (-ε₀)) := Real.sqrt_pos.2 (by linarith [Real.exp_lt_one_iff.2 (neg_lt_zero.2 hε₀)])
  refine mul_lt_of_lt_one_right (Real.exp_pos _) ?_
  rw [div_lt_one (by positivity)]
  nlinarith [pow_pos hr 2]

/-- The second branch `W` of the one-token curve, minus `V`, is `m (s - e^ε)`. -/
theorem curve_sub_draftCost (hε₀ : 0 ≤ ε₀) (ε : ℝ) :
    Real.tanh (ε₀ / 2) + (1 - Real.exp (ε - ε₀)) / (Real.exp ε₀ + 1) - draftCost ε₀ =
      starMass ε₀ * (starLevel ε₀ - Real.exp ε) := by
  have h1 : Real.exp (-ε₀) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 := Real.exp_pos (-ε₀)
  have hsq : √(1 - Real.exp (-ε₀)) ^ 2 = 1 - Real.exp (-ε₀) := Real.sq_sqrt (by linarith)
  have hr0 := Real.sqrt_nonneg (1 - Real.exp (-ε₀))
  have hE : Real.exp ε₀ * Real.exp (-ε₀) = 1 := by rw [← Real.exp_add]; simp
  rw [Real.exp_sub, draftCost, tanh_half, starMass, starLevel]
  generalize √(1 - Real.exp (-ε₀)) = r at *
  have h3 : Real.exp (-ε₀) = 1 - r ^ 2 := by linarith
  rw [h3] at hE h2
  have h4 : Real.exp ε₀ = 1 / (1 - r ^ 2) := eq_div_of_mul_eq h2.ne' hE
  have h5 : 0 < 2 - r ^ 2 := by linarith
  have h6 : 0 < 1 + r := by linarith
  have h7 : 1 / (1 - r ^ 2) + 1 = (2 - r ^ 2) / (1 - r ^ 2) := by field_simp; ring
  rw [h4, h7]
  field_simp
  ring

/-- The masses of the star pair have the sum `1`. -/
theorem star_total (hε₀ : 0 ≤ ε₀) : draftCost ε₀ + starMass ε₀ * (starLevel ε₀ + Real.exp ε₀) = 1 := by
  have h := curve_sub_draftCost hε₀ ε₀
  have hE := Real.exp_pos ε₀
  have h1 : starMass ε₀ * Real.exp ε₀ * (Real.exp ε₀ + 1) = 1 := by unfold starMass; field_simp
  have h2 : Real.tanh (ε₀ / 2) = 1 - 2 * (starMass ε₀ * Real.exp ε₀) := by
    rw [tanh_half, starMass]; field_simp; ring
  rw [sub_self, Real.exp_zero, sub_self, zero_div, add_zero] at h
  linarith

/-- **The left law of the star pair is a probability law.** -/
theorem isFinLaw_starP (hε₀ : 0 ≤ ε₀) : IsFinLaw (starP ε₀) := by
  have hm := (starMass_pos ε₀).le
  have hs : 0 ≤ starLevel ε₀ := zero_le_one.trans (one_le_starLevel hε₀)
  have hE : 0 ≤ Real.exp ε₀ - 1 := sub_nonneg.2 (Real.one_le_exp hε₀)
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    exacts [draftCost_nonneg hε₀, mul_nonneg hs hm, mul_nonneg hE hm, hm, le_rfl]
  · have h := star_total hε₀
    simp only [starP, Fin.sum_univ_five, Matrix.cons_val]
    linarith

/-- The right law is the left law in the reverse order. -/
theorem starQ_eq_rev (ε₀ : ℝ) (i : Fin 5) : starQ ε₀ i = starP ε₀ (Fin.rev i) := by
  fin_cases i <;> rfl

/-- **The right law of the star pair is a probability law.** -/
theorem isFinLaw_starQ (hε₀ : 0 ≤ ε₀) : IsFinLaw (starQ ε₀) := by
  refine ⟨fun i => starQ_eq_rev ε₀ i ▸ (isFinLaw_starP hε₀).1 _, ?_⟩
  simp only [starQ_eq_rev]
  exact (Equiv.sum_comp Fin.revPerm (starP ε₀)).trans (isFinLaw_starP hε₀).2

/-! ### One token -/

/-- The curve of the star pair for the weights `0 ≤ x ≤ y`. -/
theorem star_curve (hε₀ : 0 ≤ ε₀) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ∑ j, max (x * starP ε₀ j - y * starQ ε₀ j) 0 =
      x * draftCost ε₀ + starMass ε₀ * max (x * starLevel ε₀ - y) 0 := by
  have hm := (starMass_pos ε₀).le
  have hs := one_le_starLevel hε₀
  have hE : 0 ≤ (Real.exp ε₀ - 1) * starMass ε₀ := mul_nonneg (sub_nonneg.2 (Real.one_le_exp hε₀)) hm
  have hV := draftCost_nonneg hε₀
  have hy := hx.trans hxy
  simp only [starP, starQ, Fin.sum_univ_five, Matrix.cons_val]
  have e0 : max (x * draftCost ε₀ - y * 0) 0 = x * draftCost ε₀ := by
    rw [mul_zero, sub_zero, max_eq_left (mul_nonneg hx hV)]
  have e1 : max (x * (starLevel ε₀ * starMass ε₀) - y * starMass ε₀) 0 = starMass ε₀ * max (x * starLevel ε₀ - y) 0 := by
    rw [mul_max_of_nonneg _ _ hm, mul_zero]
    congr 1
    ring
  have e2 : max (x * ((Real.exp ε₀ - 1) * starMass ε₀) - y * ((Real.exp ε₀ - 1) * starMass ε₀)) 0 = 0 :=
    max_eq_right (sub_nonpos.2 (mul_le_mul_of_nonneg_right hxy hE))
  have e3 : max (x * starMass ε₀ - y * (starLevel ε₀ * starMass ε₀)) 0 = 0 :=
    max_eq_right (sub_nonpos.2 (mul_le_mul hxy (le_mul_of_one_le_left hm hs) hm hy))
  have e4 : max (x * 0 - y * draftCost ε₀) 0 = 0 := max_eq_right (by nlinarith [mul_nonneg hy hV])
  rw [e0, e1, e2, e3, e4]
  ring

/-- **The one-token curve of the star pair.** For each `ε ≥ 0` it is `max(V, W(ε))`, the one-token value of view B in
`isGreatest_draftView_all`. -/
theorem star_hockeyStick (hε₀ : 0 ≤ ε₀) {ε : ℝ} (hε : 0 ≤ ε) :
    finHockeyStick (Real.exp ε) (starP ε₀) (starQ ε₀) =
      max (draftCost ε₀) (Real.tanh (ε₀ / 2) + (1 - Real.exp (ε - ε₀)) / (Real.exp ε₀ + 1)) := by
  have h := star_curve hε₀ zero_le_one (Real.one_le_exp hε)
  simp only [one_mul] at h
  rw [finHockeyStick, h, mul_max_of_nonneg _ _ (starMass_pos ε₀).le, ← curve_sub_draftCost hε₀, mul_zero, ← max_add_add_left,
    add_sub_cancel, add_zero, max_comm]

section Draft

variable {Ω : Type*} [Fintype Ω]

/-- The exchange of the two weighted laws. -/
private theorem sum_max_swap {ι : Type*} [Fintype ι] {p q : ι → ℝ} (hp : IsFinLaw p) (hq : IsFinLaw q) (x y : ℝ) :
    ∑ i, max (x * p i - y * q i) 0 = x - y + ∑ i, max (y * q i - x * p i) 0 := by
  have h : ∀ i, max (x * p i - y * q i) 0 = x * p i - y * q i + max (y * q i - x * p i) 0 := fun i => by
    rcases le_total (x * p i) (y * q i) with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  simp only [h]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hp.2, hq.2, mul_one, mul_one]

/-- The weighted sum is a scaled hockey-stick divergence at the level `y / x`. -/
private theorem sum_max_scale {ι : Type*} [Fintype ι] {x : ℝ} (hx : 0 < x) (y : ℝ) (a b : ι → ℝ) :
    ∑ i, max (x * a i - y * b i) 0 = x * finHockeyStick (y / x) a b := by
  rw [finHockeyStick, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_max_of_nonneg _ _ hx.le, mul_zero, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hx.ne']

/-- The one-token bound for the weights `0 ≤ x ≤ y`. -/
private theorem dominated_of_le (hε₀ : 0 ≤ ε₀) {p p' q : Ω → ℝ} (hp : IsFinLaw p) (hp' : IsFinLaw p') (hq : IsFinLaw q)
    (h : RatioAdj ε₀ p p') {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ∑ i, max (x * draftView p q i - y * draftView p' q i) 0 ≤ ∑ j, max (x * starP ε₀ j - y * starQ ε₀ j) 0 := by
  rcases hx.eq_or_lt with rfl | hx0
  · refine le_trans (le_of_eq (sum_eq_zero fun i _ => max_eq_right ?_)) (sum_nonneg fun _ _ => le_max_right _ _)
    have := mul_nonneg hxy ((isFinLaw_draftView hp' hq).1 i)
    linarith
  · have hu : 1 ≤ y / x := (one_le_div hx0).2 hxy
    have hexp : Real.exp (Real.log (y / x)) = y / x := Real.exp_log (by linarith)
    have hε : 0 ≤ Real.log (y / x) := Real.log_nonneg hu
    rw [sum_max_scale hx0, sum_max_scale hx0, ← hexp, star_hockeyStick hε₀ hε]
    refine mul_le_mul_of_nonneg_left ?_ hx
    rcases le_total (Real.log (y / x)) ε₀ with h1 | h1
    · exact draftView_le_max hε h1 hp hp' hq h
    · exact (draftView_le_draftCost hε₀ h1 hp hp' hq h).trans (le_max_left _ _)

/-- **One token: the star pair dominates each admissible pair.** Let `c` be a pair of laws of view B for one token: neighbouring target
laws and one public draft law, on a finite vocabulary of any size. Then for all weights `x, y ≥ 0` the sum of the positive parts of
`x P - y Q` is at most the same sum for the star pair. With `x = 1` this is the hockey-stick divergence at each level `y ≥ 0`, also
below `1`. -/
theorem star_dominates (hε₀ : 0 ≤ ε₀) {c : (Ω ⊕ Ω × Ω → ℝ) × (Ω ⊕ Ω × Ω → ℝ)} (hc : c ∈ draftPairs Ω ε₀) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∑ i, max (x * c.1 i - y * c.2 i) 0 ≤ ∑ j, max (x * starP ε₀ j - y * starQ ε₀ j) 0 := by
  obtain ⟨p, p', q, hp, hp', hq, h, rfl⟩ := hc
  rcases le_total x y with hxy | hxy
  · exact dominated_of_le hε₀ hp hp' hq h hx hxy
  · have h1 := dominated_of_le hε₀ hp' hp hq h.symm hy hxy
    have h2 : ∑ j, max (y * starP ε₀ j - x * starQ ε₀ j) 0 = ∑ j, max (y * starQ ε₀ j - x * starP ε₀ j) 0 := by
      rw [← Equiv.sum_comp Fin.revPerm]
      refine sum_congr rfl fun j _ => ?_
      rw [starQ_eq_rev, starQ_eq_rev, Fin.revPerm_apply, Fin.rev_rev]
    rw [sum_max_swap (isFinLaw_draftView hp hq) (isFinLaw_draftView hp' hq),
      sum_max_swap (isFinLaw_starP hε₀) (isFinLaw_starQ hε₀), ← h2]
    exact add_le_add_right h1 _

end Draft

/-! ### Adaptive composition of a dominating pair -/

section Compose

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The mass of an event of transcripts, split at the first token. -/
private theorem sum_transcript_succ [DecidableEq ι] (P : List ι → ι → ℝ) (T : ℕ) (S : Finset (Fin (T + 1) → ι)) :
    ∑ y ∈ S, transcriptLaw P (T + 1) y =
      ∑ i, P [] i * ∑ y ∈ univ.filter (fun y : Fin T → ι => (Fin.cons i y : Fin (T + 1) → ι) ∈ S),
        transcriptLaw (fun h => P (i :: h)) T y := by
  have h1 : ∑ y ∈ S, transcriptLaw P (T + 1) y = ∑ y, if y ∈ S then transcriptLaw P (T + 1) y else 0 := by simp
  rw [h1, ← (Fin.consEquiv fun _ : Fin (T + 1) => ι).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have e : (Fin.consEquiv fun _ : Fin (T + 1) => ι) (i, y) = Fin.cons i y := rfl
  simp only [e, transcriptLaw, Fin.cons_zero, Fin.tail_cons, mul_ite, mul_zero]

/-- **Adaptive composition of a dominating pair.** Let the nonnegative vectors `A, B` dominate each pair of the class `C` for all
weights `x, y ≥ 0`. Then the `T`-fold products of `A` and `B` dominate each pair of transcript laws with conditional pairs in `C`. -/
theorem transcript_dominated {C : Set ((ι → ℝ) × (ι → ℝ))} {A B : κ → ℝ} (hA : ∀ j, 0 ≤ A j) (hB : ∀ j, 0 ≤ B j)
    (hC : ∀ c ∈ C, (∀ i, 0 ≤ c.1 i) ∧ ∀ i, 0 ≤ c.2 i)
    (hdom : ∀ c ∈ C, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ∑ i, max (x * c.1 i - y * c.2 i) 0 ≤ ∑ j, max (x * A j - y * B j) 0)
    (T : ℕ) {P Q : List ι → ι → ℝ} (hPQ : ∀ h, (P h, Q h) ∈ C) (S : Finset (Fin T → ι)) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * ∑ z ∈ S, transcriptLaw P T z - y * ∑ z ∈ S, transcriptLaw Q T z ≤
      ∑ w : Fin T → κ, max (x * ∏ k, A (w k) - y * ∏ k, B (w k)) 0 := by
  classical
  induction T generalizing P Q x y with
  | zero =>
    simp only [transcriptLaw, univ_eq_empty, prod_empty, mul_one]
    rcases S.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · simp
    · have hS : S = {z} := Finset.eq_singleton_iff_unique_mem.2 ⟨hz, fun _ _ => Subsingleton.elim _ _⟩
      simp [hS]
  | succ T ih =>
    rw [sum_transcript_succ, sum_transcript_succ, mul_sum, mul_sum, ← sum_sub_distrib]
    calc _ ≤ ∑ i, ∑ w : Fin T → κ, max (x * P [] i * ∏ k, A (w k) - y * Q [] i * ∏ k, B (w k)) 0 := by
          refine sum_le_sum fun i _ => ?_
          rw [← mul_assoc, ← mul_assoc]
          exact ih (fun h => hPQ (i :: h)) _ (mul_nonneg hx ((hC _ (hPQ [])).1 i)) (mul_nonneg hy ((hC _ (hPQ [])).2 i))
      _ = ∑ w : Fin T → κ, ∑ i, max (x * (∏ k, A (w k)) * P [] i - y * (∏ k, B (w k)) * Q [] i) 0 := by
          rw [sum_comm]
          refine sum_congr rfl fun w _ => sum_congr rfl fun i _ => ?_
          rw [mul_right_comm x, mul_right_comm y]
      _ ≤ ∑ w : Fin T → κ, ∑ j, max (x * (∏ k, A (w k)) * A j - y * (∏ k, B (w k)) * B j) 0 :=
          sum_le_sum fun w _ => hdom _ (hPQ []) _ _ (mul_nonneg hx (prod_nonneg fun _ _ => hA _))
            (mul_nonneg hy (prod_nonneg fun _ _ => hB _))
      _ = _ := by
          rw [sum_comm, ← (Fin.consEquiv fun _ : Fin (T + 1) => κ).sum_comp, Fintype.sum_prod_type]
          refine sum_congr rfl fun j _ => sum_congr rfl fun w _ => ?_
          have e : (Fin.consEquiv fun _ : Fin (T + 1) => κ) (j, w) = Fin.cons j w := rfl
          simp only [e, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
          rw [mul_assoc, mul_assoc, mul_comm (A j), mul_comm (B j)]

end Compose

/-! ### `T` adaptive tokens -/

section Tokens

variable {Ω : Type*} [Fintype Ω]

/-- **The account is an upper bound** for each number of tokens `T`, each real `ε` and each finite vocabulary. After each history the
adversary chooses new neighbouring target laws and a new public draft law. The observer sees the output tokens, the accept bits and the
rejected draft tokens. -/
theorem starAccount_mem_upperBounds (hε₀ : 0 ≤ ε₀) (T : ℕ) (ε : ℝ) :
    finHockeyStick (Real.exp ε) (fun w : Fin T → Fin 5 => ∏ k, starP ε₀ (w k)) (fun w => ∏ k, starQ ε₀ (w k)) ∈
      upperBounds (adaptiveValues (draftPairs Ω ε₀) T ε) := by
  rintro _ ⟨P, Q, hPQ, S, rfl⟩
  have h := transcript_dominated (isFinLaw_starP hε₀).1 (isFinLaw_starQ hε₀).1
    (fun c hc => ⟨(isFinLaw_of_mem_draftPairs hc).1.1, (isFinLaw_of_mem_draftPairs hc).2.1⟩)
    (fun c hc x y hx hy => star_dominates hε₀ hc hx hy) T hPQ S zero_le_one (Real.exp_pos ε).le
  simpa only [one_mul, finHockeyStick] using h

/-- **The account after `s^T`.** For `e^ε ≥ s^T` the value of the account is `1 - (1 - V)^T`. -/
theorem starAccount_eq (hε₀ : 0 ≤ ε₀) {T : ℕ} {ε : ℝ} (hε : starLevel ε₀ ^ T ≤ Real.exp ε) :
    finHockeyStick (Real.exp ε) (fun w : Fin T → Fin 5 => ∏ k, starP ε₀ (w k)) (fun w => ∏ k, starQ ε₀ (w k)) =
      1 - (1 - draftCost ε₀) ^ T := by
  have hP := isFinLaw_starP hε₀
  have hQ := isFinLaw_starQ hε₀
  have hs := one_le_starLevel hε₀
  have hs0 : 0 ≤ starLevel ε₀ := zero_le_one.trans hs
  -- `R` is the left law without its point `0`
  set R : Fin 5 → ℝ := fun j => if j = 0 then 0 else starP ε₀ j with hR
  have hRsum : ∑ j, R j = 1 - draftCost ε₀ := by
    have h1 := hP.2
    rw [Fin.sum_univ_succ] at h1 ⊢
    simp only [hR, ite_true, Fin.succ_ne_zero, ite_false, zero_add]
    have h2 : starP ε₀ 0 = draftCost ε₀ := rfl
    linarith
  have hratio : ∀ j, j ≠ 0 → starP ε₀ j ≤ starLevel ε₀ * starQ ε₀ j := by
    have hm := (starMass_pos ε₀).le
    have hE : 0 ≤ (Real.exp ε₀ - 1) * starMass ε₀ := mul_nonneg (sub_nonneg.2 (Real.one_le_exp hε₀)) hm
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · exact le_rfl
    · exact le_mul_of_one_le_left hE hs
    · exact (le_mul_of_one_le_left hm hs).trans (le_mul_of_one_le_left (mul_nonneg hs0 hm) hs)
    · exact mul_nonneg hs0 (draftCost_nonneg hε₀)
  have hterm : ∀ w : Fin T → Fin 5, max (∏ k, starP ε₀ (w k) - Real.exp ε * ∏ k, starQ ε₀ (w k)) 0 =
      ∏ k, starP ε₀ (w k) - ∏ k, R (w k) := fun w => by
    by_cases hw : ∃ k, w k = 0
    · obtain ⟨k, hk⟩ := hw
      have h1 : ∏ k, starQ ε₀ (w k) = 0 := prod_eq_zero (mem_univ k) (by rw [hk]; rfl)
      have h2 : ∏ k, R (w k) = 0 := prod_eq_zero (mem_univ k) (by simp [hR, hk])
      rw [h1, h2, mul_zero, sub_zero, max_eq_left (prod_nonneg fun _ _ => hP.1 _)]
    · push Not at hw
      have h2 : ∏ k, R (w k) = ∏ k, starP ε₀ (w k) := prod_congr rfl fun k _ => by simp [hR, hw k]
      have h3 : ∏ k, starP ε₀ (w k) ≤ starLevel ε₀ ^ T * ∏ k, starQ ε₀ (w k) := by
        calc _ ≤ ∏ k, starLevel ε₀ * starQ ε₀ (w k) := prod_le_prod₀ (fun _ _ => hP.1 _) fun k _ => hratio _ (hw k)
          _ = _ := by simp [prod_mul_distrib]
      rw [h2, sub_self]
      exact max_eq_right (sub_nonpos.2 (h3.trans (mul_le_mul_of_nonneg_right hε (prod_nonneg fun _ _ => hQ.1 _))))
  simp only [finHockeyStick, hterm]
  rw [sum_sub_distrib, ← Fintype.sum_pow, ← Fintype.sum_pow, hP.2, hRsum, one_pow]

/-- **The lower bound for every real `ε`.** For at least four tokens in the vocabulary and each `T`, some adaptive choice of laws and
some event give a value of at least `1 - (1 - V)^T`. -/
theorem exists_draftView_adaptive_ge (hΩ : 4 ≤ Fintype.card Ω) (hε₀ : 0 ≤ ε₀) (T : ℕ) (ε : ℝ) :
    ∃ x ∈ adaptiveValues (draftPairs Ω ε₀) T ε, 1 - (1 - draftCost ε₀) ^ T ≤ x := by
  classical
  obtain ⟨p, p', q, hp, hp', hq, h, hge⟩ := exists_draftView_ge hΩ hε₀
  have hP := isFinLaw_draftView hp hq
  have hQ := isFinLaw_draftView hp' hq
  have hmem : (draftView p q, draftView p' q) ∈ draftPairs Ω ε₀ := ⟨p, p', q, hp, hp', hq, h, rfl⟩
  -- the event of `Q`-mass `0` has `P`-mass at least `V`: take a large level
  refine exists_adaptiveValues_ge (Λ := draftCost ε₀) hmem ⟨hP, hQ⟩ (A := univ.filter fun i => draftView p' q i = 0) ?_
    (sum_eq_zero fun i hi => (mem_filter.1 hi).2) T ε
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ i, draftView p q i / draftView p' q i ≤ M :=
    ⟨∑ i, draftView p q i / draftView p' q i,
      fun i => single_le_sum (f := fun i => draftView p q i / draftView p' q i)
        (fun j _ => div_nonneg (hP.1 j) (hQ.1 j)) (mem_univ i)⟩
  refine (hge M).trans ?_
  rw [finHockeyStick, sum_filter]
  refine sum_le_sum fun i _ => ?_
  split_ifs with h0
  · rw [h0, mul_zero, sub_zero, max_eq_left (hP.1 i)]
  · have hpos : 0 < draftView p' q i := lt_of_le_of_ne (hQ.1 i) (Ne.symm h0)
    refine (max_eq_right (sub_nonpos.2 ((div_le_iff₀ hpos).1 ((hM i).trans ?_)))).le
    linarith [Real.add_one_le_exp M]

/-- **The exact value for `e^ε ≥ s^T`.** For at least four tokens in the vocabulary, each `T` and each `ε` with `s^T ≤ e^ε`, the largest
value `P(S) - e^ε P'(S)` of `T` adaptive tokens is `1 - (1 - V)^T`. -/
theorem isGreatest_adaptive_of_starLevel (hΩ : 4 ≤ Fintype.card Ω) (hε₀ : 0 ≤ ε₀) {T : ℕ} {ε : ℝ}
    (hε : starLevel ε₀ ^ T ≤ Real.exp ε) :
    IsGreatest (adaptiveValues (draftPairs Ω ε₀) T ε) (1 - (1 - draftCost ε₀) ^ T) := by
  have hub := starAccount_mem_upperBounds (Ω := Ω) hε₀ T ε
  rw [starAccount_eq hε₀ hε] at hub
  obtain ⟨x, hx, hle⟩ := exists_draftView_adaptive_ge hΩ hε₀ T ε
  exact ⟨le_antisymm hle (hub hx) ▸ hx, hub⟩

/-- The same statement with the crossing point `ε* = log s`: the value is exact for each `ε ≥ T ε*`. -/
theorem isGreatest_adaptive_of_log (hΩ : 4 ≤ Fintype.card Ω) (hε₀ : 0 ≤ ε₀) {T : ℕ} {ε : ℝ}
    (hε : T * Real.log (starLevel ε₀) ≤ ε) :
    IsGreatest (adaptiveValues (draftPairs Ω ε₀) T ε) (1 - (1 - draftCost ε₀) ^ T) := by
  refine isGreatest_adaptive_of_starLevel hΩ hε₀ ?_
  rw [← Real.exp_log (zero_lt_one.trans_le (one_le_starLevel hε₀)), ← Real.exp_nat_mul]
  exact Real.exp_le_exp.2 hε

end Tokens

end SpecAccount

end DPLean
