import DPLean.Prediction.SpeculativeTwoPairs
import DPLean.Prediction.SpeculativeAccount

/-!
# Speculative decoding with visible rejected drafts over many adaptive steps

## Setting

The values in `adaptiveValues (draftPairs Ω ε₀) T ε` are event differences
`P(S) - exp ε * Q(S)` for the two transcript laws. The largest value is taken
over all admissible choices of the laws and all events.

| Choice | Setting |
|---|---|
| Adjacency | After each history the target laws satisfy `RatioAdj ε₀`. Each is at most `exp ε₀` times the other, pointwise. |
| Observer | `draftView` gives the output, the acceptance bit and the draft token on rejection. |
| Sampling | One public draft per step, with the same law on both data sets. On rejection the replacement follows the normalized positive residual. |
| Adaptation | The number `T` of output tokens is fixed. All laws may depend on the observed history. |
| Vocabulary and arithmetic | Any finite vocabulary for bounds. At least four symbols for attainment. Exact real arithmetic. |
| Construction | An upper bound for every event and an attaining choice from `exists_draftView_adaptive_ge`. |

## Results

Write `E = exp ε₀`, `u = exp ε`, `t = tanh (ε₀ / 2)`, `V = draftCost ε₀`,
`s = crossLevel ε₀ = starLevel ε₀`, `ε* = log s` and `R(T) = 1 - (1 - V)^T`.
Assume `ε₀ ≥ 0`.

* `many_tokens_step` applies to any finite vocabulary, any real `ε` and any
  `n ≥ 0`. Let `B ≤ 1` and `L ≥ B` bound the values for `n` tokens at `u` and
  `u/E` respectively. The bound at `uE` follows from the one at `u`.
  The bound for `n + 1` tokens is `max(B + (1 - B)V, t + (L + B)/(E + 1))`.
* `three_tokens_le` for `T = 3` and `u ≥ E s`, and `many_tokens_le` for `T ≥ 3`
  and `u ≥ E^(T-2) s`, give the upper bound `R(T)` for any finite vocabulary.
  With at least four symbols, `isGreatest_three_tokens` and `isGreatest_many_tokens`
  give the exact value in the respective ranges.
* `many_tokens_ranges` compares `(T-2)ε₀ + ε*` with `T ε*` for every natural
  `T` and `ε₀ > 0`. Their order is the order of `T` and `1 + ε₀/(ε₀ - ε*)`.
  The first level is known to be sufficient only for `T ≥ 3`.
  Both log levels vanish for `ε₀ = 0` (`many_tokens_ranges_zero`).
  For `E = 4/3` the order reverses between three and four tokens
  (`many_tokens_ranges_example`). These comparisons do not depend on vocabulary size.
* `iterated_tokens_le` gives the bound `R(T)` for any finite vocabulary, every
  `T ≥ 0` and `ε ≥ iterationThreshold ε₀ T`. With at least four symbols,
  `isGreatest_iterated_tokens` gives equality in this range. For `T ≥ 3` the
  threshold is at most both log levels above (`iterationThreshold_le`).
  Numerical (not in Lean): the threshold is strictly smaller than both on the grid that was
  tested (14 values of `ε₀` from `0.01` to `6`, `T = 3, …, 6`).

  | `ε₀` | `T` | threshold | `(T-2)ε₀ + ε*` | `T ε*` | `R(T)` |
  |---|---|---|---|---|---|
  | `0.1` | `10` | `0.0769` | `0.8428` | `0.4281` | `0.5481` |
  | `0.3` | `5` | `0.3403` | `1.0792` | `0.8959` | `0.6668` |
  | `1` | `3` | `1.5339` | `1.7816` | `2.3449` | `0.8858` |
  | `1` | `8` | `2.7166` | `6.7816` | `6.2530` | `0.9969` |

  The proved ranges are not the largest ones. Numerical (one search program, not in Lean), for `T = 3` and
  `ε₀ = 1`: a search found values above `R(3)` up to the log level `1.2012`; the threshold
  here is `1.5339`. The least level lies between these two numbers.

## Proof

`event_interpolation` uses the two continuation bounds and the fact that an event
has probability at most one. Summing over the opening observation gives a
nonnegative combination of the hockey-stick divergences at levels one and `E`,
plus `B`. The same mixture weight bounds both divergences by `draftView_mixture`.

At three tokens, the account gives `B = R(2)` at `u ≥ E s`.
`curve_at_ratio` bounds the one-token curve at `s/E` by `V + 4(V-t)`.
`two_tokens_near_crossing` then bounds the two-token excess at `u/E` by
`(V-t)(E+1)(1-V)^2`. This makes both terms of the step at most `R(3)`.
For larger counts the induction hypothesis applies at both levels.

`iterationExcess` uses the same recursion when the preceding excess vanishes.
Elsewhere `account_step` uses the continuation bounds at `u/s`, `u` and `u s`.
The proof takes three maxima over the finite set of opening observations and interpolates
with nonnegative coefficients (`envelope_weights`, `envelope_event`).
`star_dominates` bounds each positive part. The infimum in `iterationThreshold`
is included because each event inequality holds at the infimum (`bound_at_inf`).

## Scope and prior work (not in Lean)

Open here, for `T ≥ 3`: the values below the proved ranges, and the least log level
from which the value equals `R(T)`. The proved ranges are sufficient. No theorem says
that they are the largest ranges. With fewer than four vocabulary symbols the file has only the
upper bound. For `T ≥ 1`, `ε₀ > 0` and `ε ≥ T ε₀` it is not attained there (hand argument: the
one-token value is then at most `t < V`, see `DPLean.Prediction.SpeculativeDecoding`).
The results give no value for one specified pair of target laws.
Blocks of drafts and private draft laws lie outside this setting.

Adaptive composition of dominating pairs is KNOWN: arXiv 2106.08567v3, Theorem 10. The form
`1 - (1 - δ)^T` for adaptive steps is KNOWN from optimal composition (arXiv 1311.0776; the
theorem number was not read again for this file). Side channels of speculative decoding are
KNOWN: arXiv 2411.01076, without differential privacy. The joint law of a public draft and the
output, relative to a public reference, appears in arXiv 2610.38126v1, Proposition 3.2. We did
not find the many-token value in the stated range or the recursion for neighbouring laws in the
sources that we examined (29 December 2026). This is a small exact answer.
-/

open Finset

namespace DPLean.SpecDecoding.ManyTokens

open TwoPairs SpecAccount

/-! ### A step from two continuation bounds -/

private theorem choose_slope (E : ℝ) {L B : ℝ} (hB : B ≤ 1) (hL : B ≤ L) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 - B ∧ d * (1 - 1 / E) ≤ L - B ∧
      (d = 1 - B ∨ d * (1 - 1 / E) = L - B) := by
  by_cases h : (1 - B) * (1 - 1 / E) ≤ L - B
  · exact ⟨_, sub_nonneg.mpr hB, le_rfl, h, Or.inl rfl⟩
  have hp : 0 < 1 - 1 / E := by
    by_contra! hn
    exact h ((mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hB) hn).trans (sub_nonneg.mpr hL))
  have he := div_mul_cancel₀ (L - B) hp.ne'
  exact ⟨_, div_nonneg (sub_nonneg.mpr hL) hp.le, (div_le_iff₀ hp).mpr (le_of_not_ge h),
    he.le, Or.inr he⟩

private theorem event_interpolation {E B L d x y a b : ℝ} (hE : 0 < E)
    (hd : 0 ≤ d) (hd' : d ≤ 1 - B) (he : d = 1 - B ∨ d * (1 - 1 / E) = L - B)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : a ≤ 1) (hb : 0 ≤ b)
    (hB : a - b ≤ B) (hL : a - b / E ≤ L) :
    x * a - y * b ≤ B * x + d * max (x - y) 0 + (1 - B - d) * max (x - E * y) 0 := by
  have h₁ := le_max_left (x - y) (0 : ℝ)
  have h₂ := le_max_right (x - y) (0 : ℝ)
  have h₃ := le_max_left (x - E * y) (0 : ℝ)
  have h₄ := le_max_right (x - E * y) (0 : ℝ)
  by_cases h : a ≤ B + d
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by linarith) h₄)
    rcases le_total a B with h' | h'
    · nlinarith [mul_nonneg hy hb, mul_nonneg hd h₂]
    · linarith [mul_le_mul_of_nonneg_left (show a - B ≤ b by linarith) hy,
        mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr h'),
        mul_le_mul_of_nonneg_right (show a - B ≤ d by linarith) h₂]
  have hdL : d * (1 - 1 / E) = L - B := he.resolve_left (by intro e; linarith)
  have hb' : d + E * (a - B - d) ≤ b := by
    field_simp at hL hdL
    linarith
  linarith [mul_le_mul_of_nonneg_left hb' hy, mul_le_mul_of_nonneg_left h₁ hd,
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ a - B - d by linarith),
    mul_le_mul_of_nonneg_right (show a - B - d ≤ 1 - B - d by linarith) h₄]

private theorem mixture_bound {E V B L d θ A C : ℝ} (hE : 1 ≤ E)
    (hd : 0 ≤ d) (hd' : d ≤ 1 - B) (hdL : d * (1 - 1 / E) ≤ L - B)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hA : A ≤ (1 - θ) * V + θ * ((E - 1) / (E + 1) + (1 - 1 / E) / (E + 1)))
    (hC : C ≤ (1 - θ) * V + θ * ((E - 1) / (E + 1))) :
    B + d * A + (1 - B - d) * C ≤
      max (B + (1 - B) * V) ((E - 1) / (E + 1) + (L + B) / (E + 1)) := by
  have hD : 0 < E + 1 := by linarith
  have hW : B + d * ((E - 1) / (E + 1) + (1 - 1 / E) / (E + 1)) +
      (1 - B - d) * ((E - 1) / (E + 1)) ≤ (E - 1) / (E + 1) + (L + B) / (E + 1) := by
    rw [mul_add, ← mul_div_assoc d (1 - 1 / E)]
    have hs : B + d * ((E - 1) / (E + 1)) + (1 - B - d) * ((E - 1) / (E + 1)) =
        (E - 1) / (E + 1) + (B + B) / (E + 1) := by
      field_simp
      ring
    linarith [div_le_div_of_nonneg_right hdL hD.le,
      show (L - B) / (E + 1) + (B + B) / (E + 1) = (L + B) / (E + 1) by ring]
  have hv := le_max_left (B + (1 - B) * V) ((E - 1) / (E + 1) + (L + B) / (E + 1))
  have hw := hW.trans (le_max_right (B + (1 - B) * V) _)
  linarith only [mul_le_mul_of_nonneg_left hA hd,
    mul_le_mul_of_nonneg_left hC (sub_nonneg.mpr hd'),
    mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hθ'), mul_le_mul_of_nonneg_left hw hθ]

private theorem event_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : List ι → ι → ℝ) (n : ℕ) (S : Finset (Fin (n + 1) → ι)) :
    ∑ y ∈ S, transcriptLaw P (n + 1) y =
      ∑ i, P [] i * ∑ y ∈ univ.filter (fun y : Fin n → ι => (Fin.cons i y : Fin (n + 1) → ι) ∈ S),
        transcriptLaw (fun h => P (i :: h)) n y := by
  rw [show ∑ y ∈ S, transcriptLaw P (n + 1) y =
      ∑ y, if y ∈ S then transcriptLaw P (n + 1) y else 0 by simp,
    ← (Fin.consEquiv fun _ : Fin (n + 1) => ι).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have e : (Fin.consEquiv fun _ : Fin (n + 1) => ι) (i, y) = Fin.cons i y := rfl
  simp only [e, transcriptLaw, Fin.cons_zero, Fin.tail_cons, mul_ite, mul_zero]

variable {Ω : Type*} [Fintype Ω] {ε₀ ε : ℝ} {n : ℕ}

/-- For any finite vocabulary, bound the value for `n + 1` tokens. The bound `B` at
`u = exp ε` also holds at `u E` by monotonicity. The bound `L` is for `u / E`. -/
theorem many_tokens_step (hε₀ : 0 ≤ ε₀) {B L : ℝ} (hB : B ≤ 1) (hL : B ≤ L)
    (hu : B ∈ upperBounds (adaptiveValues (draftPairs Ω ε₀) n ε))
    (hlo : L ∈ upperBounds (adaptiveValues (draftPairs Ω ε₀) n (ε - ε₀))) :
    max (B + (1 - B) * draftCost ε₀) (Real.tanh (ε₀ / 2) + (L + B) / (Real.exp ε₀ + 1)) ∈
      upperBounds (adaptiveValues (draftPairs Ω ε₀) (n + 1) ε) := by
  classical
  rintro _ ⟨P, Q, hC, S, rfl⟩
  have hE := Real.one_le_exp hε₀
  have hE' := Real.exp_pos ε₀
  obtain ⟨d, hd, hd', hdL, he⟩ := choose_slope (Real.exp ε₀) hB hL
  obtain ⟨hP, hQ⟩ := isFinLaw_of_mem_draftPairs (hC [])
  have hsum : ∑ y ∈ S, transcriptLaw P (n + 1) y - Real.exp ε * ∑ y ∈ S, transcriptLaw Q (n + 1) y ≤
      ∑ i, (B * P [] i + d * max (P [] i - 1 * Q [] i) 0 +
        (1 - B - d) * max (P [] i - Real.exp ε₀ * Q [] i) 0) := by
    rw [event_sum, event_sum, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    let A := univ.filter (fun y : Fin n → Ω ⊕ Ω × Ω => (Fin.cons i y : Fin (n + 1) → _) ∈ S)
    have hPi : IsFinLaw (transcriptLaw (fun h => P (i :: h)) n) :=
      isFinLaw_transcriptLaw fun h _ => (isFinLaw_of_mem_draftPairs (hC (i :: h))).1
    have hQi : IsFinLaw (transcriptLaw (fun h => Q (i :: h)) n) :=
      isFinLaw_transcriptLaw fun h _ => (isFinLaw_of_mem_draftPairs (hC (i :: h))).2
    have hi := hu ⟨_, _, fun h => hC (i :: h), A, rfl⟩
    have hj := hlo ⟨_, _, fun h => hC (i :: h), A, rfl⟩
    rw [Real.exp_sub, div_mul_eq_mul_div] at hj
    rw [one_mul, mul_left_comm (Real.exp ε)]
    exact event_interpolation hE' hd hd' he (hP.1 i) (hQ.1 i) (hPi.sum_le_one A)
      (mul_nonneg (Real.exp_pos ε).le (sum_nonneg fun y _ => hQi.1 y)) hi hj
  refine hsum.trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hP.2, mul_one]
  obtain ⟨p, p', q, hp, hp', hq, h, eq⟩ := hC []
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj eq
  obtain ⟨θ, ht, ht', hm⟩ := draftView_mixture hε₀ hp hp' hq h
  have h₁ := hm 1 le_rfl
  have h₂ := hm _ hE
  rw [← e₁, ← e₂, max_eq_left (le_add_of_nonneg_right (div_nonneg
    (sub_nonneg.mpr ((div_le_one hE').mpr hE)) (by positivity))), tanh_half] at h₁
  rw [← e₁, ← e₂, div_self hE'.ne', sub_self, zero_div, add_zero, max_self, tanh_half] at h₂
  rw [tanh_half]
  exact mixture_bound hE hd hd' hdL ht ht' h₁ h₂

/-! ### The constant value from three tokens on -/

private theorem slack_nonneg (hε₀ : 0 ≤ ε₀) (n : ℕ) :
    0 ≤ (draftCost ε₀ - Real.tanh (ε₀ / 2)) * (Real.exp ε₀ + 1) * (1 - draftCost ε₀) ^ n := by
  have hd := sub_nonneg.mpr (tanh_le_draftCost hε₀)
  have hv := sub_pos.mpr (draftCost_lt_one hε₀)
  positivity

private theorem constant_step (hε₀ : 0 ≤ ε₀)
    (hu : 1 - (1 - draftCost ε₀) ^ n ∈ upperBounds (adaptiveValues (draftPairs Ω ε₀) n ε))
    (hlo : 1 - (1 - draftCost ε₀) ^ n +
      (draftCost ε₀ - Real.tanh (ε₀ / 2)) * (Real.exp ε₀ + 1) * (1 - draftCost ε₀) ^ n ∈
      upperBounds (adaptiveValues (draftPairs Ω ε₀) n (ε - ε₀))) :
    1 - (1 - draftCost ε₀) ^ (n + 1) ∈ upperBounds (adaptiveValues (draftPairs Ω ε₀) (n + 1) ε) := by
  have hB := sub_le_self (1 : ℝ) (pow_nonneg (sub_pos.mpr (draftCost_lt_one hε₀)).le n)
  intro z hz
  refine (many_tokens_step hε₀ hB (le_add_of_nonneg_right (slack_nonneg hε₀ n)) hu hlo hz).trans ?_
  rw [pow_succ]
  apply max_le
  · exact le_of_eq (by ring)
  · rw [tanh_half]
    exact le_of_eq (by field_simp; ring)

private theorem curve_decreasing (hε₀ : 0 ≤ ε₀) {u v : ℝ} (hu : u ≤ v) :
    tokenCurve ε₀ v ≤ tokenCurve ε₀ u := by
  have hs := zero_le_one.trans (cross_facts hε₀).1
  have hE := sub_nonneg.mpr (Real.one_le_exp hε₀)
  unfold tokenCurve
  gcongr

private theorem level_ratio (hε₀ : 0 ≤ ε₀) :
    let v := crossLevel ε₀ / Real.exp ε₀
    3 / 4 ≤ v ∧ v ≤ 1 ∧ 1 - 1 / Real.exp ε₀ ≤ 4 * (1 - v) ∧
      (1 - draftCost ε₀) * (Real.exp ε₀ + 1) = 1 + v := by
  dsimp only
  obtain ⟨-, hs, hsum⟩ := cross_facts hε₀
  have hE := Real.exp_pos ε₀
  let r := √(1 - Real.exp (-ε₀))
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 - 1 / Real.exp ε₀ := by
    dsimp [r]
    rw [Real.exp_neg, ← one_div, Real.sq_sqrt (sub_nonneg.mpr
      ((div_le_one hE).mpr (Real.one_le_exp hε₀)))]
  have hr1 : r ≤ 1 := by nlinarith [one_div_pos.mpr hE]
  have hv : crossLevel ε₀ / Real.exp ε₀ = (1 + 2 * r) / (1 + r) ^ 2 := by
    rw [crossLevel, mul_div_cancel_left₀ _ hE.ne']
  refine ⟨?_, (div_le_one hE).mpr hs, ?_, ?_⟩
  · rw [hv, le_div_iff₀ (by positivity)]
    nlinarith
  · rw [hv, ← hr2, show 1 - (1 + 2 * r) / (1 + r) ^ 2 = r ^ 2 / (1 + r) ^ 2 by
      field_simp; ring, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ 4 - (1 + r) ^ 2 by nlinarith)]
  · field_simp
    linarith

private theorem curve_at_ratio (hε₀ : 0 ≤ ε₀) :
    tokenCurve ε₀ (crossLevel ε₀ / Real.exp ε₀) ≤
      draftCost ε₀ + 4 * (draftCost ε₀ - Real.tanh (ε₀ / 2)) := by
  obtain ⟨hv, hv', hr, hx⟩ := level_ratio hε₀
  have hp : 0 < crossLevel ε₀ / Real.exp ε₀ := by linarith
  rw [tokenCurve_swap hε₀ hp, tokenCurve_of_one_le hε₀ ((one_le_inv₀ hp).mpr hv'),
    mul_max_of_nonneg _ _ hp.le, ← max_add_add_left]
  have hE := Real.exp_pos ε₀
  rw [tanh_half]
  generalize crossLevel ε₀ / Real.exp ε₀ = v at *
  generalize Real.exp ε₀ = E at *
  have ht : (E - 1) / (E + 1) * (E + 1) = E - 1 := div_mul_cancel₀ _ (by positivity)
  apply max_le
  · apply le_of_mul_le_mul_right _ (show 0 < E + 1 by positivity)
    linarith [congrArg (fun z => v * z) hx, mul_nonneg (show 0 ≤ 1 - v by linarith)
      (show 0 ≤ 4 - (1 + v) by linarith)]
  · have hh : v * (1 - v⁻¹ / E) / (E + 1) * (E + 1) = v - 1 / E := by
      rw [div_mul_cancel₀ _ (by positivity), mul_sub, mul_one, ← mul_div_assoc, mul_inv_cancel₀ hp.ne']
    rw [mul_add, ← mul_div_assoc v (1 - v⁻¹ / E)]
    apply le_of_mul_le_mul_right _ (show 0 < E + 1 by positivity)
    linarith [congrArg (fun z => v * z) ht]

private theorem two_token_slack {E V t G : ℝ} (hE : 0 < E)
    (ht : t * (E + 1) = E - 1) (hV : t ≤ V) (hx : 7 / 4 ≤ (1 - V) * (E + 1))
    (hG : G ≤ V + 4 * (V - t)) :
    max (1 - (1 - V) ^ 2) (t + (G + V) / (E + 1)) ≤
      1 - (1 - V) ^ 2 + (V - t) * (E + 1) * (1 - V) ^ 2 := by
  have hd := sub_nonneg.mpr hV
  have hD : 0 < E + 1 := by positivity
  have hx' : 4 ≤ (1 - V) * (E + 1) + ((1 - V) * (E + 1)) ^ 2 := by nlinarith
  refine max_le (le_add_of_nonneg_right (by positivity)) ?_
  rw [add_comm t, ← le_sub_iff_add_le, div_le_iff₀ hD]
  linarith only [hG, mul_le_mul_of_nonneg_left hx' hd, congrArg (fun z => V * z) ht]

private theorem two_tokens_near_crossing (hε₀ : 0 ≤ ε₀) (hε : crossLevel ε₀ ≤ Real.exp ε) :
    1 - (1 - draftCost ε₀) ^ 2 +
      (draftCost ε₀ - Real.tanh (ε₀ / 2)) * (Real.exp ε₀ + 1) * (1 - draftCost ε₀) ^ 2 ∈
      upperBounds (adaptiveValues (draftPairs Ω ε₀) 2 ε) := by
  classical
  intro z hz
  have hE := Real.exp_pos ε₀
  obtain ⟨hv, -, -, hx⟩ := level_ratio hε₀
  refine (two_tokens_le hε₀ hε hz).trans (two_token_slack hE ?_ (tanh_le_draftCost hε₀) ?_ ?_)
  · rw [tanh_half, div_mul_cancel₀ _ (by positivity)]
  · linarith
  · rw [Real.exp_sub]
    exact (curve_decreasing hε₀ (div_le_div_of_nonneg_right hε hE.le)).trans (curve_at_ratio hε₀)

/-- Three adaptive tokens, any finite vocabulary, at levels at least `E s`. -/
theorem three_tokens_le (hε₀ : 0 ≤ ε₀) (hε : Real.exp ε₀ * crossLevel ε₀ ≤ Real.exp ε) :
    1 - (1 - draftCost ε₀) ^ 3 ∈ upperBounds (adaptiveValues (draftPairs Ω ε₀) 3 ε) := by
  obtain ⟨hs, hsE, -⟩ := cross_facts hε₀
  have h₂ : starLevel ε₀ ^ 2 ≤ Real.exp ε := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_right hsE (zero_le_one.trans hs)).trans hε
  have hu := starAccount_mem_upperBounds (Ω := Ω) hε₀ 2 ε
  rw [starAccount_eq hε₀ h₂] at hu
  refine constant_step hε₀ hu (two_tokens_near_crossing hε₀ ?_)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos ε₀), mul_comm]
  exact hε

private theorem attained_of_bound (hΩ : 4 ≤ Fintype.card Ω) (hε₀ : 0 ≤ ε₀)
    (hu : 1 - (1 - draftCost ε₀) ^ n ∈ upperBounds (adaptiveValues (draftPairs Ω ε₀) n ε)) :
    IsGreatest (adaptiveValues (draftPairs Ω ε₀) n ε) (1 - (1 - draftCost ε₀) ^ n) := by
  obtain ⟨x, hx, h⟩ := exists_draftView_adaptive_ge hΩ hε₀ n ε
  exact ⟨le_antisymm h (hu hx) ▸ hx, hu⟩

/-- Three adaptive tokens, at least four vocabulary symbols, at levels at least `E s`. -/
theorem isGreatest_three_tokens (hΩ : 4 ≤ Fintype.card Ω) (hε₀ : 0 ≤ ε₀)
    (hε : Real.exp ε₀ * crossLevel ε₀ ≤ Real.exp ε) :
    IsGreatest (adaptiveValues (draftPairs Ω ε₀) 3 ε) (1 - (1 - draftCost ε₀) ^ 3) :=
  attained_of_bound hΩ hε₀ (three_tokens_le hε₀ hε)

/-- Upper bound for any finite vocabulary and `T ≥ 3` adaptive tokens at levels
at least `E^(T-2) s`. -/
theorem many_tokens_le (hε₀ : 0 ≤ ε₀) {T : ℕ} (hT : 3 ≤ T)
    (hε : Real.exp ε₀ ^ (T - 2) * crossLevel ε₀ ≤ Real.exp ε) :
    1 - (1 - draftCost ε₀) ^ T ∈ upperBounds (adaptiveValues (draftPairs Ω ε₀) T ε) := by
  induction T, hT using Nat.le_induction generalizing ε with
  | base => exact three_tokens_le hε₀ (by simpa using hε)
  | succ n hn ih =>
    have hlo : Real.exp ε₀ ^ (n - 2) * crossLevel ε₀ ≤ Real.exp (ε - ε₀) := by
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos ε₀), mul_right_comm, ← pow_succ,
        show n - 2 + 1 = n + 1 - 2 by omega]
      exact hε
    have hu := ih (hlo.trans (Real.exp_le_exp.mpr (sub_le_self ε hε₀)))
    exact constant_step hε₀ hu fun _ hz =>
      (ih hlo hz).trans (le_add_of_nonneg_right (slack_nonneg hε₀ n))

/-- With at least four vocabulary symbols, the bound for `T ≥ 3` is attained
for every `exp ε ≥ E^(T-2) s`. -/
theorem isGreatest_many_tokens (hΩ : 4 ≤ Fintype.card Ω) (hε₀ : 0 ≤ ε₀) {T : ℕ} (hT : 3 ≤ T)
    (hε : Real.exp ε₀ ^ (T - 2) * crossLevel ε₀ ≤ Real.exp ε) :
    IsGreatest (adaptiveValues (draftPairs Ω ε₀) T ε) (1 - (1 - draftCost ε₀) ^ T) :=
  attained_of_bound hΩ hε₀ (many_tokens_le hε₀ hT hε)

/-! ### Comparison of sufficient levels -/

/-- The order of the two log levels, for positive `ε₀`. The comparison is algebraic for every
natural `T`. The level `b` is sufficient for each `T`, the level `a` only for `T ≥ 3`. The
number `c` is larger than `2`. -/
theorem many_tokens_ranges (hε₀ : 0 < ε₀) (T : ℕ) :
    let a := (T - 2 : ℝ) * ε₀ + Real.log (crossLevel ε₀)
    let b := T * Real.log (crossLevel ε₀)
    let c := ε₀ / (ε₀ - Real.log (crossLevel ε₀)) + 1
    (a < b ↔ (T : ℝ) < c) ∧ (a = b ↔ (T : ℝ) = c) ∧ (b < a ↔ c < (T : ℝ)) := by
  dsimp only
  have hs := zero_lt_one.trans_le (cross_facts hε₀.le).1
  have hg := sub_pos.mpr ((Real.log_lt_iff_lt_exp hs).mpr (starLevel_lt_exp hε₀))
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_lt_iff_lt_add, lt_div_iff₀ hg]
    constructor <;> intro h <;> linarith
  · rw [← sub_eq_iff_eq_add, eq_div_iff hg.ne']
    constructor <;> intro h <;> linarith
  · rw [← lt_sub_iff_add_lt, div_lt_iff₀ hg]
    constructor <;> intro h <;> linarith

/-- For `ε₀ = 0` both log levels vanish for every token count. -/
theorem many_tokens_ranges_zero (T : ℕ) :
    (T - 2 : ℝ) * 0 + Real.log (crossLevel 0) = 0 ∧ (T : ℝ) * Real.log (crossLevel 0) = 0 := by
  simp [crossLevel]

/-- At `E = 4/3` the two sufficient levels change order between three and four tokens. -/
theorem many_tokens_ranges_example :
    let s := crossLevel (Real.log (4 / 3))
    (4 / 3) * s < s ^ 3 ∧ s ^ 4 < (4 / 3) ^ 2 * s := by
  have hr : √(1 - (4 / 3 : ℝ)⁻¹) = 1 / 2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  dsimp only [crossLevel]
  rw [Real.exp_neg, Real.exp_log (by norm_num), hr]
  norm_num

/-! ### The account step with arbitrary continuation bounds -/

private noncomputable def eventEnvelope (s C p q r x y : ℝ) : ℝ :=
  C * x + p * max (s * x - y) 0 + q * max (x - y) 0 + r * max (x - s * y) 0

private theorem envelope_weights {s C B M : ℝ} (hs : 1 ≤ s) (hB : B ≤ 1)
    (hc : C ≤ B) (hm : (s + 1) * B ≤ M + C) (ht : M ≤ B + s - 1) :
    ∃ p q r : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ B = C + (s - 1) * p ∧
      M = s * B + (s - 1) * (p + q) ∧ B + p + q + r = 1 := by
  rcases hs.eq_or_lt with he | he
  · subst s
    refine ⟨0, 0, 1 - B, le_rfl, le_rfl, sub_nonneg.mpr hB, ?_, ?_, ?_⟩ <;> linarith
  have hd := sub_pos.mpr he
  refine ⟨(B - C) / (s - 1), (M + C - (s + 1) * B) / (s - 1), (B + s - 1 - M) / (s - 1),
    div_nonneg (sub_nonneg.mpr hc) hd.le, div_nonneg (sub_nonneg.mpr hm) hd.le,
    div_nonneg (sub_nonneg.mpr ht) hd.le, ?_, ?_, ?_⟩ <;> field_simp <;> ring

private theorem envelope_event {s C B M p q r x y a b : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (ep : B = C + (s - 1) * p) (eq : M = s * B + (s - 1) * (p + q)) (er : B + p + q + r = 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : a ≤ 1) (hb : 0 ≤ b)
    (hc : a - s * b ≤ C) (hg : a - b ≤ B) (hm : s * a - b ≤ M) :
    x * a - y * b ≤ eventEnvelope s C p q r x y := by
  unfold eventEnvelope
  have hu := le_max_left (s * x - y) (0 : ℝ)
  have hv := le_max_left (x - y) (0 : ℝ)
  have hw := le_max_left (x - s * y) (0 : ℝ)
  have hu' := le_max_right (s * x - y) (0 : ℝ)
  have hv' := le_max_right (x - y) (0 : ℝ)
  have hw' := le_max_right (x - s * y) (0 : ℝ)
  have h₁ := mul_le_mul_of_nonneg_left hu hp
  have h₂ := mul_le_mul_of_nonneg_left hv hq
  have h₃ := mul_nonneg hr hw'
  have e := congrArg (fun z => z * x) ep
  rcases le_total b p with h | h
  · linarith only [mul_le_mul_of_nonneg_left hc hx, mul_le_mul_of_nonneg_left hu hb,
      mul_le_mul_of_nonneg_right h hu', mul_nonneg hq hv', h₃]
  rcases le_total b (p + q) with h' | h'
  · linarith only [e, h₁, h₃, mul_le_mul_of_nonneg_left hg hx,
      mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_right (show b - p ≤ q by linarith) hv']
  rcases le_total a (B + p + q) with h'' | h''
  · linarith only [e, h₁, h₂, h₃, mul_le_mul_of_nonneg_left h'' hx,
      mul_le_mul_of_nonneg_left h' hy]
  have hb' : p + q + s * (a - (B + p + q)) ≤ b := by linarith
  linarith only [e, h₁, h₂, mul_le_mul_of_nonneg_left hb' hy,
    mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr h''),
    mul_le_mul_of_nonneg_right (show a - (B + p + q) ≤ r by linarith) hw']

private theorem envelope_total {s C B M p q r V m w : ℝ} (hs : 1 ≤ s)
    (hV : 0 ≤ V) (hm : 0 ≤ m) (hw : 0 ≤ w)
    (ep : B = C + (s - 1) * p) (eq : M = s * B + (s - 1) * (p + q)) (er : B + p + q + r = 1) :
    eventEnvelope s C p q r V 0 + (eventEnvelope s C p q r (s * m) m +
      (eventEnvelope s C p q r w w + (eventEnvelope s C p q r m (s * m) + eventEnvelope s C p q r 0 V))) =
      V + M * m + B * w + C * m := by
  have hs' := zero_le_one.trans hs
  have hsm : m ≤ s * m := le_mul_of_one_le_left hm hs
  have hsw : w ≤ s * w := le_mul_of_one_le_left hw hs
  have hss : m ≤ s * (s * m) := hsm.trans (mul_le_mul_of_nonneg_left hsm hs')
  simp only [eventEnvelope, mul_zero, sub_zero, zero_sub, sub_self, max_self,
    max_eq_left hV, max_eq_left (mul_nonneg hs' hV), max_eq_right (neg_nonpos.mpr hV),
    max_eq_right (neg_nonpos.mpr (mul_nonneg hs' hV)), max_eq_left (sub_nonneg.mpr hss),
    max_eq_left (sub_nonneg.mpr hsm), max_eq_left (sub_nonneg.mpr hsw),
    max_eq_right (sub_nonpos.mpr hsm), max_eq_right (sub_nonpos.mpr hsw),
    max_eq_right (sub_nonpos.mpr hss)]
  rw [eq, ep]
  rw [ep] at er
  linear_combination V * er

private theorem envelope_dominated (hε₀ : 0 ≤ ε₀) {P Q : Ω ⊕ Ω × Ω → ℝ}
    (hc : (P, Q) ∈ draftPairs Ω ε₀) {s C p q r : ℝ} (hs : 0 ≤ s)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    ∑ i, eventEnvelope s C p q r (P i) (Q i) ≤
      ∑ j, eventEnvelope s C p q r (starP ε₀ j) (starQ ε₀ j) := by
  have h₁ := star_dominates hε₀ hc hs zero_le_one
  have h₂ := star_dominates hε₀ hc zero_le_one zero_le_one
  have h₃ := star_dominates hε₀ hc zero_le_one hs
  simp only [one_mul] at h₁ h₂ h₃
  have hP : ∑ i, P i = 1 := (isFinLaw_of_mem_draftPairs hc).1.2
  simp only [eventEnvelope, sum_add_distrib, ← mul_sum, hP, (isFinLaw_starP hε₀).2]
  exact add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ hp))
    (mul_le_mul_of_nonneg_left h₂ hq)) (mul_le_mul_of_nonneg_left h₃ hr)

private theorem account_events (hε₀ : 0 ≤ ε₀) {P Q : Ω ⊕ Ω × Ω → ℝ}
    (hc : (P, Q) ∈ draftPairs Ω ε₀) {a b : Ω ⊕ Ω × Ω → ℝ} {L U H : ℝ}
    (ha : ∀ i, a i ≤ 1) (hb : ∀ i, 0 ≤ b i)
    (hl : ∀ i, starLevel ε₀ * a i - b i ≤ starLevel ε₀ * L)
    (hu : ∀ i, a i - b i ≤ U) (hh : ∀ i, a i - starLevel ε₀ * b i ≤ H) :
    ∑ i, (P i * a i - Q i * b i) ≤
      draftCost ε₀ + starMass ε₀ * (starLevel ε₀ * L + (Real.exp ε₀ - 1) * U + H) := by
  obtain ⟨hP, hQ⟩ := isFinLaw_of_mem_draftPairs hc
  have hne := nonempty_of_sum_ne_zero (hP.2.trans_ne one_ne_zero)
  let s := starLevel ε₀
  have hs : 1 ≤ s := one_le_starLevel hε₀
  obtain ⟨i, -, hi⟩ := univ.exists_max_image (fun k => a k - s * b k) hne
  obtain ⟨j, -, hj⟩ := univ.exists_max_image (fun k => a k - b k) hne
  obtain ⟨k, -, hk⟩ := univ.exists_max_image (fun k => s * a k - b k) hne
  let C := a i - s * b i
  let B := a j - b j
  let M := s * a k - b k
  have hCB : C ≤ B := (sub_le_sub_left (le_mul_of_one_le_left (hb i) hs) (a i)).trans (hj i (mem_univ i))
  have hmid : (s + 1) * B ≤ M + C := by
    change (s + 1) * (a j - b j) ≤ _
    dsimp [M, C]
    linarith only [hi j (mem_univ j), hk j (mem_univ j)]
  have htop : M ≤ B + s - 1 := by
    dsimp [M, B]
    linarith only [hj k (mem_univ k), mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr (ha k))]
  obtain ⟨p, q, r, hp, hq, hr, ep, eq, er⟩ := envelope_weights hs
    ((sub_le_self _ (hb j)).trans (ha j)) hCB hmid htop
  have hsum := envelope_dominated hε₀ hc (C := C) (zero_le_one.trans hs) hp hq hr
  refine le_trans (sum_le_sum fun l _ => envelope_event hp hq hr ep eq er (hP.1 l) (hQ.1 l)
    (ha l) (hb l) (hi l (mem_univ l)) (hj l (mem_univ l)) (hk l (mem_univ l))) (hsum.trans ?_)
  have hm := (starMass_pos ε₀).le
  have hw := mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hε₀)) hm
  simp only [starP, starQ, Fin.sum_univ_five, Matrix.cons_val, add_assoc]
  refine (envelope_total hs (draftCost_nonneg hε₀) hm hw ep eq er).le.trans ?_
  have hM : M ≤ starLevel ε₀ * L := hl k
  have hB : B ≤ U := hu j
  have hC : C ≤ H := hh i
  linarith only [mul_le_mul_of_nonneg_right hM hm, mul_le_mul_of_nonneg_right hB hw,
    mul_le_mul_of_nonneg_right hC hm]

private theorem account_step (hε₀ : 0 ≤ ε₀) {L U H : ℝ}
    (hl : L ∈ upperBounds (adaptiveValues (draftPairs Ω ε₀) n (ε - Real.log (starLevel ε₀))))
    (hu : U ∈ upperBounds (adaptiveValues (draftPairs Ω ε₀) n ε))
    (hh : H ∈ upperBounds (adaptiveValues (draftPairs Ω ε₀) n (ε + Real.log (starLevel ε₀)))) :
    draftCost ε₀ + starMass ε₀ * (starLevel ε₀ * L + (Real.exp ε₀ - 1) * U + H) ∈
      upperBounds (adaptiveValues (draftPairs Ω ε₀) (n + 1) ε) := by
  classical
  rintro _ ⟨P, Q, hC, S, rfl⟩
  let A := fun i => univ.filter (fun y : Fin n → Ω ⊕ Ω × Ω => (Fin.cons i y : Fin (n + 1) → _) ∈ S)
  let a := fun i => ∑ y ∈ A i, transcriptLaw (fun h => P (i :: h)) n y
  let b := fun i => Real.exp ε * ∑ y ∈ A i, transcriptLaw (fun h => Q (i :: h)) n y
  have hs := zero_lt_one.trans_le (one_le_starLevel hε₀)
  rw [event_sum, event_sum, mul_sum, ← sum_sub_distrib]
  refine le_trans (b := ∑ i, (P [] i * a i - Q [] i * b i)) (le_of_eq (sum_congr rfl ?_)) ?_
  · intro i _
    rw [mul_left_comm (Real.exp ε)]
  apply account_events hε₀ (hC []) (a := a) (b := b)
  · intro i
    exact (isFinLaw_transcriptLaw fun h _ => (isFinLaw_of_mem_draftPairs (hC (i :: h))).1).sum_le_one (A i)
  · intro i
    have hQ : IsFinLaw (transcriptLaw (fun h => Q (i :: h)) n) :=
      isFinLaw_transcriptLaw fun h _ => (isFinLaw_of_mem_draftPairs (hC (i :: h))).2
    exact mul_nonneg (Real.exp_pos ε).le (sum_nonneg fun y _ => hQ.1 y)
  · intro i
    have hi := hl ⟨_, _, fun h => hC (i :: h), A i, rfl⟩
    rw [Real.exp_sub, Real.exp_log hs, div_mul_eq_mul_div] at hi
    have hi' := mul_le_mul_of_nonneg_left hi hs.le
    rw [mul_sub, mul_div_cancel₀ _ hs.ne'] at hi'
    exact hi'
  · exact fun i => hu ⟨_, _, fun h => hC (i :: h), A i, rfl⟩
  · intro i
    have hi := hh ⟨_, _, fun h => hC (i :: h), A i, rfl⟩
    rw [Real.exp_add, Real.exp_log hs, mul_comm (Real.exp ε), mul_assoc] at hi
    exact hi

/-! ### Iteration -/

/-- Upper bound on the excess over `1 - (1 - V)^n` at any real log level for
any finite vocabulary. The account uses the improved bounds from the preceding depth. -/
noncomputable def iterationExcess (ε₀ : ℝ) : ℕ → ℝ → ℝ
  | 0, ε => max (1 - Real.exp ε) 0
  | n + 1, ε =>
    if starLevel ε₀ ^ (n + 1) ≤ Real.exp ε ∨
        3 ≤ n + 1 ∧ Real.exp ε₀ ^ (n + 1 - 2) * crossLevel ε₀ ≤ Real.exp ε then 0
    else if iterationExcess ε₀ n ε = 0 then
      max 0 (iterationExcess ε₀ n (ε - ε₀) / (Real.exp ε₀ + 1) -
        (draftCost ε₀ - Real.tanh (ε₀ / 2)) * (1 - draftCost ε₀) ^ n)
    else
      starMass ε₀ * (starLevel ε₀ * iterationExcess ε₀ n (ε - Real.log (starLevel ε₀)) +
        (Real.exp ε₀ - 1) * iterationExcess ε₀ n ε + iterationExcess ε₀ n (ε + Real.log (starLevel ε₀)))

private theorem excess_nonneg (hε₀ : 0 ≤ ε₀) (n : ℕ) (ε : ℝ) : 0 ≤ iterationExcess ε₀ n ε := by
  induction n generalizing ε with
  | zero => exact le_max_right _ _
  | succ n ih =>
    rw [iterationExcess]
    split_ifs
    · exact le_rfl
    · exact le_max_left _ _
    · exact mul_nonneg (starMass_pos ε₀).le (add_nonneg
        (add_nonneg (mul_nonneg (zero_le_one.trans (one_le_starLevel hε₀)) (ih _))
          (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hε₀)) (ih _))) (ih _))

private theorem account_constant (hε₀ : 0 ≤ ε₀) (hε : starLevel ε₀ ^ n ≤ Real.exp ε) :
    1 - (1 - draftCost ε₀) ^ n ∈ upperBounds (adaptiveValues (draftPairs Ω ε₀) n ε) := by
  have h := starAccount_mem_upperBounds (Ω := Ω) hε₀ n ε
  rwa [starAccount_eq hε₀ hε] at h

private theorem iteration_bound (hε₀ : 0 ≤ ε₀) (n : ℕ) (ε : ℝ) :
    1 - (1 - draftCost ε₀) ^ n + iterationExcess ε₀ n ε ∈
      upperBounds (adaptiveValues (draftPairs Ω ε₀) n ε) := by
  induction n generalizing ε with
  | zero =>
    simpa [finHockeyStick, iterationExcess] using starAccount_mem_upperBounds (Ω := Ω) hε₀ 0 ε
  | succ n ih =>
    rw [iterationExcess]
    split_ifs with h hs
    · rw [add_zero]
      rcases h with h | ⟨hn, h⟩
      · exact account_constant hε₀ h
      · exact many_tokens_le hε₀ hn h
    · have hu := ih ε
      rw [hs, add_zero] at hu
      have hB := sub_le_self (1 : ℝ) (pow_nonneg (sub_pos.mpr (draftCost_lt_one hε₀)).le n)
      have step := many_tokens_step hε₀ hB
        (le_add_of_nonneg_right (excess_nonneg hε₀ n (ε - ε₀))) hu (ih (ε - ε₀))
      intro z hz
      refine (step hz).trans ?_
      rw [pow_succ, ← max_add_add_left, tanh_half]
      apply max_le_max
      · exact le_of_eq (by ring)
      · exact le_of_eq (by field_simp; ring)
    · intro z hz
      refine (account_step hε₀ (ih _) (ih ε) (ih _) hz).trans ?_
      rw [pow_succ]
      apply le_of_eq
      linear_combination (1 - (1 - draftCost ε₀) ^ n) * star_total hε₀

/-- A sufficient log level for any number of tokens. Take the infimum over
nonnegative log levels certified by either closed formula or by the preceding
threshold and the bound on the excess at the lower level. -/
noncomputable def iterationThreshold (ε₀ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => sInf {z : ℝ | 0 ≤ z ∧
      (starLevel ε₀ ^ (n + 1) ≤ Real.exp z ∨
       (3 ≤ n + 1 ∧ Real.exp ε₀ ^ (n + 1 - 2) * crossLevel ε₀ ≤ Real.exp z) ∨
       (iterationThreshold ε₀ n ≤ z ∧ iterationExcess ε₀ n (z - ε₀) ≤
         (draftCost ε₀ - Real.tanh (ε₀ / 2)) * (Real.exp ε₀ + 1) * (1 - draftCost ε₀) ^ n))}

/-- For any `T ≥ 3`, the threshold from iteration is at most both closed log levels. -/
theorem iterationThreshold_le (hε₀ : 0 ≤ ε₀) {T : ℕ} (hT : 3 ≤ T) :
    iterationThreshold ε₀ T ≤ min (T * Real.log (crossLevel ε₀))
      ((T - 2 : ℝ) * ε₀ + Real.log (crossLevel ε₀)) := by
  have hs := (cross_facts hε₀).1
  have hl := Real.log_nonneg hs
  have he := Real.exp_log (zero_lt_one.trans_le hs)
  have ht : 2 ≤ T := by omega
  have ht' : 0 ≤ (T - 2 : ℝ) := sub_nonneg.mpr (by exact_mod_cast ht)
  have hcast : (T - 2 : ℝ) = ((T - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub ht]; norm_num
  cases T with
  | zero => omega
  | succ n =>
    rw [iterationThreshold]
    apply le_min
    · refine csInf_le ⟨0, fun _ hz => hz.1⟩ ⟨by positivity, Or.inl ?_⟩
      rw [Real.exp_nat_mul, he]
      exact le_rfl
    · refine csInf_le ⟨0, fun _ hz => hz.1⟩ ⟨by positivity, Or.inr (Or.inl ⟨hT, ?_⟩)⟩
      rw [Real.exp_add, he, hcast, Real.exp_nat_mul]

private theorem bound_at_inf {A : Set ℝ} (hA : A.Nonempty) (hε : sInf A ≤ ε)
    {R : ℝ} (h : ∀ z ∈ A, R ∈ upperBounds (adaptiveValues (draftPairs Ω ε₀) n z)) :
    R ∈ upperBounds (adaptiveValues (draftPairs Ω ε₀) n ε) := by
  classical
  rintro _ ⟨P, Q, hc, S, rfl⟩
  let a := ∑ y ∈ S, transcriptLaw P n y
  let b := ∑ y ∈ S, transcriptLaw Q n y
  have hb : 0 ≤ b := sum_nonneg fun y _ =>
    transcriptLaw_nonneg (fun i _ => (isFinLaw_of_mem_draftPairs (hc i)).2.1) y
  have he : ∀ z ∈ A, a - Real.exp z * b ≤ R := fun z hz => h z hz ⟨P, Q, hc, S, rfl⟩
  change a - Real.exp ε * b ≤ R
  obtain ⟨z, hz⟩ := hA
  rcases hb.eq_or_lt with hb | hb
  · simpa only [← hb, mul_zero, sub_zero] using he z hz
  rcases le_or_gt a R with ha | ha
  · exact (sub_le_self a (mul_nonneg (Real.exp_pos ε).le hb.le)).trans ha
  have hp := div_pos (sub_pos.mpr ha) hb
  have hg : Real.log ((a - R) / b) ≤ sInf A := by
    refine le_csInf ⟨z, hz⟩ fun t ht => (Real.log_le_iff_le_exp hp).mpr ((div_le_iff₀ hb).mpr ?_)
    linarith [he t ht]
  linarith [(div_le_iff₀ hb).mp ((Real.log_le_iff_le_exp hp).mp (hg.trans hε))]

/-- All finite vocabularies and all token counts, including the endpoint of the iteration. -/
theorem iterated_tokens_le (hε₀ : 0 ≤ ε₀) (hε : iterationThreshold ε₀ n ≤ ε) :
    1 - (1 - draftCost ε₀) ^ n ∈ upperBounds (adaptiveValues (draftPairs Ω ε₀) n ε) := by
  induction n generalizing ε with
  | zero =>
    rw [iterationThreshold] at hε
    exact account_constant hε₀ (by simpa using Real.one_le_exp hε)
  | succ n ih =>
    rw [iterationThreshold] at hε
    have hs := one_le_pow₀ (one_le_starLevel hε₀) (n := n + 1)
    refine bound_at_inf ?_ hε ?_
    · exact ⟨_, Real.log_nonneg hs, Or.inl (Real.exp_log (zero_lt_one.trans_le hs)).ge⟩
    rintro z ⟨-, hz | ⟨hn, hz⟩ | ⟨hz, hd⟩⟩
    · exact account_constant hε₀ hz
    · exact many_tokens_le hε₀ hn hz
    · exact constant_step hε₀ (ih hz) fun _ hx =>
        (iteration_bound hε₀ n (z - ε₀) hx).trans (add_le_add_right hd _)

/-- For at least four vocabulary symbols and any fixed token count, the value is
attained throughout the range from `iterationThreshold`. -/
theorem isGreatest_iterated_tokens (hΩ : 4 ≤ Fintype.card Ω) (hε₀ : 0 ≤ ε₀)
    (hε : iterationThreshold ε₀ n ≤ ε) :
    IsGreatest (adaptiveValues (draftPairs Ω ε₀) n ε) (1 - (1 - draftCost ε₀) ^ n) :=
  attained_of_bound hΩ hε₀ (iterated_tokens_le hε₀ hε)

end DPLean.SpecDecoding.ManyTokens
