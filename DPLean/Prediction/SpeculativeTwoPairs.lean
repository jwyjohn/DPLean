import DPLean.Prediction.SpeculativeDecoding

/-!
# Speculative decoding with visible rejected drafts: two extremal pairs, and the exact value for two tokens

## The setting

This file continues `DPLean.Prediction.SpeculativeDecoding`. The observer sees the output token, the accept bit and the rejected draft token
(view B, `draftView`). The target laws `p, p'` of neighbouring data satisfy `p x ≤ e^ε₀ p' x` and `p' x ≤ e^ε₀ p x` for each token `x`
(`RatioAdj`; both can be `0`). The draft law `q` is public: it is the same for both data sets.
An *admissible pair* is `(P, Q) = (draftView p q, draftView p' q)`. Write `H[u] = ∑ (P - u Q)₊` (`finHockeyStick`), `E = e^ε₀`,
`t = tanh (ε₀ / 2)`, `r = √(1 - e^(-ε₀))`, `V = draftCost ε₀ = 2 t / (1 + r)` and `W(u) = t + (1 - u / E) / (E + 1)`.

For one token and at least four tokens in the vocabulary, the library has the largest value of `H[u]` for each level `u ≥ 1` alone:
`max(V, W(u))` (`isGreatest_draftView_all`). The library uses two examples, one for `V` and one for `W(u)`.
This file asks what one pair can do at *several levels together*. This question decides the value for two tokens.

## Results

One token:

1. `draftView_two_levels` (each finite vocabulary, `ε₀ ≥ 0`): `H[1] + (r² + 2 r) H[E] ≤ 2 t (1 + r)`. The same as a trade-off:
   `draftView_tradeoff`.
2. Equality holds for two examples: `exists_equality_four` (at least 4 tokens, `H[1] = H[E] = V`) and `exists_equality_three` (at least
   3 tokens, `H[1] = 1 - e^(-ε₀)`, `H[E] = t`).
3. `draftView_mixture` (each finite vocabulary, `ε₀ ≥ 0`): for each admissible pair there is one `θ ∈ [0, 1]` with
   `H[u] ≤ (1 - θ) V + θ max(W(u), t)` for all `u ≥ 1` together.
4. `level_exp_le_tanh`, `curve_le_of_level_one` (each finite vocabulary, `ε₀ ≥ 0`): if `H[1] = 1 - e^(-ε₀)`, the largest value at `ε = 0`, then
   `H[E] ≤ t`, and `H[e^ε] ≤ max(W(e^ε), t)` for each `ε ≥ 0`. So no single admissible pair attains the one-token curve at `ε = 0` and at an
   `ε` with `e^ε > crossLevel ε₀` (`no_common_pair`, `not_exists_common_pair`; `ε₀ > 0`). `draftView_tradeoff` gives the same for
   sequences of pairs: if `H[1]` tends to `1 - e^(-ε₀)`, the upper limit of `H[E]` is at most `t` (this sentence is not a separate theorem).

Exactly two adaptive tokens (after each first outcome there is a new pair and a new public draft law):

5. `two_tokens_le` (each finite vocabulary, `ε₀ ≥ 0`, `e^ε ≥ crossLevel ε₀`): each value `P(S) - e^ε Q(S)` is at most
   `max(1 - (1 - V)², t + (G(e^(ε - ε₀)) + V) / (E + 1))`, where `G = tokenCurve ε₀` is the one-token curve.
6. `isGreatest_two_tokens` (at least 4 tokens, the same range): this number is attained, so it is the exact value.
7. `exists_two_tokens_ge` (at least 4 tokens, each real `ε`): this number is a lower bound, also outside of the range of item 6.

`crossLevel ε₀ = E (1 + 2 r) / (1 + r)²` is the level at which `V` and `W` cross. It is in `[1, E]` (`cross_facts`), so item 6 contains all
`ε ≥ ε₀`. The theorem `isGreatest_draftView_adaptive` of the library needs `ε ≥ 2 ε₀` for two tokens.

## Proof of item 1

Let `A = (q - p)₊`, `A' = (q - p')₊`, `B = (p - q)₊`, `B' = (p' - q)₊`, `Z = ∑ A = ∑ B`, `Z' = ∑ A' = ∑ B'`, `a = ∑ (A - A')₊`,
`a' = ∑ (A' - A)₊`, `b(l) = ∑ (B - l B')₊`.

* The accepted part of `H[1]` is `a'`, and the accepted part of `H[E]` is `0`. If `Z > 0`, `l ≥ 0` and `l Z' ≤ u Z`, the rejected part of
  `H[u]` is at most `a + b(l) (1 - a / Z)` (`rejectPart_le`).
* `a' + b(1) ≤ t`, `a ≤ t`, and `a + b(E) + E a' ≤ (E - 1) (1 - Z)` (`budget`).
* `Z = 0`: then `H[E] = 0`, and `H[1] ≤ 1 - e^(-ε₀)`. `Z < Z'`: use `l = Z / Z'` and the convexity of `b`; then `H[E] ≤ t` (`scalar_three`).
* `Z ≥ E Z'`, or `Z' ≤ Z ≤ E Z'` with `t - a' ≤ (E - 1) (1 - Z) - a - E a'`: one number `b` is sufficient for both levels (`scalar_one`).
* `Z' ≤ Z ≤ E Z'` with the opposite inequality: after a change of variables the claim is that a quadratic polynomial `Q(η, δ, α)` is nonnegative
  on a polytope (`quad_nonneg`). It is concave in `α`, so the two ends of the interval of `α` are sufficient (`concave_ends`). The end
  `α = 0` (`quad_zero`) has a case `r + r² ≥ 1`. There the discriminant is compared with `0`, again by concavity.

## Limits

* All statements are about ONE token (items 1 to 4) or about exactly TWO adaptive tokens (items 5 to 7), with one draft token for each step.
* **Open:** the exact value for two tokens and `1 ≤ e^ε < crossLevel ε₀`. Item 7 gives a lower bound, and
  `SpecAccount.starAccount_mem_upperBounds` gives an upper bound. Numerical, not in Lean: for `ε₀ = 1` and `ε = 0` the value is between
  `0.8215` and `0.8415`.
* Levels below `1`: for one token the file has the curve (`tokenCurve_swap`), the upper bound for `u ≥ 0` (`token_step`) and an example that
  attains it for `u > 0` and at least four tokens (`exists_attain`). For two tokens the lower bound of item 7 holds for each real `ε`. The exact
  value (item 6) is only for `e^ε ≥ crossLevel ε₀`. The relation is symmetric, so for each `ε ≥ 0` the largest two-token value at `-ε` is
  `1 - e^(-ε)` plus `e^(-ε)` times the largest value at `ε` (hand argument, not in Lean).
* The range of `ε` in items 5 and 6 comes from the proof: the levels `e^ε / crossLevel ε₀`, `e^ε` and `e^ε crossLevel ε₀` must be at least `1`.
* The modelling choices are those of `DPLean.Prediction.SpeculativeDecoding`: a public draft model, exact real arithmetic, no blocks of drafts.

## Earlier work

* The algorithm is KNOWN (arXiv 2211.17192v2, arXiv 2302.01318v1). Side channels of speculative decoding are KNOWN (arXiv 2411.01076).
* The composition of dominating pairs for adaptive steps is KNOWN (arXiv 2106.08567, Theorem 10).
* Bounds for the privacy cost of the visible run time of a rejection sampler are KNOWN (arXiv 2108.00965v2, Theorem 10; Corollary 11 adds
  the sampled answer). There the observer sees the number of iterations, not the rejected proposals.
* That no single pair of data sets attains the privacy curve at all levels is PARTLY KNOWN, for other mechanisms: arXiv 2106.08567v3,
  Appendix A, Example 16 (distance to instability), and arXiv 2405.20769v1, Section 5, Proposition 11 (composition of a mechanism with
  subsampling without replacement).
* The inequality of item 1, the mixture of item 3 and the two-token formula for this class: we did not find them in the sources that we
  examined (29 December 2026).
-/

open Finset

namespace DPLean

namespace SpecDecoding

namespace TwoPairs

/-! ### Scalar lemma I: one number for both levels -/

/-- **Scalar lemma I.** One number `b` for both levels. -/
private theorem scalar_one {r E t a a' b Z : ℝ} (hr : 0 < r) (hr1 : r < 1) (hE : E * (1 - r ^ 2) = 1) (hE1 : 1 < E)
    (ht : t * (2 - r ^ 2) = r ^ 2) (ha : 0 ≤ a) (hat : a ≤ t) (ha' : 0 ≤ a') (hb : 0 ≤ b) (hbt : b ≤ t - a')
    (hs : a + b + E * a' ≤ (E - 1) * (1 - Z)) (haZ : a ≤ Z) (hbZ : b ≤ Z) (hZ : 0 < Z) :
    a' * Z + (1 + r) ^ 2 * (a * Z + b * Z - a * b) ≤ ((1 + r) ^ 2 * t + t * (1 - r ^ 2)) * Z := by
  have hE0 : 0 < E := by linarith
  have hc : E - 1 = E * r ^ 2 := by linear_combination hE
  have hct : (E - 1) * (1 - t) = 2 * t := by rw [hc]; linear_combination (-E) * ht + 2 * t * hE
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith
  have hκ : 0 < (1 + r) ^ 2 := by positivity
  have hZZ : a * Z + b * Z - a * b ≤ Z * Z := by nlinarith [mul_nonneg (sub_nonneg.2 haZ) (sub_nonneg.2 hbZ)]
  have ht0 : 0 < t := by
    have : 0 < t * (2 - r ^ 2) := by rw [ht]; positivity
    exact (pos_iff_pos_of_mul_pos this).2 (by linarith)
  have hκ1 : 0 ≤ r ^ 2 + 2 * r := by positivity
  have hq := mul_nonneg ht0.le hr2.le
  have done : a * Z + b * Z - a * b ≤ t * Z → a' ≤ t * (1 - r ^ 2) →
      a' * Z + (1 + r) ^ 2 * (a * Z + b * Z - a * b) ≤ ((1 + r) ^ 2 * t + t * (1 - r ^ 2)) * Z := fun h h' => by
    have a1 := mul_le_mul_of_nonneg_left h hκ.le
    have a2 := mul_le_mul_of_nonneg_right h' hZ.le
    linarith
  rcases le_total (t * (1 - r ^ 2)) a' with h | h
  · -- large `a'`
    have h1 : E * (a * Z + b * Z - a * b) ≤ E * ((r ^ 2 - a') * Z) := by
      have a1 := mul_le_mul_of_nonneg_left hZZ (by linarith : 0 ≤ E - 1)
      have a2 := mul_le_mul_of_nonneg_right hs hZ.le
      have a3 := mul_nonneg ha hb
      have a4 : E * ((r ^ 2 - a') * Z) = (E - 1) * Z - E * a' * Z := by rw [hc]; ring
      rw [a4]
      linarith
    have h2 := le_of_mul_le_mul_left h1 hE0
    have h3 := mul_le_mul_of_nonneg_left h2 hκ.le
    have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hκ1) hZ.le
    have h5 : ((1 + r) ^ 2 * t + t * (1 - r ^ 2)) * Z = (1 + r) ^ 2 * (r ^ 2 * Z) - (r ^ 2 + 2 * r) * (t * (1 - r ^ 2)) * Z := by
      linear_combination ((1 + r) ^ 2 * Z) * ht
    rw [h5]
    linarith
  · rcases le_total Z t with hZt | hZt
    · exact done (hZZ.trans (mul_le_mul_of_nonneg_right hZt hZ.le)) h
    rcases le_total (a + b) t with hst | hst
    · refine done ?_ h
      have a1 := mul_le_mul_of_nonneg_right hst hZ.le
      have a3 := mul_nonneg ha hb
      linarith
    · -- the quadratic case
      have hbt' : b ≤ t := by linarith
      have h1 : a * Z + b * Z - a * b ≤ t * Z + (a + b - t) * (Z - t) := by
        nlinarith [mul_nonneg (sub_nonneg.2 hat) (sub_nonneg.2 hbt')]
      have hw := sub_nonneg.2 hZt
      have hτ : 0 ≤ t - E * a' := by
        have : t - E * a' = E * (t * (1 - r ^ 2) - a') := by linear_combination (-t) * hE
        rw [this]
        exact mul_nonneg hE0.le (sub_nonneg.2 h)
      have hσ : a + b - t ≤ (t - E * a') - (E - 1) * (Z - t) := by linarith
      have hEa := mul_nonneg hE0.le ha'
      have h2 : (1 + r) ^ 2 * (((t - E * a') - (E - 1) * (Z - t)) * (Z - t)) ≤ (t - E * a') * (1 - r ^ 2) * Z := by
        obtain ⟨τ, hτd⟩ : ∃ τ, τ = t - E * a' := ⟨_, rfl⟩
        have hτt : 0 ≤ t - τ := by rw [hτd]; linarith
        rw [← hτd] at hτ ⊢
        have e : (1 - r) * (τ * (1 - r ^ 2) * Z - (1 + r) ^ 2 * ((τ - (E - 1) * (Z - t)) * (Z - t))) =
            (1 + r) * ((r * (Z - t) - (1 - r) * τ) ^ 2 + (1 - r) ^ 2 * (τ * (t - τ))) := by
          rw [hc]
          linear_combination ((1 + r) * r ^ 2 * (Z - t) ^ 2) * hE
        have h0 : 0 < 1 - r := by linarith
        have : 0 ≤ (1 - r) * (τ * (1 - r ^ 2) * Z - (1 + r) ^ 2 * ((τ - (E - 1) * (Z - t)) * (Z - t))) := by
          rw [e]; positivity
        linarith [nonneg_of_mul_nonneg_right this h0]
      have h3 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_right (mul_le_mul_of_nonneg_right hσ hw) _)) hκ.le
      have h4 : (t - E * a') * (1 - r ^ 2) = t * (1 - r ^ 2) - a' := by linear_combination (-a') * hE
      rw [h4] at h2
      linarith

/-- **Case III**, `Z < Z'`. -/
private theorem scalar_three {t a a' b b₁ l Z Z' : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hbt : b₁ ≤ t - a') (hb₁ : 0 ≤ b₁) (haZ : a ≤ Z)
    (hZ : 0 ≤ Z) (hZZ : Z' = Z + a' - a) (hl1 : l ≤ 1) (hl : l * Z' = Z)
    (hb : b ≤ l * b₁ + (1 - l) * Z) : a * Z + b * (Z - a) ≤ t * Z := by
  have h1 := sub_nonneg.2 haZ
  have h2 := mul_le_mul_of_nonneg_right hb h1
  have h3 : (1 - l) * (Z - a) ≤ a' - a := by
    have : (1 - l) * (Z - a) ≤ (1 - l) * Z' := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have h4 := mul_le_mul_of_nonneg_right h3 hZ
  have h5 : l * b₁ * (Z - a) ≤ (t - a') * Z := by
    have : l * (Z - a) ≤ 1 * Z := mul_le_mul hl1 (by linarith) h1 zero_le_one
    calc l * b₁ * (Z - a) = b₁ * (l * (Z - a)) := by ring
      _ ≤ b₁ * (1 * Z) := mul_le_mul_of_nonneg_left this hb₁
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right hbt hZ
  nlinarith

/-! ### Scalar lemma II: a quadratic polynomial on a polytope

In this part `E (1 - r²) = 1`, so `1 / E = 1 - r²`. The names of the lemmas `quad_*` say which end of the interval of `α` they treat. -/

/-- The polynomial `Q(η, δ, α)` of the last case. -/
private noncomputable def quad (r E η δ α : ℝ) : ℝ :=
  (E - 1 + η - (E - 1) * α + δ) * (1 - r ^ 2 + (1 + r) ^ 2 * η - α) -
    (E * η - (E - 1) * α + δ) * ((1 + r) ^ 2 * (1 - α) - (r ^ 2 + 2 * r) * δ)

/-- The end `α = 1 - δ`. -/
private theorem quad_upper_one {r E η δ : ℝ} (hr : 0 < r) (hE : E * (1 - r ^ 2) = 1) (hE1 : 1 < E) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hX : 0 ≤ E * η - (E - 1) * (1 - δ) + δ) : 0 ≤ quad r E η δ (1 - δ) := by
  have h1 : r ^ 2 ≤ η + δ := by
    have : E * η - (E - 1) * (1 - δ) + δ = E * (η + δ - r ^ 2) := by linear_combination -hE
    rw [this] at hX
    have := nonneg_of_mul_nonneg_right hX (by linarith)
    linarith
  have e : quad r E η δ (1 - δ) = η * (η + δ - r ^ 2 + (r ^ 2 + 2 * r) * η + E * (r ^ 2 + 2 * r) * δ) := by
    unfold quad; linear_combination δ * hE
  rw [e]
  have : 0 ≤ η + δ - r ^ 2 := by linarith
  positivity

/-- The end `α = 1 - η`. -/
private theorem quad_upper_two {r E η δ : ℝ} (hr : 0 < r) (hE : E * (1 - r ^ 2) = 1) (hE1 : 1 < E) (hη1 : η ≤ 1) (hδ : 0 ≤ δ) (hδη : δ ≤ η)
    (hX : 0 ≤ E * η - (E - 1) * (1 - η) + δ) : 0 ≤ quad r E η δ (1 - η) := by
  have hη : 0 ≤ η := hδ.trans hδη
  have e : quad r E η δ (1 - η) = (E - 1) * (r ^ 2 + 2 * r) * (η * (1 - η)) + (η * η + δ * (η - r ^ 2)) +
      (r ^ 2 + 2 * r) * δ * (E * η - (E - 1) * (1 - η) + δ) := by
    unfold quad; linear_combination η * hE
  rw [e]
  have h1 : 0 ≤ η * η + δ * (η - r ^ 2) := by
    rcases le_total (r ^ 2) η with h | h
    · have := mul_nonneg hδ (sub_nonneg.2 h); positivity
    · have h2 : E * r ^ 2 ≤ E * (2 * η) := by nlinarith
      have h3 : r ^ 2 ≤ 2 * η := le_of_mul_le_mul_left h2 (by linarith)
      nlinarith [mul_nonneg (sub_nonneg.2 hδη) (sub_nonneg.2 h)]
  have h2 := mul_nonneg hη (sub_nonneg.2 hη1)
  have h3 : 0 ≤ E - 1 := by linarith
  positivity

/-- The end of `α` at which the factor `E η - (E - 1) α + δ` is `0`. -/
private theorem quad_upper_three {r E η δ α : ℝ} (hr : 0 < r) (hE : E * (1 - r ^ 2) = 1) (hE1 : 1 < E) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hα : α ≤ 1 - δ) (hX : E * η - (E - 1) * α + δ = 0) : 0 ≤ quad r E η δ α := by
  have e : quad r E η δ α = (E - 1) * (1 - η) * (1 - r ^ 2 + (1 + r) ^ 2 * η - α) := by
    unfold quad; rw [hX]; linear_combination (1 - r ^ 2 + (1 + r) ^ 2 * η - α) * hX
  rw [e]
  have h1 : E * α ≤ E * (1 - r ^ 2 + η) := by nlinarith
  have h2 : α ≤ 1 - r ^ 2 + η := le_of_mul_le_mul_left h1 (by linarith)
  have h3 : 0 ≤ (r ^ 2 + 2 * r) * η := by positivity
  exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by nlinarith)

private theorem cost_sq {r E : ℝ} (hE : E * (1 - r ^ 2) = 1) : E - (r ^ 2 + 2 * r) = E * (1 - r - r ^ 2) ^ 2 := by
  linear_combination (r ^ 2 + 2 * r) * hE

/-- The end `α = 1 - δ - (1 + E) η`. -/
private theorem quad_lower {r E η δ : ℝ} (hr : 0 < r) (hE : E * (1 - r ^ 2) = 1) (hE1 : 1 < E) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (h : 0 ≤ 1 - δ - (1 + E) * η) : 0 ≤ quad r E η δ (1 - δ - (1 + E) * η) := by
  have hE' : E = 1 / (1 - r ^ 2) := eq_one_div_of_mul_eq_one_left hE
  have h0 : 1 - r ^ 2 ≠ 0 := right_ne_zero_of_mul (hE.trans_ne one_ne_zero)
  have hK : 0 ≤ E - (r ^ 2 + 2 * r) := by rw [cost_sq hE]; have : 0 < E := by linarith
                                          positivity
  have e : quad r E η δ (1 - δ - (1 + E) * η) = η * ((1 - δ - (1 + E) * η) * ((E - 1) * ((1 + r) ^ 2 + E * (r ^ 2 + 2 * r))) +
      δ * (E - (r ^ 2 + 2 * r)) + η * (E * (E - (r ^ 2 + 2 * r)))) := by
    unfold quad; rw [hE']; field_simp; ring
  rw [e]
  have h3 : 0 < E - 1 := by linarith
  positivity

/-- A concave quadratic polynomial that is nonnegative at two points is nonnegative between them. -/
private theorem concave_ends {A B C l u x : ℝ} (hC : 0 ≤ C) (hl : 0 ≤ A + B * l - C * l ^ 2) (hu : 0 ≤ A + B * u - C * u ^ 2)
    (h1 : l ≤ x) (h2 : x ≤ u) : 0 ≤ A + B * x - C * x ^ 2 := by
  rcases (h1.trans h2).eq_or_lt with h | h
  · have : x = l := le_antisymm (h ▸ h2) h1
    rwa [this]
  · have e : (u - l) * (A + B * x - C * x ^ 2) = (u - x) * (A + B * l - C * l ^ 2) + (x - l) * (A + B * u - C * u ^ 2) +
        C * ((u - l) * ((x - l) * (u - x))) := by ring
    have a1 := sub_nonneg.2 h1
    have a2 := sub_nonneg.2 h2
    have a3 := sub_pos.2 h
    refine nonneg_of_mul_nonneg_right (a := u - l) ?_ a3
    rw [e]
    positivity

/-- The end `α = 0`. -/
private theorem quad_zero {r E η δ : ℝ} (hr : 0 < r) (hr1 : r < 1) (hE : E * (1 - r ^ 2) = 1) (hE1 : 1 < E) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hδ : 0 ≤ δ) (h : 1 - δ - (1 + E) * η ≤ 0) : 0 ≤ quad r E η δ 0 := by
  have hE' : E = 1 / (1 - r ^ 2) := eq_one_div_of_mul_eq_one_left hE
  have h0 : 1 - r ^ 2 ≠ 0 := right_ne_zero_of_mul (hE.trans_ne one_ne_zero)
  have hE0 : 0 < E := by linarith
  have e : quad r E η δ 0 = ((1 + r) * η - r) ^ 2 + δ * (η - r ^ 2 + (r ^ 2 + 2 * r) * (δ - (1 - (1 + E) * η))) := by
    unfold quad; linear_combination hE
  have hKp : 0 < r ^ 2 + 2 * r := by positivity
  have hb : 0 ≤ δ - (1 - (1 + E) * η) := by linarith
  -- the value at `δ₀ = 1 - (1 + E) η`, and the increase from `δ₀`
  have e0 : quad r E η δ 0 = E * (1 - r - r ^ 2) ^ 2 * (η * (1 - η)) + (δ - (1 - (1 + E) * η)) *
      ((r ^ 2 + 2 * r) * (δ - (1 - (1 + E) * η)) +
        (2 * (r ^ 2 + 2 * r) * (1 - (1 + E) * η) - (2 * r * (1 + r) - (1 + (r ^ 2 + 2 * r) * (1 + E)) * η))) := by
    unfold quad; rw [hE']; field_simp; ring
  have hη' := mul_nonneg hη (sub_nonneg.2 hη1)
  have small : ((r ^ 2 + 2 * r) * (1 + E) - 1) * η ≤ 2 * r → 0 ≤ quad r E η δ 0 := fun hs => by
    rw [e0]
    have : 0 ≤ 2 * (r ^ 2 + 2 * r) * (1 - (1 + E) * η) - (2 * r * (1 + r) - (1 + (r ^ 2 + 2 * r) * (1 + E)) * η) := by
      nlinarith
    positivity
  rcases le_total (r + r ^ 2) 1 with hg | hg
  · have hg' : r ^ 2 * (1 + E) ≤ 1 := by
      have : E * (1 - r ^ 2 * (1 + E)) = E * (E * ((1 - r - r ^ 2) * (1 + r - r ^ 2))) := by
        rw [hE']; field_simp; ring
      have h2 : 0 ≤ E * ((1 - r - r ^ 2) * (1 + r - r ^ 2)) :=
        mul_nonneg hE0.le (mul_nonneg (by linarith) (by nlinarith))
      have := mul_left_cancel₀ hE0.ne' this
      linarith
    rcases le_total ((1 + E) * η) 1 with h1 | h1
    · refine small ?_
      have : (1 + E) * (((r ^ 2 + 2 * r) * (1 + E) - 1) * η) ≤ (1 + E) * (2 * r) := by
        have a1 : (r ^ 2 + 2 * r) * (1 + E) - 1 ≤ 2 * r * (1 + E) := by linarith
        have a2 := mul_le_mul_of_nonneg_right a1 (by positivity : 0 ≤ (1 + E) * η)
        have a3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * r * (1 + E))
        linarith
      exact le_of_mul_le_mul_left this (by linarith)
    · have : r ^ 2 ≤ η := le_of_mul_le_mul_left (by linarith : (1 + E) * r ^ 2 ≤ (1 + E) * η) (by linarith)
      have : 0 ≤ η - r ^ 2 := by linarith
      rw [e]
      positivity
  · -- `K (E - 1) ≥ 1`
    have hKc : 1 ≤ (r ^ 2 + 2 * r) * (E - 1) := by
      have : (r ^ 2 + 2 * r) * (E - 1) - 1 = E * ((r + r ^ 2) ^ 2 - 1) := by
        linear_combination (r ^ 2 + 2 * r + 1) * hE
      have h2 : 0 ≤ E * ((r + r ^ 2) ^ 2 - 1) := mul_nonneg hE0.le (by nlinarith)
      linarith
    by_cases hs : ((r ^ 2 + 2 * r) * (1 + E) - 1) * η ≤ 2 * r
    · exact small hs
    push Not at hs
    by_cases hM : 2 * r * (1 + r) ≤ (1 + (r ^ 2 + 2 * r) * (1 + E)) * η
    · have : quad r E η δ 0 = ((1 + r) * η - r) ^ 2 + (r ^ 2 + 2 * r) * δ ^ 2 +
          δ * ((1 + (r ^ 2 + 2 * r) * (1 + E)) * η - 2 * r * (1 + r)) := by rw [e]; ring
      rw [this]
      have := sub_nonneg.2 hM
      positivity
    push Not at hM
    -- the discriminant is a concave function of `η`, and it has the right sign at the two ends
    have key : (2 * r * (1 + r) - (1 + (r ^ 2 + 2 * r) * (1 + E)) * η) ^ 2 ≤ 4 * (r ^ 2 + 2 * r) * (r - (1 + r) * η) ^ 2 := by
      obtain ⟨N, hN⟩ : ∃ N, N = 1 + (r ^ 2 + 2 * r) * (1 + E) := ⟨_, rfl⟩
      have hN1 : 2 * (1 + r) ^ 2 ≤ N := by rw [hN]; linarith
      have hN2 : 2 * r < N - 2 := by nlinarith
      have hN0 : 0 < N - 2 := by linarith
      have hN3 : 0 < N := by linarith
      rw [← hN] at hM ⊢
      have hs' : 2 * r < (N - 2) * η := by rw [hN]; linarith
      have hy : (N - 2) * (2 * r / (N - 2)) = 2 * r := by field_simp
      have hy1 : 2 * r / (N - 2) ≤ 1 := by rw [div_le_one hN0]; exact hN2.le
      have hy0 : 0 ≤ 2 * r / (N - 2) := by positivity
      have hz : N * (2 * r * (1 + r) / N) = 2 * r * (1 + r) := by field_simp
      have hC : 0 ≤ N ^ 2 - 4 * (r ^ 2 + 2 * r) * (1 + r) ^ 2 := by
        have a1 := mul_self_le_mul_self (by positivity) hN1
        have a2 : 0 ≤ 4 * (1 + r) ^ 2 := by positivity
        nlinarith
      have := concave_ends (A := 4 * (r ^ 2 + 2 * r) * r ^ 2 - (2 * r * (1 + r)) ^ 2)
        (B := 4 * r * (1 + r) * N - 8 * (r ^ 2 + 2 * r) * r * (1 + r)) (l := 2 * r / (N - 2)) (u := 2 * r * (1 + r) / N) (x := η) hC
        ?_ ?_ ?_ ?_
      · linarith
      · generalize 2 * r / (N - 2) = y at hy hy1 hy0
        have a1 : 4 * (r ^ 2 + 2 * r) * r ^ 2 - (2 * r * (1 + r)) ^ 2 +
            (4 * r * (1 + r) * N - 8 * (r ^ 2 + 2 * r) * r * (1 + r)) * y -
            (N ^ 2 - 4 * (r ^ 2 + 2 * r) * (1 + r) ^ 2) * y ^ 2 =
            4 * (r ^ 2 + 2 * r) * (E * (1 - r - r ^ 2) ^ 2 * (y * (1 - y))) - (2 * r - (N - 2) * y) ^ 2 := by
          rw [hN, hE']; field_simp; ring
        rw [a1, hy, sub_self]
        have := mul_nonneg hy0 (sub_nonneg.2 hy1)
        have : 0 ≤ 4 * (r ^ 2 + 2 * r) * (E * (1 - r - r ^ 2) ^ 2 * (y * (1 - y))) := by positivity
        simpa using this
      · generalize 2 * r * (1 + r) / N = y at hz
        have a1 : 4 * (r ^ 2 + 2 * r) * r ^ 2 - (2 * r * (1 + r)) ^ 2 +
            (4 * r * (1 + r) * N - 8 * (r ^ 2 + 2 * r) * r * (1 + r)) * y -
            (N ^ 2 - 4 * (r ^ 2 + 2 * r) * (1 + r) ^ 2) * y ^ 2 =
            4 * (r ^ 2 + 2 * r) * (r - (1 + r) * y) ^ 2 - (2 * r * (1 + r) - N * y) ^ 2 := by ring
        rw [a1, hz, sub_self]
        have : 0 ≤ 4 * (r ^ 2 + 2 * r) * (r - (1 + r) * y) ^ 2 := by positivity
        simpa using this
      · rw [div_le_iff₀ hN0]; linarith
      · rw [le_div_iff₀ hN3]; linarith
    have : 4 * (r ^ 2 + 2 * r) * quad r E η δ 0 =
        (2 * (r ^ 2 + 2 * r) * δ - (2 * r * (1 + r) - (1 + (r ^ 2 + 2 * r) * (1 + E)) * η)) ^ 2 +
        (4 * (r ^ 2 + 2 * r) * (r - (1 + r) * η) ^ 2 - (2 * r * (1 + r) - (1 + (r ^ 2 + 2 * r) * (1 + E)) * η) ^ 2) := by
      rw [e]; ring
    have h4 : 0 ≤ 4 * (r ^ 2 + 2 * r) * quad r E η δ 0 := by
      rw [this]; exact add_nonneg (sq_nonneg _) (sub_nonneg.2 key)
    exact nonneg_of_mul_nonneg_right h4 (by positivity)

/-- The polynomial is nonnegative on the polytope. -/
private theorem quad_nonneg {r E η δ α : ℝ} (hr : 0 < r) (hr1 : r < 1) (hE : E * (1 - r ^ 2) = 1) (hE1 : 1 < E) (hη : 0 ≤ η)
    (hδ : 0 ≤ δ) (hα : 0 ≤ α) (h1 : α ≤ 1 - η) (h2 : α ≤ 1 - δ) (hX : 0 ≤ E * η - (E - 1) * α + δ)
    (h3 : 1 ≤ δ + (1 + E) * η + α) : 0 ≤ quad r E η δ α := by
  have hc : 0 < E - 1 := by linarith
  have hquad : ∀ x, quad r E η δ x = quad r E η δ 0 + (quad r E η δ 1 - quad r E η δ 0 + (E - 1) * (r ^ 2 + 2 * r)) * x -
      (E - 1) * (r ^ 2 + 2 * r) * x ^ 2 := fun x => by unfold quad; ring
  -- the lower end
  obtain ⟨l, hl, hl'⟩ : ∃ l, l ≤ α ∧ 0 ≤ quad r E η δ l := by
    rcases le_total 0 (1 - δ - (1 + E) * η) with h | h
    · exact ⟨_, by linarith, quad_lower hr hE hE1 hη hδ h⟩
    · exact ⟨0, hα, quad_zero hr hr1 hE hE1 hη (by linarith) hδ h⟩
  -- the upper end
  obtain ⟨u, hu, hu'⟩ : ∃ u, α ≤ u ∧ 0 ≤ quad r E η δ u := by
    have hz : E * η - (E - 1) * ((E * η + δ) / (E - 1)) + δ = 0 := by field_simp; ring
    have hle : α ≤ (E * η + δ) / (E - 1) := by rw [le_div_iff₀ hc]; linarith
    rcases le_total η δ with h | h
    · rcases le_total 0 (E * η - (E - 1) * (1 - δ) + δ) with h' | h'
      · exact ⟨_, h2, quad_upper_one hr hE hE1 hη hδ h'⟩
      · exact ⟨_, hle, quad_upper_three hr hE hE1 hη (by linarith) (by rw [div_le_iff₀ hc]; linarith) hz⟩
    · rcases le_total 0 (E * η - (E - 1) * (1 - η) + δ) with h' | h'
      · exact ⟨_, h1, quad_upper_two hr hE hE1 (by linarith) hδ h h'⟩
      · exact ⟨_, hle, quad_upper_three hr hE hE1 hη (by linarith) (by rw [div_le_iff₀ hc]; nlinarith) hz⟩
  rw [hquad] at hl' hu' ⊢
  exact concave_ends (by positivity) hl' hu' hl hu
/-- The polynomial inequality in the original variables. -/
private theorem scalar_two {r E t a a' D Z : ℝ} (hr : 0 < r) (hr1 : r < 1) (hE : E * (1 - r ^ 2) = 1) (hE1 : 1 < E)
    (ht : t * (2 - r ^ 2) = r ^ 2) (hat : a ≤ t) (ha' : 0 ≤ a')
    (hD : D = t - a' - ((E - 1) * (1 - Z) - a - E * a')) (hD0 : 0 ≤ D) (hDt : D ≤ t - a') (haZ : a ≤ Z) (haa : a' ≤ a)
    (hZE : Z ≤ E * (Z + a' - a)) :
    a' * Z + (1 + r) ^ 2 * (a * Z + (t - a') * (Z - a)) - (r ^ 2 + 2 * r) * (D * (Z - a)) ≤
      ((1 + r) ^ 2 * t + t * (1 - r ^ 2)) * Z := by
  have hc : E - 1 = E * r ^ 2 := by linear_combination hE
  have hc0 : 0 < E - 1 := by linarith
  have hct : (E - 1) * (1 - t) = 2 * t := by rw [hc]; linear_combination (-E) * ht + 2 * t * hE
  have ht0 : 0 < t := by
    have : 0 < t * (2 - r ^ 2) := by rw [ht]; positivity
    exact (pos_iff_pos_of_mul_pos this).2 (by nlinarith)
  obtain ⟨η, hη⟩ : ∃ η, t * η = t - a := ⟨(t - a) / t, by field_simp⟩
  obtain ⟨α, hα⟩ : ∃ α, t * α = a' := ⟨a' / t, by field_simp⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, t * δ = D := ⟨D / t, by field_simp⟩
  have hX : t * (E * η - (E - 1) * α + δ) = (E - 1) * (Z - a) := by
    linear_combination E * hη - (E - 1) * hα + hδ + hD - hct
  have hζ : t * (E - 1 + η - (E - 1) * α + δ) = (E - 1) * Z := by
    linear_combination hη - (E - 1) * hα + hδ + hD - hct
  have pos : ∀ {x : ℝ}, 0 ≤ t * x → 0 ≤ x := fun h => nonneg_of_mul_nonneg_right h ht0
  have hQ : 0 ≤ quad r E η δ α := by
    refine quad_nonneg hr hr1 hE hE1 (pos (by rw [hη]; linarith)) (pos (by rw [hδ]; exact hD0)) (pos (by rw [hα]; exact ha'))
      (sub_nonneg.1 (pos ?_)) (sub_nonneg.1 (pos ?_)) (pos ?_) (sub_nonneg.1 (pos ?_))
    · linarith
    · linarith
    · rw [hX]; exact mul_nonneg hc0.le (by linarith)
    · have : t * (δ + (1 + E) * η + α - 1) = E * (Z + a' - a) - Z := by
        linear_combination hδ + (1 + E) * hη + hα + hD - hct
      rw [this]; linarith
  have e : (E - 1) * (((1 + r) ^ 2 * t + t * (1 - r ^ 2)) * Z -
      (a' * Z + (1 + r) ^ 2 * (a * Z + (t - a') * (Z - a)) - (r ^ 2 + 2 * r) * (D * (Z - a)))) = t ^ 2 * quad r E η δ α := by
    have e1 : t ^ 2 * quad r E η δ α = (t * (E - 1 + η - (E - 1) * α + δ)) * (t * (1 - r ^ 2) + (1 + r) ^ 2 * (t * η) - t * α) -
        (t * (E * η - (E - 1) * α + δ)) * ((1 + r) ^ 2 * (t - t * α) - (r ^ 2 + 2 * r) * (t * δ)) := by
      unfold quad; ring
    rw [e1, hX, hζ, hη, hα, hδ]; ring
  have h := nonneg_of_mul_nonneg_right (e ▸ mul_nonneg (sq_nonneg t) hQ) hc0
  linarith

/-! ### Facts for one token -/

private theorem tok_accept (p p' q : ℝ) : max (min p q - min p' q) 0 = max (max (q - p') 0 - max (q - p) 0) 0 := by
  rcases le_total p q with h | h <;> rcases le_total p' q with h' | h' <;> simp only [max_def, min_def] <;> split_ifs <;> linarith

private theorem tok_tv (p p' q : ℝ) :
    max (max (q - p') 0 - max (q - p) 0) 0 + max (max (p - q) 0 - max (p' - q) 0) 0 ≤ max (p - p') 0 := by
  have h1 := le_max_left (p - p') 0
  have h2 := le_max_right (p - p') 0
  rcases le_total p q with h | h <;> rcases le_total p' q with h' | h'
  · rw [max_eq_left (sub_nonneg.2 h), max_eq_left (sub_nonneg.2 h'), max_eq_right (sub_nonpos.2 h),
      max_eq_right (sub_nonpos.2 h'), sub_self, max_self, add_zero]
    exact max_le (by linarith) h2
  · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h'), max_eq_right (sub_nonpos.2 h),
      max_eq_left (sub_nonneg.2 h'), max_eq_right (by linarith), max_eq_right (by linarith), add_zero]
    exact h2
  · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h'), max_eq_left (sub_nonneg.2 h),
      max_eq_right (sub_nonpos.2 h'), max_eq_left (by linarith), max_eq_left (by linarith)]
    linarith
  · rw [max_eq_right (sub_nonpos.2 h), max_eq_right (sub_nonpos.2 h'), max_eq_left (sub_nonneg.2 h),
      max_eq_left (sub_nonneg.2 h'), sub_self, max_self, zero_add]
    exact max_le (by linarith) h2

private theorem tok_tv' (p p' q : ℝ) : max (max (q - p) 0 - max (q - p') 0) 0 ≤ max (p' - p) 0 := by
  simp only [max_def]
  split_ifs <;> linarith

/-- The budget of one token: the overlap `min(p, q)` pays for all three changes. -/
private theorem tok_budget {p p' q E : ℝ} (hE : 1 ≤ E) (hp : 0 ≤ p) (hp' : 0 ≤ p') (hq : 0 ≤ q) (h1 : p ≤ E * p') (h2 : p' ≤ E * p) :
    max (max (q - p) 0 - max (q - p') 0) 0 + max (max (p - q) 0 - E * max (p' - q) 0) 0 +
      E * max (max (q - p') 0 - max (q - p) 0) 0 ≤ (E - 1) * min p q := by
  have a1 := mul_nonneg (sub_nonneg.2 hE) hp
  have a2 := mul_nonneg (sub_nonneg.2 hE) hq
  have a3 := mul_nonneg (sub_nonneg.2 hE) hp'
  have hE0 : 0 ≤ E := by linarith
  rcases le_total p q with h | h <;> rcases le_total p' q with h' | h'
  · rw [min_eq_left h, max_eq_left (sub_nonneg.2 h), max_eq_left (sub_nonneg.2 h'), max_eq_right (sub_nonpos.2 h),
      max_eq_right (sub_nonpos.2 h'), mul_zero, sub_zero, max_self, add_zero]
    rcases le_total p p' with h3 | h3
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; linarith
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; linarith
  · have h4 := mul_nonneg hE0 (sub_nonneg.2 h')
    rw [min_eq_left h, max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h'), max_eq_right (sub_nonpos.2 h),
      max_eq_left (sub_nonneg.2 h'), max_eq_right (b := (0 : ℝ)) (a := 0 - E * (p' - q)) (by linarith), sub_zero,
      max_eq_left (sub_nonneg.2 h), max_eq_right (b := (0 : ℝ)) (a := 0 - (q - p)) (by linarith)]
    linarith
  · have h4 := mul_nonneg hE0 (sub_nonneg.2 h')
    rw [min_eq_right h, max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h'), max_eq_left (sub_nonneg.2 h),
      max_eq_right (sub_nonpos.2 h'), max_eq_right (b := (0 : ℝ)) (a := 0 - (q - p')) (by linarith), mul_zero, sub_zero, sub_zero,
      max_eq_left (sub_nonneg.2 h), max_eq_left (sub_nonneg.2 h')]
    linarith
  · rw [min_eq_right h, max_eq_right (sub_nonpos.2 h), max_eq_right (sub_nonpos.2 h'), max_eq_left (sub_nonneg.2 h),
      max_eq_left (sub_nonneg.2 h'), sub_zero, max_self, zero_add, mul_zero, add_zero]
    exact max_le (by linarith) (by linarith)

/-- One rejected run. -/
private theorem reject_term {A A' B B' l : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hA' : 0 ≤ A') (hB' : 0 ≤ B') (hl : 0 ≤ l) :
    max (A * B - l * (A' * B')) 0 ≤ A * B - (A - max (A - A') 0) * (B - max (B - l * B') 0) := by
  have e : ∀ x y : ℝ, x - max (x - y) 0 = min x y := fun x y => by
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  have hlB := mul_nonneg hl hB'
  have h0 : 0 ≤ min B (l * B') := le_min hB hlB
  have h1 : min A A' * min B (l * B') ≤ A' * (l * B') := mul_le_mul (min_le_right _ _) (min_le_right _ _) h0 hA'
  have h2 : min A A' * min B (l * B') ≤ A * B := mul_le_mul (min_le_left _ _) (min_le_left _ _) h0 hA
  rw [e, e]
  exact max_le (by linarith) (by linarith)

/-! ### Sums over the vocabulary -/

variable {Ω : Type*} [Fintype Ω]

/-- The mass that moves from `(q - g)₊` to `(q - f)₊`. -/
private noncomputable def shiftA (f g q : Ω → ℝ) : ℝ := ∑ x, max (max (q x - f x) 0 - max (q x - g x) 0) 0

/-- The hockey-stick value of the two surplus functions `(p - q)₊` and `(p' - q)₊` at the level `l`. -/
private noncomputable def surplus (p p' q : Ω → ℝ) (l : ℝ) : ℝ := ∑ x, max (max (p x - q x) 0 - l * max (p' x - q x) 0) 0

/-- The rejected part of the divergence. -/
private noncomputable def rejectPart (p p' q : Ω → ℝ) (u : ℝ) : ℝ := ∑ x, ∑ y, max (max (q x - p x) 0 * max (p y - q y) 0 / gap p q -
      u * (max (q x - p' x) 0 * max (p' y - q y) 0 / gap p' q)) 0

private theorem stick_eq {p p' q : Ω → ℝ} (hp : IsFinLaw p) (hp' : IsFinLaw p') (hq : IsFinLaw q) (u : ℝ) :
    finHockeyStick u (draftView p q) (draftView p' q) =
      ∑ x, max (min (p x) (q x) - u * min (p' x) (q x)) 0 + rejectPart p p' q u := by
  rw [finHockeyStick, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [draftView_inl hp hq, draftView_inl hp' hq, draftView_inr hp hq, draftView_inr hp' hq, rejectPart]

private theorem rejectPart_le {p p' q : Ω → ℝ} (hp : IsFinLaw p) (hq : IsFinLaw q) (hZ : 0 < gap p q) {e l : ℝ}
    (hl0 : 0 ≤ l) (hl : l * gap p' q ≤ e * gap p q) :
    rejectPart p p' q e * gap p q ≤ shiftA p p' q * gap p q + surplus p p' q l * (gap p q - shiftA p p' q) := by
  have hZs : ∑ x, max (q x - p x) 0 = gap p q := gap_comm hp hq
  have hZ'0 : 0 ≤ gap p' q := gap_nonneg _ _
  have hterm : ∀ x y, max (max (q x - p x) 0 * max (p y - q y) 0 / gap p q -
      e * (max (q x - p' x) 0 * max (p' y - q y) 0 / gap p' q)) 0 * gap p q ≤
      max (q x - p x) 0 * max (p y - q y) 0 - (max (q x - p x) 0 - max (max (q x - p x) 0 - max (q x - p' x) 0) 0) *
        (max (p y - q y) 0 - max (max (p y - q y) 0 - l * max (p' y - q y) 0) 0) := fun x y => by
    refine le_trans ?_ (reject_term (le_max_right (q x - p x) 0) (le_max_right (p y - q y) 0) (le_max_right (q x - p' x) 0)
      (le_max_right (p' y - q y) 0) hl0)
    rw [max_mul_of_nonneg _ _ hZ.le, zero_mul, sub_mul, div_mul_cancel₀ _ hZ.ne']
    refine max_le_max (sub_le_sub_left ?_ _) le_rfl
    have hW : 0 ≤ max (q x - p' x) 0 * max (p' y - q y) 0 := mul_nonneg (le_max_right _ _) (le_max_right _ _)
    rcases hZ'0.eq_or_lt with h0 | h0
    · have : max (p' y - q y) 0 = 0 :=
        (sum_eq_zero_iff_of_nonneg fun z _ => le_max_right (p' z - q z) 0).1 h0.symm y (mem_univ y)
      rw [this]; simp
    · set W := max (q x - p' x) 0 * max (p' y - q y) 0
      calc l * W = l * gap p' q * (W / gap p' q) := by field_simp
        _ ≤ e * gap p q * (W / gap p' q) := by gcongr
        _ = e * (W / gap p' q) * gap p q := by ring
  rw [rejectPart, sum_mul]
  calc _ ≤ ∑ x, ∑ y, (max (q x - p x) 0 * max (p y - q y) 0 -
          (max (q x - p x) 0 - max (max (q x - p x) 0 - max (q x - p' x) 0) 0) *
            (max (p y - q y) 0 - max (max (p y - q y) 0 - l * max (p' y - q y) 0) 0)) := by
        refine sum_le_sum fun x _ => ?_
        rw [sum_mul]
        exact sum_le_sum fun y _ => hterm x y
    _ = gap p q * gap p q - (gap p q - shiftA p p' q) * (gap p q - surplus p p' q l) := by
        simp only [sum_sub_distrib]
        rw [← sum_mul_sum, ← sum_mul_sum, sum_sub_distrib, sum_sub_distrib, hZs]
        rfl
    _ = _ := by ring

private theorem shiftA_nonneg (f g q : Ω → ℝ) : 0 ≤ shiftA f g q := sum_nonneg fun _ _ => le_max_right _ _

private theorem surplus_nonneg (p p' q : Ω → ℝ) (l : ℝ) : 0 ≤ surplus p p' q l := sum_nonneg fun _ _ => le_max_right _ _

private theorem shiftA_le_gap {p p' q : Ω → ℝ} (hp : IsFinLaw p) (hq : IsFinLaw q) : shiftA p p' q ≤ gap p q := by
  rw [← gap_comm hp hq]
  exact sum_le_sum fun x _ => max_le (by linarith [le_max_right (q x - p' x) 0]) (le_max_right _ _)

private theorem surplus_le_gap (p p' q : Ω → ℝ) {l : ℝ} (hl : 0 ≤ l) : surplus p p' q l ≤ gap p q :=
  sum_le_sum fun x _ => max_le (by linarith [mul_nonneg hl (le_max_right (p' x - q x) 0)]) (le_max_right _ _)

private theorem surplus_anti (p p' q : Ω → ℝ) {l m : ℝ} (h : l ≤ m) : surplus p p' q m ≤ surplus p p' q l :=
  sum_le_sum fun _ _ => max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_right h (le_max_right _ _)) _) le_rfl

private theorem surplus_convex (p p' q : Ω → ℝ) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    surplus p p' q l ≤ l * surplus p p' q 1 + (1 - l) * gap p q := by
  rw [surplus, surplus, gap, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => max_le ?_ ?_
  · have := mul_le_mul_of_nonneg_left (le_max_left (max (p x - q x) 0 - 1 * max (p' x - q x) 0) 0) hl0
    linarith
  · exact add_nonneg (mul_nonneg hl0 (le_max_right _ _)) (mul_nonneg (by linarith) (le_max_right _ _))

/-- The rejection masses differ by the two shifts. -/
private theorem gap_shift {p p' q : Ω → ℝ} (hp : IsFinLaw p) (hp' : IsFinLaw p') (hq : IsFinLaw q) :
    gap p' q = gap p q + shiftA p' p q - shiftA p p' q := by
  rw [← gap_comm hp hq, ← gap_comm hp' hq, gap, gap, shiftA, shiftA, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rcases le_total (max (q x - p x) 0) (max (q x - p' x) 0) with h | h
  · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]; ring
  · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring

private theorem accept_one (p p' q : Ω → ℝ) : ∑ x, max (min (p x) (q x) - 1 * min (p' x) (q x)) 0 = shiftA p' p q :=
  sum_congr rfl fun x _ => by rw [one_mul, tok_accept]

private theorem tv_le (p p' q : Ω → ℝ) : shiftA p' p q + surplus p p' q 1 ≤ gap p p' := by
  rw [shiftA, surplus, gap, ← sum_add_distrib]
  exact sum_le_sum fun x _ => by rw [one_mul]; exact tok_tv _ _ _

private theorem shiftA_le_tv (p p' q : Ω → ℝ) : shiftA p p' q ≤ gap p' p := sum_le_sum fun _ _ => tok_tv' _ _ _

variable {ε₀ : ℝ} {p p' q : Ω → ℝ}

private theorem budget (hε₀ : 0 ≤ ε₀) (hp : IsFinLaw p) (hp' : IsFinLaw p') (hq : IsFinLaw q) (h : RatioAdj ε₀ p p') :
    shiftA p p' q + surplus p p' q (Real.exp ε₀) + Real.exp ε₀ * shiftA p' p q ≤ (Real.exp ε₀ - 1) * (1 - gap p q) := by
  rw [← sum_min hp, shiftA, surplus, shiftA, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun x _ => tok_budget (Real.one_le_exp hε₀) (hp.1 x) (hp'.1 x) (hq.1 x) (h x).1 (h x).2

private theorem accept_exp (hε₀ : 0 ≤ ε₀) (hq : IsFinLaw q) (h : RatioAdj ε₀ p p') :
    ∑ x, max (min (p x) (q x) - Real.exp ε₀ * min (p' x) (q x)) 0 = 0 := by
  refine sum_eq_zero fun x _ => max_eq_right (sub_nonpos.2 ?_)
  rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le]
  exact min_le_min (h x).1 (le_mul_of_one_le_left (hq.1 x) (Real.one_le_exp hε₀))

/-! ### One token: two levels together -/

private theorem facts_r (hε₀ : 0 ≤ ε₀) : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ r = √(1 - Real.exp (-ε₀)) ∧ Real.exp ε₀ * (1 - r ^ 2) = 1 ∧
    Real.tanh (ε₀ / 2) * (2 - r ^ 2) = r ^ 2 ∧ draftCost ε₀ * (1 + r) = 2 * Real.tanh (ε₀ / 2) ∧
    1 - Real.exp (-ε₀) = r ^ 2 := by
  have h1 : Real.exp (-ε₀) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 := Real.exp_pos (-ε₀)
  have hr0 := Real.sqrt_nonneg (1 - Real.exp (-ε₀))
  have hsq : √(1 - Real.exp (-ε₀)) ^ 2 = 1 - Real.exp (-ε₀) := Real.sq_sqrt (by linarith)
  have hE : Real.exp ε₀ * Real.exp (-ε₀) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine ⟨_, hr0, by nlinarith, rfl, by rw [hsq, sub_sub_cancel, hE], ?_, ?_, hsq.symm⟩
  · have h3 := Real.exp_pos ε₀
    rw [hsq, tanh_half, div_mul_eq_mul_div, div_eq_iff (by linarith)]
    linear_combination 2 * hE
  · rw [draftCost, div_mul_cancel₀ _ (by linarith)]

/-- One token, each finite vocabulary: `H[1] ≤ 1 - e^(-ε₀)`. (The case `ε = 0` of `draftView_le_max`.) -/
theorem level_one_le (hε₀ : 0 ≤ ε₀) (hp : IsFinLaw p) (hp' : IsFinLaw p') (hq : IsFinLaw q) (h : RatioAdj ε₀ p p') :
    finHockeyStick 1 (draftView p q) (draftView p' q) ≤ 1 - Real.exp (-ε₀) := by
  have h1 := draftView_le_max le_rfl hε₀ hp hp' hq h
  rw [Real.exp_zero] at h1
  refine h1.trans (max_le ?_ ?_)
  · obtain ⟨r, hr0, hr1, -, hE, ht, hV, hr2⟩ := facts_r hε₀
    rw [hr2]
    have h2 : 0 < 2 - r ^ 2 := by nlinarith
    have h3 : (1 + r) * (2 - r ^ 2) * draftCost ε₀ ≤ (1 + r) * (2 - r ^ 2) * r ^ 2 := by
      have : (1 + r) * (2 - r ^ 2) * draftCost ε₀ = 2 * r ^ 2 := by linear_combination (2 - r ^ 2) * hV + 2 * ht
      rw [this]
      have h4 : (1 + r) * (2 - r ^ 2) * r ^ 2 - 2 * r ^ 2 = r ^ 3 * (2 - r - r ^ 2) := by ring
      have h5 : 0 ≤ r ^ 3 * (2 - r - r ^ 2) := mul_nonneg (by positivity) (by nlinarith)
      linarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  · have := Real.exp_pos ε₀
    rw [zero_sub, tanh_half, Real.exp_neg]
    refine le_of_eq ?_
    field_simp

/-- **Two levels together**, one token. For each finite vocabulary, each admissible pair and `ε₀ ≥ 0`, with `r = √(1 - e^(-ε₀))`:
`H[1] + (r² + 2 r) H[e^ε₀] ≤ 2 tanh (ε₀ / 2) (1 + r)`. -/
theorem draftView_two_levels (hε₀ : 0 ≤ ε₀) (hp : IsFinLaw p) (hp' : IsFinLaw p') (hq : IsFinLaw q) (h : RatioAdj ε₀ p p') :
    finHockeyStick 1 (draftView p q) (draftView p' q) + (√(1 - Real.exp (-ε₀)) ^ 2 + 2 * √(1 - Real.exp (-ε₀))) *
        finHockeyStick (Real.exp ε₀) (draftView p q) (draftView p' q) ≤
      2 * Real.tanh (ε₀ / 2) * (1 + √(1 - Real.exp (-ε₀))) := by
  have hone := level_one_le hε₀ hp hp' hq h
  obtain ⟨r, hr0, hr1, hr, hE, ht, -, hr2⟩ := facts_r hε₀
  rw [hr2] at hone
  rw [← hr]
  have hsum : 2 * Real.tanh (ε₀ / 2) * (1 + r) = r ^ 2 + (r ^ 2 + 2 * r) * Real.tanh (ε₀ / 2) := by linear_combination ht
  have hE1' : 1 ≤ Real.exp ε₀ := Real.one_le_exp hε₀
  have hK : 0 ≤ r ^ 2 + 2 * r := by positivity
  have hεt : ε₀ = 0 ∨ 0 < ε₀ := hε₀.eq_or_lt.imp Eq.symm id
  have small : finHockeyStick (Real.exp ε₀) (draftView p q) (draftView p' q) ≤ Real.tanh (ε₀ / 2) →
      finHockeyStick 1 (draftView p q) (draftView p' q) + (r ^ 2 + 2 * r) *
        finHockeyStick (Real.exp ε₀) (draftView p q) (draftView p' q) ≤ 2 * Real.tanh (ε₀ / 2) * (1 + r) := fun hs => by
    have := mul_le_mul_of_nonneg_left hs hK
    linarith
  have hTV := (tv_le p p' q).trans (gap_le_tanh hε₀ hp hp' h)
  have hat := (shiftA_le_tv p p' q).trans (gap_le_tanh hε₀ hp' hp h.symm)
  have hs1 := stick_eq hp hp' hq 1
  have hs2 := stick_eq hp hp' hq (Real.exp ε₀)
  rw [accept_one] at hs1
  rw [accept_exp hε₀ hq h, zero_add] at hs2
  have ha := shiftA_nonneg p p' q
  have ha' := shiftA_nonneg p' p q
  have hb1 := surplus_nonneg p p' q 1
  have hbE := surplus_nonneg p p' q (Real.exp ε₀)
  have hb1E := surplus_anti p p' q hE1'
  have hb1Z := surplus_le_gap p p' q zero_le_one
  have haZ := shiftA_le_gap (p' := p') hp hq
  have hZZ := gap_shift hp hp' hq
  have hbud := budget hε₀ hp hp' hq h
  have hZ0 := gap_nonneg p q
  have hZ'0 := gap_nonneg p' q
  have hR := fun (hZ : 0 < gap p q) (e l : ℝ) => rejectPart_le (p' := p') (e := e) (l := l) hp hq hZ
  have hbl := fun (l : ℝ) => surplus_convex p p' q (l := l)
  rw [hs1, hs2] at small ⊢
  rw [hs1] at hone
  rcases hZ0.eq_or_lt with hZ | hZ
  · -- no draft is rejected
    refine small (le_trans (le_of_eq ?_) (ha.trans hat))
    have hB : ∀ y, max (p y - q y) 0 = 0 := fun y =>
      (sum_eq_zero_iff_of_nonneg fun z _ => le_max_right (p z - q z) 0).1 hZ.symm y (mem_univ y)
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => max_eq_right ?_
    rw [hB, mul_zero, zero_div, zero_sub, neg_nonpos]
    exact mul_nonneg (by linarith) (div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) hZ'0)
  replace hR := hR hZ
  generalize rejectPart p p' q = R at *
  generalize gap p q = Z at *
  generalize gap p' q = Z' at *
  generalize shiftA p p' q = a at *
  generalize shiftA p' p q = a' at *
  generalize surplus p p' q = b at *
  generalize Real.tanh (ε₀ / 2) = t at *
  have hZa := sub_nonneg.2 haZ
  rcases lt_or_ge Z Z' with hc | hc
  · -- `Z < Z'`
    have hZ' : 0 < Z' := hZ.trans hc
    have hl : Z / Z' * Z' = Z := div_mul_cancel₀ _ hZ'.ne'
    have hl0 : 0 ≤ Z / Z' := by positivity
    have hl1 : Z / Z' ≤ 1 := (div_le_one hZ').2 hc.le
    refine small (le_of_mul_le_mul_right ((hR _ _ hl0 ?_).trans
      (scalar_three (t := t) ha ha' (by linarith) hb1 haZ hZ.le hZZ hl1 hl (hbl _ hl0 hl1))) hZ)
    rw [hl]
    exact le_mul_of_one_le_left hZ.le hE1'
  -- `Z' ≤ Z`
  rcases hεt with h0 | h0
  · -- `ε₀ = 0`
    have hr00 : r = 0 := by
      have : r ^ 2 = 0 := by rw [← hr2, h0]; simp
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    rw [hsum, hr00]
    rw [hr00] at hone
    linarith
  have hE1 : 1 < Real.exp ε₀ := Real.one_lt_exp_iff.2 h0
  have hr0' : 0 < r := by
    refine hr0.lt_of_ne' fun hr00 => ?_
    rw [hr00] at hE
    linarith
  have hEl := hR (Real.exp ε₀) (Real.exp ε₀) (by linarith) (by gcongr)
  generalize Real.exp ε₀ = E at *
  have hsum2 : 2 * t * (1 + r) = (1 + r) ^ 2 * t + t * (1 - r ^ 2) := by ring
  rw [hsum2]
  refine le_of_mul_le_mul_right ?_ hZ
  have hone' : ∀ β, b E ≤ β → R 1 * Z ≤ a * Z + β * (Z - a) → β ≤ t - a' → β ≤ Z → a + β + E * a' ≤ (E - 1) * (1 - Z) →
      (a' + R 1 + (r ^ 2 + 2 * r) * R E) * Z ≤ ((1 + r) ^ 2 * t + t * (1 - r ^ 2)) * Z := fun β h1 h2 h3 h4 h5 => by
    refine le_trans ?_ (scalar_one hr0' hr1 hE hE1 ht ha hat ha' (hbE.trans h1) h3 h5 haZ h4 hZ)
    have h6 := mul_le_mul_of_nonneg_left (hEl.trans (add_le_add_right (mul_le_mul_of_nonneg_right h1 hZa) _)) hK
    linarith
  rcases le_total (E * Z') Z with hc2 | hc2
  · -- `Z ≥ E Z'`
    exact hone' (b E) le_rfl (hR 1 E (by linarith) (by linarith)) (by linarith) (by linarith) hbud
  · have hR1 := hR 1 1 zero_le_one (by linarith)
    rcases le_total (t - a') ((E - 1) * (1 - Z) - a - E * a') with hD | hD
    · refine hone' (b 1) hb1E hR1 (by linarith) hb1Z (by linarith)
    · refine le_trans ?_ (scalar_two (D := t - a' - ((E - 1) * (1 - Z) - a - E * a')) hr0' hr1 hE hE1 ht hat ha' rfl
        (by linarith) (by linarith) haZ (by linarith) (by rw [← hZZ]; exact hc2))
      have h6 := mul_le_mul_of_nonneg_right (by linarith : b 1 ≤ t - a') hZa
      have h7 := mul_le_mul_of_nonneg_right (by linarith : b E ≤ (E - 1) * (1 - Z) - a - E * a') hZa
      have h8 := mul_le_mul_of_nonneg_left (hEl.trans (add_le_add_right h7 _)) hK
      linarith

section Stick

variable {ι : Type*} [Fintype ι]

/-- The hockey-stick value is a convex function of the level. -/
theorem stick_convex (P Q : ι → ℝ) {l u m : ℝ} (h1 : l ≤ u) (h2 : u ≤ m) :
    (m - l) * finHockeyStick u P Q ≤ (m - u) * finHockeyStick l P Q + (u - l) * finHockeyStick m P Q := by
  rw [finHockeyStick, finHockeyStick, finHockeyStick, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have a1 := mul_le_mul_of_nonneg_left (le_max_left (P i - l * Q i) 0) (sub_nonneg.2 h2)
  have a2 := mul_le_mul_of_nonneg_left (le_max_left (P i - m * Q i) 0) (sub_nonneg.2 h1)
  have a3 := mul_nonneg (sub_nonneg.2 h2) (le_max_right (P i - l * Q i) 0)
  have a4 := mul_nonneg (sub_nonneg.2 h1) (le_max_right (P i - m * Q i) 0)
  rw [mul_max_of_nonneg _ _ (by linarith), mul_zero]
  exact max_le (by linarith) (by linarith)

/-- The hockey-stick value is a nonincreasing function of the level. -/
theorem stick_anti {P Q : ι → ℝ} (hQ : ∀ i, 0 ≤ Q i) {u v : ℝ} (h : u ≤ v) : finHockeyStick v P Q ≤ finHockeyStick u P Q :=
  sum_le_sum fun i _ => max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_right h (hQ i)) _) le_rfl

end Stick

/-- The numbers of the two examples. -/
private theorem curve_facts (hε₀ : 0 ≤ ε₀) :
    Real.tanh (ε₀ / 2) + (1 - 1 / Real.exp ε₀) / (Real.exp ε₀ + 1) = 1 - Real.exp (-ε₀) ∧
    1 - Real.exp (-ε₀) - draftCost ε₀ =
      (√(1 - Real.exp (-ε₀)) ^ 2 + 2 * √(1 - Real.exp (-ε₀))) * (draftCost ε₀ - Real.tanh (ε₀ / 2)) := by
  constructor
  · have := Real.exp_pos ε₀
    rw [tanh_half, Real.exp_neg]
    field_simp
  · obtain ⟨r, hr0, hr1, hr, hE, ht, hV, hr2⟩ := facts_r hε₀
    rw [← hr, hr2]
    linear_combination (-(1 + r)) * hV - ht

/-- **The trade-off**, one token. A value `H[e^ε₀]` above `tanh (ε₀ / 2)` costs a part of the largest value `1 - e^(-ε₀)` at `ε = 0`. This is
`draftView_two_levels` in another form. -/
theorem draftView_tradeoff (hε₀ : 0 ≤ ε₀) (hp : IsFinLaw p) (hp' : IsFinLaw p') (hq : IsFinLaw q) (h : RatioAdj ε₀ p p') :
    (√(1 - Real.exp (-ε₀)) ^ 2 + 2 * √(1 - Real.exp (-ε₀))) *
        (finHockeyStick (Real.exp ε₀) (draftView p q) (draftView p' q) - Real.tanh (ε₀ / 2)) ≤
      1 - Real.exp (-ε₀) - finHockeyStick 1 (draftView p q) (draftView p' q) := by
  have h1 := draftView_two_levels hε₀ hp hp' hq h
  obtain ⟨r, hr0, hr1, hr, hE, ht, hV, hr2⟩ := facts_r hε₀
  rw [← hr] at h1 ⊢
  rw [hr2]
  linarith

/-- **Two curves control each pair**, one token. For each finite vocabulary and each admissible pair there is one `θ ∈ [0, 1]` such that for all
levels `u ≥ 1` together `H[u]` is at most the mixture of `V` (weight `1 - θ`) and `max(W(u), t)` (weight `θ`). -/
theorem draftView_mixture (hε₀ : 0 ≤ ε₀) (hp : IsFinLaw p) (hp' : IsFinLaw p') (hq : IsFinLaw q) (h : RatioAdj ε₀ p p') :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ ∀ u : ℝ, 1 ≤ u → finHockeyStick u (draftView p q) (draftView p' q) ≤
      (1 - θ) * draftCost ε₀ +
        θ * max (Real.tanh (ε₀ / 2) + (1 - u / Real.exp ε₀) / (Real.exp ε₀ + 1)) (Real.tanh (ε₀ / 2)) := by
  have hone := level_one_le hε₀ hp hp' hq h
  have hQ := (isFinLaw_draftView hp' hq).1
  rcases hε₀.eq_or_lt with h0 | h0
  · refine ⟨0, le_rfl, zero_le_one, fun u hu => ?_⟩
    rw [sub_zero, one_mul, zero_mul, add_zero]
    refine (stick_anti hQ hu).trans (hone.trans ?_)
    rw [← h0, neg_zero, Real.exp_zero, sub_self]
    exact draftCost_nonneg le_rfl
  have htr := draftView_tradeoff hε₀ hp hp' hq h
  have hEV := draftView_le_draftCost hε₀ le_rfl hp hp' hq h
  obtain ⟨hW, hV⟩ := curve_facts hε₀
  have hK : 0 ≤ √(1 - Real.exp (-ε₀)) ^ 2 + 2 * √(1 - Real.exp (-ε₀)) := by positivity
  have hVt : Real.tanh (ε₀ / 2) < draftCost ε₀ := (tanh_lt_draftCost h0).1
  have hE1 : 1 < Real.exp ε₀ := Real.one_lt_exp_iff.2 h0
  have hanti := fun u v => stick_anti (P := draftView p q) (u := u) (v := v) hQ
  have hconv := fun u => stick_convex (draftView p q) (draftView p' q) (l := 1) (u := u) (m := Real.exp ε₀)
  generalize √(1 - Real.exp (-ε₀)) ^ 2 + 2 * √(1 - Real.exp (-ε₀)) = K at *
  generalize 1 - Real.exp (-ε₀) = R at *
  generalize Real.exp ε₀ = E at *
  generalize draftCost ε₀ = V at *
  generalize Real.tanh (ε₀ / 2) = t at *
  generalize (fun u => finHockeyStick u (draftView p q) (draftView p' q)) = H at *
  have hE0 : 0 < E := by linarith
  -- it is sufficient to compare the two levels `1` and `E`
  have two : ∀ θ : ℝ, 0 ≤ θ → finHockeyStick 1 (draftView p q) (draftView p' q) ≤ (1 - θ) * V + θ * R →
      finHockeyStick E (draftView p q) (draftView p' q) ≤ (1 - θ) * V + θ * t →
      ∀ u : ℝ, 1 ≤ u → finHockeyStick u (draftView p q) (draftView p' q) ≤ (1 - θ) * V + θ * max (t + (1 - u / E) / (E + 1)) t := by
    intro θ hθ h1 h2 u hu
    rcases le_total u E with hu' | hu'
    · have h3 := hconv u hu hu'
      have h4 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hu')
      have h5 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hu)
      have h6 : (E - u) * ((1 - θ) * V + θ * R) + (u - 1) * ((1 - θ) * V + θ * t) =
          (E - 1) * ((1 - θ) * V + θ * (t + (1 - u / E) / (E + 1))) := by
        rw [← hW]; field_simp; ring
      have h7 : finHockeyStick u (draftView p q) (draftView p' q) ≤ (1 - θ) * V + θ * (t + (1 - u / E) / (E + 1)) :=
        le_of_mul_le_mul_left (by linarith) (sub_pos.2 hE1)
      exact h7.trans (add_le_add_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hθ) _)
    · exact ((hanti _ _ hu').trans h2).trans (add_le_add_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ) _)
  rcases le_total (finHockeyStick E (draftView p q) (draftView p' q)) t with hc | hc
  · exact ⟨1, zero_le_one, le_rfl, two 1 zero_le_one (by linarith) (by linarith)⟩
  · have hd : 0 < V - t := sub_pos.2 hVt
    obtain ⟨θ, hθ⟩ : ∃ θ, θ * (V - t) = V - finHockeyStick E (draftView p q) (draftView p' q) :=
      ⟨_, div_mul_cancel₀ _ hd.ne'⟩
    have hθ0 : 0 ≤ θ := nonneg_of_mul_nonneg_left (by rw [hθ]; linarith) hd
    refine ⟨θ, hθ0, le_of_mul_le_mul_right (by linarith) hd, two θ hθ0 ?_ (by linarith)⟩
    have : θ * (R - V) = K * (V - finHockeyStick E (draftView p q) (draftView p' q)) := by
      rw [hV, ← hθ]; ring
    linarith

/-- One token: if an admissible pair has the largest value `1 - e^(-ε₀)` at `ε = 0`, its value at `ε = ε₀` is at most `tanh (ε₀ / 2)`. -/
theorem level_exp_le_tanh (hε₀ : 0 ≤ ε₀) (hp : IsFinLaw p) (hp' : IsFinLaw p') (hq : IsFinLaw q) (h : RatioAdj ε₀ p p')
    (h1 : finHockeyStick 1 (draftView p q) (draftView p' q) = 1 - Real.exp (-ε₀)) :
    finHockeyStick (Real.exp ε₀) (draftView p q) (draftView p' q) ≤ Real.tanh (ε₀ / 2) := by
  rcases hε₀.eq_or_lt with h0 | h0
  · subst h0
    rw [Real.exp_zero, h1]
    simp
  · have htr := draftView_tradeoff hε₀ hp hp' hq h
    have hr : 0 < √(1 - Real.exp (-ε₀)) := Real.sqrt_pos.2 (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith)))
    rw [h1, sub_self] at htr
    exact sub_nonpos.1 (nonpos_of_mul_nonpos_right htr (by positivity))

/-- One token: if an admissible pair has the largest value `1 - e^(-ε₀)` at `ε = 0`, then for each `ε ≥ 0` its value is at most
`max(W(e^ε), tanh (ε₀ / 2))`. -/
theorem curve_le_of_level_one (hε₀ : 0 ≤ ε₀) (hp : IsFinLaw p) (hp' : IsFinLaw p') (hq : IsFinLaw q) (h : RatioAdj ε₀ p p')
    (h1 : finHockeyStick 1 (draftView p q) (draftView p' q) = 1 - Real.exp (-ε₀)) {ε : ℝ} (hε : 0 ≤ ε) :
    finHockeyStick (Real.exp ε) (draftView p q) (draftView p' q) ≤
      max (Real.tanh (ε₀ / 2) + (1 - Real.exp (ε - ε₀)) / (Real.exp ε₀ + 1)) (Real.tanh (ε₀ / 2)) := by
  have h2 := level_exp_le_tanh hε₀ hp hp' hq h h1
  rcases le_total ε₀ ε with hu | hu
  · exact ((stick_anti (isFinLaw_draftView hp' hq).1 (Real.exp_le_exp.2 hu)).trans h2).trans (le_max_right _ _)
  · rcases hε₀.eq_or_lt with h0 | h0
    · have : ε = ε₀ := le_antisymm hu (h0 ▸ hε)
      rw [this]
      exact h2.trans (le_max_right _ _)
    refine le_trans ?_ (le_max_left _ _)
    have hE1 : 1 < Real.exp ε₀ := Real.one_lt_exp_iff.2 h0
    have h3 := stick_convex (draftView p q) (draftView p' q) (Real.one_le_exp hε) (Real.exp_le_exp.2 hu)
    have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 (Real.one_le_exp hε))
    rw [h1, ← (curve_facts hε₀).1] at h3
    rw [Real.exp_sub]
    refine le_of_mul_le_mul_left ((h3.trans (add_le_add_right h4 _)).trans (le_of_eq ?_)) (sub_pos.2 hE1)
    field_simp
    ring

/-- **Equality in `draftView_two_levels`**, one token, at least four tokens in the vocabulary: an example with `H[1] = H[e^ε₀] = V`. -/
theorem exists_equality_four (hΩ : 4 ≤ Fintype.card Ω) (hε₀ : 0 ≤ ε₀) :
    ∃ p p' q : Ω → ℝ, IsFinLaw p ∧ IsFinLaw p' ∧ IsFinLaw q ∧ RatioAdj ε₀ p p' ∧
      finHockeyStick 1 (draftView p q) (draftView p' q) = draftCost ε₀ ∧
      finHockeyStick (Real.exp ε₀) (draftView p q) (draftView p' q) = draftCost ε₀ ∧
      finHockeyStick 1 (draftView p q) (draftView p' q) + (√(1 - Real.exp (-ε₀)) ^ 2 + 2 * √(1 - Real.exp (-ε₀))) *
        finHockeyStick (Real.exp ε₀) (draftView p q) (draftView p' q) = 2 * Real.tanh (ε₀ / 2) * (1 + √(1 - Real.exp (-ε₀))) := by
  obtain ⟨p, p', q, hp, hp', hq, h, hge⟩ := exists_draftView_ge hΩ hε₀
  have h1 := hge 0
  rw [Real.exp_zero] at h1
  have h2 := le_antisymm (draftView_le_draftCost hε₀ le_rfl hp hp' hq h) (hge ε₀)
  have h3 := draftView_two_levels hε₀ hp hp' hq h
  rw [h2] at h3
  obtain ⟨r, hr0, hr1, hr, -, -, hV, -⟩ := facts_r hε₀
  rw [← hr] at h3 ⊢
  have h4 : finHockeyStick 1 (draftView p q) (draftView p' q) = draftCost ε₀ := by
    refine le_antisymm ?_ h1
    have : draftCost ε₀ + (r ^ 2 + 2 * r) * draftCost ε₀ = 2 * Real.tanh (ε₀ / 2) * (1 + r) := by linear_combination (1 + r) * hV
    linarith
  refine ⟨p, p', q, hp, hp', hq, h, h4, h2, ?_⟩
  rw [h4, h2]
  linear_combination (1 + r) * hV

/-- **Equality in `draftView_two_levels`**, one token, at least three tokens in the vocabulary: an example with `H[1] = 1 - e^(-ε₀)` and
`H[e^ε₀] = tanh (ε₀ / 2)`. -/
theorem exists_equality_three (hΩ : 3 ≤ Fintype.card Ω) (hε₀ : 0 ≤ ε₀) :
    ∃ p p' q : Ω → ℝ, IsFinLaw p ∧ IsFinLaw p' ∧ IsFinLaw q ∧ RatioAdj ε₀ p p' ∧
      finHockeyStick 1 (draftView p q) (draftView p' q) = 1 - Real.exp (-ε₀) ∧
      finHockeyStick (Real.exp ε₀) (draftView p q) (draftView p' q) = Real.tanh (ε₀ / 2) ∧
      finHockeyStick 1 (draftView p q) (draftView p' q) + (√(1 - Real.exp (-ε₀)) ^ 2 + 2 * √(1 - Real.exp (-ε₀))) *
        finHockeyStick (Real.exp ε₀) (draftView p q) (draftView p' q) = 2 * Real.tanh (ε₀ / 2) * (1 + √(1 - Real.exp (-ε₀))) := by
  obtain ⟨p, p', q, hp, hp', hq, h, hge⟩ := exists_draftView_ge_three hΩ hε₀
  have h1 := hge 0
  rw [Real.exp_sub, Real.exp_zero, (curve_facts hε₀).1] at h1
  have h2 := le_antisymm (level_one_le hε₀ hp hp' hq h) h1
  have h3 := hge ε₀
  rw [sub_self, Real.exp_zero, sub_self, zero_div, add_zero] at h3
  have h4 := le_antisymm (level_exp_le_tanh hε₀ hp hp' hq h h2) h3
  refine ⟨p, p', q, hp, hp', hq, h, h2, h4, ?_⟩
  rw [h2, h4]
  obtain ⟨r, -, -, hr, -, ht, -, hr2⟩ := facts_r hε₀
  rw [← hr, hr2]
  linear_combination (-1) * ht

/-! ### Two adaptive tokens -/

/-- The level `E (1 + 2 r) / (1 + r)²` with `E = e^ε₀` and `r = √(1 - e^(-ε₀))`. The two terms of the one-token value cross at this level
(`draftCost_le_iff`). The same number is `SpecAccount.starLevel` in `DPLean.Prediction.SpeculativeAccount`, and `tokenCurve ε₀` is the
hockey-stick curve of the star pair of that file. -/
noncomputable def crossLevel (ε₀ : ℝ) : ℝ :=
  Real.exp ε₀ * ((1 + 2 * √(1 - Real.exp (-ε₀))) / (1 + √(1 - Real.exp (-ε₀))) ^ 2)

/-- The one-token curve at the level `u ≥ 0`, as a sum of hinges:
`V + ((s - u)₊ + (E - 1) (1 - u)₊ + (1 - s u)₊) / (E (E + 1))` with `s = crossLevel ε₀`. For `u ≥ 1` it is `max(V, W(u))`
(`tokenCurve_of_one_le`), and for `0 < u` it satisfies `G(u) = 1 - u + u G(1 / u)` (`tokenCurve_swap`). -/
noncomputable def tokenCurve (ε₀ u : ℝ) : ℝ :=
  draftCost ε₀ + (max (crossLevel ε₀ - u) 0 + (Real.exp ε₀ - 1) * max (1 - u) 0 + max (1 - crossLevel ε₀ * u) 0) /
    (Real.exp ε₀ * (Real.exp ε₀ + 1))

/-- The crossing level is in `[1, e^ε₀]`. The third fact says that the curve has the value `1` at the level `0`. -/
theorem cross_facts (hε₀ : 0 ≤ ε₀) : 1 ≤ crossLevel ε₀ ∧ crossLevel ε₀ ≤ Real.exp ε₀ ∧
    crossLevel ε₀ + Real.exp ε₀ = (1 - draftCost ε₀) * (Real.exp ε₀ * (Real.exp ε₀ + 1)) := by
  rw [crossLevel]
  obtain ⟨r, hr0, hr1, hr, hE, ht, hV, hr2⟩ := facts_r hε₀
  rw [← hr]
  have h1 : 0 < 1 - r ^ 2 := by nlinarith
  have h2 : 0 < 2 - r ^ 2 := by linarith
  have hE' : Real.exp ε₀ = 1 / (1 - r ^ 2) := eq_one_div_of_mul_eq_one_left hE
  have hV' : draftCost ε₀ = 2 * r ^ 2 / ((2 - r ^ 2) * (1 + r)) := by
    rw [eq_div_iff (by positivity)]; linear_combination (2 - r ^ 2) * hV + 2 * ht
  rw [hE', hV']
  refine ⟨?_, ?_, ?_⟩
  · rw [div_mul_div_comm, one_mul, le_div_iff₀ (by positivity), one_mul]
    nlinarith [pow_nonneg hr0 3, pow_nonneg hr0 4]
  · refine mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 ?_)
    nlinarith
  · have h3 : 1 / (1 - r ^ 2) + 1 = (2 - r ^ 2) / (1 - r ^ 2) := by field_simp; ring
    rw [h3]
    have h4 : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
    have h5 : 0 < 1 - r := by linarith
    rw [h4]
    field_simp
    ring

/-- **No common pair**, one token. For `ε₀ > 0`: if an admissible pair has the largest value `1 - e^(-ε₀)` at `ε = 0`, then at each `ε` with
`e^ε > crossLevel ε₀` its value is strictly less than `draftCost ε₀`. -/
theorem no_common_pair (hε₀ : 0 < ε₀) (hp : IsFinLaw p) (hp' : IsFinLaw p') (hq : IsFinLaw q) (h : RatioAdj ε₀ p p')
    (h1 : finHockeyStick 1 (draftView p q) (draftView p' q) = 1 - Real.exp (-ε₀)) {ε : ℝ} (hε : crossLevel ε₀ < Real.exp ε) :
    finHockeyStick (Real.exp ε) (draftView p q) (draftView p' q) < draftCost ε₀ := by
  have hE := Real.exp_pos ε₀
  have hε0 : 0 ≤ ε := Real.one_le_exp_iff.1 ((cross_facts hε₀.le).1.trans hε.le)
  have hW : ¬ draftCost ε₀ ≤ Real.tanh (ε₀ / 2) + (1 - Real.exp (ε - ε₀)) / (Real.exp ε₀ + 1) := by
    rw [draftCost_le_iff hε₀.le ε, not_le, Real.exp_sub, lt_div_iff₀ hE, mul_comm]
    exact hε
  exact (curve_le_of_level_one hε₀.le hp hp' hq h h1 hε0).trans_lt (max_lt (not_le.1 hW) (tanh_lt_draftCost hε₀).1)

/-- `W` in terms of the crossing level. -/
private theorem second_eq (hε₀ : 0 ≤ ε₀) (u : ℝ) : Real.tanh (ε₀ / 2) + (1 - u / Real.exp ε₀) / (Real.exp ε₀ + 1) =
    draftCost ε₀ + (crossLevel ε₀ - u) / (Real.exp ε₀ * (Real.exp ε₀ + 1)) := by
  obtain ⟨-, -, h3⟩ := cross_facts hε₀
  have hE := Real.exp_pos ε₀
  rw [tanh_half]
  field_simp
  linear_combination -h3

/-- For `u ≥ 1` the curve is the one-token value of `isGreatest_draftView_all`. -/
theorem tokenCurve_of_one_le (hε₀ : 0 ≤ ε₀) {u : ℝ} (hu : 1 ≤ u) : tokenCurve ε₀ u =
    max (draftCost ε₀) (Real.tanh (ε₀ / 2) + (1 - u / Real.exp ε₀) / (Real.exp ε₀ + 1)) := by
  obtain ⟨h1, -, -⟩ := cross_facts hε₀
  have hE := Real.exp_pos ε₀
  rw [second_eq hε₀, tokenCurve, max_eq_right (by linarith : 1 - u ≤ 0),
    max_eq_right (by nlinarith : 1 - crossLevel ε₀ * u ≤ 0), mul_zero, add_zero, add_zero]
  rcases le_total (crossLevel ε₀) u with h | h
  · rw [max_eq_right (by linarith), zero_div, add_zero, max_eq_left]
    have := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (by positivity : 0 ≤ Real.exp ε₀ * (Real.exp ε₀ + 1))
    linarith
  · rw [max_eq_left (by linarith), max_eq_right]
    have := div_nonneg (sub_nonneg.2 h) (by positivity : 0 ≤ Real.exp ε₀ * (Real.exp ε₀ + 1))
    linarith

/-- The one-token curve is the exact one-token value: for at least four tokens and each `ε ≥ 0`, `tokenCurve ε₀ (e^ε)` is the largest
hockey-stick value of an admissible pair. (This is `isGreatest_draftView_all` in the notation of this file.) -/
theorem isGreatest_tokenCurve (hΩ : 4 ≤ Fintype.card Ω) (hε₀ : 0 ≤ ε₀) {ε : ℝ} (hε : 0 ≤ ε) :
    IsGreatest {x | ∃ p p' q : Ω → ℝ, IsFinLaw p ∧ IsFinLaw p' ∧ IsFinLaw q ∧ RatioAdj ε₀ p p' ∧
      x = finHockeyStick (Real.exp ε) (draftView p q) (draftView p' q)} (tokenCurve ε₀ (Real.exp ε)) := by
  rw [tokenCurve_of_one_le hε₀ (Real.one_le_exp hε), ← Real.exp_sub]
  exact isGreatest_draftView_all hΩ hε₀ hε

/-- **No single admissible pair attains the one-token curve at two such levels**, for each finite vocabulary and `ε₀ > 0`: not at `ε = 0` and
at an `ε` with `e^ε > crossLevel ε₀` together. -/
theorem not_exists_common_pair (hε₀ : 0 < ε₀) {ε : ℝ} (hε : crossLevel ε₀ < Real.exp ε) :
    ¬ ∃ p p' q : Ω → ℝ, IsFinLaw p ∧ IsFinLaw p' ∧ IsFinLaw q ∧ RatioAdj ε₀ p p' ∧
      finHockeyStick 1 (draftView p q) (draftView p' q) = tokenCurve ε₀ 1 ∧
      finHockeyStick (Real.exp ε) (draftView p q) (draftView p' q) = tokenCurve ε₀ (Real.exp ε) := by
  rintro ⟨p, p', q, hp, hp', hq, h, h1, h2⟩
  obtain ⟨c1, c2⟩ := curve_facts hε₀.le
  have hone : tokenCurve ε₀ 1 = 1 - Real.exp (-ε₀) := by
    rw [tokenCurve_of_one_le hε₀.le le_rfl, c1, max_eq_right]
    have h3 := mul_nonneg (by positivity : 0 ≤ √(1 - Real.exp (-ε₀)) ^ 2 + 2 * √(1 - Real.exp (-ε₀)))
      (sub_nonneg.2 (tanh_le_draftCost hε₀.le))
    linarith
  have h4 := no_common_pair hε₀ hp hp' hq h (h1.trans hone) hε
  rw [h2, tokenCurve_of_one_le hε₀.le ((cross_facts hε₀.le).1.trans hε.le)] at h4
  exact absurd (le_max_left _ _) (not_le.2 h4)

/-- The reflection of the curve. -/
theorem tokenCurve_swap (hε₀ : 0 ≤ ε₀) {u : ℝ} (hu : 0 < u) : tokenCurve ε₀ u = 1 - u + u * tokenCurve ε₀ u⁻¹ := by
  obtain ⟨-, -, h3⟩ := cross_facts hε₀
  have hE := Real.exp_pos ε₀
  have e : ∀ a b : ℝ, max (a - b * u) 0 = a - b * u + u * max (b - a * u⁻¹) 0 := fun a b => by
    rw [mul_max_of_nonneg _ _ hu.le, mul_zero, mul_sub, mul_left_comm, mul_inv_cancel₀ hu.ne', mul_one]
    rcases le_total (a - b * u) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have e1 := e (crossLevel ε₀) 1
  have e2 := e 1 1
  have e3 := e 1 (crossLevel ε₀)
  rw [one_mul] at e1 e2 e3
  rw [one_mul] at e2
  rw [tokenCurve, tokenCurve, e1, e2, e3]
  field_simp
  linear_combination (1 - u) * h3

/-- One token, each finite vocabulary: the curve bounds each pair of the class at each level `u ≥ 0`. -/
theorem token_step (hε₀ : 0 ≤ ε₀) {c : (Ω ⊕ Ω × Ω → ℝ) × (Ω ⊕ Ω × Ω → ℝ)} (hc : c ∈ draftPairs Ω ε₀) {u : ℝ} (hu : 0 ≤ u) :
    finHockeyStick u c.1 c.2 ≤ tokenCurve ε₀ u := by
  have big : ∀ c ∈ draftPairs Ω ε₀, ∀ u : ℝ, 1 ≤ u → finHockeyStick u c.1 c.2 ≤ tokenCurve ε₀ u := by
    rintro _ ⟨p, p', q, hp, hp', hq, h, rfl⟩ u hu
    have hu0 : 0 < u := by linarith
    rw [tokenCurve_of_one_le hε₀ hu, ← Real.exp_log hu0]
    rcases le_total (Real.log u) ε₀ with h1 | h1
    · rw [← Real.exp_sub]
      exact draftView_le_max (Real.log_nonneg hu) h1 hp hp' hq h
    · exact (draftView_le_draftCost hε₀ h1 hp hp' hq h).trans (le_max_left _ _)
  obtain ⟨h1, h2⟩ := isFinLaw_of_mem_draftPairs hc
  rcases le_total 1 u with h | h
  · exact big c hc u h
  rcases hu.eq_or_lt with h0 | h0
  · -- `u = 0`
    obtain ⟨h3, -, h4⟩ := cross_facts hε₀
    have hE := Real.exp_pos ε₀
    have : tokenCurve ε₀ 0 = 1 := by
      rw [tokenCurve]
      simp only [mul_zero, sub_zero]
      rw [max_eq_left (by linarith), max_eq_left zero_le_one, mul_one, add_assoc, sub_add_cancel, h4,
        mul_div_cancel_right₀ _ (by positivity)]
      ring
    rw [← h0, this, ← h1.2, finHockeyStick]
    exact le_of_eq (sum_congr rfl fun i _ => by rw [zero_mul, sub_zero, max_eq_left (h1.1 i)])
  · rw [finHockeyStick_swap h0 h1.2 h2.2, tokenCurve_swap hε₀ h0]
    have hc' : (c.2, c.1) ∈ draftPairs Ω ε₀ := by
      obtain ⟨p, p', q, hp, hp', hq, h, rfl⟩ := hc
      exact ⟨p', p, q, hp', hp, hq, h.symm, rfl⟩
    exact add_le_add_right (mul_le_mul_of_nonneg_left (big _ hc' u⁻¹ ((one_le_inv₀ h0).2 h)) h0.le) _

/-- The same bound for arbitrary weights `x, y ≥ 0` of the two laws. -/
private theorem token_step_mul (hε₀ : 0 ≤ ε₀) {c : (Ω ⊕ Ω × Ω → ℝ) × (Ω ⊕ Ω × Ω → ℝ)} (hc : c ∈ draftPairs Ω ε₀) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : ∑ i, max (x * c.1 i - y * c.2 i) 0 ≤ draftCost ε₀ * x +
      (max (crossLevel ε₀ * x - y) 0 + (Real.exp ε₀ - 1) * max (x - y) 0 + max (x - crossLevel ε₀ * y) 0) /
        (Real.exp ε₀ * (Real.exp ε₀ + 1)) := by
  have hE1 : 1 ≤ Real.exp ε₀ := Real.one_le_exp hε₀
  obtain ⟨-, h2⟩ := isFinLaw_of_mem_draftPairs hc
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0, sum_eq_zero fun i _ => max_eq_right (by linarith [mul_nonneg hy (h2.1 i)]), mul_zero, zero_add]
    have h5 : 0 ≤ Real.exp ε₀ - 1 := by linarith
    positivity
  · have h1 := mul_le_mul_of_nonneg_left (token_step hε₀ hc (div_nonneg hy hx)) hx
    have e : ∀ a b : ℝ, x * max (a - b * (y / x)) 0 = max (a * x - b * y) 0 := fun a b => by
      rw [mul_max_of_nonneg _ _ hx, mul_zero]
      congr 1
      field_simp
    have e1 := e (crossLevel ε₀) 1
    have e2 := e 1 1
    have e3 := e 1 (crossLevel ε₀)
    rw [one_mul, one_mul] at e1 e2
    rw [one_mul] at e2 e3
    rw [finHockeyStick, mul_sum] at h1
    refine (le_of_eq (sum_congr rfl fun i _ => ?_)).trans (h1.trans (le_of_eq ?_))
    · rw [mul_max_of_nonneg _ _ hx, mul_zero]
      congr 1
      field_simp
    · rw [tokenCurve, ← e1, ← e2, ← e3]
      ring

/-- **Two adaptive tokens, the upper bound**, for each finite vocabulary and each `ε` with `e^ε ≥ crossLevel ε₀`. The two numbers belong to the two
first pairs of `exists_equality_four` and `exists_equality_three`; by `draftView_mixture` each other first pair is not better than a mixture. -/
theorem two_tokens_le [DecidableEq Ω] (hε₀ : 0 ≤ ε₀) {ε : ℝ} (hε : crossLevel ε₀ ≤ Real.exp ε) :
    max (1 - (1 - draftCost ε₀) ^ 2)
      (Real.tanh (ε₀ / 2) + (tokenCurve ε₀ (Real.exp (ε - ε₀)) + draftCost ε₀) / (Real.exp ε₀ + 1)) ∈
      upperBounds (adaptiveValues (draftPairs Ω ε₀) 2 ε) := by
  rintro _ ⟨P, Q, hC, S, rfl⟩
  obtain ⟨hs1, hsE, hsum⟩ := cross_facts hε₀
  have hE1 : 1 ≤ Real.exp ε₀ := Real.one_le_exp hε₀
  have hu0 := Real.exp_pos ε
  have hc0 := hC []
  obtain ⟨l1, l2⟩ := isFinLaw_of_mem_draftPairs hc0
  -- the second token
  have h1 : ∑ y ∈ S, transcriptLaw P 2 y - Real.exp ε * ∑ y ∈ S, transcriptLaw Q 2 y ≤
      ∑ i, (draftCost ε₀ * P [] i + (max (crossLevel ε₀ * P [] i - Real.exp ε * Q [] i) 0 +
        (Real.exp ε₀ - 1) * max (P [] i - Real.exp ε * Q [] i) 0 +
        max (P [] i - crossLevel ε₀ * (Real.exp ε * Q [] i)) 0) / (Real.exp ε₀ * (Real.exp ε₀ + 1))) := by
    refine (le_finHockeyStick _ _ _ S).trans ?_
    rw [finHockeyStick, ← (finTwoArrowEquiv _).symm.sum_comp, Fintype.sum_prod_type]
    refine sum_le_sum fun i _ => ?_
    refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_))
      (token_step_mul hε₀ (hC [i]) (l1.1 i) (mul_nonneg hu0.le (l2.1 i)))
    simp [transcriptLaw, finTwoArrowEquiv, mul_assoc]
  refine h1.trans ?_
  rw [sum_add_distrib, ← mul_sum, l1.2, mul_one, ← sum_div, sum_add_distrib, sum_add_distrib, ← mul_sum]
  -- the first token: three levels of one pair
  obtain ⟨p, p', q, hp, hp', hq, h, hpq⟩ := hc0
  obtain ⟨hP, hQ⟩ := Prod.mk.inj hpq
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := draftView_mixture hε₀ hp hp' hq h
  rw [← hP, ← hQ] at hθ
  have hs0 : 0 < crossLevel ε₀ := by linarith
  have a1 := mul_le_mul_of_nonneg_left (hθ (Real.exp ε / crossLevel ε₀) ((one_le_div hs0).2 hε)) hs0.le
  have a2 := mul_le_mul_of_nonneg_left (hθ (Real.exp ε) (hs1.trans hε)) (sub_nonneg.2 hE1)
  have a3 := hθ (crossLevel ε₀ * Real.exp ε) (by nlinarith)
  have b1 : ∑ i, max (crossLevel ε₀ * P [] i - Real.exp ε * Q [] i) 0 =
      crossLevel ε₀ * finHockeyStick (Real.exp ε / crossLevel ε₀) (P []) (Q []) := by
    rw [finHockeyStick, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_max_of_nonneg _ _ hs0.le, mul_zero]
    congr 1
    field_simp
  have b3 : ∑ i, max (P [] i - crossLevel ε₀ * (Real.exp ε * Q [] i)) 0 =
      finHockeyStick (crossLevel ε₀ * Real.exp ε) (P []) (Q []) := by simp only [finHockeyStick, mul_assoc]
  rw [b1, b3]
  change _ + (_ + (Real.exp ε₀ - 1) * finHockeyStick (Real.exp ε) (P []) (Q []) + _) / _ ≤ _
  have hD : 0 < Real.exp ε₀ * (Real.exp ε₀ + 1) := by positivity
  refine (add_le_add_right (div_le_div_of_nonneg_right (add_le_add (add_le_add a1 a2) a3) hD.le) _).trans ?_
  -- the bound is a mixture of the two numbers
  have w : ∀ v : ℝ, max (Real.tanh (ε₀ / 2) + (1 - v / Real.exp ε₀) / (Real.exp ε₀ + 1)) (Real.tanh (ε₀ / 2)) =
      Real.tanh (ε₀ / 2) + max (1 - v / Real.exp ε₀) 0 / (Real.exp ε₀ + 1) := fun v => by
    rw [← max_div_div_right (by positivity), zero_div, ← max_add_add_left, add_zero]
  rw [w, w, w]
  have c1 : crossLevel ε₀ * max (1 - Real.exp ε / crossLevel ε₀ / Real.exp ε₀) 0 =
      max (crossLevel ε₀ - Real.exp (ε - ε₀)) 0 := by
    rw [mul_max_of_nonneg _ _ hs0.le, mul_zero, Real.exp_sub]
    congr 1
    field_simp
  have c3 : 1 - crossLevel ε₀ * Real.exp ε / Real.exp ε₀ = 1 - crossLevel ε₀ * Real.exp (ε - ε₀) := by
    rw [Real.exp_sub]; ring
  have key : draftCost ε₀ + (crossLevel ε₀ * ((1 - θ) * draftCost ε₀ + θ * (Real.tanh (ε₀ / 2) +
        max (1 - Real.exp ε / crossLevel ε₀ / Real.exp ε₀) 0 / (Real.exp ε₀ + 1))) +
      (Real.exp ε₀ - 1) * ((1 - θ) * draftCost ε₀ + θ * (Real.tanh (ε₀ / 2) +
        max (1 - Real.exp ε / Real.exp ε₀) 0 / (Real.exp ε₀ + 1))) +
      ((1 - θ) * draftCost ε₀ + θ * (Real.tanh (ε₀ / 2) +
        max (1 - crossLevel ε₀ * Real.exp ε / Real.exp ε₀) 0 / (Real.exp ε₀ + 1)))) / (Real.exp ε₀ * (Real.exp ε₀ + 1)) =
      (1 - θ) * (1 - (1 - draftCost ε₀) ^ 2) +
        θ * (Real.tanh (ε₀ / 2) + (tokenCurve ε₀ (Real.exp (ε - ε₀)) + draftCost ε₀) / (Real.exp ε₀ + 1)) := by
    rw [tokenCurve, ← c1, c3, ← Real.exp_sub, tanh_half]
    generalize max (1 - Real.exp ε / crossLevel ε₀ / Real.exp ε₀) 0 = m₁
    generalize max (1 - Real.exp (ε - ε₀)) 0 = m₂
    generalize max (1 - crossLevel ε₀ * Real.exp (ε - ε₀)) 0 = m₃
    have hs : crossLevel ε₀ = (1 - draftCost ε₀) * (Real.exp ε₀ * (Real.exp ε₀ + 1)) - Real.exp ε₀ := by linarith
    have hEp := Real.exp_pos ε₀
    rw [hs]
    field_simp
    ring
  rw [key]
  have d1 := mul_le_mul_of_nonneg_left (le_max_left (1 - (1 - draftCost ε₀) ^ 2)
    (Real.tanh (ε₀ / 2) + (tokenCurve ε₀ (Real.exp (ε - ε₀)) + draftCost ε₀) / (Real.exp ε₀ + 1))) (sub_nonneg.2 hθ1)
  have d2 := mul_le_mul_of_nonneg_left (le_max_right (1 - (1 - draftCost ε₀) ^ 2)
    (Real.tanh (ε₀ / 2) + (tokenCurve ε₀ (Real.exp (ε - ε₀)) + draftCost ε₀) / (Real.exp ε₀ + 1))) hθ0
  linarith

/-- Some pair of the class and some event attain the one-token curve at the level `u > 0`. -/
theorem exists_attain (hΩ : 4 ≤ Fintype.card Ω) (hε₀ : 0 ≤ ε₀) {u : ℝ} (hu : 0 < u) :
    ∃ c ∈ draftPairs Ω ε₀, ∃ A : Finset (Ω ⊕ Ω × Ω), ∑ i ∈ A, c.1 i - u * ∑ i ∈ A, c.2 i = tokenCurve ε₀ u := by
  have big : ∀ u : ℝ, 1 ≤ u → ∃ p p' q : Ω → ℝ, IsFinLaw p ∧ IsFinLaw p' ∧ IsFinLaw q ∧ RatioAdj ε₀ p p' ∧
      finHockeyStick u (draftView p q) (draftView p' q) = tokenCurve ε₀ u := fun u hu => by
    obtain ⟨p, p', q, hp, hp', hq, h, e⟩ := (isGreatest_draftView_all hΩ hε₀ (Real.log_nonneg hu)).1
    refine ⟨p, p', q, hp, hp', hq, h, ?_⟩
    rw [Real.exp_sub, Real.exp_log (by linarith)] at e
    rw [tokenCurve_of_one_le hε₀ hu]
    exact e.symm
  have fin : ∀ c ∈ draftPairs Ω ε₀, finHockeyStick u c.1 c.2 = tokenCurve ε₀ u →
      ∃ c ∈ draftPairs Ω ε₀, ∃ A : Finset (Ω ⊕ Ω × Ω), ∑ i ∈ A, c.1 i - u * ∑ i ∈ A, c.2 i = tokenCurve ε₀ u :=
    fun c hc e => ⟨c, hc, _, (finHockeyStick_eq_sum u c.1 c.2).symm.trans e⟩
  rcases le_total 1 u with h1 | h1
  · obtain ⟨p, p', q, hp, hp', hq, h, e⟩ := big u h1
    exact fin (_, _) ⟨p, p', q, hp, hp', hq, h, rfl⟩ e
  · obtain ⟨p, p', q, hp, hp', hq, h, e⟩ := big u⁻¹ ((one_le_inv₀ hu).2 h1)
    refine fin (_, _) ⟨p', p, q, hp', hp, hq, h.symm, rfl⟩ ?_
    rw [finHockeyStick_swap hu (isFinLaw_draftView hp' hq).2 (isFinLaw_draftView hp hq).2, e, ← tokenCurve_swap hε₀ hu]

/-- Three outcomes of the three-token example of `exists_draftView_ge_three`. -/
private theorem exists_outcomes (hΩ : 3 ≤ Fintype.card Ω) (hε₀ : 0 ≤ ε₀) :
    ∃ c ∈ draftPairs Ω ε₀, ∃ i₁ i₂ i₃ : Ω ⊕ Ω × Ω, i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
      c.1 i₁ = Real.tanh (ε₀ / 2) ∧ c.2 i₁ = 0 ∧
      c.1 i₂ = 1 / (Real.exp ε₀ + 1) ∧ c.2 i₂ = 1 / (Real.exp ε₀ * (Real.exp ε₀ + 1)) ∧
      c.1 i₃ = 1 / (Real.exp ε₀ + 1) ∧ c.2 i₃ = Real.exp ε₀ / (Real.exp ε₀ + 1) := by
  classical
  obtain ⟨f⟩ : Nonempty (Fin 3 ↪ Ω) := Function.Embedding.nonempty_of_card_le (by simpa using hΩ)
  have hf := f.injective
  have h01 : f 0 ≠ f 1 := hf.ne (by decide)
  have h02 : f 0 ≠ f 2 := hf.ne (by decide)
  have h12 : f 1 ≠ f 2 := hf.ne (by decide)
  have hE : 1 ≤ Real.exp ε₀ := Real.one_le_exp hε₀
  rw [tanh_half]
  generalize hEE : Real.exp ε₀ = E at *
  have hE0 : 0 < E := by linarith
  have hE1 : 0 < E + 1 := by linarith
  have hEm : 0 ≤ E - 1 := by linarith
  -- a function with three values
  set g : ℝ → ℝ → ℝ → Ω → ℝ := fun a b c x => (if x = f 0 then a else 0) + (if x = f 1 then b else 0) + (if x = f 2 then c else 0)
    with hg
  have g0 : ∀ a b c, g a b c (f 0) = a := fun a b c => by simp [hg, h01, h02]
  have g1 : ∀ a b c, g a b c (f 1) = b := fun a b c => by simp [hg, h01.symm, h12]
  have g2 : ∀ a b c, g a b c (f 2) = c := fun a b c => by simp [hg, h02.symm, h12.symm]
  have law : ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 → IsFinLaw (g a b c) := fun {a b c} ha hb hc h => by
    refine ⟨fun x => ?_, ?_⟩
    · simp only [hg]
      split_ifs <;> positivity
    · simp only [hg]
      rw [sum_add_distrib, sum_add_distrib]
      simpa using h
  have lP : IsFinLaw (g (1 / (E + 1)) (1 / (E + 1)) ((E - 1) / (E + 1))) :=
    law (by positivity) (by positivity) (by positivity) (by field_simp; ring)
  have lP' : IsFinLaw (g (E / (E + 1)) (1 / (E * (E + 1))) ((E - 1) / (E * (E + 1)))) :=
    law (by positivity) (by positivity) (by positivity) (by field_simp; ring)
  have lQ : IsFinLaw (g (E / (E + 1)) (1 / (E + 1)) 0) := law (by positivity) (by positivity) le_rfl (by field_simp; ring)
  have hadj : RatioAdj ε₀ (g (1 / (E + 1)) (1 / (E + 1)) ((E - 1) / (E + 1)))
      (g (E / (E + 1)) (1 / (E * (E + 1))) ((E - 1) / (E * (E + 1)))) := by
    have key : ∀ a b : ℝ, 0 ≤ a → b = E * a → a ≤ E * b ∧ b ≤ E * a := fun a b ha hb => by
      have h1 : a ≤ b := hb ▸ le_mul_of_one_le_left ha hE
      exact ⟨h1.trans (le_mul_of_one_le_left (ha.trans h1) hE), hb.le⟩
    have k0 := key (1 / (E + 1)) (E / (E + 1)) (by positivity) (mul_one_div _ _).symm
    have k1 := (key (1 / (E * (E + 1))) (1 / (E + 1)) (by positivity) (by field_simp)).symm
    have k2 := (key ((E - 1) / (E * (E + 1))) ((E - 1) / (E + 1)) (by positivity) (by field_simp)).symm
    intro x
    rw [hEE]
    by_cases x0 : x = f 0
    · rw [x0, g0, g0]; exact k0
    by_cases x1 : x = f 1
    · rw [x1, g1, g1]; exact k1
    by_cases x2 : x = f 2
    · rw [x2, g2, g2]; exact k2
    simp [hg, x0, x1, x2]
  have v1 : 1 / (E * (E + 1)) ≤ 1 / (E + 1) := one_div_le_one_div_of_le hE1 (le_mul_of_one_le_left hE1.le hE)
  have v2 : 1 / (E + 1) ≤ E / (E + 1) := by gcongr
  have v3 : E / (E + 1) - 1 / (E + 1) = (E - 1) / (E + 1) := by ring
  have hZ : gap (g (1 / (E + 1)) (1 / (E + 1)) ((E - 1) / (E + 1))) (g (E / (E + 1)) (1 / (E + 1)) 0) = (E - 1) / (E + 1) := by
    have : ∀ x, max (g (1 / (E + 1)) (1 / (E + 1)) ((E - 1) / (E + 1)) x - g (E / (E + 1)) (1 / (E + 1)) 0 x) 0 =
        if x = f 2 then (E - 1) / (E + 1) else 0 := fun x => by
      by_cases x2 : x = f 2
      · rw [x2, g2, g2, sub_zero, ite_eq_left rfl, max_eq_left (by positivity)]
      rw [ite_eq_right x2]
      refine max_eq_right (sub_nonpos.2 ?_)
      by_cases x0 : x = f 0
      · rw [x0, g0, g0]; exact v2
      by_cases x1 : x = f 1
      · rw [x1, g1, g1]
      simp [hg, x0, x1, x2]
    rw [gap, sum_congr rfl fun x _ => this x]
    simp
  refine ⟨(_, _), ⟨_, _, _, lP, lP', lQ, hadj, rfl⟩, .inr (f 0, f 2), .inl (f 1), .inl (f 0), by simp, by simp,
    by simp [h01.symm], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only
    rw [draftView_inr lP lQ, hZ, g0, g0, g2, g2, v3, sub_zero, max_eq_left (by positivity), mul_self_div_self]
  · simp only
    rw [draftView_inr lP' lQ, g0, g0, sub_self, max_self, zero_mul, zero_div]
  · simp only
    rw [draftView_inl lP lQ, g1, g1, min_self]
  · simp only
    rw [draftView_inl lP' lQ, g1, g1, min_eq_left v1]
  · simp only
    rw [draftView_inl lP lQ, g0, g0, min_eq_left v2]
  · simp only
    rw [draftView_inl lP' lQ, g0, g0, min_self]

/-- A strategy for two steps: the first pair `c`, then the pair `d i` and the event `A i` after the outcome `i`. -/
theorem two_step_value {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Set ((ι → ℝ) × (ι → ℝ))} {c : (ι → ℝ) × (ι → ℝ)} (hc : c ∈ C)
    {d : ι → (ι → ℝ) × (ι → ℝ)} (hd : ∀ i, d i ∈ C) (A : ι → Finset ι) (ε : ℝ) :
    ∑ i, (c.1 i * ∑ j ∈ A i, (d i).1 j - Real.exp ε * (c.2 i * ∑ j ∈ A i, (d i).2 j)) ∈ adaptiveValues C 2 ε := by
  let F : (ι → ℝ) → (ι → ι → ℝ) → List ι → ι → ℝ := fun a b h => match h with
    | [] => a
    | i :: _ => b i
  have hF : ∀ (a : ι → ℝ) (b : ι → ι → ℝ), ∑ y ∈ univ.filter (fun y : Fin 2 → ι => y 1 ∈ A (y 0)), transcriptLaw (F a b) 2 y =
      ∑ i, a i * ∑ j ∈ A i, b i j := fun a b => by
    rw [sum_filter, ← (finTwoArrowEquiv _).symm.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    simp [transcriptLaw, F, finTwoArrowEquiv, mul_sum]
  refine ⟨F c.1 fun i => (d i).1, F c.2 fun i => (d i).2, fun h => ?_, univ.filter fun y => y 1 ∈ A (y 0), ?_⟩
  · cases h with
    | nil => exact hc
    | cons i l => exact hd i
  · rw [hF, hF, sum_sub_distrib, mul_sum]

/-- **Two adaptive tokens, a lower bound for each real `ε`**, for at least four tokens in the vocabulary. For the second number the first pair is
the example of `exists_draftView_ge_three`, and the second pair depends on the first outcome. -/
theorem exists_two_tokens_ge [DecidableEq Ω] (hΩ : 4 ≤ Fintype.card Ω) (hε₀ : 0 ≤ ε₀) (ε : ℝ) :
    ∃ x ∈ adaptiveValues (draftPairs Ω ε₀) 2 ε, max (1 - (1 - draftCost ε₀) ^ 2)
      (Real.tanh (ε₀ / 2) + (tokenCurve ε₀ (Real.exp (ε - ε₀)) + draftCost ε₀) / (Real.exp ε₀ + 1)) ≤ x := by
  have hE1 : 1 ≤ Real.exp ε₀ := Real.one_le_exp hε₀
  -- the first number: use a large level
  have n1 : ∃ x ∈ adaptiveValues (draftPairs Ω ε₀) 2 ε, 1 - (1 - draftCost ε₀) ^ 2 ≤ x := by
    obtain ⟨P, Q, hC, S, e⟩ := (isGreatest_draftView_adaptive hΩ hε₀ 2 (le_max_left (((2 : ℕ) : ℝ) * ε₀) ε)).1
    refine ⟨_, ⟨P, Q, hC, S, rfl⟩, ?_⟩
    rw [e]
    refine sub_le_sub_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (le_max_right _ _)) ?_) _
    exact sum_nonneg fun y _ => transcriptLaw_nonneg (fun l _ => (isFinLaw_of_mem_draftPairs (hC l)).2.1) y
  -- the second number
  have n2 : ∃ x ∈ adaptiveValues (draftPairs Ω ε₀) 2 ε,
      Real.tanh (ε₀ / 2) + (tokenCurve ε₀ (Real.exp (ε - ε₀)) + draftCost ε₀) / (Real.exp ε₀ + 1) ≤ x := by
    obtain ⟨c, hc, i₁, i₂, i₃, h12, h13, h23, p1, q1, p2, q2, p3, q3⟩ := exists_outcomes (Ω := Ω) (by omega) hε₀
    obtain ⟨d₂, hd₂, A₂, e₂⟩ := exists_attain hΩ hε₀ (Real.exp_pos (ε - ε₀))
    obtain ⟨d₃, hd₃, A₃, e₃⟩ := exists_attain hΩ hε₀ (Real.exp_pos (ε + ε₀))
    refine ⟨_, two_step_value hc (d := fun i => if i = i₂ then d₂ else d₃) (fun i => by split_ifs <;> assumption)
      (fun i => if i = i₁ then univ else if i = i₂ then A₂ else if i = i₃ then A₃ else ∅) ε, ?_⟩
    rw [← sum_subset (subset_univ {i₁, i₂, i₃}) fun i _ hi => ?_]
    · rw [sum_insert (by simp [h12, h13]), sum_insert (by simp [h23]), sum_singleton]
      simp only [ite_true, ite_eq_right h12, ite_eq_right h12.symm, ite_eq_right h13.symm, ite_eq_right h23.symm]
      rw [(isFinLaw_of_mem_draftPairs hd₃).1.2, p1, q1, p2, q2, p3, q3]
      have hV : draftCost ε₀ ≤ tokenCurve ε₀ (Real.exp (ε + ε₀)) := by
        have h5 : 0 ≤ Real.exp ε₀ - 1 := by linarith
        rw [tokenCurve]
        exact le_add_of_nonneg_right (by positivity)
      rw [← e₃] at hV
      rw [← e₂, mul_one, zero_mul, mul_zero, sub_zero]
      refine add_le_add_right ?_ _
      rw [Real.exp_add] at hV
      rw [Real.exp_sub, add_div]
      refine add_le_add (le_of_eq ?_) ((div_le_div_of_nonneg_right hV (by positivity)).trans (le_of_eq ?_))
      · field_simp
      · field_simp
    · simp only [mem_insert, mem_singleton, not_or] at hi
      simp [hi.1, hi.2.1, hi.2.2]
  obtain ⟨x, hx, h1⟩ := n1
  obtain ⟨y, hy, h2⟩ := n2
  rcases le_total x y with h | h
  · exact ⟨y, hy, max_le (h1.trans h) h2⟩
  · exact ⟨x, hx, max_le h1 (h2.trans h)⟩

/-- **Two adaptive tokens, the exact value**, for at least four tokens in the vocabulary and each `ε` with `e^ε ≥ crossLevel ε₀`. The largest value
`P(S) - e^ε Q(S)` over all adaptive choices and all events is `max(1 - (1 - V)², t + (G(e^(ε - ε₀)) + V) / (e^ε₀ + 1))`, where `G` is the
one-token curve `tokenCurve ε₀`. The value for `1 ≤ e^ε < crossLevel ε₀` is open. -/
theorem isGreatest_two_tokens [DecidableEq Ω] (hΩ : 4 ≤ Fintype.card Ω) (hε₀ : 0 ≤ ε₀) {ε : ℝ} (hε : crossLevel ε₀ ≤ Real.exp ε) :
    IsGreatest (adaptiveValues (draftPairs Ω ε₀) 2 ε) (max (1 - (1 - draftCost ε₀) ^ 2)
      (Real.tanh (ε₀ / 2) + (tokenCurve ε₀ (Real.exp (ε - ε₀)) + draftCost ε₀) / (Real.exp ε₀ + 1))) := by
  have hub := two_tokens_le (Ω := Ω) hε₀ hε
  obtain ⟨x, hx, h⟩ := exists_two_tokens_ge hΩ hε₀ ε
  exact ⟨le_antisymm h (hub hx) ▸ hx, hub⟩

end TwoPairs

end SpecDecoding

end DPLean
