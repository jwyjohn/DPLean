# Referee check of round 12: speculative decoding with visible rejected drafts (Claude Opus 5.6, 25 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan12.md`; its claim names differ from the theorem names of the final document `docs/训练程序的细节、评委与版本、提前停止与三个公开问题.md`. Claims that are not in the final document were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan12_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper or reads the code of a public program, the comparison is the reviewer's reading; a person should compare it with the source before any outside use. This repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

Question file: `reviews/prompt_scan12_specdec_check.txt` (claims S1 to S6). Note: Section 3 of `scan12_own_open.md`. My scripts: `scratch/night12/opus_s12_specdec/`. I ran no script of the scout; I looked at two of them (`spec_t2_search.py`, `spec_t2_run.py`) after my own searches.

**Order of reading.** Library file (docstring and statements) first, then web pages of arXiv 2411.01076 and 2610.38126, then the note. The claims S1 to S6 were already visible in the question file. The web pages were read through a summarising tool, not word by word.

**Setting for all claims.** `ε₀ > 0`, `E = e^ε₀`. `Ω` is a finite vocabulary. `p, p', q` are laws on `Ω` with `p ≤ E p'` and `p' ≤ E p` for each token (`RatioAdj`, a symmetric relation: it is the guarantee of the target model for one token, and it can come from add/remove, replacement or zero-out). The draft law `q` is public and equal for both data sets. One draft token for each step. The observer sees the output token, the accept bit and the rejected draft (view B). `T` is fixed. Exact real arithmetic.

Notation of the note: `r = √(1-1/E)`, `t = tanh(ε₀/2)`, `V = 2t/(1+r)`, `c = E-1`, `K = r²+2r`, `κ = (1+r)²`, `s* = e^{ε*} = E(1+2r)/κ`, `m = 1/(E(E+1))`. `H[u] = Σ(P-uQ)₊`, `H'[u] = Σ(Q-uP)₊`. `R_T = 1-(1-V)^T`. `F_T(u)` is the exact `T`-token value at the level `u = e^ε`.

## 1. Verdict table

| Claim | Correctness | Attained? | Prior art | Collision risk |
|---|---|---|---|---|
| **S1** `H[1] + (r²+2r) H[E] ≤ 2t(1+r)` | **FULLY PROVED.** Each case, each end point and each identity re-derived. Region of Case II complete. Excess at most `0` in 54 general searches | Yes, by both example pairs (3 and 4 tokens) | NOT FOUND | low |
| **S2** one `θ` for all `ε ≥ 0` | **FULLY PROVED** (from S1) | – | NOT FOUND | low |
| **S3** no single worst pair | **FULLY PROVED**, also for limits | – | NOT FOUND | low |
| **S4** two tokens, `ε ≥ ε*` | **FULLY PROVED** | Yes, with at least 4 tokens | NOT FOUND | low |
| **S5** five-point account, exact for `ε ≥ Tε*` | **FULLY PROVED**. The upper bound holds for each vocabulary; "exact" needs 4 tokens | Yes for `ε ≥ Tε*` | Composition KNOWN (2106.08567, Theorem 10; v1 June 2021). The pair and the range: NOT FOUND | low |
| **S6** recursion for `T`, `ε ≥ (T-2)ε₀+ε*` | **FULLY PROVED, and it becomes simpler** (Section 5): for `T ≥ 3` the second recursion never wins. The value is just `1-(1-V)^T` | Yes | NOT FOUND | low |
| Note, "Open": at `ε₀ = 1`, `ε = 0` "a different pair" gives 0.82153 | **Correction.** The pair of `W` itself gives 0.821533 | Yes | – | – |
| Note: "in all tested cases the gap is less than 0.021" | True for the note's table. **Not general**: 0.0238 for `ε₀ = 0.3`, `T = 5`, `ε = 0` | – | – | – |
| **New, mine**: S4 formula for `T = 2` and **all** `ε ≥ 0` | **ONLY NUMERIC**, reduced to one inequality J (Section 6) | Lower bound attained | NOT FOUND | low |

## 2. S1

### 2.1 Facts against the library

* **F1.** `min(p,q) = q-A`, so `(min(p,q)-min(p',q))₊ = (A'-A)₊`. Correct.
* **F2.** `p-q = B-A`. For `p > p'`, `p-p' = (B-B')+(A'-A)` with both terms `≥ 0`; for `p ≤ p'` both positive parts are 0. So `a'+b(1) = Σ(p-p')₊ ≤ t` (`gap_le_tanh`). `a ≤ t` by the exchanged pair.
* **F3.** Token by token, left side `≤ c·min(p,q)`:
  `p ≤ p'`: only `(A-A')₊ = min(p',q)-min(p,q) ≤ (E-1)min(p,q)`. `p > p'`, `q ≤ p'`: `p-q-E(p'-q) ≤ cq`. `p' < q ≤ p`: `(p-q)+E(q-p') ≤ cq`. `q > p`: `E(p-p') ≤ (E-1)p`. All use only `p ≤ Ep'` or `p' ≤ Ep`. Correct.
* **F4.** `b` is a sum of convex functions, `b(0) = Z`. Correct.
* **F5.** This is `reject_sum_le` (private) of the library, with `l Z' ≤ u Z`, plus the accepted part, which is `a'` for `u = 1` and `0` for `u = E`. Correct.

### 2.2 The cases

* **Degenerate.** `Z = 0`: `H[E] = 0`, `H[1] ≤ r² ≤ κV`. `Z' = 0`: `q = p'`, both values `≤ t`, and `κt ≤ κV`. Correct.
* **Case III (`ρ < 1`).** `(Z-a) = (Z'-a') ≤ Z'` gives `(1-ρ)(Z-a) ≤ a'-a`. Hence `H[E] ≤ t`. `H[1] ≤ r²` is `draftView_le_max` at `ε = 0`, because `W(0) = r² ≥ V`. Correct.
* **Case I.** The three steps are right. In step 1, `f ≤ Z` uses `a, b ≤ Z`: `f = Z-(Z-a)(Z-b)/Z`. In step 3, `y ≥ c(Z-t)` uses `c-2t = ct`. The discriminant is `(g-1)²τ(τ-t) ≤ 0`. For `1 ≤ ρ ≤ E` the choice `b = min(t-a', Z)` satisfies all four conditions.
* **Case II.** `H[E] ≤ a+(t-a'-D)x`, `H[1] ≤ a'+a+(t-a')x` (the term `λDx` is dropped, `x ≥ 0`). The rescaled claim is exactly `Q ≥ 0`, with `ζ = cZ/t > 0`.
  *Is the region complete?* It contains the consequences of `ρ ≥ 1`, `b(E) ≥ 0`, `a ≤ Z`, `ρ ≤ E`, `D ≥ 0`. A larger region only makes the claim stronger, so no missing constraint can hurt.
  *Concavity.* The coefficient of `α²` in `Q` is `-cK < 0`. So for fixed `(η,δ)` the minimum is at an end of the interval `[max(0, 1-δ-(1+E)η), min(1-η, 1-δ, (Eη+δ)/c)]`. These are L1, L2, U2, U1, U3. No end is missing.

| End | Check | Result |
|---|---|---|
| U1 (`η ≤ δ`) | identity; `X ≥ 0` gives `η+δ ≥ r²`; coefficients `κ, 1+EK ≥ 1` | right |
| U2 (`δ ≤ η`) | identity; for `η < r²` uses `2Eη ≥ (2E-1)η+δ ≥ c`. For `η ≥ r²` all terms are `≥ 0` (the note does not say this) | right |
| U3 | `α ≤ 1-δ` and `cα = Eη+δ` give `Eα ≤ Eη+1` | right |
| L2 | identity `Q = η·ℓ`; three vertex values | right |
| L1 (i) | `Q(δ₀) = E(1-r-r²)²η(1-η)`; `Q` convex in `δ` | right |
| L1 (ii) | `Q(0) = ((1+r)η-r)²` | right |
| L1 (iii), `r+r² < 1` | `η_b ≥ 1/(1+E)` is the same as `r²(1+E) ≤ 1` | right |
| L1 (iii), `r+r² ≥ 1` | affine comparison on `[η_b, η_a]`. `Kc ≥ 1` and `N₁ ≥ 4+2r`, with equality at the golden ratio (checked exactly), and both sides increase in `r`. At `η_b` one needs `η_b ≤ 1`; it follows from `N₁ ≥ 4+2r`. The identity for `Q(δ₀)` is algebraic, so it is valid also for `δ₀(η_b) < 0` | right |

All identities pass in my own sympy script `ref_algebra.py`. The note's formula for the vertex, `δ_v > δ₀ ⇔ (N₁-2)η > 2r`, is right.

### 2.3 General search

`ref_s1_search.py`: differential evolution over **all** admissible triples (`p'` free, `p` free in the ratio box, `q` free, zeros permitted). 4, 5, 6 tokens; `ε₀ ∈ {0.1, 0.5, 0.96, 1, 2, 4}` (0.96 is near the golden-ratio point); two random starts and one start near the example pairs. Largest excess over the bound: `0.0`. In most runs the bound is reached to `10⁻⁹` also from random starts; the worst run stops `3.5·10⁻⁶` below.

## 3. S2 and S3

**S2.** `θ = min(1, (V-H[E])/(V-t))`, `H[E] ≤ V`. The right side is `(1-θ)V+θ max(W,t)`, affine in `u` on `[1,E]`. At `u = E` it is `(1-θ)V+θt ≥ H[E]`. At `u = 1`: if `θ < 1`, S1 gives `H[1] ≤ κV-K H[E] = V+θK(V-t) = V+θ(r²-V)`; if `θ = 1`, use `H[1] ≤ r²`. `H` is convex in between and nonincreasing after `E`. Correct. It contains `draftView_le_max` and `draftView_le_draftCost`.

**S3.** `H[1] = r²` in S1 gives `H[E] ≤ t`; convexity gives `H[e^ε] ≤ max(W(ε), t) < V` for `ε > ε*`. The admissible set for a fixed vocabulary has the same closed inequality S1, so limits do not help. For `0 < ε ≤ ε*` the pair of `W` does attain the curve together with `ε = 0`; the claim is only about `ε > ε*`, as the note says.

## 4. S4 and S5

**`G` as hinges.** `G(u) = V + m(s*-u)₊ + (E-1)m(1-u)₊ + m(1-s*u)₊` for all `u ≥ 0`. I checked the slopes `0, -m, -1/(E+1), -(1-V)` and `G(0) = 1`, which is `V+m(s*+E) = 1`. For `u < 1`, `G(u) = 1-u+uG(1/u)` is the exact one-token value, because the relation is symmetric (`finHockeyStick_swap`), and it is attained by an exchanged pair.

**S4.** For a first pair `(P,Q)` the best continuation gives `Σ_o P(o)G(uQ(o)/P(o)) = V+m(s*H[u/s*]+(E-1)H[u]+H[us*])`. For `u ≥ s*` the three levels are `≥ 1`. S2 with one `θ` bounds this by a convex combination of two numbers: for the pair of `V`, `V+mV(s*+E) = 1-(1-V)²`; for the pair of `W`, `t+(G(u/E)+G(uE))/(E+1)` with `G(uE) = V`. Both are attained: the class is closed under a choice that depends on the history, and each level is attained by one pair with 4 tokens. Values at `ε₀ = ε = 1`: `0.7705922`. The library's formula `(V+E-1/E)/(E+1)` is the same number.

`ref_s4_search.py` (4 and 5 tokens, four `ε₀`, six `ε`): largest excess `1.1·10⁻¹⁶`.

**When does the first pair `W` win? (new, closed form.)** Let `x = (1-V)(E+1) = 2-r²/κ`. Then `F_2(e^ε) = R_2` exactly for `ε ≥ ε₂`, where `ε₂ ≥ ε*` solves `G(e^{ε-ε₀}) = V+x(V-t)`. Let `y = xc/κ`. Then `e^{ε₂-ε₀} = s*-y` if this is `≥ 1`, else `(s*+c-y)/E`; and `ε₂ = ε*` if `r⁴+4r³+5r² ≤ 1`, that is `ε₀ ≤ 0.1617`. So for `ε₀ ≤ 0.1617` the value for two tokens is `1-(1-V)²` for each `ε ≥ ε*`. `ε₂ = 0.2282, 0.4693, 1.2014, 2.9711` for `ε₀ = 0.3, 0.5, 1, 2`.

**S5.** The masses of `P*` add to `V+m(s*+E) = 1`. Its curve is the hinge formula for `G`, so it is exact for all real `ε`. Adaptive composition, without division: let `Φ_T(x,y) = Σ_w (xP*^T(w)-yQ*^T(w))₊`. One token: `Σ_i (xP_i-yQ_i)₊ ≤ Φ_1(x,y)` for all `x,y ≥ 0`. Induction: `Σ_i Φ_T(xP_i,yQ_i) = Σ_w Σ_i (xP*^T(w)P_i-yQ*^T(w)Q_i)₊ ≤ Σ_w Φ_1(xP*^T(w),yQ*^T(w)) = Φ_{T+1}(x,y)`. So the function `G` for **all** `u ≥ 0` is needed, also `u < 1`; one constant is not sufficient. For `u ≥ s*^T` only the words with a point of `Q*`-mass 0 count, and their `P*`-mass is `R_T`. The lower bound `R_T` for each `ε` is in the library (`exists_adaptiveValues_ge`). Correct.

## 5. S6: second check, and a simpler result

**The range is right.** Claim: `F_T` is constant for `u ≥ S_T = E^{T-1}s*`. `F_{T-1}` is convex and nonincreasing (a supremum of hockey-stick curves), `F_{T-1}(0) = 1`, and constant `= R_{T-1}` after `S_{T-1} = E^{T-2}s*`. So it is `R_{T-1}+∫(s-u)₊dν(s)` with `ν` on `[0,S_{T-1}]`. For `u ≥ S_{T-1}` all levels `u/s` are `≥ 1`, S2 applies with one `θ`, and

    F_T(u) = max{ R_T , t + (F_{T-1}(u/E) + R_{T-1})/(E+1) },   u ≥ E^{T-2}s*.

The first branch is exactly `V+(1-V)R_{T-1} = R_T`. The level `u/E` is again in the range for `T-1`. So the recursion closes down to `G`.

**It collapses.** Put `D_T = F_T-R_T ≥ 0`. Since `t+2R_{T-1}/(E+1) = 1-(1-t)(1-V)^{T-1}`,

    D_T(u) = max{ 0 , D_{T-1}(u/E)/(E+1) - (V-t)(1-V)^{T-1} }.

So `D_T(u) > 0` needs `G(u/E^{T-1})-V > (V-t)(x+x²+…+x^{T-1})`. In the range, `u/E^{T-1} ≥ s*/E`, and `G(s*/E)-V = (V-t)·max(κ,x)` (computer algebra and numeric check). `κ < 4`, `7/4 < x < 2`, so `x+x² > 4.8 > max(κ,x)`. Therefore:

> **S6'.** For `T ≥ 3`, at least 4 tokens and `ε ≥ (T-2)ε₀+ε*`, the largest value is exactly `1-(1-V)^T`. Only `T = 2` has a second branch.

A search over the first pair for `T = 3` (with the S4 formula and the account S5 as an upper bound for the continuation) at `ε = ε₀+ε*` and a larger `ε`, for `ε₀ ∈ {0.1, 0.5, 1, 2}`, gives excess `≤ 0`.

Neither range contains the other: `(T-2)ε₀+ε*` is better for small `T`, `Tε*` for large `T`. **A much better range by iteration (numerical evaluation of a proved bound):** use the recursion wherever `F_{T-1}` is already known to be constant, and the account step elsewhere (`ref_multi.py`).

| `ε₀`, `T` | `R_T` | exact for `ε ≥` (iteration) | `Tε*` | `(T-2)ε₀+ε*` | library `Tε₀` |
|---|---|---|---|---|---|
| 0.1, 10 | 0.548119 | **0.0769** | 0.4281 | 0.8428 | 1 |
| 0.05, 30 | 0.714714 | **0.0405** | – | – | 1.5 |
| 0.3, 5 | 0.666787 | 0.3403 | 0.8959 | 1.0792 | 1.5 |
| 1, 3 | 0.885829 | 1.5339 | 2.3449 | 1.7816 | 3 |
| 1, 8 | 0.996932 | 2.7166 | 6.2530 | 6.7816 | 8 |

**Rule for a practitioner.** With `ε₀ = 0.1` for each token and visible rejected drafts, 10 tokens have worst case `δ = 0.5481` for each `ε ≥ 0.08`. A larger `ε` never helps. Do not release rejected drafts, or use the repair of the library.

**Table of the note.** I reproduce all entries within one unit of the fourth digit (for example `0.8035` and `0.8206` at `ε₀ = 1`, `ε = 0.392`; the note has `0.8036` and `0.8207`, probably rounding of `ε`). My iteration improves upper bounds: `ε₀ = 0.1, T = 10, ε = 0`: `0.5692` (note `0.5718`); at `ε = 0.108` and `0.214` the value is now exact, `0.5481`.

## 6. What stays open: `T = 2`, `0 ≤ ε < ε*`

**Best bracket.** Lower: the S4 formula itself, by the pair of `W` (attained). Upper: account S5.

| `ε₀` | `ε` | lower | upper | general search |
|---|---|---|---|---|
| 0.1 | 0 | 0.164257 | 0.165107 | 0.164256 |
| 0.5 | 0 | 0.576046 | 0.589780 | 0.576045 |
| 1 | 0 | 0.821533 | 0.841465 | 0.821529 |
| 1 | 0.469 | 0.800392 | 0.815479 | 0.800392 |
| 2 | 0 | 0.971481 | 0.979252 | 0.971481 |

**Conjecture.** The S4 formula is exact for **all** `ε ≥ 0`. (`ref_joint.py`: 4, 5, 6 tokens, seven values of `ε₀` from 0.05 to 4, `ε = 0` and `ε = ε*/2`; no excess above `2·10⁻¹⁶`.) The note's search reported a different pair at `ε = 0`; the pair of `W` gives the same number, `t+(1-1/E+V/E+V)/(E+1) = 0.821533`.

**Reduction (mine).** For `u < s*` the level `u/s*` is below 1. The swap gives `s*H[u/s*] = s*-u+uH'[s*/u]`, and `H[1] = H'[1]`. Convexity on `[1,E]` bounds the value by `const + αH[1]+βH[E]+γH'[E]`, with explicit `α,β,γ ≥ 0`. At the pair of `W`: `(H[1],H[E],H'[E]) = (r², t, t/E)` and `t+t/E = r²`. The weights satisfy `0 ≤ β-γ ≤ αK` (grid of 400 `ε₀` × 50 levels, equality at `ε*`). So S1 plus the following inequality is sufficient:

> **J.** `H[1] + μ(H[E]+H'[E]) ≤ r²(1+μ)` for `μ = min(K/2, 1/c)`.

The needed `μ` is smaller than this on my grid of ten `ε₀` from 0.02 to 4. The largest valid `μ` found by search is clearly larger for small `ε₀` (0.419 against 0.151 needed at `ε₀ = 0.02`) and equals `1/c` for `ε₀ ≥ 0.3`. For `μ = 1/c`, J is the same as `H[E]+H'[E] ≤ (E-1)Σ min(P,Q)`. J is **ONLY NUMERIC**. Two warnings: `H[E]+H'[E] ≤ r²` alone is false (the search reaches about `2t`), and J with `μ = 1/c` fails for small `ε₀` (at `0.1` the largest valid `μ` is at most `1.812`, and `1/c = 9.51`).

## 7. Prior art

* **arXiv 2411.01076** (v1 1 November 2024, v4 11 February 2026): side channel by packet sizes, attacks and padding. No differential privacy (abstract page).
* **arXiv 2610.38126** (28 October 2026): Propositions 3.1 and 3.2 on rejected drafts and the joint view, against a public reference. No hockey-stick value for neighbouring data. It composes by a KL or Rényi ledger.
* **arXiv 2610.08678v2** (13 October 2026, secure speculative decoding): total variation only for the output quality (first 100 000 characters read).
* **arXiv 2106.08567** (v1 June 2021): Theorem 10, adaptive composition of dominating pairs; Lemma 9, a pair exists for each curve of the class. So the existence of a pair `(P*,Q*)` FOLLOWS EASILY from the known curve; the explicit five points are a computation.
* Five web searches (private or DP speculative decoding, exact values, Zenodo/GitHub, public comments, pith.science): **S1, S4, S6' NOT FOUND**, no public comment or corrigendum found. This is a search-engine result, not a proof of absence.

## 8. Ranking for Lean

| Rank | Target | Importance | Collision | Length (my estimate) |
|---|---|---|---|---|
| 1 | **S5**: account for all `T`, `ε`; exact for `ε ≥ Tε*` | medium to high: gives a usable `δ` for a stream | low | short, 150 to 250 lines; needs no S1 |
| 2 | **S1 + S2 + S3** | medium: the structural result | low | 350 to 500 lines, mostly L1 and Case I |
| 3 | **S4** (`T = 2`, `ε ≥ ε*`) | medium: closes most of the stated open problem | low | 150 to 250 lines after S2 |
| 4 | **S6'** (`T ≥ 3`) | medium | low | 150 to 250 lines after S4; needs a convex-function step |
| – | J and `T = 2`, `ε < ε*` | – | – | not ready: no proof |

I recommend S5 first. It is independent of the long case proof, and it already improves the library's range from `Tε₀` to `Tε*`.

### 8.1 Target S5

*Definitions.* `starP ε₀, starQ ε₀ : Fin 5 → ℝ`, `starP = ![V, s*m, (E-1)m, m, 0]`, `starQ = ![0, m, (E-1)m, s*m, V]`.

*Statements.* `0 ≤ ε₀`, `Ω` finite.
(a) `IsFinLaw (starP ε₀)`, `IsFinLaw (starQ ε₀)`.
(b) For `c ∈ draftPairs Ω ε₀` and `x, y ≥ 0`: `∑ i, max (x*c.1 i - y*c.2 i) 0 ≤ ∑ j, max (x*starP ε₀ j - y*starQ ε₀ j) 0`.
(c) For each `T`, each real `ε`: `finHockeyStick (exp ε) (fun w : Fin T → Fin 5 => ∏ k, starP ε₀ (w k)) (fun w => ∏ k, starQ ε₀ (w k)) ∈ upperBounds (adaptiveValues (draftPairs Ω ε₀) T ε)`.
(d) For `4 ≤ card Ω` and `exp ε ≥ s*^T`: `IsGreatest (adaptiveValues (draftPairs Ω ε₀) T ε) (1 - (1 - draftCost ε₀)^T)`.

*Proof.*
1. With `r_facts`: `V+m(s*+E) = 1`, `1 ≤ s* ≤ E`. In `r`: `m = (1-r²)²/(2-r²)`, `s* = (1+2r)/((1-r)(1+r)³)`. Here `s* ≥ 1` is `(1-r)(1+r)³ ≤ 1+2r`, that is `1+2r-2r³-r⁴ ≤ 1+2r`.
2. (b), `x = 0` or `y = 0`: trivial with (a). `y ≥ x > 0`, `u = y/x`: the left side is `x·finHockeyStick u`, at most `x·max(V, W)` by `draftView_le_max` (`u ≤ E`) or `x·V` by `draftView_le_draftCost`. The right side is `x(V+m(s*-u)₊)`, because the third and fourth points give 0. `W(log u) = V+m(s*-u)` is the identity behind `draftCost_le_iff`.
3. (b), `0 < y < x`: `(xP-yQ)₊ = xP-yQ+(yQ-xP)₊`. Sum: `x-y+Σ(yQ-xP)₊`. Apply step 2 to the exchanged pair (`RatioAdj.symm`). The star pair is symmetric under the reflection of `Fin 5`, so the right side has the same form. (Or use `finHockeyStick_swap`.)
4. Generalise (c): for all `x, y ≥ 0`, all `P, Q` with conditional pairs in the class, all `S`: `x∑_S transcriptLaw P T - y∑_S transcriptLaw Q T ≤ Φ_T(x,y)`. Induction on `T` for all `P, Q, S, x, y`. `T = 0`: `S` is empty or full. Step: `sum_transcriptLaw_succ` (private, same file as `transcriptLaw`) splits off the first token `i`; the induction hypothesis with `(xP_i, yQ_i)` bounds the part of `i`; exchange the two finite sums; use (b) at `(x·P*^T(w), y·Q*^T(w))`; collect with `Fin.consEquiv` and `Fin.prod_univ_succ`.
5. (d), upper bound: if `w` has no letter 0, then `∏P*(w_k) ≤ s*^T∏Q*(w_k)` (each ratio is at most `s*`; letter 4 has `P* = 0`), so its term is 0. If `w` has a letter 0, its `Q*`-mass is 0. The total `P*`-mass of these words is `1-(1-V)^T` (`Finset.prod_univ_sum`, `Fintype.piFinset`). Lower bound: `exists_adaptiveValues_ge` with the pair of `exists_four_tokens`, as in `isGreatest_draftView_adaptive`.

*Minimum deliverable:* (a), (b), (c).

### 8.2 Target S1, S2, S3

*Statement S1.* `0 ≤ ε₀`, `IsFinLaw p, p', q`, `RatioAdj ε₀ p p'`, `r = √(1-exp(-ε₀))`:
`finHockeyStick 1 (draftView p q) (draftView p' q) + (r²+2r) * finHockeyStick (exp ε₀) (draftView p q) (draftView p' q) ≤ 2 * tanh(ε₀/2) * (1+r)`.

*Proof.* Work with `E = 1/(1-r²)`, `t = r²/(2-r²)`, `0 < r < 1` (`r_facts`; `r = 0` gives `p = p'`).
1. Sums `a, a', b(l), Z, Z'`; F1 to F5 of Section 2.1. Library: `gap_le_tanh`, `reject_sum_le`, `draftView_inl`, `draftView_inr`, `sum_min`, `gap_comm`; F3 extends `step_four_a` by the term `E(A'-A)₊`.
2. Cases `Z = 0`, `Z' = 0`, `Z < Z'` (Case III) as in Section 2.2, with `draftView_le_max` at `ε = 0`.
3. **Scalar lemma I.** `0 ≤ a ≤ t`, `0 ≤ a'`, `0 ≤ b ≤ t-a'`, `a+b+Ea' ≤ c(1-Z)`, `a, b ≤ Z`, `0 < Z` imply `a'Z+κ(aZ+bZ-ab) ≤ (κt+t/E)Z`. Proof: Case I, steps 1 to 3. For step 3 give Lean `(t-a)(t-b) ≥ 0`, `y ≥ c(Z-t)`, and the square `(2gy-(g-1)τ)² ≥ 0` with `4gc = (g-1)²` and `τ ≤ t`.
4. **Scalar lemma II.** `Q ≥ 0` on the region. In Lean avoid concavity: for `α = (1-w)α₀+wα₁`, `Q(α) = (1-w)Q(α₀)+wQ(α₁)+cKw(1-w)(α₁-α₀)²` (`ring`). Then six separate lemmas U1, U2, U3, L2, L1a (`δ₀ ≥ 0`), L1b (`δ₀ < 0`), each with the identity of Section 2.2.
5. L1 (iii): from `S = r-(1+r)η` and `M = 2r(1+r)-N₁η` prove `0 ≤ M ≤ 2√K·S`; then `4KQ = (2Kδ-M)²+4KS²-M² ≥ 0`. To avoid `√K`, prove `M² ≤ 4KS²` with `η` a convex combination of `η_a, η_b`. The two end facts are `Kc ≥ 1` and `N₁ ≥ 4+2r` for `r+r² ≥ 1`.
6. Choice of the scalar lemma: `ρ ≥ E`: I with `b = b(E)`. `1 ≤ ρ ≤ E`, `D ≤ 0`: I with `b = min(t-a', Z)`. `1 ≤ ρ ≤ E`, `D ≥ 0`: II.

*S2.* `∃ θ ∈ [0,1], ∀ u ≥ 1, finHockeyStick u P Q ≤ (1-θ)V+θ·max(t+(1-u/E)/(E+1)) t`. Proof in Section 3; it needs convexity of `u ↦ finHockeyStick u` (a finite sum of `max` of affine functions). *S3* follows with `H[1] = 1-exp(-ε₀)`.

*Minimum deliverable:* S1 and S2. If step 5 is too long: S1 for `r+r² < 1` (`ε₀ < 0.481`) needs no case (iii).

### 8.3 Target S4

*Statement.* `4 ≤ card Ω`, `0 < ε₀`, `exp ε ≥ s*`, `Gs u = finHockeyStick u (starP ε₀) (starQ ε₀)`:
`IsGreatest (adaptiveValues (draftPairs Ω ε₀) 2 ε) (max (1-(1-V)^2) (t+(Gs (exp(ε-ε₀))+V)/(E+1)))`.

*Proof.* Upper bound: step 4 of 8.1 for the second token only. The value is at most `Σ_j Σ_i (P*_j P_i - uQ*_j Q_i)₊ = V+m(s*H[u/s*]+(E-1)H[u]+H[us*])`. All levels are `≥ 1`. Insert S2; the bound is affine in `θ`; the ends `θ = 0, 1` are the two numbers (use `V+mV(s*+E) = 1-(1-V)²`, and `us* ≥ E`-type cases through `max(W,t)`). Lower bound: the first number is `exists_adaptiveValues_ge`. The second: first token from `exists_draftView_ge_three`; after the outcome with ratio `P/Q = E` use a pair that attains `Gs(u/E)`, after ratio `1/E` a pair for `Gs(uE) = V`, after `Q = 0` anything. For the level `u/E < 1` use an exchanged pair. The library lemma gives only the value of `H`, so the proof must expose the four outcomes `(t,0), (1,1/E)/(E+1), (1,E)/(E+1), (0,(1-1/E)/(E+1))`.

*Minimum deliverable:* the upper bound plus attainment at `ε₀ ≤ ε`.

### 8.4 Target S6'

After S4: `T ≥ 3`, `ε ≥ (T-2)ε₀+ε*`, value `1-(1-V)^T`. The proof is Section 5. The hard part for Lean is the representation of the convex function `F_{T-1}` by hinges. Do this only after S4.

## 9. Not read, not checked

* No PDF. OpenReview, eprint.iacr.org, Google Scholar, Project Euclid: not read. arXiv 2211.17192 and 2302.01318 were not opened again; I used the algorithm as the library states it. Of 2106.08567, 2610.38126 and 2610.08678 only the first 100 000 characters were read.
* I did not run the scout's scripts. I did not check blocks of several drafts, a private draft model or floating-point effects.
* No Lean code was compiled. The line counts are estimates. The onset values in Section 5 are double-precision numbers, not interval bounds.
