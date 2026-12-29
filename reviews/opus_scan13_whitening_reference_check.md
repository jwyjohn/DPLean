# Referee check of round 13: whitening over a batch, and a fixed noisy reference (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that chose the targets and coordinates this work. The candidates under review came from a search by a different model (gpt-6.3-astra); the Lean proofs were written later by that model. The scouting notes and brief files that the review names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. A short list of the claims is `reviews/claims_scan13.md`; the claim names of the review differ from the theorem names of the final document `docs/高斯阈值检验、装批与抽样率、用户级均值与白化、多个词的推测解码.md`. Claims that are not in the final document were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan13_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

Note under review: `scan13_own_open.md`, Sections 2 and 3. My scripts: `scratch/night13/opus_s13_whitening_reference/` (`a_check.py`, `b_check.py`, `c_follow.py`, `d_follow.py`).
I did not run, copy or open the scout's scripts.
**Order of reading.** Library docstrings and W4 of round 12 first, then the note, then the outside papers. The outside papers were read through a page
reader that answers questions about the HTML text. Long pages were cut (see Section 6).

**The open questions in my words.** J1(d): how far can clip-then-whiten move, for each batch size, with several deleted prompts, with or without a
stabiliser? K1: what does the stopping time cost if one hidden noisy value enters all checks? Z4: what is the exact profile of the noisy winner for a
fixed number `K ≥ 3` of candidates, if one real count changes?

## 1. Verdict table

| Claim | Correctness | Attained? | Prior art | Depth | Collision risk |
|---|---|---|---|---|---|
| **A1** binary, `c ≥ 0` | **FULLY PROVED** | yes | FOLLOWS EASILY; formula NOT FOUND | a remark | low |
| **A2** real, `c = 0` | **FULLY PROVED**, with one correction and two missing lines | no for `m ≥ 2`; **yes for `m = 1`** | `G = r = 1` order PARTLY KNOWN (our W4(iii)); general formula NOT FOUND | a small exact answer | low |
| **A2+** (new, mine) | upper bound valid for **every** `c ≥ 0`; exact for every `c` if rewards have no range; closed bound `(C/G)√(n(n+m))` | – | NOT FOUND | makes A2 usable | low |
| **B** both releases | **FULLY PROVED** | yes | NOT FOUND; not a corollary of the library | a small exact answer | medium |

## 2. Readings

**A.** Rollouts are the unit of the formula. `m, r ≥ 1`, `n = m + r`.
- After the deletion the mean and the deviation are computed again from the `m` retained rollouts. The retained rewards and score vectors do not change.
- Zero deviation: with `c = 0` the advantages are `0`. This is needed for A1 (retained rewards all `0`). It agrees with `x / 0 = 0` in Lean.
- The adversary chooses all score vectors in the ball of radius `C`, one for each rollout. A real model gives correlated scores; this is not modelled.
- The only divisor is the public `G`. A division by the private `n` is outside the claim.
- **The value depends on `n`, which is private under add/remove.** Noise needs the maximum over the allowed batches. A1 increases in `n` and in the cap
  on `r`. A2 increases in `m` and in `r` separately (numerical, `m < 70`, `r < 40`; not proved). For a FIXED larger size `n`, A2 is **not** monotone in
  `r`: `n = 3` gives `3.4142` for `r = 1` and `2.8284` for `r = 2`. So "at most `r` deleted" needs a maximum over the smaller values too.
- One update. No sampling.

**B.** "Uniform" means: for one fixed `ε`, the supremum over the challengers' scores, the reference score, the change `d' ∈ [0, d]`, both directions and all
events. The best `a` depends on `ε`. Strict or weak improvement gives the same law, because ties have probability zero. The challengers' scores are fixed
and **the same** for both data sets. Only one of the two releases is published, and no noisy score.

**The last hypothesis of B is essential.** If the reference is fixed and the challengers move by amounts in `[0, d]`, the formula fails.
Example (numerical): winner, `T = 2`, equal scores, one challenger moves by `1`, `τ = 1`, `σ = 0.5`, `ε = 0`: divergence `0.4641`, formula `0.3561`.
For the stopping time a search with `T = 3` and the same noises gives `0.4468` against `0.3605`. If all challengers move by the same amount, the formula
holds (translation). So B does not cover one validation patient who enters all scores.

## 3. Claim A: the proof

Scores: `max ‖Σ a_i w_i‖` over `‖w_i‖ ≤ C` is `C Σ|a_i|`. So the question is the 1-norm of the change of the coefficients, with `0` for a deleted rollout.

**A1.** Correct. For share of ones `p`: the coefficient of a one is `1/(√(p/(1-p)) + c/(1-p))` and of a zero is `-1/(√((1-p)/p) + c/p)`. Both decrease
in `p`. After a possible complement the full batch has the larger `p`. So retained changes are `≤ 0`, and only the `h` added ones have a positive change.
Both coefficient vectors have sum zero, so the 1-norm is `2h(1-p)/(√(p(1-p)) + c)`, `p = (a+h)/n`. It is largest for `a = 0`: `2q/(√q + nc)`,
`q = h(n-h)`. This increases in `q`, so `h = min(r, ⌊n/2⌋)`. Endpoints `p, p' ∈ {0,1}` are consistent with the zero convention.

**A2, upper bound.** Correct. `y` = whitened small batch padded with zeros, `z` = whitened large batch, `α = sd_m/sd_n`, `z = αy + b`.
`b` is constant on the retained block and has sum zero. `‖y‖² = m`, `‖z‖² = n = α²m + ‖b‖²`.
Case `α ≤ 1`: `w·(z-y) = -(1-α) w·y + w·b ≤ √m‖u‖ + √n‖v‖`.
Case `α > 1`: `‖z-y‖² = n + m - 2αm < r`, so the 1-norm is below `√(nr)`; the signs `s = m`, `t = 0` or `-1` give `√((r)(n+m))` or
`√((r+1)(n+m-1))`, both `≥ √(nr)`.
Norms: `‖u‖² = m - s²/m`, `‖v‖² = r + s²/m - (s+t)²/n`.

**Missing or wrong in the note.**
1. *Not attained* needs `m ≥ 2`. For `m = 1` the small batch has deviation zero, and the value is attained. For `m ≥ 2` equality needs `u = 0`, which
   gives at most `n`. Signs with `s = 0` or `s = 1` give strictly more than `n`: for even `m`, `m + √(nr-1) > n` since `mr > 1`; for odd `m ≥ 3`
   use `√(m²-1) ≥ m - 1/m` and `t = -1` (odd `r`) or `t = 0` (even `r`). So the supremum is not attained. The note does not prove this.
2. "Their coordinates are in the allowed interval" has no proof. The crude bound for `|v - ηu|` is `4`, and the divisor `5` needs `2.5`. At the maximising
   signs I found at most `2.43` (`n < 60`), so no failure. Use the divisor `9`; then the line is trivial. The limit `η → 0` is unchanged.

**Extension 1: every `c ≥ 0`.** Put `β_m = sd_m/(sd_m + c)`, `β_n = sd_n/(sd_n + c)`, both in `[0,1]`. The change is `(αβ_n - β_m)y + β_n b`.
For `α ≤ 1` the first factor is in `[-1,1]`, so the same bound holds. For `α > 1`: `β_n ≤ β_m ≤ αβ_n`, so the squared norm is
`nβ_n² - 2αmβ_nβ_m + mβ_m² ≤ nβ_n² - mβ_m² ≤ r`. Hence **the A2 value is an upper bound for each `c ≥ 0`**. It is the limit for `c → 0`.
If the rewards have no public range, scale them up: the A2 value is then exact for **every** `c`.

**Extension 2: a closed bound.** Cauchy-Schwarz: `√m‖u‖ + √n‖v‖ ≤ √(m+n)·√(‖u‖²+‖v‖²) ≤ √(n(n+m))`. For even `m, r` the signs `s = t = 0` give `m + √(nr)`.
So the exact value is between `m + √(nr)` (at least `n`) and `√(n(n+m))` (at most `√2 n`). The trivial bound is `n + m`.

**Numbers** (`128` prompts, `4` deleted, `G = 4`; so `m = 496`, `r = 16`, `n = 512`):

| Quantity | Value / C |
|---|---|
| A1, `c = 0`; `1e-4`; `1e-2` | `44.5421`; `44.5165`; `42.1213` |
| A2, best signs `s = ∓88, t = ±16` | `148.2552` |
| `(m + √(nr))/4`; `√(n(n+m))/4`; trivial | `146.63`; `179.60`; `252` |
| My data in [0,1], `c = 0`; `1e-8`; `1e-4`; `1e-2`; `0.1` | `148.2551`; `148.1966`; `142.4380`; `95.6554`; `34.4265` |
| Clip then centre, no whitening, binary example `2rm/(nG)` | `7.75` |

The value `142.44` for `c = 1e-4` is larger than the example `134.44` of the note. It is an example, not a maximum.

**Tests.** A1: all block counts for `n ≤ 13`, all `2^n` vectors for `n ≤ 9`, six values of `c`; largest difference `4e-15`. A2: random starts and local search
over real rewards, `n ≤ 9`, `c ∈ {0, 0.001, 0.1}`; no value above the formula beyond `1.1e-7` (rounding at tiny spreads). For `n ≤ 7` the search came close
to the formula in each case; for `n = 8, 9` it was sometimes lower (weak optimiser). The explicit data reach the formula for all splits with `n < 60` (relative error `6e-7`).

## 4. Claim B: the proof

I checked each step. All are correct.
1. `R_h(Φ(b)^T) = Φ(b + h/σ)^T` is concave: its slope is `φ(b+s)Φ(b+s)^(T-1)/(φ(b)Φ(b)^(T-1))`, and both ratios decrease in `b`.
2. Stopping time: `F(x+h) ≤ R_h(F(x))` for each event, from `stopLaw_test_le`, `prod_Phi_shift_le` and the tangent at `F(x)`. The empty set `J` is the point
   `R(1) = 1`; the case "gain ≤ 0" is the point `R(0) = 0`.
3. Winner, event without the reference: `F` decreases and `R_h(u) ≥ u`. Event with the reference: condition on the largest challenger `Y` in the event;
   `max(x+h, Y) ≤ max(x, Y) + h`; then the product lemma and Jensen. `F = 1` if no challenger is outside.
4. Single crossing: `φ_τ(x-d') - kφ_τ(x)` changes sign once, from negative to positive, for each `k > 0`. The matching curve `Φ((x-a₀)/σ)^T` is above `F` on
   the right and below on the left. So `P(A) - kQ(A) ≤ H(a+d') - kH(a)`.
5. Other direction: apply step 4 to the complement with `k = e^(-ε)`. `H` increases, so `d'` can be replaced by `d`.
6. Attained: equal challengers, event "keep the reference", or its complement. The maximum over `a` exists and is positive (Gaussian tails against a geometric
   lower bound).

Only a presentation gap: the note does not say that step 4 needs every multiplier `k > 0`, also `k < 1`; step 5 uses it.

**Numbers.** `T = 9, d = 1, τ = σ = 2, ε = 0.5`: `0.0348726871411` at `a = -0.21116` and `0.0304321646065` at `a = 5.19422` (25-digit quadrature; a second
program agrees). For seven parameter sets, `T ≤ 4`, I maximised the divergence over the challengers' scores, for both releases and both directions. The hockey-stick
sum is the maximum over all events (checked by listing all subsets). Largest excess over the formula: `2e-16`; both one-sided values were reached.
(One of these runs needed better starting points.) `T = 1` gives `δ(ε; d/√(σ²+τ²))`, for `σ = τ = 2` `0.0159541`, as in Z4.

**Is it a corollary?** No. The library gives upper bounds only:
- `gaussProfile (d/τ)` by post-processing (`0.05244` at the numbers above), and K1 at each fixed reference noise;
- `winnerDelta_le_gaussProfile_centered` for `τ = σ`, `K = T + 1 = 10`: `0.04491`; `winnerDelta_le_mean_outerGain`: `0.05227`. The exact value is `0.03487`.

`winnerDelta_isGreatest` only says that the divergence is the maximum over events. The two K1 lemmas give step 2; steps 1, 3 and 4 are new for the library.
**The best use of B is Z4, not the reference story.** With `τ = σ` it is the exact maximum of `winnerDelta` for one changed real count and each `K ≥ 2`. The file
`GaussianWinnerSup.lean` lists this as open for `K ≥ 3`. For integer votes it is an upper bound (`K = 100`: `0.042472`; the integer family there gives `0.042143`).

## 5. Prior art

- arXiv 2403.13041v4, Proposition 6: **replacement** of one record, one-record L2 change, a bound with the smallest deviation in the denominator, plus the trivial
  L∞ bound `n`. No deletion of a group, no sum over the batch, no value without a lower bound on the deviation. (The library's Q2 has a failure of this bound.)
- arXiv 2610.07212v1, Section III: one warning that whitening across prompts breaks the argument. No number. Its rule uses own-group statistics.
- arXiv 2510.21060v2 (private policy optimisation): in the part read, no normalisation of advantages.
- Our W4(iii), round 12: `G = 1`, `r = 1`: the binary value by enumeration, a proof idea for `C(√(n(n-1)) + √(n-1))`, a lower construction with two-valued rewards.
  **New here:** each `r` and `G`, the stabiliser in A1, a complete proof of the exact real value.
- arXiv 2402.06137v2, Theorems 6-8: Rényi bounds for Gaussian AboveThreshold; a pure-DP ratio for noisy max with bounded queries. All queries can move there.
- arXiv 2402.06701v1, Theorem 3.2 and Corollary 3.4: upper bounds `m·δ(ε)`. Not exact.
- arXiv 2506.12553 and 2412.10357 are neighbours (generalised Gaussian argmax; sparse histogram), already known to the library or on another mechanism.
- Web searches (exact noisy max with one coordinate, noisy threshold, whitening, Zenodo and Lean terms, pith.science) gave no earlier statement. The search was thin.
  The ingredients of B (log-concavity, single crossing) are classical, so the collision risk is medium.

## 6. Not read
Appendices of 2403.13041v4, the later parts of 2610.07212v1 and 2510.21060v2, the end of 2402.06701v1, OpenReview, ePrint, Google Scholar. Zenodo and GitHub were searched only through a web search engine.

## 7. Targets for Lean

**Ranking: 1. A (A1 and A2 in one file). 2. B, stated for `winnerDelta`.** A has only finite sums, closes an item of J1, and gives a warning that trainers can use:
whitening costs the order of the whole batch. B is deeper as mathematics and closes the real-count part of Z4, but it needs integrals.
Neither is a result that the field would cite alone.

### T1. Whitening
**Setting.** Finite types `M`, `R` with `m = #M ≥ 1`, `r = #R ≥ 1`, `n = m + r`. `x : M ⊕ R → ℝ`, `c ≥ 0`. `white c x i = (x i - mean x)/(sd x + c)`, population deviation.
`D(x) = Σ_{i∈M} |white c x i - white c (x|M) i| + Σ_{i∈R} |white c x i|`.
1. `D(x) ≤ √(n(n+m))` for all real `x` and all `c ≥ 0`.
2. `D(x) ≤ B(m,r) = max_{s,t} [√(m²-s²) + √(n(r+s²/m)-(s+t)²)]`, same hypotheses; `s, t` run over the sums of `m` and `r` signs.
3. `c = 0`: for each `η > 0` some `x` in `[0,1]` has `D(x) > B(m,r) - η`. So `B(m,r)` is the least upper bound.
4. `x` in `{0,1}`, `c ≥ 0`: `D(x) ≤ 2q/(√q + nc)`, `q = j(n-j)`, `j = min(r, ⌊n/2⌋)`; equality for retained rewards `0` and `j` deleted ones.
5. Transfer: `‖clipThenWhiten C (S ∪ U) r w - clipThenWhiten C S r w‖ ≤ (C/G)·D`, equality for the scores `±e`, `‖e‖ = C`. Here `S`, `U` are disjoint, `m = #S·G`, `r = #U·G`.

**Proof.** Section 3. For 1 and 2 no projections are necessary: with `w = sign(change)`, `s = Σ_M w`, `t = Σ_R w`, use `Σ_M y w = Σ_M y (w - s/m)` and
`Σ b w = Σ b (w - (s+t)/n - u)`, `u = (w - s/m)` on `M` and `0` on `R`; then Cauchy-Schwarz twice. (If a change is `0`, take the sign `+1`.)
For 3 take `x = 1/2 + (v - ηu)/9` with maximising signs; whitening is a continuous function of `η` on the block `M` after division by `η`.
For 4 use the two monotone coefficient formulas of Section 3.
**Minimum deliverable.** 1, 4, 5, and the lower bound `m + √(nr) - η` for even `m, r` (`s = t = 0`, so `u` and `v` are explicit: `±1` on the blocks).
This already shows the order: between `n` and `√2 n`. The integer maximum (2, 3) is the second step.
**Library.** `batchMean`, `batchStd`, `clipThenWhiten`, `norm_clipThenWhiten_sub_eq`, `rolloutAverage`; Mathlib `Finset.sum_mul_sq_le_sq_mul_sq`.
For the noise: `gaussian_mechanism_gdp`; the lower side by `gaussian_mechanism_gdp_lower` for each example and a limit, because the supremum is not attained.
State the GDP result for batches with a fixed family of sizes, or prove monotonicity in `m` first.

### T2. The noisy winner with one changed real count
**Statement.** `K ≥ 2`, `σ > 0`, `Δ > 0`, `ε ≥ 0`, `H(a) = ∫ Φ(a/σ + z)^(K-1) dN(0,1)(z)`. Then
`IsGreatest (oneCountValues K σ Δ ε) (max (⨆ a, H(a+Δ) - e^ε H(a)) (⨆ a, 1 - H(a) - e^ε (1 - H(a+Δ))))`.
Second statement: the same formula with `Φ((a + τz)/σ)^T` for `stopTime` with the common noisy threshold `N(μ, τ²)`, `T ≥ 1`, `τ > 0`, only `μ` changes by at most `Δ`.

**Proof.** Section 4, in this order.
(i) `Φ(b+s)/Φ(b)` and `φ(b+s)/φ(b) = exp(-sb - s²/2)` decrease in `b`. So for `l = R'(Φ(b₀)^T)` the function `b ↦ Φ(b+s)^T - lΦ(b)^T` has its maximum at `b₀` (sign of the derivative).
(ii) *Shift lemma*: if `Φ(b₀)^T = F(x)`, then `F(x+h) ≤ Φ(b₀ + h/σ)^T`.
(iii) *Crossing lemma*: if `F` and `F*` are measurable with values in `[0,1]`, `F ≤ F*` right of `x₀` and `F ≥ F*` left of `x₀`, then `∫(F - F*)(φ_τ(x-d) - kφ_τ(x)) dx ≤ 0`, where `x₀` is the zero of the bracket.
(iv) Combine; complement for the other direction; equal scores for attainment; tails for the existence of the maximum.
**Minimum deliverable.** The stopping-time statement (no Jensen step), with `⨆` and both directions. Then the winner.
**Library.** `stopLaw_test_le`, `prod_Phi_shift_le`, `antitone_ratio_shift`, `phi_mul_lt_Phi_sq`, `exists_lateGap_eq` and `exists_earlyGap_eq` (pattern for attainment), `winnerDelta_isGreatest`, `argmax_law_eq_winProb`, `oneCountValues_two_isGreatest` (check for `K = 2`).
**Main risk.** The law of the largest challenger inside the event. To avoid it, integrate over the noise of the challengers in the event with Fubini and use Jensen for that product law.
**State in the docstring:** only one score changes; the formula fails if the challengers move by different amounts.
