# Independent audit of a Lean file, round 13, part p6_inrange (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The files in `scratch/` (including the reviewer's own check files), the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict | Problems |
|---|---|---|
| `DPLean/Selection/GaussianThresholdInRange.lean` | PASS WITH TEXT FIXES | 1 moderate (in an imported file), 5 minor. No false or vacuous theorem found. |

| No. | Place | Severity | Problem |
|---|---|---|---|
| 1 | `GaussianAboveThreshold.lean`, and `GaussianThresholdBinary.lean` | moderate | Two sentences are out of date: "No Lean theorem treats a public threshold in `[0, 1]`" is now false, and threshold `0` is called open. |
| 2 | lines 60-61 | minor | The text says that the failing scales are large. It gives no value, and it does not say that the number of checks is extremely large. |
| 3 | lines 63-65 | minor | The list of open cases is not complete. |
| 4 | line 10 | minor | The range `[0,1]` stands in the row about the paper. The adjacency of the paper has no such range. |
| 5 | line 62 | minor | "The worked example" does not say whose example. |
| 6 | lines 67-71 | minor | Theorem 7 of arXiv 2402.06137v1 applies at these scales. The text does not say this, and "this upper bound" is unclear. |

## Exact replacements

**1a, `GaussianAboveThreshold.lean`.** Old: "No Lean theorem treats a public threshold in `[0, 1]`." New:

> The file `DPLean/Selection/GaussianThresholdInRange.lean` treats a public threshold `τ` in the range of the queries: it proves a failure for `√10 - 3 < τ ≤ 1` and very large `ε₀` (`same_scales_fail_inRange`), and it proves the printed inequality for queries in `[0,1]`, `τ ≥ 0`, `τ ε₀ ≤ 1/10` and `δ ≤ 1/2` (`inRange_failure_requires`), so also for the threshold `0`.

Old: "OPEN here: queries in `{0,1}` with the public threshold `0` (the threshold of the worked example of that paper), and small `ε₀` with a threshold in `[0, 1]`." New:

> OPEN here: queries in `{0,1}` with a threshold `0 < τ ≤ √10 - 3` and `τ ε₀ > 1/10`, and moderate `ε₀` with a threshold in `(√10 - 3, 1]`.

**1b, `GaussianThresholdBinary.lean`.** Old: "For the threshold `0` a coarse search found no failure; this case is open here." New:

> For the threshold `0` the printed inequality holds for queries in `[0,1]` (`approx_inRange` in `DPLean/Selection/GaussianThresholdInRange.lean`).

The sentence "No theorem here treats a public threshold in `[0, 1]`" stays true, because of "here".

**2, lines 60-61.** Old: "The failing scale parameters here are large and far from the experiments." New:

> The failing parameters of the theorem are far from every practical use. Numerical: for `τ = 1` the condition needs `ε₀ ≥ 4775`, and the prefix length at that value is about `10^920730`; for `τ = 1/2` it needs `ε₀ ≥ 11845`, and the length is about `10^(1.84 * 10⁶)`. Numerical, failures exist for much smaller parameters (`ε₀ = 12` for `τ = 1`, `ε₀ = 32` for `τ = 1/2`).

**3, lines 63-65.** Old: "The results leave open whether failure is possible for `0 < τ ≤ √10 - 3` with `τ ε₀ > 1/10`. They do not determine a sharp cutoff in `ε₀` for any positive threshold." New:

> The results leave open whether failure is possible for `0 < τ ≤ √10 - 3` with `τ ε₀ > 1/10`. For `√10 - 3 < τ ≤ 1` they leave open the range `1/(10 τ) < ε₀ < 4000 / (τ + 3 - √10)`. They do not treat a negative threshold.

**4, line 10.** New row:

> | Inputs and adjacency | The paper: two lists of `N` values with `abs (q i - q' i) ≤ 1` at each check, both signs allowed, no range of values printed. This file: lists in `[0,1]`, where the relation always holds. The failing lists are in `{0,1}`. |

**5, line 62.** Old: "The worked example uses threshold zero." New: "The worked example of the paper uses threshold zero."

**6, lines 69-71.** Old: "We did not find this upper bound or a public comment giving this failure of Theorem 1 of arXiv 2509.08804v1 in the sources searched." New:

> The scales `2 / ε₀` and `4 / ε₀` satisfy its condition, so a bound free of the number of checks is known here, with other constants. We did not find the bound of `approx_inRange`, or a public comment on Theorem 1 of arXiv 2509.08804v1, in the sources searched.

## 1. Lean check

- The file compiles alone: no output, exit code 0.
- Each of the three main theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
- No `sorry`, `axiom`, `native_decide`, `admit`.

## 2. The paper (arXiv 2509.08804v1, HTML; the listing shows one version only)

| Item | Paper | Lean |
|---|---|---|
| Shared noise | `r_T ~ N(T, 2/ε)`, drawn once | coordinate `none`, scale `2/ε₀` |
| Fresh noise | `r ~ N(q[i], 4/ε)` in each step | coordinate `some i`, scale `4/ε₀` |
| Second parameter of `N` | standard deviation (Section 2) | the variance is the square of the scale |
| Test | `r ≥ r_T` gives `1` | `ω none ≤ v i + ω (some i)` |
| Release and stop | bits; exit after the first `1`, or at the end | first index, or `none` (the same information) |
| Threshold | `T` is the mean of `r_T`; no condition; `T = 0` in the worked example | `v i = q i - τ`; the same event after a shift by `τ` |
| Adjacency | absolute difference at most `1` for each `i` | the same |
| Direction, monotone queries | no condition. The experiments call any pair in `{0,1}^N` adjacent, so both directions are included | both signs |
| Range of `ε` | all `ε > 0` | large `ε₀` is inside the range |
| Range of `δ` | `0 < δ ≤ 1/(1+N)`, so equality is permitted | `δ = 1/(N+1)` |
| Budget | `ε_prv ≥ 5ε²/32 + (√5/2) ε √(log(1/δ))` | the least printed value |
| Proof | none; it is said to follow from earlier results of Zhu and Wang | - |

- Count: the prefix has `n` checks and the last block has one check. So `N = n + 1`, and `log((n+1)+1) = log(N+1)`, `1/((n+1)+1) = 1/(N+1)`. The count is right.
- The verification language of the paper has finite rational inputs. Binary lists and rational `τ` are in this class.

## 3. The theorems in plain words

**`same_scales_fail_inRange`.** Let `√10 - 3 < τ ≤ 1` and `ε₀ ≥ 4000/(τ + 3 - √10)`. Then some `n ≥ 1` and binary lists of length `N = n+1` exist, with changes of both signs, such that `P(stop at check N) > e^ε P'(stop at check N) + 1/(N+1)` at the least printed budget.
- The lists are `0…01` and `1…10`. The theorem states only their existence; the docstring describes them.
- `N` depends on `τ` and `ε₀`. This is "there is `N`", not "for all large `N`".
- Lean `example`: the theorem applies at `τ = 1/2`, `ε₀ = 12200` and at `τ = 1`, `ε₀ = 4820`.

**`approx_inRange`.** Let `τ ≥ 0`, `ε₀ > 0`, `0 < δ ≤ 1/2`, lists in `[0,1]`. Then `(ε, δ)` holds for each event, for `ε` at least the printed budget plus `τ ε₀²/8 - ε₀/80`.
- The hypothesis on `(q, q')` is symmetric. So both orders are covered.
- `|q i - q' i| ≤ 1` is automatic from `[0,1]` (Lean `example`).
- Threshold `0`: I proved in Lean, from this theorem, the printed inequality for every `N ≥ 1`, all lists in `[0,1]`, all events, `0 < δ ≤ 1/(N+1)`, and both orders. Every `N ≥ 1` is covered because `1/(N+1) ≤ 1/2`. For `N = 0` there is one output only and nothing to prove.
- The result is stronger than the printed claim there: `δ` does not have to be small in `N`.

**`inRange_failure_requires`.** Under the same conditions, a failure at the printed budget needs `τ ε₀ > 1/10`.
- The hypothesis can be true. A Lean `example` takes the witness of the first theorem at `τ = 1`, `ε₀ = 4820`, `δ = 1/(N+1)`, and applies the third theorem to it.
- Consequence: for `ε₀ = 0.5` (the value in the experiments) the printed inequality holds for each `0 ≤ τ ≤ 1/5` and each `N`, for queries in `[0,1]`.

**Consistency.** In the first theorem `τ ε₀ > 0.16 * 4000 / 0.84 > 1/10`. So there is no conflict. Open cases:
- `0 < τ ≤ √10 - 3` with `τ ε₀ > 1/10`;
- `√10 - 3 < τ ≤ 1` with `1/(10τ) < ε₀ < 4000/(τ + 3 - √10)`;
- negative `τ` (the proof appears to extend easily; not checked in Lean), and `τ > 1` outside `same_scales_fail_binary`.

## 4. Size of the witness

`n = floor(exp(b²/2))` at the least permitted `ε₀`:

| τ | least ε₀ | b | log10 n |
|---|---|---|---|
| 0.163 | 5.54e6 | 4.51e5 | 4.4e10 |
| 0.17 | 5.18e5 | 4.40e4 | 4.2e8 |
| 0.25 | 45598 | 5650 | 6.93e6 |
| 0.5 | 11844 | 2911 | 1.84e6 |
| 0.75 | 6806 | 2297 | 1.15e6 |
| 1 | 4775 | 2059 | 9.21e5 |

These parameters have no practical meaning. The docstring says only "large and far from the experiments" (problem 2).

## 5. Numbers

mpmath, 60 digits, trapezoid rule with steps `1/8` and `1/16` (they agree to at least 4 digits). A second program on a log scale gives the same ratios for rows 2 and 5.

| τ | ε₀ | blocks | budget | P(A) | P'(A) | excess / δ |
|---|---|---|---|---|---|---|
| 3 | 4 | 10⁸, 10⁵ | 21.6946 | 3.87373e-8 | 4.89087e-18 | 2.5844 |
| 1 | 12 | 10⁹, 10³ | 83.5753 | 1.56604e-9 | 3.82963e-47 | 1.4903 |
| 1 | 16 | 8·10¹³, 22000 | 141.2135 | 3.75641e-13 | 6.23771e-77 | 29.945 |
| 0.75 | 16 | 10⁹, 10² | 121.4337 | 1.80161e-9 | 5.36547e-63 | 1.508 |
| 0.5 | 32 | 5·10¹⁴, 3 | 368.1404 | 1.10224e-14 | 8.38656e-176 | 5.192 |

- `ε₀ = 0.5`, `δ = 0.01`: the least printed budget is `1.238694`. At `1.24` the cost of `prob_le_mixed` is `0.000921` for `N = 25` and `0.000184` for `N = 5`. The docstring is right.

**Search for failures.** Two blocks of any length, `δ ≤ 1/(N+1)`, `ε₀` from a list between `0.5` and `1000`. The score is `min(log(P/δ), log(P/P') - ε)`; a failure needs a positive score.

| τ | failures found at |
|---|---|
| 0, 0.02, 0.05, 0.08, 0.1, 0.12, 0.14, 0.16 | none. The best score is about `-0.42`, at `ε₀ = 0.5`. For `τ = 0.16` it is `-8.3` at `ε₀ = 200` |
| 0.17 | none up to 1000 |
| 0.2 | from 400 |
| 0.25 | from 150 |
| 0.3 | from 100 |
| 0.4 | from 48 |
| 0.5 | from 32 |
| 0.75 | from 16 |
| 1 | from 12 |

- A finer grid with a last block of one check: `0.17` has a positive score from `ε₀ = 2000`, `0.18` from `1000`. For `0.08`, `0.12`, `0.15`, `0.16` the score is negative on the grid from `200` to `20000`, and it falls quickly. `0.165` was also negative, but it is above `√10 - 3`, so the grid is too coarse there.
- Random and local search with two to five blocks and the best union of blocks, `τ` in `{0, 0.05, 0.1, 0.16}`, `ε₀` in `{4, 16, 64, 200}`, and lists in `[0,1]` for `τ = 0.1, 0.16`: no failure. As a control the same search finds failures at `(1/2, 48)` and `(1, 16)`. At `ε₀ = 200` this search is weak (it ends far from the two-block optimum).
- By hand, not a proof: put `s = ε₀/4` and keep only terms of order `s²` in the exponents. For two blocks the limit of the failure region is `τ = √10 - 3`. So this number appears to be the true limit of the two-block method, not a loss of the proof. This does not exclude other lists or terms of lower order.
- `approx_inRange` was tested with random and optimised real lists (up to five blocks), `τ` in `{0, 0.16, 0.5, 1, 3}`, `ε₀` in `{0.5, 4, 32}`: no violation.

## 6. Docstring

- Proof sketch of the failure: `b = τ s + a/2`, the interval `(a, a+1]`, the split at `a + 2s - 4`, the levels `b - 2` and `b + s - 2`, survival with probability at least `1/2`: all agree with the proof.
- Proof sketch of the upper bound: `3b + 41/20 = 2√5 √(log(1/δ))`, the shift by `2s`, the factor `exp(2s² + 2sb)`: all agree. The sum `2s² + 2sb + 2s(τs + b/2 + 1) + s²/2` is the stated budget.
- "Saves `ε₀/80`" and "for each block length": right.
- What stays valid: one direction (`approx_same_scales`), other constants (`approx_mixed_scales`), and threshold `0`. All are stated. The first two need `δ ≤ 1/(N+1)`.
- Wording: the required sentence "The inequality as printed fails for these parameters and this reading" is present, below a header with the version and the theorem number. No sentence says that the paper is wrong. No "first", "new", "novel".
- arXiv 2402.06137v1: Theorem 7 is a Rényi bound for nonnegative queries, threshold `≥ 0`, `σ_Z ≥ √3 σ_X`, and it has no term in the number of checks. Theorem 10 is an ex-post bound, a ratio of expectations at the stopping index `t`, for queries in `[a, b]`. Both sentences are right.

## 7. Brief

The file proves more than the main goal: an interval of thresholds in form (a), a necessary condition on `τ ε₀`, and threshold `0` (optional item 3). It does not reach the better goal "each `τ` in `(0, 1]`".

## 8. Prior art

| Statement | Status | Depth |
|---|---|---|
| Failure of the printed inequality with a threshold in `(√10 - 3, 1]` | NOT FOUND | a remark on one printed statement; a careful counterexample at extreme parameters |
| Some bound free of the number of checks for `τ ≥ 0`, nonnegative queries, these scales | KNOWN (Theorem 7 of arXiv 2402.06137v1, credited there to Zhu and Wang) | - |
| `approx_inRange` with these constants | PARTLY KNOWN (the kind of bound is known; these constants and the threshold term were not found) | a small useful result; the method (condition on the shared noise, shift it, bound a Gaussian tail ratio) is standard |
| `inRange_failure_requires` | FOLLOWS EASILY from `approx_inRange` | a remark |

- Comparison at `ε₀ = 0.5`, `τ = 0`, `δ = 0.01`: Theorem 7 with the standard conversion gives about `1.574`; `approx_inRange` gives `1.2324`. So the new constants are better there.
- Four web searches and the arXiv listing: no erratum, no second version, no public comment on Theorem 1. This is weak evidence.
- The most useful part for a reader is the positive result: at threshold `0` the printed budget is right for queries in `[0,1]`, for every number of checks.

## Not checked

- The proceedings version of the paper, its artifact, and the body of the paper of Zhu and Wang.
- The Lean witness itself by integration (its parameters are too large). Only smaller instances of the same construction were integrated.
- The search has no error certificate, and it does not cover all lists.
- The closed folders.
