# Independent audit of a Lean file, round 13, part p4 (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The files in `scratch/` (including the reviewer's own check files), the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict | Problems |
|---|---|---|
| `DPLean/Selection/GaussianThresholdBinary.lean` | PASS WITH TEXT FIXES | 1 moderate, 3 minor. No false or vacuous theorem found. |

| No. | Lines | Severity | Problem |
|---|---|---|---|
| 1 | 53 | moderate | The case "threshold in `[0, 1]`" is called open. Numerically the printed inequality fails there too, for example at threshold `1` with `ε₀ = 12` or `16`. |
| 2 | 55-57 | minor | Theorem 7 of arXiv 2402.06137v1 is cited without its conditions, and without the fact that its bound is also free of the number of checks. |
| 3 | 52 | minor | The text does not say that the cutoff of the proof is extremely large. |
| 4 | 14 | minor | The text does not say how the paper treats the threshold (no condition in Theorem 1; the only value used in its worked example is `0`). |

## Exact replacements

**Problem 1, line 53.** Replace "The printed bound for binary queries and a public threshold in `[0, 1]` remains open here." by:

> No theorem here treats a public threshold in `[0, 1]`. Numerical: the inequality as printed also fails for some parameters of this case.
> For the public threshold `1`, `ε₀ = 12`, blocks of `10⁹` and `10³` checks and `δ = 1/(N+1)`, the excess `P(A) - exp ε * P'(A)` is about `1.49 δ`.
> For the threshold `1/2`, `ε₀ = 32` and blocks of `5 * 10¹⁴` and `3` checks it is about `5.19 δ`. For the threshold `0` a coarse search found no failure; this case is open here.

The imported file `GaussianAboveThreshold.lean` has the same claim ("OPEN here: queries in `{0,1}` with a public threshold inside the range of the query values, for example `0`, or another threshold in `[0, 1]`"). It needs the same change. It can keep "open" for the threshold `0`.

**Problem 2, lines 55-57.** Replace "Theorems 7 and 10 of arXiv 2402.06137v1 give a related Rényi bound for nonnegative queries and an ex-post bound for bounded queries." by:

> Theorem 7 of arXiv 2402.06137v1 (credited there to Zhu and Wang) gives a Rényi bound that is also free of the number of checks, for nonnegative queries, a public threshold `≥ 0` and `sq ≥ √3 sT`.
> Theorem 10 there gives an ex-post bound for queries with values in a bounded interval; it depends on the stopping time.

**Problem 3, line 52.** Replace "No explicit cutoff for `N` is proved here." by:

> No explicit cutoff for `N` is proved here. The proof uses `b ≥ 30`, so its cutoff is above `10¹⁹⁷`; numerical, for `ε₀ = 4` its conditions need `N` of about `10^86600`. Numerical, the inequality already fails for much smaller `N`.

**Problem 4, line 14.** Replace the row by:

> | Query input | `v i = q i - τ` for public threshold `τ`. Theorem 1 of the paper has no condition on the threshold; the worked example of the paper uses the threshold `0`. |

## 1. Lean check

- The file compiles: no output, exit code 0.
- The copy with `#print axioms`: each of the three main theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
- No `sorry`, `axiom`, `native_decide`, `admit`.

## 2. Statements

`same_scales_fail_binary`:
- Quantifiers: `ε₀ > 0`, then `N₀`, then every `N ≥ N₀`, then `τ`, `q`, `q'`, `A`. This is the docstring.
- `τ` is a function of `ε₀` and `N` only, and both inputs use the same `τ`. So it is public.
- The scales are `2/ε₀` and `4/ε₀`. `noise` uses their squares as variances, so they are standard deviations, as in the paper.
- The budget is `5ε₀²/32 + (√5/2) ε₀ √(log(N+1))`. This is the least printed budget at `δ = 1/(N+1)`, because `log(1/δ) = log(N+1)`. This `δ` is permitted by the paper.
- The two lists differ in both directions (`∃ i j, q i < q' i ∧ q' j < q j`). Both blocks are nonempty in the proof.
- `A` is "stop in the second block". It is not empty and not the full set. The strict inequality itself excludes `P(A) = 0`.
- The direction is right: `exp ε * P'(A) + δ < P(A)` contradicts `(ε, δ)`-DP for the adjacent pair `(q, q')`.
- The failure is not an artefact of the definitions. The integrals in part 3 do not use the file and confirm it.

`binaryThreshold_tendsto`: right, and as the docstring says (`ε₀` fixed, `N → ∞`).

`approx_mixed_lower_bounded`: right. For bad `k`, `a` the additive term can exceed one and the bound is then trivial, for example `k = 0`. Good choices exist (part 4). The lower bound is needed only for `v`. The docstring says no more than the theorem.

Paper, arXiv 2509.08804v1 (HTML):

| Item | Paper | File |
|---|---|---|
| Noise | `N(T, 2/ε)` and `N(q[i], 4/ε)`; second parameter is the standard deviation | same |
| Test | `r ≥ r_T` gives a positive answer, then exit | same |
| Adjacency | `abs(q₁[i] - q₂[i]) ≤ 1` for each `i` | same; mixed directions are permitted |
| Condition | `ε > 0`, `0 < δ ≤ 1/(1+N)`, no condition on `T` | `δ = 1/(N+1)` |
| Threshold | named in the text and used in the first line of Algorithm 1, but not in its input line; the example and Algorithm 2 use `T = 0` | public `τ`, depends on `N` |

Readings under which the printed theorem survives: all changes in one direction (`approx_same_scales`), or possibly a theorem only for `T = 0` (no failure found for binary queries).

## 3. Numerical test of the construction

Two methods: a log-scale sum on a fine grid, and mpmath (50-60 digits, two quadrature rules, step halving).

Example of the brief (`τ = 3`, `ε₀ = 4`, blocks `10⁸`, `10⁵`): budget `21.6946`, `P(A) = 3.87373e-8`, `P'(A) = 4.89087e-18`, excess `2.5844 δ`. This agrees with the expected values.

Construction of the proof at `ε₀ = 4` (`b` defined by `N Φ(-b) = 2`; excess is `P(A) - e^ε P'(A)`):

| b | log10 N | threshold | budget | log10 P(A) | log10 P'(A) | excess / δ |
|---|---|---|---|---|---|---|
| 5 | 6.84 | 2.675 | 20.25 | -6.156 | -14.894 | -0.69 (no failure) |
| 5.5 | 8.02 | 2.938 | 21.72 | -7.203 | -16.776 | 1.82 |
| 6 | 9.31 | 3.200 | 23.20 | -8.343 | -18.750 | 4.89 |
| 8 | 15.51 | 4.250 | 29.22 | -13.858 | -27.584 | 40.5 |
| 10 | 23.42 | 5.300 | 35.34 | -20.914 | -37.951 | 313 |
| 20 | 88.86 | 10.55 | 66.47 | -79.563 | -113.124 | 1.99e9 |
| 30 | 197.61 | 15.80 | 97.90 | -177.307 | -227.373 | 2.0e20 |
| 100 | 2174.2 | 52.55 | 318.9 | -1958.3 | -2123.9 | 7e215 |

- The same test for `ε₀ = 1` fails from about `b = 10`, and for `ε₀ = 8` from about `b = 5.5`.
- The proof estimates `P(A) ≥ Φ(-19b/20)/4` and the upper bound on `P'(A)` held at every tested `b`, also below the range where the proof needs them.
- At `b ≥ 200` the grid value of `P'(A)` is not reliable, because the grid stops at `1.3 b + 12`. I do not use these values. The Lean proof covers `b` from about `632` for `ε₀ = 4`; I did not test the range between by integration.

Conditions of `binary_large_levels`: the least `b` is about `631.5` for `ε₀ = 4` (`log10 N ≈ 86600`), `2408` for `ε₀ = 1`, `275` for `ε₀ = 16`.

## Threshold in `[0, 1]`: the case that the docstring calls open

Values from mpmath, 60 digits, trapezoid rule with step `1/16`. Changes under step halving are below `4e-4` relative. All have `δ = 1/(N+1)` and `A` = "stop in the second block"; the lists are zero then one, against one then zero.

| threshold | ε₀ | first block | second block | budget | P(A) | P'(A) | excess / δ |
|---|---|---|---|---|---|---|---|
| 1 | 12 | 10⁹ | 10³ | 83.5753 | 1.56604e-9 | 3.82963e-47 | 1.490 |
| 1 | 16 | 8·10¹³ | 22000 | 141.2135 | 3.75641e-13 | 6.23771e-77 | 29.945 |
| 0.75 | 16 | 10⁹ | 10² | 121.4337 | 1.80161e-9 | 5.36547e-63 | 1.508 |
| 0.5 | 32 | 5·10¹⁴ | 3 | 368.1404 | 1.10224e-14 | 8.38656e-176 | 5.192 |

- So "open for `[0, 1]`" is no longer a good description. It is a numerical result, not a Lean theorem.
- A coarse search (two blocks, `ε₀ ≤ 200`, also `δ < 1/(N+1)`) found no failure for the thresholds `0`, `0.1`, `0.25`. It found failures for `0.4` (from `ε₀ = 48` in the list), `0.5` (from `32`), `0.75` (from `16`), `1` (from `12`). The search is coarse, so this is no evidence of a proof for small thresholds.
- These `ε₀` are large. They are far from the experiments of the paper.
- Two earlier runs of my search used a range of threshold noise that was too short and gave false failures at threshold `0`. I discarded them. The table above comes from the wide range.

## 4. `approx_mixed_lower_bounded`

- 40000 random cases (`N ≤ 12`, `k ≤ 6`) and 4000 cases with two blocks of up to 299 checks at the floor and changes in both directions. The worst set `S` was found exactly from the outcome probabilities (Gauss-Legendre). No violation. Largest ratio of excess to bound: `0.0097` (random) and `0.929` (blocks). There were 518 cases with positive excess and bound below one.

Budgets for total additive cost `10⁻⁵`, scales `2/ε₀` and `4/ε₀`, best `k`, `a` and split of `δ`:

| ε₀ | printed | `approx_mixed_scales` | this theorem, c = 1 | this theorem, c = 0 | Theorem 7 + standard conversion, threshold 1 |
|---|---|---|---|---|---|
| 0.5 | 1.936 | 2.462 | 2.262 (k = 1889) | 2.243 | 2.301 |
| 1 | 3.950 | 5.049 | 4.690 (k = 2659) | 4.611 | 4.864 |
| 2 | 8.212 | 10.597 | 10.046 (k = 5522) | 9.723 | 10.782 |
| 4 | 17.674 | 23.194 | 22.811 (k = 27950) | 21.445 | 25.907 |
| 8 | 40.349 | 54.388 | 56.889 (k = 1.43e6) | 50.890 | 71.188 |

- The printed budget and `approx_mixed_scales` need `N + 1 ≤ 10⁵` at this `δ`. The theorem here holds for every `N`. So it is useful for long runs.
- It is always above the printed budget in this table (by 17 % to 41 % for c = 1). It is a valid bound, not a repair of the printed constants.
- For c = 1 and `ε₀ = 8` it is worse than `approx_mixed_scales` when that theorem applies.
- "Standard conversion" is `ε + log(1/δ)/(α-1)`. A sharper conversion can lower the last column.

## 5. Docstring

- Proof sketch: `(21b/40 + s/20)/s`, `m Φ(-(b - 9s/10))` in `[2, 3]`, the interval that starts at `19b/20`, the split at `19b/20 + 9s/5`: all agree with the proof.
- The last paragraph of the sketch (prefix of `k` checks) agrees with `prefix_miss` and `prob_prefix_bounds`.
- `ε₀ = 0.5`, `ε = 1.24`: the additive cost of `prob_le_mixed` is `0.000921` for `N = 25` and `0.000184` for `N = 5`. The sentence is right.
- "What stays valid" (one direction; `approx_mixed_scales`) agrees with the imported statements.
- arXiv 2402.06137v1: Theorem 7 is a Rényi bound for nonnegative queries, with threshold `≥ 0` and `σ_Z ≥ √3 σ_X`. Theorem 10 is an ex-post bound for queries in `[a, b]`. The sentence is right but incomplete (problem 2).
- Wording: no "first", "new", "novel". The sentence "The inequality as printed fails for these parameters and this reading" is present.

## 6. Names

No name of this file occurs in the other files of `DPLean/` that I searched. The folders that the rules close were not searched.

## Not checked

- The proceedings version of arXiv 2509.08804, the body of the paper of Zhu and Wang, and the DiPApprox artifact. So I cannot confirm the sentence that the artifact does not contain the binary failure.
- One short web search gave no earlier source for the binary failure. This is weak evidence.
- The failures for thresholds in `[0, 1]` have no Lean proof and no interval-arithmetic certificate.
- Name clashes in the closed folders.
