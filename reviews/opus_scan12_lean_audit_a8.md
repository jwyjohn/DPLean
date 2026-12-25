# Independent audit of the Lean files, round 12, part a8 (Claude Opus 5.6, 25 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper or reads the code of a public program, the comparison is the reviewer's reading; a person should compare it with the source before any outside use. This repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

## 1. Verdicts

| File | Verdict | Serious | Moderate | Minor |
|---|---|---|---|---|
| `DPLean/Prediction/SpeculativeAccount.lean` | PASS WITH TEXT FIXES | 0 | 0 | 3 (m1, m2, m4) |
| `DPLean/Prediction/SpeculativeTwoPairs.lean` | PASS WITH TEXT FIXES | 0 | 0 | 3 (m1, m3, m4) |
| `DPLean/Prediction/SpeculativeDecoding.lean` (round 11, only read as the base file) | text is out of date | 0 | 1 (M1) | 0 |

No theorem statement is false, vacuous or weaker than its text.

## 2. Problems

**M1 (moderate). `SpeculativeDecoding.lean`, lines 142 to 145, "Limits".** The text calls the value for `T ≥ 2` and `0 ≤ ε < T ε₀` open. The two new files prove a large part of it: all `ε ≥ T ε*`, and for `T = 2` all `ε ≥ ε*`. The text also gives `0.7706` only as a result without proof ("Not in Lean", "A numerical search found no larger value"). It is now the theorem `isGreatest_two_tokens`. Replace the complete list item by:

> * For `T ≥ 2` the theorem of this file assumes `ε ≥ T ε₀`. The weaker condition `ε ≥ ε₀` is not sufficient: for `T = 2` and `ε = ε₀ = 1` the largest value is `0.7706` (rounded), and `1 - (1 - V)² = 0.7647`. Two later files have more. `DPLean.Prediction.SpeculativeAccount`: the value `1 - (1 - V)^T` for each `ε ≥ T ε*`, and an upper bound for each `T` and each real `ε`. `DPLean.Prediction.SpeculativeTwoPairs`: the exact value for `T = 2` and each `ε ≥ ε*`. **Open:** the exact value for `T = 2` and `0 ≤ ε < ε*`, and for `T ≥ 3` and `0 ≤ ε < T ε*`.

**m1 (minor). Duplicated definitions.** `SpecAccount.starLevel` (`SpeculativeAccount.lean`, line 111) and `SpecDecoding.TwoPairs.crossLevel` (`SpeculativeTwoPairs.lean`, line 928) are the same expression. The proof that it is at least `1` is also there two times. `TwoPairs.tokenCurve` (line 934) is the curve of the star pair written with hinges, and the private `token_step_mul` is `star_dominates` in that notation. Suggestion: put one definition of the level and its two bounds into `SpeculativeDecoding.lean`, after `draftCost_le_iff`, and use it in both files. Without a code change, add this sentence to the docstring of `crossLevel`:

> The same number is `SpecAccount.starLevel` in `DPLean.Prediction.SpeculativeAccount`, and `tokenCurve ε₀` is the hockey-stick curve of the star pair of that file.

**m2 (minor). `SpeculativeAccount.lean`, lines 83 to 85.** The reader is not told that a second file has the exact value for two tokens. Add after "the account is only an upper bound in this file.":

> For `T = 2` and `ε ≥ ε*` the exact value is in `DPLean.Prediction.SpeculativeTwoPairs`; for `ε₀ = ε = 1` it is `0.7706`, and the account is `0.7848` (rounded).

**m3 (minor). `SpeculativeTwoPairs.lean`, line 58 and line 1356.** The open range is given as `1 ≤ e^ε < crossLevel ε₀`. Item 7 is about each real `ε`, so a reader can ask about `e^ε < 1`. That range is also not in the file. By the symmetry of the relation, the value at `-ε` follows from the value at `ε`. Replace the first sentence of the item at line 58 by:

> * **Open:** the exact value for two tokens and `1 ≤ e^ε < crossLevel ε₀`. Levels below `1` are not in this file; the relation is symmetric, so the value at `-ε` is `1 - e^(-ε)` plus `e^(-ε)` times the value at `ε` (not in Lean).

**m4 (minor). A related source is missing in "Earlier work" of both files.** Awan and Rao, *Privacy-Aware Rejection Sampling* (arXiv 2108.00965; JMLR 24, 2023), study a rejection sampler whose run time (the number of iterations) is visible. They give an `(ε, δ)` curve and a trade-off function for the run time (Theorem 10), and also for the run time together with the output (Corollary 11). The rejected proposals are not visible there. Add to both files:

> * The privacy cost of the visible run time of a rejection sampler is KNOWN (arXiv 2108.00965, Theorem 10 and Corollary 11). There the observer sees the number of iterations, not the rejected proposals.

## 3. Compile and axioms

* I compiled one copy of each file, with extra lines at the end, using `-DautoImplicit=false -DrelaxedAutoImplicit=false`. Exit code 0, no warning. The only output is that of the added `#print axioms` lines.
* 10 theorems of file 1 and 14 theorems of file 2: only `propext`, `Classical.choice`, `Quot.sound`.
* No `sorry`, `axiom`, `native_decide`, `admit` or `set_option`.
* Instances that compile: `isGreatest_adaptive_of_log` for `Fin 4`, `ε₀ = 1`, `T = 3`, `ε = 3`; `isGreatest_two_tokens` for `Fin 4`, `ε₀ = ε = 1`. So the hypotheses can be satisfied.

## 4. Definitions

* `draftView p q` is the law of the complete run: `inl x` has the mass `q(x) min(1, p(x)/q(x))`, and `inr (x, y)` has the mass `q(x) (1 - min(1, p(x)/q(x))) (p(y) - q(y))₊ / Z`. This is "accepted token" or "rejected draft and replacement". For `q x = 0` the factor `q x` removes the junk value. For `Z = 0` a rejection has probability `0`.
* `draftPairs Ω ε₀` is the set of all pairs `(draftView p q, draftView p' q)` with three laws, `RatioAdj ε₀ p p'` and the same `q`. Zero masses are permitted.
* `adaptiveValues C T ε` is the set of all `P(S) - e^ε Q(S)`, for each family of step pairs in `C` indexed by the history, and each event `S` of transcripts. Its maximum is the hockey-stick divergence. The history contains the rejected drafts.
* `starLevel`, `starMass`, `starP`, `starQ`, `crossLevel`, `tokenCurve`: as in the text. No hidden assumption.
* The one-token curve agrees in all files. For `u ≥ 1`: `tokenCurve_of_one_le`, `star_hockeyStick` and `isGreatest_draftView_all` have the same right side. For levels from `e^-6` to `e^6` the star curve, the hinge formula and the reflected round-11 curve differ by at most `4e-16`.

## 5. Numerical tests (own programs; `draftView` simulated from the algorithm)

**File 1.**

* Star pair, six values of `ε₀` from `0.05` to `4`: sums `1`, no negative mass, `1 ≤ s < e^ε₀`.
* Domination: 400 000 random admissible pairs, vocabulary 2 to 5, five `ε₀`, 43 ratios `y / x` each. Largest excess `-3e-5`, so there is no violation.
* Adaptive strategies against the account: backward recursion for `T = 2` to `7` with the two example pairs and their reversals. No value is above the account.
* `1 - (1 - V)^T` against the account at `ε = T log s`: equal to `1e-15` for the three rows of the table. At `T log s - 0.05` the account is larger, by `2e-5` to `5e-4`.
* The table: all entries are correct after rounding.
* The gap "at most `0.026`": I find `0.0256` (`ε₀ = 0.5`, `T = 3`, `ε = 0.03`). The number is right, with a small margin.

**File 2.**

* `draftView_two_levels`: differential evolution, vocabulary 2 to 6, nine `ε₀` from `0.05` to `4` (45 runs). Largest excess `2e-16`. The bound is reached to `1e-7` or better in most runs with at least 3 tokens. A few runs stop at a lower local maximum.
* Equality: both examples give slack `0` (to `5e-16`), with `H[1] = H[E] = V`, and `H[1] = 1 - e^(-ε₀)`, `H[E] = t`.
* `draftView_mixture`: the same random pairs, 60 levels, one `θ` for each pair: excess `0`. `level_exp_le_tanh`, `curve_le_of_level_one` and `no_common_pair` follow from the two-level inequality; the three-token example agrees with them.
* The inequalities in the proof sketch (`a' + b(1) ≤ t`, `a ≤ t`, the budget inequality, the two accepted parts, the bound of the rejected part): excess at most `6e-16`.
* `isGreatest_two_tokens`: search over the first pair, exact continuation for the second token, 4 to 6 tokens. Explicit transcripts of the example pairs give the same values.

| `ε₀ = 1`, `ε` | formula | search minus formula | explicit transcripts | account |
|---|---|---|---|---|
| `0.8` | `0.7837033` | `2e-16` | `0.7837033` | `0.789605` |
| `1` | `0.7705922` | `2e-16` | `0.7705922` | `0.784781` |
| `1.5` | `0.7646552` | `-3e-11` | `0.7646552` | `0.767520` |
| `2` | `0.7646552` | `-6e-12` | `0.7646552` | `0.764655` |

  Also `ε₀ = 0.3, 2, 4`: no excess above `4e-16`. At `ε₀ = ε = 1` a search with only random starts stops at `0.7679`; the starts near the example pairs reach the maximum.
* The open case `ε₀ = 1`, `ε = 0`: lower bound `0.821533`, account `0.841465`. The printed interval is right. My search finds no value above the lower bound.

**An error in my first run.** The first version of my search reported excesses up to `0.0175` in the two-level inequality. The cause was my program: it rescaled `p` after the ratio limit, so some pairs were not admissible. After the correction there is no excess. All numbers above that use this sampler are from the corrected version.

## 6. Text

* The number of tokens is given for each result. "Exact" and "largest" are supported by `IsGreatest` theorems. Numbers are marked numerical.
* The claims about the vocabulary (at least 4, at least 3, each finite) agree with the hypotheses.
* No "first", "new" or "novel", no names of research notes, no local paths.
* The referee report agrees with the files on all points that I tested.

## 7. Prior art

* arXiv 2106.08567: Theorem 10 is adaptive composition of dominating pairs; Lemma 9 characterises hockey-stick curves. The citations are right.
* arXiv 2610.38126v1: Propositions 3.1 and 3.2 compare with a public reference. No exact `(ε, δ)` curve. The citation is right.
* arXiv 2108.00965: see m4. arXiv 2608.29111 (abstract only): cloud and edge decoding with fused distributions, no speculative decoding in the abstract.
* Four web searches. An exact privacy curve for speculative decoding, or for token sampling with visible rejected drafts: NOT FOUND. This does not prove absence.

## 8. Not checked

* The original files were not compiled separately; the copies differ only by the added lines at the end.
* Papers were read through a summarising tool, two of them only for the first 100 000 characters. arXiv 2411.01076, 2211.17192 and 2302.01318 were not opened again.
* I did not check each step of the Lean proofs by hand. Blocks of drafts, a private draft model and rounding were not examined.
