# Independent audit of the Lean files, round 12, part a11 (Claude Opus 5.6, 25 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper or reads the code of a public program, the comparison is the reviewer's reading; a person should compare it with the source before any outside use. This repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

## 1. Verdict

| File | Verdict | Problems |
|---|---|---|
| `DPLean/Correlated/ErrorFeedbackThreshold.lean` | **PASS WITH TEXT FIXES** | no statement problem, 0 serious, 7 moderate, 12 minor. All are in the text |

The file compiles without output. The 27 main theorems use only `propext`, `Classical.choice`, `Quot.sound`. There is no `sorry`, `axiom`, `native_decide` or `admit`.

| No. | Line | Severity | Problem |
|---|---|---|---|
| T1 | 21–22, 37–38 | moderate | "each privacy bound for DP-SGD" is wider than the theorem |
| T2 | 55 | moderate | "a jump and not a gradual change" is true only without a limit for the number of steps |
| T3 | 103–104 | moderate | the rule does not name the adjacency, the batch law and the public bound `H`; random batch sizes are not in the rule |
| T4 | 106 | moderate | "the printed noise is 0.0168" puts `G' = H`. The definition of the paper gives a larger `G'` for this example |
| T5 | 107–108 | moderate | "the noise that DP-SGD needs" is not specified. The value of `δ(1)` depends on it (0.0008 to 0.89) |
| T6 | 88–94 | moderate | hypotheses of Theorem 3.7 and the definition of `G'` are missing. The examples are not instances of the printed setting. "This file does not evaluate the printed condition" contradicts line 106 |
| T7 | 129 | moderate (rule) | says more about arXiv 2601.15061 than that it uses this error feedback |
| T8 | 21 | minor | "nothing is stored for a later step": the residual is stored for one step |
| T9 | 46 | minor | "a shorter fill phase" is false for `M C₂ < H` |
| T10 | 82 | minor | "Before the release both states are at least `C₂`" is false for step 0 and after the drain step |
| T11 | 53, 1738 | minor | the noise bound for the opposite store also needs `M (H + C₂) ≤ B H`; the theorems do not cover `T = 420` |
| T12 | 107 | minor | 0.123 and 0.200 are rounded to the wrong side |
| T13 | 1278 | minor | the docstring names the hypothesis `H ≤ n (H - C₂)`. It is not in the statement |
| T14 | 1278, 1349, 1491 | minor | hypotheses of the statement are missing in the docstring (`C₁ ≥ 0`, `n ≥ 1`, `H > C₂`) |
| T15 | 1380 | minor | the title "Each `H > C₂` permits a store" needs `C₂ > 0` |
| T16 | 91 | minor | the condition on `ε` and "each batch that can occur" are missing |
| T17 | 98–99 | minor | the account after the repair is missing |
| T18 | 114 | minor | the reverse direction (outputs from the models) needs step sizes that are not 0 |
| T19 | 994 | minor | the title says "each bound" |

## 2. Replacement text

**T1, lines 21–22** (also T8): replace "nothing is stored for a later step. The state is the mean residual of the step before, and each privacy bound for DP-SGD with the clip norm `C₁ + H` is a bound for the algorithm." by

> nothing is stored for more than one step. The state is the mean residual of the step before. A bound for the whole transcript of DP-SGD with the clip norm `C₁ + H` is then a bound for the algorithm, if it holds for the exchange of one record, the same law of the batches, the same divisor `B`, gradients that depend on the history, and vectors in the doubled dimension (`mixedRun_le_of_dpsgd`).

**T1, line 38**: replace "So a bound for all such pairs of DP-SGD runs is a bound for the algorithm." by

> So a number `δ` that bounds the divergence, at one `ε` and in one order, of all pairs of such DP-SGD runs that differ in the record `i₀` is a bound for the algorithm at this `ε` and in this order. The law of the batches is any law on a countable set, and it is the same in both runs. A bound for the last model alone, or only for a fixed dimension, does not transfer.

**T2, line 55**: replace the paragraph by

> The stored shift for one participation does not go to `0` if `H` goes down to `C₂`. Only the number of the fill steps grows. So there is a jump at `H = C₂` if the number of steps has no limit: at `H = C₂` the shift grows as `√k`, and for each `H > C₂` there are runs in which it grows as `k` (up to `C₂`). For a fixed number `T` of steps these examples need `n + M + 2 ≤ T`. So they do not exist if `H` is too near to `C₂`, and this file states no jump for a fixed `T`.

**T3, lines 103–104**: replace the paragraph by

> Clip each raw gradient to `C₁ + C₂` before the error feedback (`C₁, C₂ > 0`). If each batch has at most `B` records and the sum is divided by the fixed number `B`, account as DP-SGD with the clip norm `C₁ + C₂`, the same law of the batches and the exchange of one record. (An accountant for Poisson batches and one added record is not an accountant for this case.) If the size of a batch can be larger than `B`, for example with Poisson batches, clip each raw gradient to a radius `C₁ + H`, do not clip the error state, and account as DP-SGD with the clip norm `C₁ + H` and this law of the batches. Without the first clip, `uniformRun_close_any` is an account only if a public bound `H` for the raw residuals of each possible record is known. If a raw gradient norm can be above `C₁ + C₂`, the ordinary accountant of DP-SGD is not valid in general.

**T4, T5, T12, lines 106–108**: replace the paragraph by

> *Numerical remarks (not in Lean; batches of a fixed size, one record exchanged).* Take `N = 42000`, `B = 1000`, `C₁ = C₂ = 1`, `C = B C₂`, `T = 420` and `δ = 8 · 10⁻⁶`. For `ε = 8` and `H = 10`, the opposite store (`n = 2`, `M = 416`, the exact divergence of the two laws in `opposite_hockeyStick_ge`) needs at least `0.0847`. A variant of it with the residuals `-H` and `H` of the exchanged record in the store phase needs at least `0.1229` (last output only, in the order `-H` against `H`). The account `uniformRun_close_any` is valid from `0.2002`. The printed formula gives `0.0168` if `H` is in the place of `G'`. With `G' = max {0, G + σ - C₁}` as in the paper, the two examples have `G' = 23` and `G' = 32`, and the formula gives `0.0385` and `0.0535`. For `ε = 1` and `H = 1.1` (`n = 11`, `M = 407`), take the noise at which the composition of `T` steps of DP-SGD with batches of a fixed size, the clip norm `C₁ + H` and one exchanged record reaches `δ` (`0.0078` to `0.0086`, for two constant pairs of data sets). Then the opposite store has `δ(1)` of about `0.6`.

**T6, lines 88–89**: replace the paragraph by

> Theorem 3.7 of the paper (version 2) gives the noise condition `σ₁² ≥ 32 T G̃ log(1/δ)/(N² ε²)` with `G̃ = C₁² + 2 min {C², G'²}` and `G' = max {0, G + σ - C₁}`, for `0 < C₁ ≤ C₂ ≤ C/B` and `B/N ≤ 1/5`. Here `G` bounds the average gradient, and `σ` is the constant of the variance assumption. The paper says that these bounds can be arbitrarily large. The text describes a minibatch and data sets that differ in one sample. The proof uses independent sampling with the rate `B/N` and one added record. No theorem of this file evaluates the printed condition. The numerical remarks below do.

**T6, lines 93–94**: replace the item by

> * If a record can have `H > C₂`, the inequality of Theorem 3.7 (version 2) as printed fails for suitable parameters and this reading: batches of a fixed size, one record exchanged, all models released. A theorem of this type for fixed losses is in `DPLean.Correlated.ErrorFeedbackRelease`. The examples here use gradients that depend on the step. So they are examples for Algorithm 2, and not instances of the setting of the theorem, which has one fixed loss for each record.

**T7, line 129**: replace by

> * Later work uses this error feedback (arXiv 2601.15061).

**T9, line 46**: replace "a larger shift with a shorter fill phase, `n (H - C₂) ≥ H`" by

> a larger shift for each participation (for `C₂ > 0`), with a fill phase that does not depend on `M`: `n (H - C₂) ≥ H`

**T10, line 82**: replace "Before the release both states are at least `C₂`, so the released part is `C₂` in both data sets." by

> Before the steps `1, …, n + M` both states are at least `C₂` (for the opposite store if `k (H + C₂) ≤ B H`), so the released part is `C₂` in both data sets. Before step `0` both states are `0`.

**T11, line 53**: after "`M B / N ≥ 16/ε`" add

> , and for the opposite store also `H > C₂` and `M (H + C₂) ≤ B H`. (These conditions do not hold for the parameters of the numerical remarks below. Those remarks use the exact divergence of the two laws.)

**T13, T14, line 1278**: replace "`H > C₂ ≥ 0`, the batches of the steps before the release have `B` records, `H ≤ n (H - C₂)`, and the record" by

> `H > C₂ ≥ 0`, `C₁ ≥ 0`, `n ≥ 1`, the batches of the steps before the release have `B ≥ 1` records, and the record

and add at the end: "The condition `H ≤ n (H - C₂)` is needed only for the bound `H` on the residuals (`oppositeGrad_residual_le`)."

**T14, line 1349**: replace "`C₂ ≥ 0`, `H ≥ 0`, and" by "`C₁ ≥ 0`, `C₂ ≥ 0`, `H ≥ 0`, `n ≥ 1`, and". **Line 1491**: replace "If `M (H + C₂) ≤ B H`," by "If `H > C₂ ≥ 0`, `C₁ ≥ 0`, `n ≥ 1` and `M (H + C₂) ≤ B H`,".

**T15, line 1380**: replace the title by "**Each `H > C₂ > 0` permits a store.**", and add at the end: "(For `C₂ = 0` the statement is true, but the difference is `0`.)"

**T16, line 91**: replace "`|b_t| H ≤ B C₂`, the printed form holds with `H` in the place of `G'` for the Poisson reading, under conditions on the noise and on the Rényi order that only the printed proof has." by

> `|b_t| H ≤ B C₂` for each batch that can occur, the printed form holds with `H` in the place of `G'` for the Poisson reading, if `ε ≤ 2.3 log(1/δ)` and if the conditions on the noise and on the Rényi order hold that only the printed proof has.

**T17, line 98**: after "and do not clip the error state" add ", and account as DP-SGD with the clip norm `C₁ + H`".

**T18, line 114**: add "If all step sizes are not `0`, the outputs are also functions of the models."

**T19, line 994**: replace the title by "**Below the threshold, transfer from DP-SGD with the clip norm `C₁ + H`.**"

## 3. Details for the eight points

**1. The model: correct.** I read the HTML page of version 2 (17 April 2024). Algorithm 2 has `e⁰ = 0`, `v^t = (1/B)Σ clip(∇f(x^t;ξ_i), C₁) + clip(e^t, C₂)`, `x^{t+1} = x^t − η^t(v^t + w^t)`, `e^{t+1} = e^t + (1/B)Σ∇f(x^t;ξ_i) − v^t`, and only `x^t` is released. `state`, `value` and `efRun_eq` are the same. The history is the vector of noisy outputs. For `η^t ≠ 0` it has the same information as the models.

**2. Below.** The hypotheses of the statements and of the theorem docstrings agree. The theorems have `#b_t H ≤ B C₂`, so a batch can also have fewer than `B` records.
The transfer sentence is right only with the conditions of T1. In `mixedRun_le_of_dpsgd` the premise `hacc` is for the exchange of one record on the same index set, one law `π`, one `σ`, one `T`, one `ε`, one order, all measurable history-dependent vectors of norm at most `C₁ + H` in `E × E`. The public noise is no problem: `hacc` covers each value of it. Add/remove with a fixed divisor is the case "one gradient is 0"; a bound for only these pairs needs `mixedRun_le_of_block`.

**3. Above: correct.** Each line of the phase table is right, with the text problem T10. Without `k (H + C₂) ≤ B H` the store can leak: for `C₁ = 0`, `H = 2`, `C₂ = 1`, `B = 2`, `n = 2`, `M = 4` and four participations, the differences are `0, 0, 0, 0, −1, −3/2, −3/2, −1`. So the condition is needed for the identity as stated.

**4. The jump.** For fixed `T` the released values are continuous in the residuals. So the largest divergence for fixed `T` is continuous in `H` (paper argument, not in Lean). At `T = 420` the opposite store has 407 store steps for `H = 1.1 C₂`, 317 for `1.01 C₂`, 83 for `1.003 C₂`, and it does not fit for `1.002 C₂`. The other uses of "exact", "largest", "least" and "all" are supported: "all released values before the last step are equal" is `silent_identity`.

**5. Each size: correct.** The docstrings agree with the statements. `replace_shift_le_any` has the residual term `2 H k`. It is an upper bound; the file does not say that it is attained.

**6. Numbers** (own programs, no code of the referee).

| Text | My value | Formula or construction |
|---|---|---|
| 0.0168 | 0.01676 | printed formula with `H = 10` in the place of `G'`, `C ≥ 10` |
| 0.0847 | 0.08471 | opposite store, `n = 2`, `M = 416`, shifts `min(11k/1000, 1)`, order (special, ordinary). Other order: 0.02976 |
| 0.123 | 0.12298 | shifts `min(11k/1000, 1)` against `−min(9k/1000, 1)`, order (`−H`, `+H`). Other order: 0.11421 |
| 0.200 | 0.20011 | `Σ_k P(K=k) δ_{R_k}(8) = δ`, `K ~ Bin(420, 1/42)` |
| about 0.6 | 0.579 to 0.639 | opposite store, `n = 11`, `M = 407`, at the noise below |

*The noise for the last row* (numerical accountant, two grids):

| Noise rule for the clip norm 2.1, `ε = 1` | noise | `δ(1)` of the opposite store |
|---|---|---|
| fixed size, special gradient `±C`, others `0` | 0.00775 | 0.639 |
| fixed size, special gradient `±C`, others `−C` | 0.00862 | 0.579 |
| Poisson, one record added | 0.00431 | 0.887 |
| the curve in `uniformRun_close_below` | 0.0563 | 0.0008 |

So "about 0.6" is right for the first two rows only. In the last row `δ(1)` is still 100 times the target.

*T4 in detail.* The drain step of the opposite store has the mean gradient `−(C₁ + H) = −11`. So `G ≥ 11`. In the store phase the special gradient is `−11` and the others are `2`. The variance is `13² (1/N)(1 − 1/N)`. So the constant `σ` of the paper is about `13`, and `G' = 11 + 13 − 1 = 23`. For the variant, `σ` is about `22` and `G' = 32`.
**The conclusion does not change.** At these larger values of the printed noise the divergence of the last output is `δ(8) = 0.114` for the opposite store and `0.176` for the variant, against `8·10⁻⁶`.

**7. The wording on Theorem 3.7.** No sentence says or suggests that the paper is wrong. No failure is claimed for the Poisson reading. A careful reader can object to these points: the missing `C₁ ≤ C₂ ≤ C/B` and `B/N ≤ 1/5` (the numerical examples satisfy them with `C = B C₂`, and then the minimum is `G'²`), the missing definition of `G'`, and the step-dependent gradients (T4, T6). The paper has no upper limit for the gradients: it says that the bounds "can be arbitrarily large". The convergence theorem (Theorem 3.6) asks for `C₂ ≥ 3C₁ + σ/B`; it is not touched.
I checked the paper argument of line 91: with the lemma of the paper, the sum of the Rényi terms is at most `α ε²/(8L)`, `L = log(1/δ)`, and the conversion gives `ε²/(8L) + ε/√2 ≤ ε` for `ε ≤ 2.3 L`.

**8. The rule.** True for batches of at most `B` records with the conditions of T3. As written it is not complete for random batch sizes. The repair without the second clip is right for all batch sizes, because the state is then always the mean residual of the step before.

## 4. My tests

- Exact fractions, below: 4000 random runs (fixed and random batch sizes, also `C₁ = 0`), 15658 state identities, no failure; no violation of the shift bound.
- Exact fractions, above: 9288 silent and 3143 opposite runs, `H/C₂ ∈ {1.01, 1.1, 1.25, 1.5, 3, 10}`, `C₁ ∈ {0, 1, 5/2}`, six pairs `(B, N)`, `M ≤ 6`. I checked all residuals, the states after each phase, all released values and the difference `−2C₁/B`. No failure.
- Dimension two, history-dependent gradients: the block construction gives the same path as Algorithm 2 (error below `10⁻¹²`, 3000 runs), and all block vectors have a norm of at most `C₁ + H`.
- Search for large shifts: the largest ratio to the bound is 0.98 below the threshold and 0.86 for `replace_shift_le_any`.
- The noise inequality in 234 cases: at the stated noise the divergence is at least 389 times `δ`. So it is safe and not sharp, as the text says.

## 5. Prior art and limits of this audit

Two short web searches found no correction of Theorem 3.7, no threshold and no account for fixed-size batches. This agrees with "NOT FOUND".
**Not checked:** the conference version and its supplement (PDF only), OpenReview, Google Scholar, the public code. I read the relevant parts of arXiv 2601.15061, and not each line. I did not check the last-model-only release. I did not test the law identity `run_eq_dpsgd` by sampling; the test is path by path. I read the imported files only where this file uses them. The scripts of the referee were read once, to find which noise rule gives "about 0.6"; my values come from separate programs.
