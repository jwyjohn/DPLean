# Independent audit of the Lean files, round 12, part a13 (Claude Opus 5.6, 25 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper or reads the code of a public program, the comparison is the reviewer's reading; a person should compare it with the source before any outside use. This repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict | Serious | Moderate | Minor |
|---|---|---|---|---|
| `DPLean/Selection/StoppingTimeOnly.lean` | **PASS WITH TEXT FIXES** | 0 | 2 | 5 |

All theorems are right in meaning. All problems are in the header text.

## Problems and replacement text

**M1 (moderate), lines 56-58.** "Laplace noise is lower from `T = 2` on" suggests that Gaussian noise is better for `T = 1`. That is false. For `T = 1` no threshold noise is necessary.
The Laplace mechanism with scale `Δ` has the standard deviation `√2 Δ ≈ 1.41 Δ` at `(1, 0)`, against `3.73 Δ`. Replace the last two sentences ("The values here ... not in Lean).") by:

> The values here, for `(1, 1e-5)`, are 3.7 for `T = 1` and 5.0 for `T = 2`. So AboveThreshold with Laplace noise is lower from `T = 2` on. For `T = 1` no threshold noise is
> necessary, and Laplace noise of scale `Δ` has the standard deviation `1.4 Δ`. So Laplace noise is lower for every `T` at this privacy level (numerical, not in Lean).

"Every `T`" is safe: the value here does not decrease in `T`, because additional checks can have a very high threshold.

**M2 (moderate), lines 36-37.** "The score and the threshold of check `t` can depend on `t`, on public data and on 'not stopped before'." Read literally, the score does not depend on the private validation
data. The text also does not say that the threshold must be the same number in the two runs (in Lean: one `c` for both), or that training patients are not covered. Replace these two sentences by:

> 3. No hidden noisy score is used again. The threshold of check `t` is the same in the two runs. It can depend on `t`, on public data and on "not stopped before". The score of check `t` can also
> depend on the validation patients, and one patient moves it by at most `Δ`. Scores and thresholds do not depend on earlier noisy scores. The model at check `t` must not depend on the validation patient. The theorem gives no guarantee for the training patients.

Keep the rest of item 3 (patience rule, moving average, learning rate).

**m1 (minor), lines 53-54.** "This is much lower than the cost of the composition" is not true for small `T`: equal for `T = 1`, and 5.02 against 5.28 for `T = 2`. Replace by:

> This is never higher than the cost of the composition of `T` Gaussian mechanisms, and it is much lower for large `T`.

**m2 (minor), line 38.** 0.614 and 0.501 are values for the best threshold. Replace "it has the gain 0.614, and the formula gives 0.501 (numerical)" by:

> it has the gain 0.614 with the best `a`, and the formula gives 0.501 (numerical)

**m3 (minor), lines 9-12.** Many runs stop when the score is too LOW. Add after "stay hidden.":

> For a rule that stops when the noisy score is at most a threshold, change the sign of the scores and of the thresholds; the two directions below then change places.

**m4 (minor), lines 77-78.** Add to the limits:

> It does not treat a stop rule with two sides (stop if the noisy score leaves an interval).

**m5 (minor), lines 82-83.** The numbers alone do not say what the sources contain. Replace by:

> We did not find the exact value in the literature; the search was thin. Related bounds: target charging (arXiv 2302.11044, arXiv 2612.17559), AboveThreshold with Gaussian noise on the threshold and on the
> queries (Zhu and Wang, NeurIPS 2020; arXiv 2402.06137), and private sequential tests (arXiv 2508.06377). The statement about one bit is small, so an old source is possible.

## Details

**Compile and axioms.** A copy with 13 `#print axioms` lines compiles with no other output. Each main theorem has only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `axiom`, `native_decide`, `admit`.

**Model.** `stopTime c x` is the smallest `t` with `c t ≤ x t`, else `none` (proved: `stopTime_eq_some_iff`, `stopTime_eq_none_iff`). `scoreLaw` is a product of `N(v t, σ²)` (variance `σ ^ 2`, correct).
`scoreLaw_stopTime` connects the measure with `stopLaw`. Scores and thresholds are fixed vectors, so earlier noisy scores cannot enter. `ScoreAdj Δ u v` says that `u` is smaller by at most `Δ` at each check.
This agrees with both docstrings. "Late" has `u` first and "early" has `v` first, as named. `stopTime_dp_iff` has both directions.

**Junk values.** Both profiles are suprema of sets bounded by 1 (proved, private lemmas), over a nonempty type. For `T = 0`, `lateProfile = 1 - e^ε`; `T ≠ 0` is a hypothesis where this matters.
`σ ≠ 0` excludes a division by zero.

**Range of the maximum.** `isGreatest_*` takes the maximum over all `c`, `u`, `v : Fin T → ℝ` with `ScoreAdj` and all finite sets `A` of outcomes. `Option (Fin T)` is finite, so these are all events.
The hypotheses are satisfiable, and the value is attained by constant data. So "exact worst case" is a theorem in both directions.

**Own numerical tests** (seeded random data, own program).

| Test | Result |
|---|---|
| Lemma A: 40,000 cases, `T ≤ 5`, all subsets, zeros, ones, `g = 0`, `g > 1` | largest excess 3e-16 |
| Proof sketch, step "if it helps, the best `J` of the other checks is enough" | largest excess 1e-16 |
| `phi_mul_lt_Phi_sq` on [-35, 8]; 60 digits at -200, -50, -10, 0, 3, 10 | true; `1 - r(a + r)` is 2.5e-5 at -200 |
| `x + r(x)` increases, same grid | true |
| Worst case, free thresholds, free shifts in `[0, s]`, best event; `T = 2, 3`; `(s, ε)` = (0.4, 0.3), (1, 0), (1, 1), (2, 2); both directions | equal to the two profiles in all 16 cases (difference below 1e-15) |

Examples for `s = 1`, `ε = 1`, `T = 3`: late 0.287372, early 0.229718.

**Numbers in the text**

| Text | Recomputed |
|---|---|
| 0.614 (sum rule, `T = 3`) | 0.613524 |
| 0.501, 0.5011 (formula) | 0.501067 |
| 0.5097 (mixed signs, `T = 3`) | 0.509726, free shifts in `[-s, s]`. `T = 2`: no difference found. `T = 4`: 0.544899 against 0.530833 |
| 3.7, 5.0 (`T = 1, 2`) | 3.7306, 5.0246 (the referee report gives 5.03; the file has 5.0, which is right) |
| 11.3 against 16.7 (`T = 20`) | 11.302 against 16.684 |
| 16.6 against 37.3 (`T = 100`) | 16.601 against 37.306 |
| 4.0 (Laplace) | by hand: `√(2·2² + 2·2²) = 4` |

**Marks.** 0.614, 0.501, 0.5097, 0.5011 and the calibration numbers are marked "numerical". `sum_rule_gap` proves the formula of the gain for each `a`, not the number. The one-bit example with two checks is right by hand:
"never" has the gain of check 1 times `Φ(a_2) < 1`.

**Prior art.** Three web searches (private early stopping with only the stopping time; maximum of `T` Gaussians as a dominating pair; Gaussian sparse vector with fresh noise) gave no source for the exact curve.
The HTML pages of 2402.06137v2 and 2508.06377v2 were read through a page-reading tool, not line by line, and only the first 100,000 characters of 2508.06377v2. They put one noise on the threshold and fresh noise on each query. The tool found Rényi or
pure ex-post bounds there, and no exact `(ε, δ)` curve. For 2302.11044 and 2612.17559 only the abstract pages were read. "We did not find" is the right wording.

## Not checked
- The full text of 2302.11044 and 2612.17559; the paper of Zhu and Wang (PDF only).
- `T ≥ 4` with free shifts of one sign (the theorem covers it).
- The literature on sequential analysis for Lemma A.
