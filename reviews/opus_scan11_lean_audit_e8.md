# Independent audit of the Lean files, round 11, part e8 (Claude Opus 5.6, 25 December 2026)

> Note for this repository: this is the text of the review; in some reports a remark about local working files is shortened. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

Files: `DPLean/DataPipeline/NearDuplicateRemoval.lean` (sha1 `8259e10d`), `DPLean/DataPipeline/ScalingSensitivity.lean` (sha1 `bbf3eb40`), `DPLean/DataPipeline/NoisyMaxScores.lean` (sha1 `3ea8d1a5`).
Papers read (arXiv HTML): 2403.13041v4 (Sections 3.2, 4.1, 4.2, 5.1, Appendices C.1, C.4), 2603.00811v1 (Sections 3.1, 4, 4.3, 5, Appendix D.1, Tables 4 and 5).
My scripts and Lean tests: `scratch/night11/audit_e8/` (`nd_brute.py`, `nd_examples.py`, `nm_check.py`, `sim.py`, `worst.py`, `ND_tests.lean`, `NM_tests.lean`, `*_ax.lean`).
This part checks the statements that were changed after part e1. I read the e1 report only after my own checks.

## 1. Verdict table

| File | Verdict | Problems |
|---|---|---|
| `NearDuplicateRemoval.lean` | PASS WITH TEXT FIXES | D1 to D6, all minor (l. 31, 115, 563-565, 14-16, 36-38, 68-72) |
| `ScalingSensitivity.lean` | PASS WITH TEXT FIXES | S1 minor (l. 7-9, 26) |
| `NoisyMaxScores.lean` | PASS WITH TEXT FIXES | N1 **moderate** (l. 25-26); N2 to N8 minor (l. 11-12, 20-23, 28-29, 66-69, 87-88, 138, 502, 607-608) |

No statement problem. No false theorem, no vacuous theorem, and no hypothesis that is equal to a conclusion was found.
All points of the first audit about these files are solved (Section 6).

## 2. Problems

| Id | File, line | Severity | Problem |
|---|---|---|---|
| N1 | NoisyMax, 25-26 | moderate | "a worst-case choice: all targets have almost the same similarity" is not true, and l. 133 says that the file does not know the worst pattern |
| N2 | NoisyMax, 11-12 | minor | "The observer of the paper sees all `m` scores": the paper has three observers |
| N3 | NoisyMax, 20-23 | minor | Tables 4 and 5 also have `ε = 100` and `1000`; the caption of Figure 8 does not name the noise variant |
| N4 | NoisyMax, 87-88 | minor | `κ` and `r` are not defined in the file docstring |
| N5 | NoisyMax, 28-29 | minor | the values `0.49` and `0.93` are for the best `u`; the text does not say it |
| N6 | NoisyMax, 502 and 607-608 | minor | direction of the gap is missing; the window `w` is for all possible targets |
| N7 | NoisyMax, 68-69 | minor | `not_indist_of_alike` has a stronger hypothesis than the sentence says |
| N8 | NoisyMax, 138 | minor | "KNOWN type of error" is near to a judgement about the paper |
| D1 | NearDup, 31 | minor | "constructed worst cases" is not true for the Euclidean examples |
| D2 | NearDup, 115 | minor | "The equality needs a star frame": the star frame is sufficient, not necessary |
| D3 | NearDup, 563-565 | minor | the docstring of `mem_of_lt_card` states two facts that are only in the proof |
| D4 | NearDup, 14-16 | minor | the paper prints an equality, the file speaks about an inequality |
| D5 | NearDup, 36-38 | minor | the conditions `M ≥ 1` and `η ≤ 1/3` are missing in the sentence about `euclidean_literal_printed_lt` |
| D6 | NearDup, 68 and 71 | minor | the conditions "local rule" and "member rule" are missing |
| S1 | Scaling, 7-9 and 26 | minor | the minimum is over the collection `L`; the choice of `L` is not said; the paper prints an equality |

### Exact replacement text

**N1.** Replace the first two sentences of "The data sets of the proof" and the sentence about copies (l. 25-26, up to "(`not_indist_thousand`).") by:

> The guarantee is a statement about all target sets, so one special choice is sufficient. In the target sets of the theorems above all targets have almost the same similarity to each pool image. Copies of one image are an example
> (`not_indist_thousand`). This is not the worst case. Numerical (not in Lean): for `1000` against `1001` targets, `ε = 2` and the printed `σ`, `δ` is approximately `0.82` for equal similarities. It is more than `0.99` if the old targets have the similarity
> `-1` and the added target has the similarity `1`.

(Normal approximation of the optimal test, `worst.py`. For `ε = 5` the two values are `0.55` and more than `0.99`.)

**N2.** Replace "The observer of the paper sees all `m` scores." by:

> One of the three observers of the paper sees all `m` scores (Section 3.1). The other two see the selection mask or the trained model.

**N3.** Replace "(Appendix D.1.3) are parameters of the experiments with noise. The experiment with noise in Figure 8 has `1000` targets." by:

> (Appendix D.1.3; Tables 4 and 5 also have `100` and `1000`) are parameters of the experiments with noise. The experiment with noise in Figure 8 has `1000` targets. Its caption does not say if the noise is the noisy maximum or the noisy mean.

**N4.** Replace "For almost equal similarities the error is at most `κ^r` for each image, and it goes to zero." by:

> If the similarities of `S` are at most `s_x + σ κ`, the error is at most `κ^r` for each image, with `r = n (1/a - 1)`. It goes to zero with `κ`.

**N5.** Replace "this bound is `0.49` for `ε = 2` and `0.93` for `ε = 1`" by "this bound with the best `u` is `0.49` for `ε = 2` and `0.93` for `ε = 1`".

**N6.** L. 502-503, replace "For each pool image, the probabilities of a small score for `S` and for `S'` differ by at least `g > 0`." by:

> For each pool image, the probability of a small score for `S` is larger than the probability for `S'` by at least `g > 0`.

L. 607-608, replace "Two similarities to the same pool image differ by at most `w`." by:

> For all possible targets (not only those of `S'`), two similarities to the same pool image differ by at most `w`.

**N7.** Replace "and the added target has a similarity of at least `s_x`." (l. 68-69) by "and the added target has a similarity of at least `s_x` (in `not_indist_of_alike` it is equal to `s_x`)."

**N8.** Replace "It is a KNOWN type of error that" by "It is a KNOWN type of problem that".

**D1.** Replace "The configurations are constructed worst cases." by:

> The configurations are constructed examples. In the Euclidean space they are not the largest case. Numerical, not in Lean: in the plane with `η = 1/3`, five arms in the directions of a regular pentagon with norms from `0.9` to `1` give `5 (M - 1)` changes for `M = 2, 3, 4`. The star set of this file gives `4 (M - 1)`.

**D2.** Replace "The equality needs a star frame with `N` vectors." by:

> The equality theorems assume a star frame with `N` vectors. This is sufficient, not necessary.

**D3.** Replace the docstring of `mem_of_lt_card` by:

> **A good cluster that is too large for the data set with the new point is kept completely.** Let the good clusters of `insert z S` have at most `M` points, and let the good cluster `B` of `S` have more. Then each output for `insert z S` keeps each point of `B`.
> The reason (in the proof): all good centres of `B` are at a distance in `(η, 3 η]` from `z`, and so no point of `B` is in a good cluster of `insert z S`.

**D4.** Replace "For a collection `L` of data sets, the paper bounds the number of common records whose status changes between two neighbours in `L`." by:

> For a collection `L` of data sets, the paper gives a formula for the largest number of common records whose status changes between two neighbours in `L`. It prints an equality. This file tests the part `≤`.

**D5.** Replace "in the Euclidean unit ball the printed value is `M` and exactly `2 d` records change, for `M < 2 d`" by:

> in the Euclidean unit ball the printed value is `M` and exactly `2 d` records change, for `1 ≤ M < 2 d` and `η` in `(0, 1/3]`

**D6.** L. 68, replace "in each metric space, each record" by "in each metric space and for each local rule, each record". L. 71, replace "if one point is added or removed, the sum" by "for the member rule, if one point is added or removed, the sum".

**S1.** Replace "The proposition bounds the change of a common record if one record is replaced." by:

> The proposition prints an equality for the largest change of a common record if one record is replaced. This file tests the part `≤`.

Replace row 26 by:

> | `s` is the minimum over the two data sets | the paper takes the minimum over a collection `L` of data sets. Here `L` contains the two data sets only, and the definition of the paper permits this |

## 3. `NearDuplicateRemoval.lean`: what I checked

**Compile and axioms.** No output. 82 theorems (each line that starts with `theorem`), all with `propext`, `Classical.choice`, `Quot.sound` only. No `sorry`, `axiom`, `native_decide`, `admit`, `set_option`.

**Paper.** Closed balls with points of `S`, "good" by equality of the balls with the radii `η` and `3 η`, unit ball ("Euclidean ball with radius 1", Section 4), status of a record as a function on points, `S` as the common part (Definition 4), Proposition 3
with the factor 2, footnote 5 without it, the maximum over `S ∈ L` and `B ∈ B(S)`: all agree with the file. Section 5.1 and Appendix C.1 (Cases I and II) keep the points outside the good clusters: correct. Theorem 17 exists. No experiment with the
removal of duplicates: correct. v4 is the last version, 21 June 2024: correct.

**Statements.**

| Theorem | Result |
|---|---|
| `euclidean_printed_lt` | correct. `z ∉ S`, all points in the unit ball, printed value `M`, `M < 2 d (M - 1)`, exact count for all outputs. Outputs exist, so it is not empty (Lean test for `d = 2`, `M = 2`: 4 against 2) |
| `euclidean_literal_printed_lt`, `IsLiteralOutput` | correct. The structure has the three necessary conditions; an output exists. `d ≥ 1` follows from `M < 2 d`. Lean test for `d = 2`, `M = 3`: 4 against 3 |
| `line_add_one`, `line_replace_one` | correct for each `u > 0`; the part about `[-1, 1]` needs `u ≤ 1/300` and says so. Lean test for `u = 1/300`: 8 against 6 with real outputs |
| `card_changed_replace_dedup_le`, `card_changed_replace_le` | correct. `M` is for the two data sets only. `z₁ ∈ S` or `z₂ ∈ S` is permitted and makes no problem |
| `mem_of_lt_card` | correct. The conclusion is only `y ∈ K'` (see D3) |

**Brute force** (exact integers, `nd_brute.py`): 25,000 random sets on the line (`N = 2`) and 25,000 in the plane (`N = 5`), up to 16 points, 5 points `z` for each set (one of them is already in the set), member rule and centre rule with random local choices. No violation of `N (M - 1)`,
`N max(M - 1, 2)`, `2 N (M - 1)`, `2 N max(M - 1, 2)`, of the radius `4 η`, or of `mem_of_lt_card`. For about 6,900 and 6,100 replaced pairs the common part had a larger good cluster than `M`. On the line the bounds for one new
point are attained for `M = 2` to `6`.

**Examples** (exact fractions, `nd_examples.py`): line, `u = 1` and `u = 1/300`: 4 against 3, and 8 against 6, for all outputs; literal reading 2. Points `-20, 20, 180, 220`, `η = 10`, `0` replaced by `200`: literal reading 4 against 2. Star sets in the unit ball
for `d = 1, 2, 3`, `M = 1, 2, 3`, `η = 1/3` and `1/10`: `2 d (M - 1)` changes, and `2 d` for the literal reading. The pair example for `M = 2`: 4 changes.

## 4. `ScalingSensitivity.lean`: what I checked

No output, 7 theorems, standard axioms only. Proposition 6 prints `2/(σ_min³ n) + 2/(n σ_min)`: agrees. "Sample variances" without a formula (Appendix C.4): correct. The theorem has the size `n = 1000` in the printed bound for both divisors: correct. No junk value
(the divisor and both standard deviations are positive). My values:

| Divisor | smaller standard deviation | change of a record at `-1` | printed bound |
|---|---|---|---|
| 1000 | 0.6 | 0.016547 | 0.012593 |
| 999 | 0.600300 | 0.016539 | 0.012577 |

These are the numbers of the file. A common record at `1` changes by `0.00185` only; the file says "a common record at `-1`", so this is correct.

## 5. `NoisyMaxScores.lean`: what I checked

**Compile and axioms.** No output. 60 theorems (each line that starts with `theorem`), standard axioms only.

**Paper.** Equations (31) and (32), sensitivity 2, "adding or removing a single target sample", "each per-target similarity" in the text against the index `t` in the equation, `12.8M` (Section 4), `|T| = 100` in Section 4.3 (no noise), `|T| = 1000` in the caption of
Figure 8, `δ = 10⁻⁵` and the six values of `ε` (Appendix D.1.3): correct, with the remarks N2 and N3. The paper has no word about composition or "for each score": correct.

**Direction of `Indist`.** `Indist c P Q` is `Q A ≤ c (P A)`. The theorems use `P` = law for `S'` (larger set) and `Q` = law for `S`. The text says "for the direction from `S'` to `S`": agrees (Lean test). `DP` for the symmetric relation gives this direction.

**Statements.**

| Theorem | Result |
|---|---|
| `pool_gap_sub`, `allTargets_le_of_indist`, `allTargets_cosine` | correct. `n ≥ 1`, `σ > 0`, a nonempty pool. `w ≥ 0` follows from `hw` |
| `chernoffBound`, `chernoffBound_le_of_indist`, `chernoffBound_le_delta` | correct. The formula in the text and in Lean agree. The interval for `a` is `(n/(n+1), 1)`. `hB` holds for cosines. For `m = 0` the bound is negative |
| `not_dp_cosine_thousand`, `..._eps_one`, `..._printed` | correct. The infinite set of targets is disclosed. Lean instance: the unit sphere of the plane |
| `not_indist_thousand` | correct and not empty. Lean instance: 1000 and 1001 copies |
| `poolBound_nonpos`, `poolBound_thousand_nonpos` | correct (`-0.157` for `ε = 0`) |

`(2, 1)`-DP is provable for the same mechanism (Lean test). So the negative statements do not come from a wrong definition.

**Numbers** (`nm_check.py`):

| Claim | My value |
|---|---|
| Chernoff bound, `a = 0.99974`, `ε = 2` | 0.1282 (best `a`: 0.1283), so `1/10` is correct |
| Chernoff bound, `a = 0.99965`, `ε = 1` | 0.3608 (best `a`: 0.3703), so `3/10` is correct |
| Chernoff bound, `ε = 5`, `ε = 10` | negative for each `a` on the grid |
| Exact optimal test, equal similarities, `ε = 1, 2, 5, 10` | 0.8817, 0.8206, 0.5448, 0.1067. The other direction: 0.8817, 0.8205, 0.5445, 0.1092 |
| All target sets, 100 targets, printed `σ` | 0.4927 for `ε = 2` (`u = 2.280`), 0.9325 for `ε = 1` (`u = 2.305`) |
| All target sets, 1000 targets, `ε = 0.1` to `100` | negative (best value `-0.40` at `ε = 0.1`) |

The exact test uses the Gamma laws of the sum of the logarithmic scores. A direct simulation of the mechanism (`m = 60`, `3` against `4` targets, `σ = 0.3` and `5`) gives `0.599` and `0.602`; the Gamma formula gives `0.599`. In 20,000 random cases the Chernoff bound was never larger than the
exact value. A simulation of the event of `allTargets_le_of_indist` with random similarities agrees with the bound.

## 6. The points of the first audit (part e1)

| Point | State |
|---|---|
| N1 numbers of the paper, 1000 targets | solved: new theorems, and l. 20-23. Remark N3 |
| N2 each target set | solved: `allTargets_le_of_indist`, `allTargets_cosine`. The new sentence has the problem N1 |
| N3 equal similarities of the old targets | solved (l. 67-69, 403, 587) |
| N4 a target is a record | solved (l. 121) |
| R1 unit ball | solved: scale `u`, `norm_le_of_mem_star`, `euclidean_printed_lt` |
| R2 common part | solved: the hypothesis is removed |
| R3 Euclidean norm | solved: `euclidean_printed_lt` |
| R4 points outside the good clusters | solved: l. 34-41, `IsLiteralOutput` |
| R5 divisor of the variance | solved: the theorem has both divisors |
| R6 star of Section 5.1, R7 `M = 1` | solved (l. 124-125, l. 60) |

## 7. Text rules and search

No local path, no name of a scratch file or research note, no "novel", no "the paper is wrong". The word "first" occurs only as a tactic. "The inequality as printed fails for these parameters" is used in all three files.
Search on 25 December 2026 (two web searches, the arXiv abstract pages): no erratum, no comment and no newer version for the two papers. No earlier source for the main statements was found. arXiv 2402.06137 (selection with Gaussian noise) is about the index of the
maximum, as far as the search result shows; the authors can add it to "Earlier work".

## 8. Not checked

The picture of Figure 8 (only its caption), OpenReview pages, the ICML and ICLR versions, the code of the papers. The proofs in `DPLean/Core` and `DPLean/OneDirection` (I read only the definitions). The theorems that did not change after e1 (shared noise, `oneScore_dp`,
`training_gdp`, the sup norm) had only a fast reading. The values in N1 and the pentagon in D1 are numerical. `lake build` was not used. `DPLean.lean` did not import the three files at the time of this audit.
