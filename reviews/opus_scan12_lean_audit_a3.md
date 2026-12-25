# Independent audit of the Lean files, round 12, part a3 (Claude Opus 5.6, 25 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper or reads the code of a public program, the comparison is the reviewer's reading; a person should compare it with the source before any outside use. This repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict | Problems |
|---|---|---|
| `DPLean/PostTraining/RewardBaselines.lean` | **PASS WITH TEXT FIXES** (no statement problem) | 0 serious, 3 moderate, 5 minor |

| No. | Place | Severity | Problem |
|---|---|---|---|
| M1 | line 42, "The raw scores of such an example are large" | moderate | "This is far from practice" has no support, and it can make a real risk look small |
| M2 | lines 82–83, "Earlier work", NOT FOUND | moderate | a close earlier source for `1 - 1/n` is missing (arXiv 2007.05157), and the value follows from a one-line identity |
| M3 | line 38, "Centre, then clip" | moderate | "Attainment for `G ≠ 2` is not in Lean" hides that the value is NOT attained for `G = 1`, `n ≥ 2` |
| m1 | line 45, "Clip, then whiten" | minor | the effect of a stabiliser is not stated; real code has one |
| m2 | line 45, same item | minor | "approximately `n C`" is a little too small for small `n` |
| m3 | line 51, "Rule for a practitioner" | minor | the conditions (rewards in `[0, 1]`, noise for `2 C`) are missing |
| m4 | lines 47–48, Gaussian item | minor | "Both parameters are exact" needs `C > 0`, and is not true for odd `G` in the own-group rule |
| m5 | line 273, `norm_clipThenCentre_singleton_le` | minor | "can be positive" is true, but no theorem of the file shows it |

## Exact replacement texts

**M1.** Replace "This is far from practice (not in Lean). So `(2 n - 1) C` is a statement about the worst case of the rule, not about typical data." by
"If `C` is much smaller than the raw norms, this condition does not exclude the worst case: for `C = 0.055` and `n = 128`, `2 n C` is approximately `14`. So `(2 n - 1) C` is a statement about the worst case of the rule, and a privacy guarantee must use the worst case."

**M2.** Replace the NOT FOUND item by
"* CLOSE: arXiv 2007.05157 (appendix) proves that the sum `∑ (x i - mean x) (y i - mean y)` with data in `[0, 1]` has the sensitivity `1 - 1 / n` for the replacement of one record. For `G = 1` and dimension `1`, clip-then-centre is this sum with `y` in `[-C, C]`.
* FOLLOWS EASILY: for `G = 1` the change is `(1 - 1 / n) (ρ u - m') (v u - v')`, where `m'` and `v'` are the means without `u` (not in Lean). This gives `2 (1 - 1 / n) C`. The value `C √((G - 1) / G)` follows from the Cauchy–Schwarz inequality.
* NOT FOUND: we did not find the two values for policy-gradient training in earlier work."

**M3.** Replace "Attainment for `G ≠ 2` is not in Lean." by
"For `G = 1` and `n ≥ 2` the value is not attained: the change is at most `(2 n - 2) C` (not in Lean). For `G ≥ 3` the value is attained (not in Lean)."

**m1.** After "This file gives no upper bound for the rule." add
"With a public stabiliser `ε > 0` in the denominator there is a bound that does not depend on `n`, `(2 / ε + 1 / ε²) C`, but it is too large to be useful for a small `ε` (not in Lean)."

**m2.** Replace "the change can be approximately `n C` (numerical, not in Lean)" by
"the change can be more than `(n - 1 + √(n - 1)) C - η` for each `η > 0` and odd `n ≥ 3` (numerical, not in Lean)".

**m3.** Replace the first sentence of the rule by
"Use the statistics of the own group (sensitivity below `C`), or clip the scores first and then centre (rewards in `[0, 1]`; use the noise for the sensitivity `2 C`, not `C`)."

**m4.** Replace "Both parameters are exact (`clipThenCentre_gdp_iff`; `ownGroupSum_gdp_iff` for even `G`) in a dimension of at least `1`" by
"For `C > 0` the first parameter is exact (`clipThenCentre_gdp_iff`), and the second is exact for even `G` (`ownGroupSum_gdp_iff`; for odd `G` the smaller factor above applies), in a dimension of at least `1`".

**m5.** Replace "For `G ≥ 2` the change can be positive, so" by "For `G ≥ 2` and `C > 0` the change can be positive (not in Lean; rewards `1, 0` and scores `e, -e` give `C / 2`), so".

## Details

**Compile and axioms.** A copy with `#print axioms` for all public theorems compiles with no error and no warning. Only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `axiom`, `native_decide`, `admit`.

**Definitions.**
- `rolloutAverage`: divisor `G`, public. `batchMean`, `batchStd`: divisor `#S * G`, the REAL (private) size of each batch, and each batch uses its own size. This is the correct model of a batch statistic.
- `clipThenCentre`, `clipThenWhiten`, `ownGroupSum` clip each score vector. `centreThenClip` clips the average of one prompt. The outer sum has no divisor. The text says all this.
- `groupStd` has the divisor `G - 1`, `batchStd` has `#S * G`. For `G = 1` Lean gives `0 / 0 = 0`, so the advantage is `0`. The text agrees.
- Real code usually adds a stabiliser (`10⁻⁴` in 2610.07212v1). The own-group upper bounds stay true, because `∑ A²` becomes smaller. The text says that the file has no stabiliser.
- `IsRemoval` keeps the rewards and scores of all other prompts. `AddRemove` is symmetric. `BoundedBatch N` permits all sizes `0..N`, so the bound covers the change from one prompt to an empty batch. `noisyRelease` is `f + N(0, σ² I)`.

**Statements, own brute force** (dimensions 1 and 2, `n`, `G` in 1..4, `C = 1.3`, optimised rewards and scores).

| Rule | Result |
|---|---|
| clip, then centre | no violation; `2(1-1/n)C` reached for each `n ≥ 2`; `C/2` reached for `n = 1`, `G = 2, 4` |
| own group | no violation; both factors reached (even `G`, odd `G = 3`); `0` for `G = 1` |
| centre, then clip | no violation; `(2n-1)C` reached for `G = 2, 3, 4`; the Lean example gives it for `n = 2, 3, 7, 50` |
| centre, then clip, `G = 1` | grid search: `2, 3, 5, 7` times `C` for `n = 2, 3, 4, 5`; below `(2n-1)C` |
| bound `C + (1-1/n)B` | 20 000 random cases, no violation, largest ratio 1 |
| whitening, `n = 3, 10, 100, 400` | reached `3.41, 12.49, 109.4, 419.5` times `C`; `2√(n-1)` is `2.83, 6, 19.9, 39.9` |

In dimension 1 the optimiser did not always reach the bound (local optima). The Lean equalities cover these cases, except `centreThenClip` with `G ≠ 2`.

*Reason for M3.* With `G = 1`, the numbers `r_i - m'` of the other prompts have the sum 0. If all are 0, each old term is 0 before, so it moves by at most `C`. If not, some `r_i - m'` is negative and some is positive. The mean moves in one direction, so at least one of these terms keeps its sign and moves by at most `C`. The total is at most `C + 2(n-2)C + C = (2n-2)C`.

*Attainment for each `G ≥ 2` in M3.* Each old prompt has `k` correct rollouts, `1 ≤ k < G`, with the correct scores `(1-k/G) m₀ M e` and the wrong scores `(1-m₀)(k/G) M e`. Its gradient is `(k/G)(1-k/G)(m₀-m) M e`. I checked this identity by hand. With `m₀` between the two means and a large `M`, each old term moves by `2C`.

*Reason for m1.* The baseline part is at most `1/ε`, the term of `u` is at most `1/ε`, and the change of the deviation gives at most `1/ε²`, because `|s² - s'²| ≤ 1/n` and the mean of `|r - m'|` is at most `s'`. Numerical, `ε = 0.01`: `55` for `n = 100`, `3387` for `n = 10⁶`; the bound is `10 200`.

*Reason for M2.* The identity was tested on 2000 random cases (error below `10⁻¹⁵`), also in the form for `G ≥ 1`, which has one more term, the covariance inside the group of `u`.

**The `iff` theorems.** The hypotheses can be true together. `C > 0`: used so that the pair is not equal. `N ≥ 2`: necessary for the first (for `N = 1` the formula gives 0, and the change can be `C/2`). `∃ T, #T = N`: necessary, otherwise no batch has `N` prompts. Even `G`: necessary, for odd `G ≥ 3` the exact value is smaller. `Nontrivial E`: necessary. None of them contains the conclusion. The adjacency ranges over all batches with at most `N` prompts and rewards in `[0, 1]` (first and third), and over ALL batches with all real rewards (own group). The text agrees.

**Whitening.** `exists_clipThenWhiten_sub_gt` proves: for each `K`, `G ≥ 1`, `C > 0` there is a batch, of a size that depends on `K`, with a change above `K C`. It does not exclude a bound that grows with `n`; the text says "constant times `C`", and this is correct. The remark about real rewards is marked "numerical".

**Papers (HTML).**
- 2610.07212v1: own-group mean and deviation (divisor `G - 1`, constant `10⁻⁴`), clip of the gradient of each prompt, public divisor `qn`, sensitivity `C` (Section III-D), and the sentence that normalisation across prompts "would break it". The docstring agrees. Experiments: `C = 0.055`, `qn = 128`, `G = 8`; this is the source of the number in M1. The paper pages that I read give no raw gradient norm.
- 2303.00654v3: says that batch statistics and losses that do not split into examples may break the limit for each example. The citation is correct; a version number (v3) would help.
- 2007.05157: the appendix lemma gives `1 - 1/n` for `ncov` and `nvar`, data in `[0, 1]`, neighbours of the same size.
- No sentence says that a named paper or program has an error.

**Proof sketches.** The inequality `a + m - 2am`, the sign of the example (`m₀ = (2n+1)/(4n)` is between `1/2` and `(n+1)/(2n)`), and the odd-`G` step are correct.

## Not checked
The source code of training libraries; appendices of 2610.07212v1 beyond a keyword search. The search for earlier work was two web queries. No Lean proof was written for M3 and m1.
