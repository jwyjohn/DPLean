# Independent audit of a Lean file, round 13, part p3_loader (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The files in `scratch/` (including the reviewer's own check files), the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict |
|---|---|
| `DPLean/DataPipeline/TokenBudgetLoader.lean` | **PASS WITH TEXT FIXES** |

No theorem is false, vacuous or different from its own words. All problems are in the docstrings.

| # | Lines | Severity | Problem |
|---|---|---|---|
| T1 | 25-31, 64-67 | moderate | The token budget results are about ONE batch, cut from the front of the list. If a loader cuts the whole list into successive batches, later batches can change by more than `1 + K` records, and the number of batches can change. The text does not say this. |
| T2 | 38-42, 64-65 | moderate | "`skip_sens` gives `2 K C`" can be read as the exact value. It is only an upper bound. It is often not attained. |
| T3 | 69-76 | moderate | Prior art misses arXiv 2508.15089, which has the change by two gradients under truncation by record count. The arXiv numbers are missing, and the descriptions are too short to check. |
| T4 | 30-31 | minor | "a fixed record count avoids the factor" is not stated as a theorem for unequal lengths. It follows from `uniform_token_sens` with every size equal to 1. It is about one batch only: the sorted part shows a cost over all batches. |
| T5 | 10-16 | minor | The cost of a batch is the SUM of the lengths. Some loaders use the longest length times the number of records (padding). The bound `1 + K` does not hold for that cost. |
| T6 | 46-54 | minor | The sorted theorem covers only insertions with index below `B`. The upper bound does not use the sorting. Neither fact is explained. |
| T7 | 236-237 | minor | The docstring of `token_isGreatest` omits `L ≤ W`. |

## Exact replacements

**T4 and T1, first part.** Old (lines 29-31):

> of a leading record of length `L` with gradient `-v`. With equal positive
> lengths, `uniform_token_sens` gives `2 C` for every budget. Thus a fixed
> record count avoids the factor that depends on the ratio of lengths.

New:

> of a leading record of length `L` with gradient `-v`. With equal positive
> lengths, `uniform_token_sens` gives the upper bound `2 C` for every budget.
> A rule that takes the first `B` records is the case in which every size is 1
> and the budget is `B`. So for one batch a fixed record count avoids the factor
> that depends on the ratio of lengths.

**T2.** Old (lines 38-39):

> For the same ranges of lengths, budget and clip radius, `skip_sens` gives
> `2 K C` for the rule that continues. At a disagreement both remaining budgets

New:

> For the same ranges of lengths, budget and clip radius, `skip_sens` gives the
> upper bound `2 K C` for the rule that continues. This bound is not attained in
> general. For `ℓ = 2`, `L = 3` and `W = 3` a batch has at most one record, so the
> change is at most `2 C`, and the bound is `4 C` (not in Lean). At a disagreement both remaining budgets

**T1, second part, and T5.** Old (lines 64-67):

> There is no claim of attainment for other prefix budgets or a general
> attainment formula for skipping. The sorted result assumes a fixed number
> of outputs. It does not cover adding another batch or updating gradients
> between batches. No printed guarantee or particular program is tested.

New:

> There is no claim of attainment for other prefix budgets or a general
> attainment formula for skipping. For `W < L` the prefix bound is not attained if `C > 0`:
> the old batch has at most `K - 1` records, so the change is at most `K C`.
> The two token budget rules select one batch from the front of the list. If a loader
> cuts the whole list into successive batches, the bound does not apply to the
> later batches: they can lose and gain records at both ends, and the number of
> batches can change. The cost of a batch is the sum of the lengths. A cost that counts
> padding, the longest length times the number of records, is a different rule.
> The sorted result assumes a fixed number
> of outputs. It does not cover adding another batch or updating gradients
> between batches. No printed guarantee or particular program is tested.

**T6.** Old (lines 51-52):

> sensitivity `√(4 n + 1) C` in the Euclidean product norm. Each full block
> passes one record to the next block. Its sum changes by at most `2 C`.

New:

> sensitivity `√(4 n + 1) C` in the Euclidean product norm. The upper bound uses only
> the order of the list, not that it is sorted. An insertion after the first block
> is outside `SortedAdj`; it leaves the earlier blocks unchanged. Each full block
> passes one record to the next block. Its sum changes by at most `2 C`.

**T3.** Old (lines 69-76):

> The results are partly known. We did not find the bounded length formulas
> or the sorted vector formula. The prefix count follows easily from the
> remaining budget argument. *Average sensitivity of the Knapsack Problem*
> describes displacement in greedy prefixes. *Counting on Dummies* explains
> the replacement cost of truncation by record count. *Utility-Preserving
> Differentially Private Data Releases Via Individual Ranking Microaggregation*
> describes changes across successive sorted groups. The privacy calculation
> follows easily from the sensitivity and *Gaussian Differential Privacy*.

New:

> The results are partly known. We did not find the bounded length formulas
> or the sorted vector formula. All of them follow easily: the prefix count from the
> remaining budget argument, the sorted value from one passed record for each full block.
> *Average sensitivity of the Knapsack Problem* (arXiv 2405.13343) studies
> the greedy prefix when one item is deleted, on average over the deleted item. It shows
> that many items can change.
> *Tighter Privacy Analysis for Truncated Poisson Sampling* (arXiv 2508.15089) and
> *Counting on Dummies* (arXiv 2610.42139) explain that a new record can displace
> another one if a batch is truncated to a number of records. The sum then changes by two
> gradients. This is the value `2 C` here. *Utility-Preserving
> Differentially Private Data Releases Via Individual Ranking Microaggregation*
> (arXiv 1512.02897) treats sorted groups of a fixed size. One replaced value can move one
> boundary value through each group between the old and the new position. It bounds the sum of
> the changes of the group means, not a vector of clipped sums. The privacy calculation
> follows easily from the sensitivity and *Gaussian Differential Privacy* (arXiv 1905.02383).

**T7.** Old (line 236): `/-- For a budget divisible by the lower length bound, the full change is attained`
New: `/-- For a budget of at least `L` that is divisible by `ℓ`, the full change is attained`

## Compile and axioms

- The single-file check printed nothing, exit code 0.
- `#print axioms` for the eight main theorems: only `propext`, `Classical.choice`, `Quot.sound`.
- No `sorry`, `axiom`, `native_decide` or `admit`.

## Definitions

- `TokenRow ℓ L E`: a natural length, a proof of `ℓ ≤ size ≤ L`, and a vector. The range is part of the type. If `L < ℓ` the type is empty.
- The gradient is a free vector of the record. `rowSum` clips it. The adversary can choose it, also for the common records. It does not depend on the batch or on the model state.
- `TokenAdj`: one record at any cut. It has both directions. I checked the symmetry in Lean.
- `tokenPrefix` and `tokenSkip` are the two rules of the text. Natural subtraction is safe: it is used only after `x.size ≤ w`.
- `L ⌈/⌉ 0 = 0` (checked in Lean). `token_displacement`, `token_sens`, `uniform_token_sens`, `token_isGreatest` and `skip_sens` all have `0 < ℓ`. The sorted theorems do not use the division and do not need it.
- `SortedAdj`: the longer list is nondecreasing in the length. The new record has an index below `B`. The shorter list has `n B + r` records. The relation is symmetric. It does not run a sorting algorithm. A tie can be ordered in every way, so each stable or unstable rule that keeps the order of the common records is covered. A rule that orders ties again after the insertion is not covered.
- `batchSums`: the output has always `n + 1` coordinates. For `r = 0` the last coordinate of the shorter list is the empty sum 0, and it still gets noise. For `r = B - 1` the last block is full after the insertion. There is no change of the dimension. A real loader that releases no vector for an empty batch is outside the model. The file says this.
- `batchRelease`: noise of standard deviation `σ C` in each coordinate of all `n + 1` sums.

## Main theorems in plain mathematics

`K = ⌈L/ℓ⌉`.

1. `token_displacement`, `0 < ℓ`, every natural `W`. If the new record is taken, the old batch is `p ++ t ++ u` and the new batch is `p ++ z :: t`, with `|u| ≤ K`. If not, the old batch is the new batch and a suffix `u`, with `|u| ≤ K - 1`. The subtraction is safe: `z` exists, so `0 < ℓ ≤ L` and `K ≥ 1`.
2. `token_sens`: change at most `(1 + K) C`, for `0 < ℓ`, `C ≥ 0`, every `W`. `uniform_token_sens`: at most `2 C` if `ℓ = L`.
3. `token_isGreatest`: equality for `0 < ℓ ≤ L ≤ W`, `ℓ ∣ W`, `C ≥ 0`, `E` not trivial.
4. `sorted_isGreatest`: the largest change is `√(4n+1) C`, for `ℓ ≤ L`, `r < B`, `C ≥ 0`, `E` not trivial.
5. `sorted_gdp`: for `C, σ > 0` and finite dimension, the release is `√(4n+1)/σ`-GDP on all pairs of `SortedAdj`. One pair needs this parameter in one direction.
6. `skip_sens`: change at most `2 K C`. `skip_isGreatest`: for lengths 3 to 6 and `W = 10` the largest change is `4 C`.

Not vacuous. Lean instances in my test file: `token_isGreatest` with `ℓ = 2, L = 5, W = 6, C = 1` gives 4. `sorted_isGreatest` with `B = 2, n = 2, r = 0, C = 1` gives 3. `sorted_gdp` was instantiated with the same numbers and `σ = 1`.

## Numbers (own programs)

Two methods for the token rules. Method A: all lists up to 5 or 6 records, all positions, all new lengths. Method B: an exact recursion on the pair of remaining budgets, which covers lists of every length. The two agree for the prefix rule in every case where A is long enough. For the skip rule A never exceeds B.

Prefix rule, 3731 cases (`1 ≤ ℓ ≤ 7`, `ℓ ≤ L ≤ 16`, `0 ≤ W ≤ 40`):

- No case exceeds `K` (taken), `K - 1` (not taken) or `1 + K` (total).
- In all cases with `ℓ ∣ W` and `W ≥ L` the value is `1 + K`.
- For `W ≥ L` and `ℓ ∤ W` the value is `1 + K` or `K`. It is `K` in 165 cases, for example `(ℓ, L, W) = (2,3,3), (2,5,5), (3,4,8)`. It is `1 + K` for example in `(2,3,5)`.
- For `W < L` the value is never `1 + K`. For `W = 0` it is 0.
- The file claims no attainment in these cases. This is right.

Skip rule (`1 ≤ ℓ ≤ 6`, `ℓ ≤ L ≤ 12`, `W ≤ 30`):

- No case exceeds `2 K`. The value `2 K` occurs in 432 of 1334 cases with `W ≥ L`.
- For `ℓ = 1` and `2 ≤ L ≤ 11` the largest value over `W ≤ 40` is `L + 1`, not `2 L`. For `(ℓ, L) = (2, 3)` it is 3, not 4.
- For `(3, 6)` and `W = 10` it is 4. The value is 4 for each `W` from 8 to 20.
- The skip rule is not always worse than the prefix rule: for `(2, 3)` and `W = 5` the values are 2 and 3.

Sorted batches: for `B ≤ 4`, `n ≤ 4` and all `r < B`, including `r = 0`, random and sign search plus the alternating example give the maximum `√(4n+1) C`. No case exceeds it. Squared values by insertion index for `B = 2, n = 3, r = 0`: 13, 13, 9, 9, 5, 5, 1. So later insertions cost less. The example of the brief is right: `n` full blocks give `4 n C²` and the last block gives `C²`.

Successive batches (T1), random search, so these are lower bounds. The table compares batches with the same index.

| `(ℓ, L, W)` | `1 + K` | first changed batch | a later batch |
|---|---|---|---|
| (1, 3, 6) | 4 | 4 | 9 |
| (2, 4, 8) | 3 | 3 | 7 |
| (2, 5, 10) | 4 | 4 | 8 |
| (1, 4, 8) | 5 | 5 | 9 |

With the padded cost (T5) the first changed batch alone reaches 6 for `(1, 3, 6)` and 8 for `(1, 4, 8)`.

## Model and practice

A public token budget sampler that I read (its source page, version 2.2.0) sorts by noisy length and closes a batch at the first record that does not fit. That record starts the next batch. This is nearer to `tokenPrefix` than to `tokenSkip`. But its cost is the longest length times the number of records, and it cuts the complete list. So the theorem does not describe it. The documentation page of a second toolkit does not say how its token limit is counted. The Lean file names no program. This is right and must stay so.

## File against brief

- Items 1 to 4: proved. The upper bounds hold for every `W`; the brief has `W ≥ L`.
- Item 4: `n = m - 1`. The file covers every `r < B` and every index below `B`.
- Item 5 (optional): a bound and one exact case. This is more than the brief asks.
- The warning of the brief about small `W` is respected.

## Docstring sentences that I checked and accept

The proof sketches in lines 33-36 and 39-41 agree with the proofs: the needed inequalities are `b - x < L` if `a < x ≤ b ≤ a + L`, and `a < x ≤ L`. The attaining examples in lines 27-29, 53-54 and 567-568 are right.

## Prior art

| Statement | Status | Depth |
|---|---|---|
| Count `K` and bound `(1 + K) C` | FOLLOWS EASILY; formula NOT FOUND | a small exact answer |
| `2 C` for equal lengths | KNOWN (truncation by record count) | a remark |
| Skip rule | NOT FOUND; bound FOLLOWS EASILY | a remark |
| `√(4n+1) C` for sorted batches | FOLLOWS EASILY; formula NOT FOUND | a small exact answer |
| GDP of the release | KNOWN from the sensitivity | a remark |

- 2405.13343: Section 1.2 and 3.1 show average sensitivity of order `n` for the deterministic greedy prefix. I found no bound with the ratio of the largest to the smallest weight. Average sensitivity is a different quantity. The present description is not false, but too short.
- 2610.42139: Section 1 and 1.3 describe the displaced record and the shift by two gradients. The description is right.
- 1512.02897: Lemma 1 (Section 3.1) treats sorted clusters of size `k` and a replaced value. The description is right. The quantity is different (sum of the changes of the centroids).
- 1905.02383: right.
- 2508.15089: missing. Theorem 3.1 (add or remove) uses the difference of two gradients if the batch is truncated.
- Searches for length bucketing, sorted batches and token budgets under DP-SGD found no source with these formulas.

## Not checked

- The last parts of the long HTML pages of 2405.13343, 2610.42139 and 1512.02897. Pages were read through a text extraction tool.
- The library theorems on Gaussian noise, only their statements.
- Loaders other than the two pages above.
- The exact maximum for successive batches.
- My replacement texts were not compiled; they change docstrings only.
