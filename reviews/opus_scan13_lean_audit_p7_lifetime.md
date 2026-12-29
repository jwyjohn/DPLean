# Independent audit of a Lean file, round 13, part p7_lifetime (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The files in `scratch/` (including the reviewer's own check files), the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. Where the review reads the code of a public program, that is the reviewer's reading of the source pages (the program was not run); this repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict |
|---|---|
| `DPLean/Sampling/LifetimePrivateRates.lean` | **PASS WITH TEXT FIXES** |

No false, vacuous or mis-modelled theorem was found. The problems are in the text.

| No. | Place | Problem | Severity |
|---|---|---|---|
| F1 | docstring, `square_fates` | The two halves are about different Lean objects (example with separate version laws; adaptive run on one cohort). The text does not say this. | moderate |
| F2 | docstring, Scope | "The loader example needs a jump at every version" says too much. Jumps at every second version are enough. The growing batch size, which the example does need, is not named. | moderate |
| F3 | docstring, table | The divisor is not named. It must be public. | minor |
| F4 | docstring, Scope | The loader divergence tends to 1 very slowly for small `T`. The text gives no warning. | minor |
| F5 | docstring of `square_fates` | "The same `k²` records": the sizes are the same, not the records. | minor |
| F6 | docstring, `versionSums_ge` | The bound says nothing for `L ≤ 4 exp ε`. Not stated. | minor |
| F7 | Earlier work | The two library results that this file extends, and known finite lifetime budgets, are not named. | minor |

## 1. Compile, axioms, search for gaps

The single-file check gives no output. No `sorry`, `axiom`, `native_decide`, `admit`. The eight public theorems use only `propext`, `Classical.choice`, `Quot.sound`.
(Checked on a copy of the file with my tests added: `Tests.lean` in the scratch folder of this audit.)

## 2. What the Lean statements say (my record, made before I read the brief)

- `hockeyStick ε P Q` is `sup_S (P S - e^ε Q S)` over measurable sets. It is the real divergence, not a bound.
- `blockLaw n T r σ e b`: `T` steps of DP-SGD on `n` common records, plus record 0 if `b`. All records have the rate `r`. Common records contribute `e`; record 0 contributes 0.
- `versionSums`: the product over `j < J` of the laws of the sum of all noisy steps of version `j`.
- `separation` is `L = Σ_j T_j (n_j (q_j - p_j))² / V_j`.
- `versionSums_ge`: `‖e‖ = 1`, `q_j, p_j ≤ 1`, `V_j > 0`, `V_j ≥ n_j max(q_j, p_j) + σ²` (all for `j < J`), any real `ε`, any `σ ≥ 0`. Then
  `min(δ(P‖Q), δ(Q‖P)) ≥ 1 - (1 + e^ε)/(1 + L/4)`. The `min` is the strong form for a lower bound: both directions are large.
- `versionSums_le_steps`: the divergence for the sums is at most the divergence for all steps. So the lower bound also holds for the stronger observer.
- `loaderLoss m T σ e ε b J`: the exact divergence of `versionSums` with `n_j = (j+m)²`, rate `1/⌈(n_j + b)/(j+m)⌉`, presence `b` against not `b`.
  The limit is over `J`, the number of versions. The proof contains `loaderLoss ≤ 1` (probability laws). So the limit 1 is the largest possible value: no `(ε, δ)` with `δ < 1` holds for all `J`.
- `ratioLoss`: the `max` of both directions for `rateRun`, one adaptive run on one cohort `D`, with `x` against `D \ {x}`. The `max` is the strong form for an upper bound.
  Common rates: `B_t/N_t` without `x`, `B_t/(N_t+1)` with `x`, where `N_t = |A_t|` is the count without `x`. Records outside `A_t ∪ {x}` have rate 0.
- `ratioLoss_le`: `x ∈ D`; for `t < M`: `A_t ⊆ D \ {x}`, `0 < B_t`, `2 B_t ≤ N_t`; `σ ≠ 0`; the rule `g` is measurable in the history; `‖g t h x‖ ≤ 1` for the record `x` only; `S ≥ Σ (B_t/N_t)²`.
  Then `ratioLoss ≤ exp((2 + 2a) S - ε)/4`, `a = e^{1/σ²} - 1`, each real `ε`. Note `2 + 2a = 2 e^{1/σ²}`.
- `SquareRatioBound E T σ ε δ`: for all `J`, all finite record types, all `D`, `x`, all active sets of size `(squareBatch T t)²`, and all rules with the norm bound on `x`: `ratioLoss ≤ δ`.
- `squareRatio_budget`: `ε = max(0, 2 e^{1/σ²} T - log(4δ))` works for all these runs together. The order of the quantifiers is right (`ε` before `J`).
- `square_fates`: the two parts, for the same `T ≥ 1`, `σ > 0`, space `E`.
- `patient_rate_gap`: `n (B/(n+k) - B/n) = -k B/(n+k)` for `n > 0`.

## 3. Point 1: are the two halves of `square_fates` about the same objects?

| Item | Loader half | Ratio half | Same? |
|---|---|---|---|
| Batch size, common size | `k = j + 2`, `k²` | `k = j + 2`, `k²` | yes |
| Steps per version, noise | `T ≥ 1`, `σ > 0` | the same `T`, `σ` | yes |
| Adjacency | record 0 added in every version | `x` added in every version | yes in meaning |
| Records | each version has its own type `Fin (k²+1)` | one type `U`, one cohort `D`, active sets `A_t` | **different Lean types** |
| Contributions | one example: `e` for the others, 0 for the added record | every measurable adaptive rule with `‖g(x)‖ ≤ 1` | a "there is" against a "for all": right for this claim |
| Observer | one sum per version (weaker) | every noisy step (stronger) | right: each half has the harder observer |
| Directions | each direction tends to 1 | the larger direction is bounded | right |

The comparison is **fair in mathematics**. The example of the loader half is a member of the class of the ratio half. Hand argument (not in Lean): take nested active sets in one cohort. The contributions
of `jumpGrad` do not depend on the history, so the steps are independent. An inactive record has rate 0. So the run on one cohort has the same law as the product of the version laws. Lean checks of parts of this:
the nested active sets of the right sizes exist for all `T`, `J` (`cohorts_exist`); the ratio budget applies to `jumpGrad` on them; for one version `blockLaw` and `rateRun` are equal by `rfl`.
The step from the product of versions to one run is missing in Lean, and the text must say so (F1).

**The schedule.** Yes, in the loader half the common size is exactly `k` batches of size `k`. One more record starts a new batch, so the count goes from `k` to `k + 1` at EVERY version (Lean check: the rates are `1/(j+2)` and `1/(j+3)`).
This is the worst position in each version. How special it is:
- For a random position of the size within a batch, a jump has the chance `1/k`. The expected `L` for all versions is then finite: 0.318 for `T = 1`, `σ = 1`.
- A jump at every version is not necessary. Jumps on any set of versions with `Σ 1/k = ∞` are enough, for example every second version. So "needs a jump at every version" is not right (F2).
- The batch size must grow. For a fixed batch size `B`, `N = mB` with `m` growing by one per version, and constant `T`, the terms of `L` are at most `T B²/((m+1)² σ²)`. Their sum is finite even with a jump at every version.

## 4. Non-vacuity (Lean examples, all accepted)

1. `ratioLoss_le` with 5 records, batch 2, one step, `σ = 1`, `ε = 3`, `S = 1/4`, `jumpGrad`.
2. `SquareRatioBound` with `T = 1`, `σ = 1`, `(ε, δ) = (16, 10⁻⁵)`, for all prefixes (`budget16`).
3. The active sets that `SquareRatioBound` asks for exist for all `T`, `J`, also nested.
4. For `δ < 1` and each `ε`, `b`: `loaderLoss 2 … J > δ` for all large `J`.

On the schedule `B = k ≥ 2` and `N = k²`, so `0 < B` and `2B ≤ N` hold, with equality at `k = 2`. This is why the example starts at 2.

**The `ε` of `squareRatio_budget` at `δ = 10⁻⁵`:**

| `T` | `σ = 1` | `σ = 2` | `σ = 5` |
|---|---|---|---|
| 1 | **15.56** | 12.69 | 12.21 |
| 10 | 64.5 | 35.8 | 30.9 |
| 1000 | 5447 | 2578 | 2092 |

With `S = 0.645 T` in place of `S = T`, the first value is 13.63. The docstring sentence "These bounds give no practical choice of epsilon" is right and is present.

## 5. Point 4: numbers

Method: exact law of one step (binomial with `k²` trials plus `N(0,1)`), composition of the log-likelihood ratio by FFT. Second method: simulation of the likelihood-ratio test with 100,000 runs. These are numerical values, not certified bounds.
Schedule `k = 2, 3, …`, `σ = 1`, `T = 1`. "Loader" is the presence bit 0 against 1; the other direction is close.

| Versions `J` | `L` | loader `δ(1)` FFT / simulation | loader `δ(3)` FFT / simulation | ratio rule, closed bound at `ε = 1`, `3` (`S` = real sum) | ratio rule, dominating pair at `ε = 1`, `3` (larger direction) |
|---|---|---|---|---|---|
| 10 | 1.05 | 0.194 / 0.194 | 0.010 / 0.008 | 1.91, 0.259 | 0.101, 0.0030 |
| 100 | 3.01 | 0.457 / 0.456 | 0.139 / 0.143 | 2.90, 0.393 | 0.121, 0.0046 |
| 1000 | 5.28 | 0.636 / 0.637 | 0.335 / 0.337 | 3.05, 0.413 | 0.124, 0.0048 |
| 10000 | 7.58 | 0.751 / 0.754 | 0.506 / 0.501 | 3.06, 0.415 | 0.124, 0.0048 |

Three standard deviations of the simulation are at most 0.009 (`ε = 1`) and 0.013 (`ε = 3`). With `S = T = 1`, as in `squareRatio_le`, the closed bound is 21.1 and 2.86.

- The Cantelli bound of the file is negative in all these rows. For `T = 1`, `L ≈ ln J - 1.64`. The bound is positive for `ε = 1` only from about 270,000 versions, and for `ε = 3` only from about `e^82`. The limit is true, but slow (F4). `L` is proportional to `T`.
- The closed ratio bound says nothing at `ε = 1` in these rows. The dominating pair (computed by FFT) shows that the ratio rule is much better than its closed bound.

**The earlier example** (`T = 10`, `k = 100..10000`).
My values: `L = 45.81`, loader `δ(1) = 0.9989`, `δ(3) = 0.9971` (FFT, both directions). So the earlier "at least 0.932" is a correct lower bound and is not sharp.
The closed ratio bound with the real sum `S = 0.0995` is 0.0214 at `ε = 3`: reproduced. The dominating pair of the ratio rule gives 0.0022 at `ε = 1` and less than 0.00001 at `ε = 3`.
The Cantelli bound of the Lean file is 0.70 at `ε = 1` and negative at `ε = 3` here, so the file alone does not give 0.932. The docstring does not claim it.

**0.982 against 0.499995.** Both numbers are right. They have different denominators.
- The referee's script divides direction (i) by `(2 + a) q²`, the sharper bound of that direction. My value: 0.98182 at `σ = 0.5`, `N = 10000`, `B = 1`.
- The prover divides by `(2 + 2a) q²`, the bound that is stated in the brief and in Lean. My value: 0.499995 at `σ = 3`, `N = 10000`, `B = 1`.
- The brief's text "(log moment)/(bound)" beside `(2 + 2a)` is imprecise. No number in the Lean docstring is affected. The Lean constant is correct and loose by a factor of about 2 in the tested cases.

The inequality `1/f ≤ 4 - 5f + 2f²` for `f ≥ 1/2` is `(2f - 1)(f - 1)² ≥ 0`. Correct.

## 6. Point 5: the model against practice

I read the public source pages of one widely used DP training library (Opacus: privacy engine, data loader, sampler).
- The rate is `1 / len(data_loader)`. This is the loader rule if the loader keeps the last incomplete batch. If it drops that batch, the count is rounded down, and the jump is at another size.
- The expected batch size (used in the divisor) is computed from the length of the data set and this rate.
- The default number of steps of one pass is `int(1 / rate)`.

So with default settings the rate, the divisor and the step count all come from the private size. The theorem has a public step count and no divisor. It does **not** describe such a program as a whole. It says: if a program uses the loader rule,
with public step counts and public scaling, on sizes of this kind, no fixed `(ε, δ)` with `δ < 1` covers all numbers of versions for all contributions of norm at most 1. It says nothing about typical data.
The file names no program. Keep it so.

Assumptions about the releases: the same record is in every later version; cohorts only grow; each version is released; sampling and noise are fresh; the size sequence is fixed. Retraining on a growing cohort is plausible
(for example a registry that keeps its patients). I found no source that documents such a sequence for a named program. A pipeline that retires old data does not fit.

## 7. Prior art

| Source (HTML or abstract page) | Check |
|---|---|
| arXiv 2405.20769v2, Section 9 | Correct. It says that reading the real size violates add/remove DP. No number, no repeated releases. |
| arXiv 2602.17454v1, Section 4.3.7, Figure 8 | Correct. The figure shows the loader rule; the text treats the normalisation. No magnitude, no repeated releases. |
| arXiv 1803.06416 | Correct. Reruns on a growing database with decreasing parameters. No sampling rate, no lower bound on the privacy loss. (First part read.) |
| *On equivalence of infinite product measures* (Kakutani, 1948) | Title and year are correct (secondary pages; the paper was not opened). |

New searches (private size and sampling rate; lifetime and growing data; continual release and retraining; 2026 work on unbounded adjacency) gave nothing closer. Related: arXiv 1909.01502, arXiv 2203.03594, arXiv 2305.03783 (finite budgets for endless release by other mechanisms).

Status: private size as a problem: **KNOWN**. Product-measure dichotomy: **KNOWN**. The two-fates comparison: **NOT FOUND**, and it **FOLLOWS EASILY** from second moments and Cantelli. Depth: a small exact answer; not a result that the field would cite for its method.
A search cannot prove absence.

## 8. Against the brief

All four items are proved, with both directions of item 2. More than the brief: `σ = 0` in the lower bound, any start `m ≥ 1`, any positive `T_j` in the loader limit. Different: `S = T` by telescoping in place of `T Σ 1/j²`;
the bound `1/f ≤ 4 - 5f + 2f²` in place of the bound with `1/(1-p)`; rate 0 for inactive records in place of 1/2.
The brief's sentence that the general series criterion is not in Lean is present in the docstring.

## 9. Exact replacements

**F1.** Old:
```
* `square_fates` gives both conclusions on that schedule with the same `σ > 0` and
  `T ≥ 1` in any such space with a unit vector.
```
New:
```
* `square_fates` gives both conclusions on that schedule with the same `σ > 0` and
  `T ≥ 1` in any such space with a unit vector. The loader part is about the example
  `jumpGrad`, written as a product of separate version laws. The ratio part is about every
  admissible adaptive run on one cohort. Not in Lean: the example is also such a run on
  one cohort, because its contributions do not depend on earlier outputs.
```
**F2.** Old:
```
possible sequences. The loader example needs a jump at every version. Numerical, not in Lean,
```
New:
```
possible sequences. The loader example has a jump at every version, the worst position.
Not in Lean: jumps at every second version are also enough. The batch size must grow. With a fixed
batch size, one more batch per version and a constant step count, `L` stays bounded. Numerical, not in Lean,
```
**F3.** Old:
```
| Schedule | Fixed common sets and batch sizes. Step counts are public. |
```
New:
```
| Schedule | Fixed common sets and batch sizes. Step counts are public. The release has no divisor. A divisor must be public. |
```
**F4.** Old:
```
the result. These bounds give no practical choice of epsilon. There is no general
```
New:
```
the result. These bounds give no practical choice of epsilon. The loader limit can be slow:
for one step per version and `σ = 1`, `L` is about `log J - 1.6` (numerical, not in Lean). There is no general
```
**F5.** Old: `/-- The same `k²` records, batch size `k ≥ 2`, noise and positive step count for both rules. -/`
New: `/-- The same sizes `k²`, batch sizes `k ≥ 2`, noise and positive step count for both rules. -/`

**F6.** Old:
```
  in both directions is at least `1 - (1 + exp ε)/(1 + L/4)` for every real `ε`.
```
New:
```
  in both directions is at least `1 - (1 + exp ε)/(1 + L/4)` for every real `ε`.
  This is positive only for `L > 4 exp ε`.
```
**F7.** Old:
```
Databases* (arXiv 1803.06416) studies repeated analysis with decreasing budgets.
```
New:
```
Databases* (arXiv 1803.06416) studies repeated analysis with decreasing budgets.
arXiv 1909.01502 and arXiv 2203.03594 give finite budgets for endless releases by other methods.
In this library, `PrivateSamplingRate` has one run at one jump and `RepeatedVersions` has public rates.
```

## 10. Not checked

- The proofs line by line (Lean checks them), and the two imported files beyond the definitions and lemmas that this file uses.
- The original 1948 paper, OpenReview, Google Scholar. arXiv 1909.01502, 2203.03594 and 2305.03783 were seen only in search results.
- The numbers are floating-point values without a certified error.
