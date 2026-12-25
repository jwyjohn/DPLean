# Independent audit of the Lean files, round 12, part a5 (Claude Opus 5.6, 25 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper or reads the code of a public program, the comparison is the reviewer's reading; a person should compare it with the source before any outside use. This repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

## 1. Verdict

| File | Verdict | Serious | Moderate | Minor |
|---|---|---|---|---|
| `DPLean/Sampling/RepeatedVersions.lean` | **PASS WITH TEXT FIXES** | 0 | 2 | 5 |

No statement problem. All Lean statements have the meaning that the docstring gives, except for the text points below.

| No. | Place | Severity | Problem |
|---|---|---|---|
| P1 | "A rule for a hospital" | moderate | "A constant number of epochs per version has no finite budget for ever" has no conditions. Without them it is false |
| P2 | "Earlier work" | moderate | Two closer sources are missing. So "the nearest work that we know" is not right |
| P3 | "The results", upper bound | minor | The text says when the lower bound is empty, but not when the upper bound is empty |
| P4 | "Limits", "The two bounds do not meet" | minor | `c(σ) < e^{1/σ²} - 1` is true but not a theorem of the file. The size of the gap is not given |
| P5 | "The results", `le_affinityConst` | minor | The closed form is much smaller than `c(σ)` for large `σ`. The text does not say it |
| P6 | First bullet of the file | minor | "one budget covers all versions" for a general finite sum is only a bound on the curve. The `(ε, δ)` form is in Lean only for Plan 1 |
| P7 | Plan 1 and Plan 2 | minor | The case `B > n₀` is excluded by hypothesis. The text does not say what to do then |

## 2. Replacement texts

**P1.** Replace the first two sentences of "A rule for a hospital" by:

> Take a fixed `σ`, a fixed `B` and a planned linear growth of the cohort. A constant number of steps per version (a warm start from the last version) has a finite total cost. A constant number of epochs per version has no
> finite budget for ever in the worst case: for the example data and an observer of all noisy sums, `δ(ε)` goes to `1`. The growth matters. With constant epochs the sum is about `E₀ Σ_j q_j`, so a plan with `Σ_j q_j < ∞`
> (for example a cohort of `j² n₀` patients) has a finite sum, and `hockeyStick_versionRun_le` gives one bound for all versions.

*Reason.* With `T_j = ⌈E₀/q_j⌉` we have `T_j q_j² ≤ E₀ q_j + q_j²`. For `q_j = B/(j² n₀)` the sum is finite. So constant epochs can have a finite budget. In the other direction, constant steps with `B` growing like `j` have an infinite sum.

**P2.** Replace the last sentence of "Earlier work" ("The nearest work that we know is ...") by:

> Finite budgets for endless training on growing data are known in other settings. arXiv 1909.01502 (Sage) counts the budget for each data block: a block is retired when its budget is used, so it does not stay in all later
> versions. arXiv 2203.03594 releases a model at each time for ever with a constant `ε` for each data point, by output perturbation and a geometric sum of costs. arXiv 1803.06416 runs private analyses again on a growing database
> with decreasing budgets. We found no dichotomy in the sum `Σ_j T_j q_j²` and no lower bound for DP-SGD versions in these works.

**P3.** Add after the bullet on `hockeyStick_planRun_le`:

> The bound is below `1` only if `ε > (e^{1/σ²} - 1) S - log 4`. It uses order 2 only, so an accountant with more orders can give a much smaller value.

**P4.** Replace the bullet "The two bounds do not meet: ..." by:

> * The two bounds do not meet, and no theorem here says that one of them is sharp. The constants differ by a factor of at least `8`: `c(σ) ≤ (e^{1/σ²} - 1)/8`, because the denominator in `affinityConst` is at least `4` (not in Lean).
>   Numerical, not in Lean: `c(1) = 0.0908` and `e - 1 = 1.718`.

**P5.** Add to the bullet on `le_affinityConst`:

> The closed form is simple but small. For large `σ` it is about `1/(64 σ⁴)`, and `c(σ)` is about `1/(8 σ²)` (numerical, not in Lean; for `σ = 1`: `0.0097` and `0.0908`).

**P6.** Replace "if the sum is finite, one budget covers all versions, for all data;" by:

> if the sum is finite, one bound on the curve `δ(ε)`, which goes to `0` for large `ε`, covers all versions, for all data with contributions of `u₀` of norm at most `1`;

Alternative: add the `(ε, δ)` theorem for a summable `T_j r_j²`. I proved it in my scratch copy from `hockeyStick_versionRun_le` in about ten lines (for `E = ℝ` and two units; nothing in the proof uses this choice).

**P7.** Add to the bullet on Plan 1:

> If `B > n₀`, the first planned rates are above `1` and the theorems on the two plans do not apply. Use the rates `min(1, B/(j n₀))` with `hockeyStick_versionRun_le` or `tendsto_hockeyStick_versions`.

## 3. Compile and axioms

One Lean run, on a copy of the file with additions at the end. It printed only the axiom lines. For the 14 theorems that I listed: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `axiom`, `native_decide`, `admit` in the file.
The copy also contains `tendsto_hockeyStick_ceilEpochs` and `exists_budget_constSteps` with real data (dimension 1, two patients, `σ = 1`, `B = 1`, `n₀ = 2`). So the hypotheses can be satisfied.

## 4. Definitions

| Question | Answer |
|---|---|
| Poisson sampling with one patient as one unit? | Yes. `sampledStep` draws one independent bit for each unit, adds the contributions of the sampled units of `D`, then adds `N(0, σ² I)` |
| Rate of version `j` in all its steps? | Yes, `versionRate_add` proves it. Versions with `T j = 0` are skipped correctly. The junk value of `versionOf` (`0`) is not used, because `versionRun J` has exactly `stepsUpTo T J` steps |
| Does the observer see all versions? | Yes. The output is the list of all noisy sums. `g` can depend on all of them, also from earlier versions |
| Neighbours? | `D` and `D.erase u₀` in all steps, so the patient is removed from every version. Both directions are in each theorem |
| Rates above 1 or negative? | `ENNReal.ofReal` would cut negative rates, but all theorems need `0 ≤ q ≤ 1` |
| `linearRate B n₀ j` | `B/((j+1) n₀)`, `j` from `0`. It is a public number. Lean does not link it to the size of `D`; the text says "planned", which is right |
| `B > n₀` | Excluded by `hBn : B ≤ n₀` in all theorems on the plans (P7) |
| `growthParam` | `(B/n₀) √(e^{1/σ²} - 1)`, as in the text |

Two limits of the model are in the table of the docstring and are correct: contributions do not depend on the other patients, and the plan does not depend on the real cohort.

## 5. Is each half of the dichotomy a theorem?

| Sentence | Theorem | Same hypotheses? |
|---|---|---|
| Infinite sum: no `(ε, δ)` with `δ < 1` | `not_indist_solo` (steps), `tendsto_hockeyStick_versions` (versions) | Yes. Needs `σ ≠ 0`, rates in `[0,1]`, a vector of norm 1 |
| Finite sum: one budget | `hockeyStick_planRun_le_tsum`, `hockeyStick_versionRun_le` | Curve bound only, `ε ≥ 0` (P6) |
| Constant steps: finite for ever | `hockeyStick_constSteps_le`, `exists_budget_constSteps` | Yes: `0 < B ≤ n₀`, linear growth |
| Constant epochs: `δ` goes to 1 | `tendsto_hockeyStick_constEpochs`, `tendsto_hockeyStick_ceilEpochs` | Yes in the results section. The rule for hospitals drops the conditions (P1) |
| The two bounds do not meet | Said in "Limits" | Yes (P4 is only about precision) |

The limit has no speed in the text. For the example of the docstring with constant epochs (`T_j = 1000 j`), the proved lower bound is positive at `ε = 8` only if `Σ_{i≤j} 1/i > 35.3`, about `10^15` versions. The true curve grows much earlier.
This is not an error, but the lower bound must not be used as an estimate for a real number of versions.

## 6. Numerical checks (my own program)

**True curve against both bounds.** Product quadrature for 2 and 3 steps of the example data. "Upper" is the product form.

| Rates | σ | ε | Lower | True, remove | True, add | Upper |
|---|---|---|---|---|---|---|
| 1/2, 1/4 | 1 | 0.5 | < 0 | 0.100 | 0.032 | 0.240 |
| 1, 1/2 | 1 | 0.5 | < 0 | 0.288 | 0.280 | 0.589 |
| 1, 1/2, 1/3 | 1 | 1 | < 0 | 0.198 | 0.180 | 0.426 |
| 1, 1/2, 1/3 | 1 | -5 | 0.110 | 0.993 | 0.993 | not claimed |
| 1, 1, 1 | 0.3 | 1 | 0.132 | 0.994 | 0.994 | > 1 |

- 60 more random cases with 2 or 3 steps: no violation.
- Many steps with rate 1, `σ = 1` (exact Gaussian formula): 30 steps, `ε = 1`: lower 0.756, true 0.990. 60 steps, `ε = 3`: lower 0.909, true 0.9995.
- 400 steps with `q = 0.3`, `σ = 1`, `ε = 1` (simulation): lower 0.858, true about 0.997.
- 60 random adaptive cases with two steps, two other patients with their own gradients, both directions: no violation of the upper bound. The largest quotient to the scalar pair is 0.9992.

**Order 2.** `E L² = 1 + q² (e^{1/σ²} - 1)` agrees to 9 digits for `σ = 0.7, 1, 2` and four rates. The moment of the add direction is never larger: for `σ = 1`, `q = 0.3` it is 1.0788 against 1.1546, and the two are equal at `q = 1`.
So the bound holds in both directions, and the equality `integral_rateRatio_sq` is for the remove direction, as the file says.

**Constant.** `c(σ)` = 0.485, 0.271, 0.0908, 0.0263, 0.00464 for `σ` = 0.3, 0.5, 1, 2, 5. The closed form = 0.0620, 0.0467, 0.00968, 0.000863, 0.0000245. It is below `c(σ)` in each case, and positive.
`E √(1 + q f) ≤ 1 - c(σ) q²` holds in all 12 cases tested.

**Closed form.** The sum of `10^6` terms with a tail correction against `log(sinh(π x)/(π x))` for `x` = 0.01, 0.3, 1, 3: equal to at least 9 decimal places.

**Example of the docstring.** 4.287, 6.647, 7.013, 7.056 and 7.056 for ever: all reproduced. With `δ = 10^{-5}` the bound of the file gives `ε = 7.056 + log(25000) = 17.2`. This shows why the text rightly says that the costs are not values of `ε`.

**Proof sketch.** I checked each named inequality: `q f ≤ max f 0` for `q ∈ [0,1]`, the affinity bound, both errors at most `E √L`, the closed form from `x ≤ 0`, `L - K ≤ L²/(4K)`. No condition is missing.

## 7. Comparison with the referee report

- The lower bound, `c(σ)`, the upper bound and the closed form agree with parts 2a, 2b and 2c. My value `c(1) = 0.0908` is the same.
- The verdict "FOLLOWS EASILY; NOT FOUND for this use" agrees. The referee names only 1803.06416.
- The rule for hospitals in the referee report also omits "fixed `B`" for constant epochs. P1 applies to it too.

## 8. Search for earlier work

Four web searches. I read the pages through a tool that answers questions about the page, not line by line.

| Source | What it has | What it does not have |
|---|---|---|
| 1909.01502v2 (Sage; abstract, and the HTML conversion in part) | Block composition (Theorems 4.2 and 4.3); endless training on a growing stream; blocks are retired; says that sustained user-level privacy is an open challenge | Sum of squared rates; lower bound |
| 2203.03594v1 (abstract, and the HTML conversion in part) | A model at each time step for ever with constant `ε` (Theorem 4), geometric sum over doubling data sizes, output perturbation | DP-SGD composition; impossibility |
| 1803.06416v1 (abstract, and the HTML conversion in part) | Decreasing budgets with a convergent sum (Theorem 10) | Sampling; converse for this problem |

I found no earlier source for the dichotomy in `Σ_j T_j q_j²`.

## 9. Not checked

- The library theorems below this file (`dpsgd_one_direction`, `SGD.adaptiveRun_map_eq_pi`) were read as statements only. Their proofs are checked by Lean.
- The last parts of the three long papers. The text of Kakutani (1948); only the title is as I know it.
- No simulation in high dimension. No observer who sees only the published models.
