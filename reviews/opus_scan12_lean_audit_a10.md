# Independent audit of the Lean files, round 12, part a10 (Claude Opus 5.6, 25 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper or reads the code of a public program, the comparison is the reviewer's reading; a person should compare it with the source before any outside use. This repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

## 1. Verdict

| File | Verdict | Problems |
|---|---|---|
| `DPLean/Sampling/MergedNonexpansive.lean` | **PASS WITH TEXT FIXES** | 0 serious, 1 moderate, 4 minor. All are in the docstring. No statement problem |

| No. | Lines | Severity | Problem |
|---|---|---|---|
| 1 | 90-91 | moderate | The advice for "other convex smooth losses" has no condition. The constant `2/√(4 - β)` exists only for step size × total smoothness `β < 4` (`gradSum_step_lipschitz` has this hypothesis) |
| 2 | 97-98 | minor | Only step size `2` is named. A reader can think that a smaller step is safe. My search finds expansion also for the step sizes `1` and `0.1` |
| 3 | 87-89 | minor | Weight decay outside the clipping is not an instance of the merged theorems: their step is `x - gradSum d t x`. The text says only that the step is nonexpansive |
| 4 | 102, 112 | minor | The file does not say if `2/√(4 - β)` is sharp. Numerically it is sharp for `β ≤ 3`, `d ≥ 2`, and not for `3 < β < 4` |
| 5 | 107-109 | minor | The list of differences from the two papers is not complete (Lipschitz constants, which chain is Lipschitz) |

### Replacement texts

1. Lines 90-91: "* For other convex smooth losses do not use this value. If the step size times the total smoothness is at most `β < 4`, `mergedSum_certificate` with the constant `2/√(4 - β)` of `gradSum_step_lipschitz` gives a valid parameter. Without such a bound use `√((T - 1) + 1/N)/σ` (`mergedSum_gdp`)."
2. Lines 97-98: "* Numerical, not in Lean: for a softmax head with three classes, a feature vector of norm `1` and clip norm `1`, a search finds clipped steps that expand a distance: by the factor `1.0166` for the step size `2`, `1.0073` for `1`, and `1.0007` for `0.1`. So this model is not covered by the nonexpansive case, and a smaller step size does not repair this."
3. Lines 87-89, the sentence on weight decay outside the clipping: "Weight decay outside the clipping also keeps the step nonexpansive under a joint condition on the step size, but the merged theorems of this file do not contain such a step (both not in Lean)."
4. Add to "Limits": "* Numerical, not in Lean: for dimension at least `2` the constant `2/√(4 - β)` of Lemma C is sharp for `0 < β ≤ 3`. For `3 < β < 4` it is only an upper bound: the largest factor that a search finds is `β - 1`."
5. Lines 108-109: "shifted interpolation, arXiv 2403.00278, Lemma 3.2 and Theorem C.3 (GDP form, one noise level and one Lipschitz constant for all steps, both chains Lipschitz). Theorem 22 is for contractive maps. `chainLaw_gdp` is this method with a different noise and a different Lipschitz constant in each step, a Lipschitz condition for one chain only, and a clipped shift."

## 2. Compile and axioms

* A copy of the file with 16 `#print axioms` lines and three `example`s compiles with the two `autoImplicit` options off. The output has only the 16 axiom lines. So the file itself prints nothing.
* Each of the 16 main theorems depends on `propext`, `Classical.choice`, `Quot.sound` only. No `sorry`, `axiom`, `native_decide`, `admit` in the file.
* `example` 1 instantiates `chainLaw_gdp` with a real certificate: identity map and translation by `1`, noise levels `1` and `2`, `T = 2`, `a = (2/5, 8/5)`, `D = (0, 3/5, 0)`. The squared parameter is `4/5`. This is the exact value `2²/(1 + 4)`.
* `example` 2: `convexData` with `N = 3`, `T = 4`, `r = 7` is in `ConvexNonexpansiveAdj`. `example` 3: a linear regression record with `‖a‖² ≤ 2` satisfies `StepNonexpansive`.

## 3. Statements

**`chainLaw_gdp`.** The hypotheses can be satisfied. The conclusion is privacy amplification by iteration in GDP form.
Scalar linear test: `φ_t x = L_t x`, `φ'_t x = L_t x + c_t`, random `L_t` in `[0.3, 1.6]`, `T ≤ 6`, 300 chains. Both laws are Gaussian, so the exact squared parameter is known.
* 6000 random valid certificates: none is below the exact value.
* In 154 chains the unconstrained best payments satisfy `D_t ≥ 0`. There the certificate is equal to the exact value. In the other chains the certificate is only an upper bound, as expected.
* Pathwise test of the proof sketch: 2000 chains in dimension 2, nonlinear `φ`, discontinuous `φ'`. The gap is never above `D_t`, and it is `4·10⁻¹⁶` at the end.

**`mergedSum_nonexpansive_gdp_iff`.** The class is `NonexpansiveAdj T`: one record of one hospital is added or removed, and the steps of this hospital are nonexpansive for at least one of the two data sets. Other hospitals are free. The fields can depend on the step.
* The class is not empty, and the lower-bound data are in it for each `r` (`convexData_convexNonexpansiveAdj`). Their steps are nonexpansive with clipping: hospital `i₀` has a translation, the others have `x - clip_r x`. My largest ratio in 600000 random pairs is `1` up to rounding.
* `NonexpansiveAdj` is satisfied by the pair, not by each data set of the changed hospital. The docstrings say this correctly.
* The two smaller statements (`(ε, δ)` form, convex class) are what the text says.
* Full simulation of the lower-bound data (`N = 10`, `T = 2`, `σ = 1`, threshold test, `2.4·10⁶` runs for each data set): `δ(0) = 0.2198`, `0.2353`, `0.2365 ± 0.0004` for `r = 1, 2, 1000`. The value of the theorem is `0.2370`.
* The sentence "attained for `N = 1` or `T = 1`, least upper bound for `N, T ≥ 2`" agrees with the theorem and with this simulation. For `N = 1` the parameter is `√T/σ`, and for `T = 1` it is `1/(σ√N)`; the added record alone gives these. Non-attainment is marked "not in Lean". I found the argument plausible; I did not write a full proof.

**`mergedSum_patient_gdp`, `mergedSum_two_steps_gdp`.** A numerical minimisation over all certificates gives the two closed forms (relative error `4·10⁻¹⁵`; `N ≤ 10`, `T ≤ 6`, `h ≤ 4`; `L` from `0.4` to `2`). Both are marked as upper bounds.

**Warning example.** Exact fractions: the gradients are `(1, 0)` and `(4, 3)`, the norm of the second is `5`, the clipped values are `(1, 0)` and `(4/5, 3/5)`. Squared distances `36` and `194/5`; inner product `-6/5`.
The Hessian `½[[1,1],[1,1]]` is a projection. So the loss is convex and the gradient is cocoercive with `β = 1`. For the step size `η` the squared distance is `36 + 12η/5 + 2η²/5`, so it increases for each `η > 0`. All sentences are right.

**`clipStep_lipschitz`.** Search over clipped convex quadratics. Column 2: finite pairs, dimensions 2 and 3 (the same values up to `10⁻⁵`). Column 3: the limit for gradients of norm just above the clip norm, rank-one Hessian, dimension 2.

| `β` | finite pairs | limit | `2/√(4 - β)` |
|---|---|---|---|
| 0.5 | 1.0690 | 1.069045 | 1.069045 |
| 1 | 1.1543 | 1.154701 | 1.154701 |
| 2 | 1.4107 | 1.414214 | 1.414214 |
| 2.5 | 1.6251 | 1.632993 | 1.632993 |
| 3 | 2.0000 | 2.000000 | 2.000000 |
| 3.5 | 2.5000 | 2.500000 | 2.828427 |
| 3.9 | 2.9000 | 2.900000 | 6.324555 |

No value is above the bound. The docstring has no sharpness sentence, so there is no false sentence. The referee report says "sharp for `0 < β ≤ 2`"; the numbers show sharpness up to `β = 3`. Above `3` the search gives `β - 1`.
The named inequalities of the proof sketch (firm nonexpansiveness, the ball inequality, the bound for `β⟪p, z⟫`) hold on 6 million random pairs (smallest slack `-7·10⁻¹⁵`, rounding).

**`stepNonexpansive_scalarLink`.** Binary logistic regression, 1 to 4 records, dimension 1 to 3, random clip norms, 4000 trials for each line. Step size × total smoothness `1` and `2`: largest ratio `1.0`. For `2.05` and `2.3`: `1.05` and `1.30`. So the limit `2` is right and cannot be larger.

## 4. Numerical remarks of the docstring

* Softmax, three classes, feature norm `1`, clip norm `1`: my search gives `1.016598` for the step size `2`. This agrees with `1.0166`. See problem 2 for smaller steps.
* Simulation (`N = 10`, `T = 2`, `σ = 1`, dimension 2, 600 convex quadratic records, total smoothness `1.05`). My own data and program, with all 10 hospitals, all records, and real clipping: `δ(0) = 0.2493 ± 0.0003` for one fixed threshold test (`4.8·10⁶` runs for each data set). The limit formula gives `0.24926`.
  The docstring says "at least `0.2488`". This is consistent; my data set can differ from that of the author. The value `0.2370` is right (`0.236975`). The upper bound of `mergedSum_two_steps_cocoercive` gives `0.2519`, so there is no contradiction.
* The text does not say "convex losses with stable steps" for the main value. The warning is in the first paragraphs.

## 5. Papers (HTML pages)

| Source | Result |
|---|---|
| arXiv 1808.06651v2 (10 December 2018), Theorem 22 | Number right. Rényi form; the noise law and the contractive map can differ by step. As the file says |
| arXiv 2403.00278v2 (12 June 2024), Lemma 3.2 | Number right. GDP form, one noise level |
| arXiv 2403.00278v2, Theorem C.3 | Number right. One noise level, one Lipschitz constant `c`, sensitivities `s_k` can differ by step, both maps `c`-Lipschitz (problem 5) |
| arXiv 2407.05237, Proposition 2.1 | Number right. Part (b): constant `√2·L_λ` for a step of at most `1/(2(M + m))`; `√2` in the convex case. "Another constant" is right |
| arXiv 2006.06783, Lemma 5.1 and Theorem 5.3 | Numbers right. Theorem 5.3 is for at least 3 classes and a clip norm that is active somewhere |

A short last search found no earlier source for the value `T/(σ√(T + N - 1))` or for the constant `2/√(4 - β)`. arXiv 2408.15621v3 uses shifted interpolation for federated averaging, but its noise is added once per client and round, so it does not cover this setting. The labels in the file agree with the referee report.

## 6. Not checked

* The papers were read through a fetch tool that gives extracts, not the full text. The last parts of 1808.06651, 2407.05237, 2006.06783 and 2408.15621 were not read.
* No full proof of non-attainment for `N, T ≥ 2`. No proof of sharpness of Lemma C, only numbers.
* `DPLean/Sampling/MergedLocalModels.lean` was read only for the definitions and the lower-bound statements that this file uses.
