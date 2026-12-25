# Independent audit of the Lean files, round 11, part e6 (Claude Opus 5.6, 25 December 2026)

> Note for this repository: this is the text of the review; in some reports a remark about local working files is shortened. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict |
|---|---|
| `DPLean/Sampling/MergedLocalModels.lean` | **PASS WITH TEXT FIXES**. No statement problem found. All problems are in the docstrings |

| # | Line | Severity | Problem |
|---|---|---|---|
| P1 | 105–113 | **moderate** | A missing earlier source. Malekzadeh et al., arXiv 2101.11693 (2021, federated learning for hospitals), Section 2, already says that several local steps may break the sequential assumption of the accountant, because a step uses the previous local output and not the aggregate. 2407.19286v2 cites this remark in its footnote 2. So the objection is KNOWN. The lower bound and the exact value are not there |
| P2 | 105–113 | **moderate** | The earlier calibrations of the same type are not named: 1812.03224 (Algorithm 4), 2003.13761 (Theorem 1), 2111.09278 (Theorem 4.1) |
| P3 | 19, 90, 94–99 | **moderate** | "The least valid parameter is …" has no condition at line 19. For `T ≥ 3` the Lean lower bound uses gradient fields that depend on the step. Algorithm 2 of the paper has one fixed loss. The exact value is still right for fixed fields (written proof and simulation in Section 5), but this is not in Lean |
| P4 | 48, 113, 1493 | minor | "Best weights" means only the smallest privacy parameter. The utility is not considered. The text does not say this |
| P5 | 101–103 | minor | The related paper: say that it discusses the hidden states itself, that its bound is `2 Σ λᵢ ηᵢ Cᵢ` (Appendix C.6), and which clipping it describes for its training. Also the setting is different: all its models use the same data |
| P6 | 97 | minor | "The theorems do not say if a finite data set reaches the least valid parameter." More is known (Section 6) |
| P7 | 11 | minor | The paper prints an accounting rule and no GDP parameter. `√(T/N)/σ` is a consequence. Also the paper writes `S` for the local steps and `T` for the rounds |
| P8 | 74–76 | minor | The remark does not name the place: Lemmas 4.4 and 4.5 and footnote 6 |
| P9 | 86 | minor | "A choice of the units" is right for one public constant step size that is the same for all hospitals and steps |
| P10 | 15–16, 56 | minor | `syncRelease_gdp` is about the last average only. The text "functions of released sums" can be read as the release of all averages |
| P11 | 658 | minor | The docstring of `copyRec` does not say that the field is the gradient of a loss (a concave quadratic loss). `GradRecord` permits any measurable field |
| P12 | `LocalStepsAggregation.lean`, "Earlier work" | minor | It says "We give no verdict on the theorems of these two papers". The new file gives a verdict on one of them. A cross-reference is missing |

No serious problem.

## 1. Exact replacement text

**P1 and P2.** Add after line 112:

> * The objection is KNOWN: Malekzadeh et al., arXiv 2101.11693 (2021), Section 2, say that several local steps with secure aggregation may violate the sequential assumption of the
>   accountant, because each step starts from the previous local output. They give no lower bound and no exact value. 2407.19286v2 cites this remark (footnote 2).
> * Related guarantees that also divide the cost of several noisy local steps by the number of clients: arXiv 1812.03224, Section 5.2 and Algorithm 4; arXiv 2003.13761, Theorem 1 (the
>   factor `1/r` for `r` selected devices, Section V); arXiv 2111.09278, Theorem 4.1. This file gives no verdict on them.

**P3.** Lines 19–20:

> The least valid parameter is `√((T - 1) + 1/N)/σ`, if the gradient field of a record can depend on the number of the step: the noise of the other hospitals helps only in the last local
> step (`mergedSum_gdp_iff`). For `T = 2` the same value holds for gradient fields that do not depend on the step (`mergedSum_two_steady_iff`). For such fields and `T ≥ 3`, Lean gives the
> lower value `T/(σ √(T + N - 1))` and the same upper value.

Or, better, prove the steady case for all `T` (Section 5) and remove the condition.

**P4.** Add at the end of the item at line 48: "`Best` means the smallest privacy parameter. The utility of the merged model is not considered."

**P5.** Lines 101–103:

> **A related paper.** arXiv 2604.20985v3 (18 December 2026), Section 6.2, also gives the noise of all models to the merged model. There all models use the same data, and one record is
> replaced. The paper discusses that the local models are not fixed, and it uses a bound for all pairs of hidden states: the merged gradients differ by at most `2 ∑ λᵢ ηᵢ Cᵢ` (Appendix C.6).
> For a clipped whole gradient this is right, and the theorems are right as printed. For per-example clipping with the norm `Cᵢ` and many records, this bound does not hold, so the theorems
> do not apply. Section 2 and Appendix D.2 of the paper describe per-example clipping. (Not in Lean.)

**P6.** Line 97, in place of the sentence "The theorems do not say if …":

> The least valid parameter is the least number that is valid for all finite data sets. For `N = 1` or `T = 1` the added record alone reaches it. For `N, T ≥ 2` no pair of finite data sets
> reaches it: the clipped gradient sum of another hospital is bounded, so its hidden state cannot leave the released sum completely (a written argument, not in Lean).

**P7.** Line 11: "the printed guarantee is `√(T/N)/σ`-GDP" → "the accounting of the theorem gives `√(T/N)/σ`-GDP (the paper writes `S` for our `T`)".

**P8.** Line 74: add "The place is the step from the vector of the sums to the total sum (Lemmas 4.4 and 4.5, and footnote 6)."

**P9.** Line 86: "a choice of the units (one public constant step size for all hospitals and all steps)".

**P10.** Line 56: "Synchronisation after each step: if each step starts from the average of all models, the last average is `√(T/N)/σ`-GDP (`syncRelease_gdp`). The same bound for the release of all
averages is not in Lean."

**P11.** Line 658: add "It is the gradient of the concave loss `x ↦ -κ ‖x‖²/(2r)` in step `n` (not in Lean)."

**P12.** In the other file: "This file gives no verdict on the theorems of these two papers. For the second paper see `Sampling/MergedLocalModels.lean`."

## 2. Compile, axioms, definitions

- The file compiles and prints nothing. 23 main theorems depend only on `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `axiom`, `native_decide`, `admit`.
- `Indist c P Q` is `Q S ≤ c (P S)` for all measurable `S`. `DP` with the symmetric `MergeAdj` gives both orders. `Curve.gdp`, `Curve.approx`, `deltaGauss` are the usual objects.
- `isoGaussian E σ` is `N(0, σ² I)`. `allNoise` is a product over hospitals and steps, so the independence is explicit and is a part of the model.
- `clip 1` is the usual norm clipping. At the vector `0` it gives `0`.
- `MergeAdj`: one record more or less in one hospital. The other hospitals are equal. The data sets are finite multisets of any size.
- `mergedSum`: only the sum is visible. The hidden states are not in the output. `mergedMean_gdp_iff` is true for each curve, not only for GDP.
- `exactParam`, `printedParam`: for `N ≥ 1`, `T ≥ 1`, `σ > 0` there are no junk values. The theorems have these hypotheses. For `T = 0` the root of a negative number is `0`, but `T > 0` is assumed.
- `weightParam`: the supremum is over a finite nonempty set, so it is a real maximum. The denominator is positive under the hypotheses.
- Instances that I compiled in my scratch folder: the least element form (`IsLeast`) of `mergedSum_gdp_iff`; `T = 1` gives `1/(σ √N)`; `N = 1` gives `√T/σ`; for `N = 1` the pair "one added
  record" is `μ₀`-GDP if and only if `μ₀ ≥ √T/σ` (so the value is attained); `h = 3` with 9 and 10 equal hospitals.

**Question (c).** The definitions model `N` hospitals with `T` full-batch local steps, step size `1`, the sum of the clipped per-record gradients, and new noise in each step. A constant public step size `η`
and a clipping norm `C` are a change of the variable `x = θ/(η C)`. A public divisor is a change of `η`. A **private** divisor (the real batch size) is a different mechanism.
"Convex loss" is right. The raw losses are `-⟨e, x⟩` and `‖x‖²/(2r)`. The clipped gradient of the second is the gradient of a Huber loss, which is convex. The total clipped gradient of a reset hospital is the
projection onto the ball of radius `r`, so it is `1`-Lipschitz and is the gradient of a convex function. The step size `1` is below the limit `2/L = 2`. In Lean: the convexity of the raw losses and the
Lipschitz bound. The Huber fact is marked "not in Lean". Correct.

## 3. Question (a): arXiv 2407.19286v2

I read the HTML version with a reading tool, in several passes. The tool gives a summary and not the raw text. Version: v2, 24 March 2025, TMLR. The title in the file is right.

| Point | Paper | File |
|---|---|---|
| Release | an ideal trusted aggregator releases the sum of the updates (Theorem 4.6); the division by `N_t` is later (equation (7)) | sum, and the mean by `mergedMean_gdp_iff`. Same |
| Local steps | `S` steps, the gradient is at the previous **local** iterate (Algorithm 2) | the same, with the letter `T` |
| Clipping | per sample, then a **sum**, no divisor (Algorithm 2) | the same |
| Noise | `C N(0, σ² I)` in each local step of each client | the same with `C = 1` |
| Example 4.3 | sensitivity `C`; the sum has the variance `C² Σ σᵢ²` | `N σ²` in each step |
| Neighbours | add or remove one unit in all experiments (Section 3.1) | the same |
| Clients | disjoint data, a fixed number of steps, the same step size and clipping norm (Assumption 4.1) | the same |
| Sampling | Poisson sampling in Algorithm 2 | full batch. The file says this |
| Noise type in the experiments | Skellam | Gaussian. The file says this |

**Which reading?** The hidden local states. (1) The proof of Theorem 4.6 names the auxiliary values `z_{i,s}` as "auxiliary values (e.g., state after the previous step)". (2) Algorithm 2 uses the previous
local iterate. (3) Section 4 says that the clients do not communicate during the local steps, so the states are not functions of released sums. (4) Footnote 6 says that the auxiliary values do not
matter, because each local mechanism is private for each value of them. This is the step that needs more: a mechanism that is private for each **fixed** value can have a hidden value that depends on the
protected record.
The paper does not say in clear words that the auxiliary values can be different for the two neighbouring data sets. So it is right that the file calls this "one reading".

**Is "the inequality as printed fails for these parameters" fair?** Yes, with the reading. The file names the reading in the first paragraph, before the verdict, and gives the readings for which the theorem
is right. It also says that the data sets are built for the test. `T, N ≥ 2` are permitted by the theorem. The convex example needs no field that depends on the step, so it is a legal input of Algorithm 2 with
sampling rate `1`. The GDP form is exact for the composition in the theorem, so the failure of GDP gives a failure of `(ε(δ), δ)` for some `δ`, if the accountant is exact. The example of ten hospitals gives
explicit numbers for `ε = 1`.

## 4. Question (b): arXiv 2604.20985v3

Version: v3, 18 December 2026. Correct in the file.
- Section 6.2: full batch, `g̃ᵢ = clip(gᵢ, Cᵢ)` with norm at most `Cᵢ`, noise `(σᵢ Cᵢ)² I`. Replacement of one record (Definition 2.1).
- Appendix C.6: for arbitrary hidden states `H, H'` the merged means differ by at most `2 Σ λᵢ ηᵢ Cᵢ`. Joint convexity removes the mixture. I agree: Theorems 6.2, 6.3 and Corollary 6.4 are right for a clipped whole gradient.
- Clipping in the experiments: Section 2 describes DP-SGD with per-example clipping. Appendix D.2 (CIFAR-10) names per-sample clipping, with Opacus. Appendix D.1 (MNIST) names Opacus and the full batch of 60000, but does not
  write "per-sample". For D.1 this is an inference from the tool. So the statement of the file is supported, but the file does not give this evidence (P5).
- With per-example clipping the whole gradient has a norm of up to `n Cᵢ`. The bound for all pairs `H, H'` is then false. "They do not apply" is the right wording. The file does not say that the printed values fail. Good.

## 5. A stronger lower bound for `T ≥ 3` (P3)

The field that depends on the step is not necessary, for all `T ≥ 1` and each dimension `d ≥ 1`. Use the position as a clock. Hospital `i₀` has `r` equal records with the steady field

`h_r(x) = -e` if `⟨e, x⟩ < (T - 3/2) r`, else `-((N - 1)/r) (x - (T - 1) r e)`.

*Proof.* Fix the noises. Before the last step the state after `t` steps is `t r e + s_t`, with `s_t` the state without these records. For all large `r`, `|⟨e, s_t⟩| < r/2` and `(N - 1) ‖s_{T-1}‖ ≤ r`. So the field
pushes by `r e` in the steps `t < T - 1`, and in the last step it adds `(N - 1) s_{T-1}`. The released sum is the limit read-out of `copyData_eventually` plus the public constant `(T - 1) r e`. Subtract this
constant (post-processing) and use `indist_of_eventually_eq`. ∎ So `mergedSum_two_steady_iff` is true for all `T ≥ 1`. The change in Lean looks small. I did not write it in Lean.
Simulation, one dimension, `N = 10`, `σ = 5/3`, only the sum is read:

| `T` | `δ(1)` at `exactParam` | step-dependent copy | **steady clock field** | printed |
|---|---|---|---|---|
| 3 | 0.08361 | 0.0847 ± 0.0005 | 0.0841 ± 0.0008 | 0.000176 |
| 5 | 0.20728 | 0.2062 ± 0.0006 | 0.2073 ± 0.0008 | 0.00212 |

The field is measurable and not the gradient of a smooth loss at the switch. For a smooth loss a transition zone is necessary (not done).

## 6. Questions (d) and (e)

**(d)** Own computation and own simulation of all ten hospitals with clipping (`N = 10`, `T = 2`, `σ = 5/3`, `ε = 1`):

| Quantity | GDP parameter | `δ(1)` exact | Simulation |
|---|---|---|---|
| printed | 0.268328 | 1.0173·10⁻⁵ (≤ 2.5·10⁻⁵, as in Lean) | – |
| convex data | 0.361814 | 5.0521·10⁻⁴ (> 10⁻⁴) | (4.7 ± 0.4)·10⁻⁴ with `r = 20` |
| copying data | 0.629285 | 2.38562·10⁻² (> 10⁻²) | (2.37 ± 0.03)·10⁻² with `r = 100`; the same for `d = 3`, `r = 200` |
| steady copying data | 0.629285 | 2.38562·10⁻² | (2.35 ± 0.04)·10⁻² with `r = 100` |

The numbers in the docstring are right.

**(e)** The set of valid parameters is exactly `[exactParam, ∞)`. So it is a least element and not only an infimum. A different question is if one pair of data sets has this parameter. For `N = 1` or `T = 1`: yes (for `N = 1` compiled in
my scratch folder; for `T = 1` all states start at `0`, so the constant field gives a Gaussian shift `1` with the variance `N σ²`). For `N, T ≥ 2`: no. *Short proof.* Equality means that the log-likelihood ratio of the larger release (all
hidden states before the last step, and the sum `y`) is a function of `y`. It contains `⟨y - Σ θᵢ + Σ Gᵢ(θᵢ), v(θ)⟩/(N σ²)`, where `v(θ)` is the difference of the two last gradients and has norm `1`. So `v` is constant, and
`⟨θ₂ - G₂(θ₂), v⟩` must be constant in the state `θ₂` of another hospital. This is impossible, because `G₂` is bounded for finite data and `θ₂` has a positive density. ∎ This agrees with the referee report and is shorter. The file
says only that the theorems do not decide this. This is honest, but the reader can mix the two questions (P6).
`T = 1`: the value is `1/(σ √N)`. It agrees with `fedAggregate_one_gdp` (`1/(σ √K)`) and with the usual distributed Gaussian mechanism. `mergedSum_two_steady_iff` is also a least value: `√(1 + 1/N)/σ`.

## 7. Question (f): relation to `LocalStepsAggregation.lean`, and prior art

- That file: `√m/σ` for `m` local steps, `1/(σ √K)` for one step (both "sufficient bounds"), and an asymptotic lower bound with a sampled record. The new file: the exact value for all `N, T, σ` with a full batch, the convex failure for
  all `N, T ≥ 2`, any finite dimension, the `(ε, δ)` form, the weights. The docstring describes this correctly and gives credit for the mechanism "the other clients forget their noise". Honest.
- 2407.06496v3 (Annamalai): one model; the gradients write the history into the iterate and are divided over many equal records. No statement about several models. 2405.14457 (Cebere et al.), Section 6: one model; a threshold function
  of the other records keeps the first signal; no closed form. The credit in the file is right.
- **2101.11693** (Malekzadeh et al., 2021), Section 2, "Single vs. Multiple Local Updates": the objection of P1. It states a possible violation and not a proof. It has no lower bound.
- **2003.13761** (Hu, Guo, Gong, 2020), Theorem 1: `τ` noisy local steps, secure aggregation, only the sum is visible, one record changes. The cost of the sum is the cost of one local model divided by the number `r` of selected devices. This
  is the same type of calibration. **1812.03224** (Truex et al.), Section 5.2 and Algorithm 4: local epochs with noise divided by the number of honest parties. **2111.09278** (Noble et al.), Theorem 4.1: factor `1/√M` in the noise. I give no
  verdict on these theorems: I did not compare all their conditions.
- The formula `√((T - 1) + 1/N)/σ`: **NOT FOUND** in five web searches and in the papers above. So "NOT FOUND in the sources that were searched" is right.

## 8. Question (g): the weights

`PatientAdj` is clear: the data of one patient change at most `h` hospital queries, and query `i` changes by at most `Δᵢ`. "One record in each of `h` hospitals" is the case `Δᵢ` = clipping norm. The model is only for one synchronised step, and the
file says this. `weightParam_isLeast` is a true least value with two explicit weights. Equal hospitals: `h μ/√H < μ` if and only if `H > h²`. Right (9 hospitals and `h = 3`: equal; 10 hospitals: a gain). The comparison is with the release of
**one** hospital model. If all `H` models are released, a patient has the parameter `√h μ`, and the merged model is better if and only if `H > h`. One sentence about this would help at line 1585 (optional).

## 9. What I did not check

- The raw text of the papers. All readings are from HTML pages through a tool that gives summaries. No PDF. The page of 2003.13761, 2101.11693 and 1812.03224 is the ar5iv version, which shows no version number.
- The published versions (TMLR, NeurIPS), the public code, the experiments and tables of both papers, Poisson sampling.
- The proofs in Lean line by line. Lean checks them. I read all statements and definitions.
- Section 5 and the short proof in Section 6 are written arguments. They are not in Lean.

## 10. Summary

**PASS WITH TEXT FIXES.** The file compiles, uses only the three standard axioms, and has no vacuous statement. The definitions model Algorithm 2 of 2407.19286v2 with a full batch. The paper supports the reading "hidden local states". The
file names this reading before its verdict, so "the inequality as printed fails for these parameters" is fair. The statement about 2604.20985v3 is correct; its Section 2 and Appendix D.2 describe per-example clipping. My numbers and my
simulation agree with the example of ten hospitals. `√((T - 1) + 1/N)/σ` is a true least valid parameter; for `N, T ≥ 2` no single finite data set reaches it. For `T = 1` it is `1/(σ √N)`. The weights and `H > h²` are right.
Moderate problems, all in the text: (P1) the objection to several local steps is already in arXiv 2101.11693, Section 2, and the paper cites it; the file must name it. (P2) Three earlier calibrations of the same type are missing: 1812.03224,
2003.13761, 2111.09278. (P3) Line 19 gives the least value without the condition that, for `T ≥ 3`, the Lean lower bound uses gradient fields that depend on the step; Section 5 shows how to remove this condition. Nine minor text
points have exact replacement text in Section 1. An earlier statement of the exact value was not found.
