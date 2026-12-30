# Independent audit of a Lean file, round 13, part p24_fedgsa (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The work belongs to round 15; the title and the file name keep the numbering of round 13. The files in `scratch/` (including the reviewer's own check files), the brief, the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict | Problems |
| --- | --- | --- |
| `DPLean/Sampling/ProjectedAdapterMerge.lean` (634 lines) | PASS WITH TEXT FIXES | No statement problem. Moderate: T1 (lines 55-60, wording about the source), T3 (lines 79-84, equal weights only). Minor: T2 (line 14), T4 (lines 86-89), T5 (lines 95-96). |

Depth: a small exact answer (a short companion result). The upper half is routine. The lower half is a one-page limit argument. Importance: medium.

## 1. Compile, axioms, instances

* The file compiles with no output. No `sorry`, `axiom`, `native_decide` or `admit`.
* The eight public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
* These `example`s compile: `projMerge_iSup` for `K = 2`, `k = ![1, 2]`, weights `1/3, 2/3`, `σ = 2`, `ε = 1` (value `deltaGauss 1 (√5/2)`); `projMerge_gt` for `k = ![1, 0]`, `ε = 0`; `fedgsa_no_constant` for `C₀ = 1`, `ε = 3`, `δ = 10⁻⁵`, with a rule from `exists_leading_rule`; `fedaskVar 1 3 10⁻⁵ 1 1 1 1 100 = log²(200000)/900`; strict inequality in `count_comparison` for `![1, 2]`; a constant direction is not a rule; the first noisy pair itself is not a rule.

## 2. Definitions

* `SumAdj k c d`: `|c_i - d_i|₂ ≤ k_i` for each `i`. One patient can move both coordinates and all hospitals. The norm is the Euclidean norm. This is right for `k_i` replaced records of norm at most `1/2`, or `k_i` added or removed records of norm at most one. For replacement at norm one the distance is up to `2 k_i`. The file does not say this (T2). The relation is on real sums; the step from records is a written argument, and the file says so.
* `projMerge σ a U c`: draw `Z_i ~ N(0, σ² I₂)` independently, put `v_i = c_i + Z_i`, `u = U(v)`, `s = Σ a_i v_i`, and release `⟨u, s⟩ u`. `a` are public merge coefficients. Both coordinates of each hospital get noise BEFORE the rule. `U` and the merge see only `v`, so the upper bound is post-processing.
* `IsRule w U`: `U` is measurable, and for EACH `v` the vector `U v` has norm one and maximises `Σ w_i ⟨v_i, u⟩²/|v_i|²` on the unit circle. This is a leading eigenvector of `Σ w_i P_i`, `P_i` the projector on the line of `v_i`; for `v_i = 0` Lean's `0/0 = 0` gives the zero projector. This matches equations (8) and (10) to (12) of the source at rank one. Note that the direction is that of the mean of the PROJECTORS, not of the messages.
* Measurability is a part of `IsRule`, so the supremum theorems have it. `exists_leading_rule` builds a measurable rule for each `w`. No degenerate rule helps: with all `w_i > 0` and `K ≥ 1`, constants and the identity are excluded. For `K = 0` or `w = 0` each measurable unit vector is a rule, but `S > 0` and `w_i > 0` exclude these cases.

## 3. Theorems in plain mathematics

Let `S = Σ k_i²`.

| Theorem | Statement | Vacuous? |
| --- | --- | --- |
| `projMerge_gdp` | `σ > 0`, `U` measurable (not necessarily a rule), any real `a`: the release is `√S/σ`-GDP for `SumAdj k`. | No |
| `projMerge_le` | Also `ε ≥ 0`, `S > 0`: each ordered adjacent pair has divergence at most `deltaGauss ε (√S/σ)`. `S > 0` avoids the junk value of `deltaGauss` at 0. | No |
| `projMerge_sequence` | `w_i, a_i > 0`, `U` a rule, `σ > 0`, `ε ≥ 0`, `S > 0`: a sequence of adjacent pairs has divergences that converge to this value. `S > 0` gives `K ≥ 1`. | No |
| `projMerge_iSup` | Same conditions: the value is the least upper bound of the divergences (`IsLUB`). | No |
| `projMerge_gt` | Same conditions: each smaller `r` is exceeded by a finite adjacent pair. | No |
| `fedgsa_no_constant` | For each `C₀, ε > 0`, `0 < δ < 1` there is `K₀ > 0` such that for all `K ≥ K₀` and each rule for weights `1/K`, with `σ² = C₀ log²(2/δ)/(ε² K)` and `k = (1, 0, ..., 0)`, the release is not `(ε, δ)`-DP. | No |
| `count_comparison` | `(Σ k_i)² ≤ K S`; equality exactly when all `k_i` are equal. True also for `K = 0`. | No |
| `exists_leading_rule` | For each real `w` a measurable leading rule exists. | No |

The lower bound uses only one event, "the two released coordinates have opposite signs". The proof sketch in the docstring agrees with the Lean proof: centres, thresholds, sign lemma, limit `2σ√S(Z - t)`, null boundary. Attainment is not proved, and the docstring says "supremum" and "no claim about attainment".

## 4. Own numbers (numerical)

Simulation with a general eigensolver (not the formula of the file). `10⁶` runs for each data set. Columns `n = ...`: gap of the file's test along the file's sequence. The last two columns: lower estimates of the FULL divergence of the released pair (event chosen on half of `2·10⁶` runs, evaluated on the other half) for centres `±k_i/2` in the second coordinate.

| `k` | weights | `σ, ε` | n = 10 | n = 100 | n = 3000 | `deltaGauss` value | weighted mean | centre 0 | equal large aligned centres |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| (1,2) | 1/3, 2/3 | 2, 1 | 0.0502 | 0.1683 | 0.1710 | 0.1701 | 0.1701 | 0.1522 | 0.1682 |
| (1,1) | equal | 1, 0.5 | 0.3935 | 0.3998 | 0.4001 | 0.4001 | 0.4001 | 0.3230 | 0.3991 |
| (3,0) | equal | 2, 1 | -0.1797 | 0.3213 | 0.3207 | 0.3204 | 0.1487 | 0.1223 | 0.1482 |
| (1,0) | equal | 1, 0 | 0.3812 | 0.3831 | 0.3824 | 0.3829 | 0.2763 | 0.2261 | 0.2741 |
| (1,2) | equal | 1.5, 0.5 | 0.3374 | 0.4278 | 0.4283 | 0.4284 | 0.4001 | 0.3243 | 0.3992 |
| (2,1,3) | equal | 2, 1 | -0.1605 | 0.4604 | 0.4619 | 0.4633 | 0.4112 | 0.3152 | 0.4110 |
| (1,0,0) | equal | 1, 0.5 | 0.2344 | 0.2390 | 0.2381 | 0.2384 | 0.0772 | 0.0537 | 0.0754 |
| (1,1,1) | .2, .3, .5 | 1, 1 | 0.3568 | 0.4116 | 0.4113 | 0.4112 | 0.3687 | 0.2757 | 0.3681 |

The Monte Carlo error is about 0.001. The sequence agrees with the theorem. Near zero the projection does lose information. For equal, large, aligned centres the cost is that of the weighted mean. So the worst case needs unequal sums, as the file says.

* Row 1 shows a point that the docstring does not say: with weights proportional to the counts, the plain weighted mean has the same parameter `√S/σ` (T3).
* Written reduction: 300 random instances with real records of norm at most `1/2`, padding, truncated SVD, projectors, eigenvectors, reduced matrix and thin SVD (equations (6) to (17), `d_in = 3`). `N` times the product of the final factors agrees with the released pair up to `2·10⁻¹⁴`.
* Least `K` for which the supremum is above `δ = 10⁻⁵` (`C₀ = 1, 2, 4, 8, 16`): `ε = 3`: 9, 18, 35, 69, 137; `ε = 6`: 8, 15, 29, 57, 114. The same numbers as in the referee report.
* `count_comparison`: 100000 random instances, no failure.

## 5. The source (arXiv 2608.03267v1, HTML)

* Theorem 1: the sensitivity of the local gradient is clipped to `C = 1`; each sampled client runs DP-SGD with Gaussian noise; if `σ² = O(q_D² m q_K T log(2/δ) log(2 T q_K/δ)/(ε² K))` (equation (18)), the final factors are `(ε, δ)`-DP over the joint data set.
* So `σ²` decreases as `1/K`. With `q_D = q_K = m = T = 1` and the constant `C₀` this is `C₀ log²(2/δ)/(ε² K)`, which is `fedaskVar C₀ ε δ 1 1 1 1 K`.
* Not printed: the constant; a definition of adjacency; noise on the sum or on the mean; the weights (only `w_k ≥ 0`); a range for `ε`, `q_D` or `K`; a reason for `1/K`; a proof. The introduction speaks of record-level protection.
* Experiments: `ε = 3, 6`, `δ = 10⁻⁵`; rank 4 for one task. `K`, `m`, `q_D`, `q_K` are not printed. So "uses different training parameters from the reported experiments" can not be checked for these four (T1).
* The reading is fair and it is marked. Under these readings the example gives no violation: the constant depends on `K`; `σ²` is the variance of the averaged noise. Noise after division by the batch size is undecided. The file says all three. What stays valid is also in the file.
* The relation to `fedask_no_constant` is correct: that theorem needs many local steps, and `fedAggregate_one_gdp` gives `1/(σ√K)` for one step. Here one step is enough.

## 6. Docstring against theorems

| Lines | Check |
| --- | --- |
| 11-18 | Correct. Line 14 lacks the clipping norm (T2). |
| 22-36 | Each sentence is a theorem. The last sentence on `1/σ` and the profile is a step inside the proof of `fedgsa_no_constant`. |
| 40-51 | Agrees with the proof. |
| 55-60 | Not the required wording. The sentence on experiments says more than the page supports (T1). |
| 62-70 | Checked by section 4. Marked as not in Lean. |
| 72-75 | Correct. |
| 79-84 | Correct for the arithmetic mean. A reader can think that each linear merge is cheaper; this is false for weights proportional to the counts (T3). |
| 86-89 | Correct. It does not say "typical data", and "rank one only" can be clearer (T4). |
| 93-102 | Correct. arXiv 2610.33712 is about projections on a manifold, and one more related source is missing (T5). No product name, no review site, no "first" or "new". |

## 7. Prior art

* Supremum for the projected merge: NOT FOUND. Upper bound: FOLLOWS EASILY. Objection to the printed rate: PARTLY KNOWN.
* The public machine review (dated 5 August 2026) opened for me. It questions the direction of the noise condition and the factor `1/K`. The docstring reports this correctly.
* arXiv 2610.33712, Theorem 10 (Section 4): record-level guarantee without dependence on the number of participating clients. Proposition 9: the aggregation is post-processing. No lower bound for a projected merge.
* arXiv 2505.12805v2, Corollary 3.1: server-side SVD as post-processing; the noise condition does not contain the number of clients; no lower bound seen.
* arXiv 2605.19813 and 2601.13001 (seen only as search results): general lower bounds for private federated learning, and leakage of nonlinear aggregation in consensus. No sign of this statement.

## 8. The file against the brief

All targets are complete: 1(a), 1(b) for all positive weights, 2 and 3. The brief asked for exactly the wording in line 56. The audit task asks for "the statement as printed fails for these parameters and this reading". T1 uses the second form.

## 9. Exact replacements

Each old text occurs exactly once. A copy with all five replacements compiles with no output.

### T1 (moderate): wording of the statement about the source; reading and parameters in one place; the settings that the source does not print

Old text:
```text
For Theorem 1, equation (18),
**the rate as printed, read with one constant that does not depend on the number of hospitals, fails for this merge rule**.
The source prints no constant, no adjacency and no noise normalisation. Here the noise is on
the clipped sum and the final factors are observed. One changed record has replacement
sensitivity one. There is one full-batch step with `q_D = q_K = m = T = 1`. This example uses
different training parameters from the reported experiments.
```
New text:
```text
For Theorem 1, equation (18), of version v1
**the statement as printed fails for these parameters and this reading**.
The parameters are `q_D = q_K = m = T = 1` (one full-batch step), any `ε > 0` and `0 < δ < 1`,
weights `1/K` and every sufficiently large `K`. The reading is ours: the symbol `O` stands for one
constant that does not depend on `K`, the noise is on the clipped sum, the final factors are
observed, and one record is replaced with sensitivity one.
The source prints no constant, no definition of adjacency and no noise normalisation. Its
introduction speaks of record-level protection. Its clipping norm is one, so the gradients of
norm at most `1/2` below are permitted. The source evaluates `ε = 3` and `ε = 6` with
`δ = 10⁻⁵`. It does not print `K`, `m`, `q_D` or `q_K` for its experiments, and no reported
model is tested here.
```

### T2 (minor): the patient model and the clipping norm

Old text:
```text
| Adjacency | `SumAdj k c d` bounds the Euclidean distance at hospital `i` by the natural count `k i`. |
```
New text:
```text
| Adjacency | `SumAdj k c d` bounds the Euclidean distance at hospital `i` by the natural count `k i`. This models `k i` replaced records with vectors of norm at most `1/2`, or `k i` added or removed records of norm at most one. For replacement at norm one use `2 * k i`. |
```

### T3 (moderate): the comparison holds for equal weights only

Old text:
```text
profile supremum for projection. This comparison gives no utility ranking.
```
New text:
```text
profile supremum for projection. This comparison is for equal weights. A weighted mean with
public weights `w i > 0` has the parameter `(∑ i, w i * k i)/(σ √(∑ i, (w i)²))`. It is at most
`√S/σ`, with equality when the weights are proportional to the counts. The comparison gives no
utility ranking.
```

### T4 (minor): limits

Old text:
```text
construction with several hospitals the sums become strongly unequal. There is no claim
about attainment, any fixed size, higher ranks or the privacy cost of a trained model.
```
New text:
```text
construction with several hospitals the sums become strongly unequal. The value is a worst case
over inputs, so it says nothing about typical data. Only rank one with two outputs is proved.
There is no claim about attainment, any fixed size, higher ranks or the privacy cost of a
trained model.
```

### T5 (minor): prior art

Old text:
```text
  The projection-based aggregation in arXiv 2610.33712, Section 4, also has a record guarantee
  independent of the client count.
```
New text:
```text
  In arXiv 2610.33712, Section 4, Theorem 10 gives a record guarantee for aggregation with
  projections on a manifold. It does not depend on the number of participating clients.
  In arXiv 2505.12805v2, Corollary 3.1 treats a server-side SVD of private adapters as
  post-processing, with a noise condition that does not contain the number of clients.
  Neither has a lower bound for the projected merge.
```

## 10. Not checked

* The non-attainment argument of the referee report, and ranks above one.
* The reading with noise after the division by the batch size.
* The web pages were read through a page tool that gives summaries, not word by word. PDF-only sources were not read.
* The privacy proofs in the library files that this file imports.
