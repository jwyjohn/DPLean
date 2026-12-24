# codex review (lean audit d1: truncated Laplace noise, bucketized exponential mechanism, composition for one secret), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Finding |
|---|---|---|
| T1. Lean definitions | OK | The density, clipping, independent noise and nearest-word projection match the stated reading of arXiv v1. |
| T1. Eight experimental settings | OK | The paper specifies the eight budgets, the dimensions and \(\delta=4^{-d}\). |
| T1. Counterexamples | OK | Both observations give genuine counterexamples. The released-word construction permits every measurable tie rule. |
| T1. Exact loss and worst displacement | OK | The extrema are attained. The vocabulary quantifier is appropriate. |
| T1. Dimension one | PROBLEM | The opening statement omits the strict endpoint restriction. |
| T1. Calibration | PROBLEM | The prose omits hypotheses. The corrected width can also be smaller than the printed width. |
| T1. Numerical results | OK | All ten loss values and all four width pairs reproduce. |
| T1. Published scope and prior art | PROBLEM | The padding and projection claims need qualifications. The proceedings theorem remains unchecked. |
| T2. Sampling probabilities | OK | Both arXiv versions prescribe sampling over occupied buckets. Appendix C uses a different normalization. |
| T2. Default counterexample | OK | The artificial embedding table works under both sensitivity readings. |
| T2. Modelling choices | PROBLEM | The table omits several conventions. The description of the complete mechanism is too broad. |
| T2. General repairs | OK | The sufficient bounds follow from the stated hypotheses. |
| T2. Arbitrary positive sensitivity | OK | The theorem is genuine. Its prior-art verdict is **FOLLOWS EASILY** from the counterexample calculation. |
| T2. Optimal \(\log(N/2)\) | OK | The constant is optimal in the stated class. Its prior-art verdict is **FOLLOWS EASILY** from the count bound and the example family. |
| T2. Numerical results | OK | Both reported numerical pairs reproduce. The strict inequalities hold. |
| S1. Guessing game | OK | This is a faithful finite interpretation of Appendix C.1. Definition 3.1 needs the interpretation stated in the file. |
| S1. Additive counterexamples | OK | The examples satisfy the component guarantees. The joint attacks attain the reported values. |
| S1. General composition | PROBLEM | The prose assigns the reciprocal-cap formula to the general adaptive theorem. |
| S1. Exact optima | OK | The sets contain the intended mechanisms, priors and attacks. The maxima are attained. |
| S1. Simplified additive criterion | PROBLEM | The prose permits an incorrect reading involving the capped product. |
| S1. Earlier work | PROBLEM | Earlier exact adaptive composition results exist. The broad **NOT FOUND** verdict for the real-budget optimum is unsafe. |
| S1. Pipeline scope | OK | The file correctly distinguishes Theorem 3 from the argument used for the pipeline. |
| Lean verification | OK | All three files elaborate. All 132 checked declarations use only the three standard Lean axioms. |

## 1. Verification of the Lean files

I checked copies of the three files with `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false`. I ran one Lean process at a time. I compared each original against the corresponding portion of its checked copy after verification. All three comparisons succeeded.

| File | `#print axioms` checks | Result |
|---|---:|---|
| `TruncatedLaplaceVector.lean` | 36 | `propext`, `Classical.choice`, `Quot.sound` |
| `BucketExponential.lean` | 59 | `propext`, `Classical.choice`, `Quot.sound` |
| `SecretComposition.lean` | 37 | `propext`, `Classical.choice`, `Quot.sound` |

The checks include every main theorem discussed below. They include the counterexamples, the calibration theorems, the exact maxima and the optimality results.

I found no `sorryAx`, additional axioms, admitted proofs or native evaluation axioms.

I also checked three independent statements in Lean.

* The printed scalar law at the dimension-one endpoint has mass zero under Lean's totalized logarithm.
* `bucketProb` can return a positive value for an unoccupied label.
* The simplified additive criterion has a counterexample under the ambiguous reading of its prose.

All three checks succeeded.

The project files remained unchanged. All audit files are under `scratch/night10/codex_l10_d1/`.

## 2. T1. `DPLean/Noise/TruncatedLaplaceVector.lean`

### 2.1. Comparison with the published statement

**Lines 8 to 38, 206 to 217, 436 to 443, 606 to 630 and 740 to 746.**

I checked [arXiv 2410.08027v1](https://arxiv.org/html/2410.08027v1), including Definition 2, Section 4, Algorithm 1, Theorems 1 to 4, Section 6.1 and Appendix B. The [submission history](https://arxiv.org/abs/2410.08027) lists one version.

| Lean definition | Paper | Verdict |
|---|---|---|
| `truncLapPrintedRate` | Theorem 3, \(\alpha=\epsilon/(2C\sqrt d)\) | OK |
| `truncLapPrintedWidth` | Theorem 3, \(A=-\alpha^{-1}\log(1-\epsilon/(2\delta^{1/d}\sqrt d))\) | OK |
| `truncLapPrintedNorm` | Theorem 3, \(B=2C/\delta^{1/d}\) | OK |
| `truncLap` | Equation (3), symmetric truncated exponential density | OK |
| `truncLapVec` | Independent coordinate draws | OK |
| `truncLapMech` | Equation (1) followed by addition of noise | OK |
| `IsNearestWord` | Equation (2), Euclidean distance to original embeddings | OK |

The clipping implementation in `DPLean/Core/Sensitivity.lean`, lines 78 to 82, is the expression in Equation (1). It also gives the natural value zero for a zero embedding.

Theorem 3 prints a repeated noise subscript. Section 4 explicitly specifies independent, identically distributed coordinates. The file chooses that reading and states it immediately. This is appropriate.

Definition 2 compares every pair of words. Restriction to unequal words loses nothing for ordinary nonnegative privacy parameters.

The observer in Theorem 3 sees the vector. Algorithm 1 returns a string. A string containing one word gives the projected-word observation formalized here.

**Experimental settings.** Section 6.1 explicitly specifies 300-dimensional embeddings, a vocabulary of 10000 words, \(\delta=1/4^d\), and the eight budgets in `truncLapSettings`, lines 1072 to 1073.

It specifies the dummy-dimension trick at \(\epsilon=10\) and \(20\), with dimensions 500 and 1700 respectively. These are the only two padding cases identified in that experimental description.

The padding values and the complete implementation of the padding operation are unspecified.

**Proceedings.** I read the [ACL Anthology entry](https://aclanthology.org/2024.emnlp-main.231/). It confirms EMNLP 2024, November 2024, pages 3980 to 3993. Its abstract describes the high-dimensional extension and the variance comparison.

The entry supplies the mathematical text through a PDF link. I found no publisher HTML containing Theorem 3, Algorithm 1 or Appendix B. I could not establish identity between the proceedings formulas and arXiv v1.

The restriction to arXiv v1 in lines 17 to 21 and 133 is justified.

### 2.2. The counterexamples

**Lines 52 to 65, 807 to 856, 919 to 1111 and 1658 to 1779.**

The vector theorem uses clipped centers \(Ce_1\) and \(-Ce_1\). An event beyond the second support has probability zero under the second input. Its probability under the first input exceeds the stated lower bound.

This proves failure at every finite comparison level \(\epsilon'\), provided

\[
0\leq\delta'<\min\left\{\frac12,\delta^{1/d}-\frac{\epsilon}{2\sqrt d}\right\}.
\]

The comparison-level quantifier is genuine. Increasing \(\epsilon'\) cannot compensate for a positive probability against zero.

The released-word version puts a third projection site at

\[
(2A-3C)e_1.
\]

Its boundary with \(Ce_1\) is at \((A-C)e_1\). This is the upper support boundary for the input centered at \(-Ce_1\). The construction therefore preserves the distinguishing event, apart from a null boundary.

**The external projection site is permitted.** Equation (1) clips the input. Equation (2) uses the original embedding table for projection. The paper imposes no global norm bound on that table.

For \(\delta=4^{-d}\), the printed width satisfies \(A>4C\). Consequently the third site has norm greater than \(5C\). The line construction uses such a site at all eight budgets.

Lines 130 and 147 disclose this choice. The opening paragraph gives insufficient prominence to it for a public account.

The `Fin 10000` construction is genuine. Lines 1020 to 1041 place the other 9999 sites at distinct positions in \([-C,C]\). The theorem proves injectivity and existence of a measurable projection. It then quantifies over every measurable nearest-word rule.

There is no vacuity from an empty class of projections.

The three-word construction inside the clipping ball is a different theorem. Its additional hypothesis, line 1659, is

\[
e^\epsilon\left(1+\frac{\epsilon}{2\sqrt d}\right)<2-4\cdot4^{-d}.
\]

The concrete theorems discharge it for dimension four and the four experimental budgets through \(0.5\).

The report's construction using only unit vectors at all eight settings remains a separate mathematical result. See `reviews/codex_scan9_text_check.md`, lines 620 to 778.

**Replacement for lines 12 to 15**

> The embeddings are artificial. For all eight settings, the inequality as printed fails for the noisy vector and for the released word. The released-word construction uses one original projection site outside the clipping ball, as permitted by Equation (2). For the four budgets through 0.5, a separate Lean construction uses three sites inside the clipping ball.

**Replacement for lines 52 to 55**

> The vector counterexample excludes every comparison level \(\epsilon'\) and every nonnegative \(\delta'\) below the displayed threshold. The projected-word counterexample uses original sites \(Ce_1,-Ce_1,(2A-3C)e_1\), with every additional site on the same line at coordinate at most \(C\).

### 2.3. Exact loss of a displacement

**Lines 44 to 48, 214 to 217, 532 to 597.**

`truncLapVec_event` identifies a measurable distinguishing event.

`hockeyStick_truncLapVec` proves the exact divergence under

\[
\alpha>0,\qquad A>0,\qquad \alpha\|s\|_1\leq\epsilon.
\]

The loss is

\[
1-\prod_i(1-T_A(|s_i|)).
\]

The scalar tail has three branches. They cover displacements through \(A\), between \(A\) and \(2A\), and beyond \(2A\). This matters for the minimum-width proof.

The likelihood-ratio hypothesis carries real content. Without it, the common support can also contribute positive hockey-stick divergence.

`truncLapVec_isLeast` minimizes over all nonnegative real \(\delta\) satisfying symmetric indistinguishability for the fixed pair of normalized vector laws.

The set is nonempty. The displayed loss belongs to it. The exceptional event proves necessity in both directions. The result includes the coincident-center case, with minimum zero.

The prose describes this theorem correctly.

### 2.4. Worst displacement and the vocabulary quantifier

**Lines 69 to 78, 1190 to 1193, 1281 to 1351 and 1400 to 1405.**

The precise concavity condition is

\[
R\leq A,\qquad
e^{\alpha R}\leq(2e^{\alpha A}-1)(1-\alpha R).
\]

There are also positivity and nonempty-coordinate hypotheses.

For vector privacy over clipped embeddings, \(R=2C\). The theorem further requires

\[
2\alpha C\sqrt m\leq\epsilon.
\]

The report gives the equivalent condition in Section 1.7.

`truncLap_true_delta` uses the intended set. Its mechanism parameters include the fixed printed value \(4^{-d}\). The variable minimized by `IsLeast` is the admissible privacy slack for that fixed mechanism.

The quantifiers cover:

* Every vocabulary type `W : Type`.
* Every embedding function on that vocabulary.
* Every embedding table with raw coordinates zero outside the fixed nonempty set \(S\).
* Every pair of different input words.
* Every measurable event of the noisy vector.

Here \(m=|S|\). The mechanism still adds noise in all \(d\) coordinates.

The quantifier includes infinite and empty vocabularies. This causes no difficulty. The upper bound is pairwise. The lower bound uses `Bool`, with two distinct antipodal embeddings.

The `Type` restriction causes no loss for this result. The two-word witness already establishes the same minimum over finite public vocabularies.

The statement concerns the vector observer. The nearest-word projection does not occur in this `IsLeast` set.

**Padding qualification.** Fixed nonzero raw dummy coordinates can acquire different values after clipping. This happens when two input embeddings have different clipping factors. The formal condition of zero raw coordinates avoids this issue.

**Replacement for lines 69 to 73**

> Fix a nonempty set \(S\) of \(m\) informative coordinates. Assume that every original embedding is zero outside \(S\). For \(R\leq A\) and \(e^{\alpha R}\leq(2e^{\alpha A}-1)(1-\alpha R)\), an equal-magnitude displacement on \(S\) maximizes the exceptional mass over the Euclidean ball of radius \(R\). For clipped embeddings, take \(R=2C\) and assume \(2\alpha C\sqrt m\leq\epsilon\). With the printed parameters, \(\delta=4^{-d}\) and \(0<2\epsilon<\sqrt d\), these conditions hold automatically.

**Replacement for lines 77 to 78 and 150 to 156**

> The full-dimensional result permits displacements in all coordinates. The padded result assumes 300 informative coordinates and zero padding. Zero padding is preserved by clipping. The paper specifies the padded dimensions at budgets 10 and 20 but leaves the padding values unspecified.

### 2.5. Independent numerical reconstruction

**Lines 75 to 105 and 1486 to 1491.**

I recomputed the probabilities directly from the normalized scalar tail. I used 1120-digit decimal arithmetic for the calibration calculation to retain the difference \(1-(1-\delta)^{1/m}\).

The column headed “Analytic lower bound” evaluates `truncLapWorst_ge`. The next column evaluates the exact formula. Both are numerical evaluations.

| \(d\) | \(m\) | \(\epsilon\) | Lean strict bound | Analytic lower bound | Exact loss, numerical |
|---:|---:|---:|---:|---:|---:|
| 300 | 300 | 0.05 | 0.986 | 0.9865008292 | 0.9869201181 |
| 300 | 300 | 0.1 | 0.986 | 0.9861590961 | 0.9865889570 |
| 300 | 300 | 0.2 | 0.985 | 0.9854494578 | 0.9859011802 |
| 300 | 300 | 0.5 | 0.983 | 0.9830946818 | 0.9836180610 |
| 300 | 300 | 1 | 0.978 | 0.9782931417 | 0.9789585353 |
| 300 | 300 | 5 | 0.839 | 0.8396068065 | 0.8429455581 |
| 500 | 500 | 10 | 0.445 | 0.4457669117 | 0.4492458822 |
| 1700 | 1700 | 20 | 0.264 | 0.2649112686 | 0.2662667626 |
| 500 | 300 | 10 | 0.366 | 0.3669106241 | 0.3708932321 |
| 1700 | 300 | 20 | 0.121 | 0.1212780589 | 0.1229075034 |

All ten rounded entries in the docstring are correct. The common strict bounds \(0.264\) and \(0.121\) are Lean theorems.

The printed values of \(\delta\) are approximately \(2.40992\cdot10^{-181}\), \(9.33264\cdot10^{-302}\) and \(3.14786\cdot10^{-1024}\), respectively.

The dimension-four calculation also checks.

\[
\alpha=\frac18,\quad A=8\log2,\quad B=8,\quad
\delta=\frac1{256}.
\]

The exceptional mass along the chosen coordinate is numerically \(0.1420127083\), exceeding the certified \(1/8\).

For \(C=1\) and \(m=d\), the widths reproduce as follows.

| \(d\) | \(\epsilon\) | Printed width, numerical | Corrected width, numerical |
|---:|---:|---:|---:|
| 300 | 0.05 | 4.0115916 | 285580.199206 |
| 300 | 5 | 5.9666483 | 2887.764785 |
| 500 | 10 | 10.0549467 | 3107.090849 |
| 1700 | 20 | 14.4775400 | 9726.442813 |

**Numerical labelling.** Lines 80 to 93 correctly distinguish Lean bounds from numerical evaluations. Line 104 explicitly labels the corrected widths. The four rounded printed widths in line 105 lack an equally explicit label.

**Replacement for lines 104 to 105**

> Numerical evaluations for \(C=1\), \(m=d\) and \(\delta=4^{-d}\) give the following pairs of printed and corrected half-widths. At \((d,\epsilon)=(300,0.05),(300,5),(500,10),(1700,20)\), the pairs are approximately \((4.01,285580),(5.97,2887.8),(10.05,3107.1),(14.48,9726.4)\).

### 2.6. Dimension one and corrected calibration

**Lines 14 to 15, 97 to 102, 154 to 156, 1817 to 1819 and 1881 to 2004.**

The dimension-one theorem is correct throughout the finite-parameter range

\[
C>0,\quad\delta>0,\quad0<\epsilon<2\delta.
\]

The printed condition includes equality.

At equality the logarithm has argument zero. The printed formula has no finite real width. The limiting distribution is ordinary Laplace, which satisfies pure \(\epsilon\)-DP.

Lean assigns `Real.log 0 = 0`. I proved independently that this makes `truncLapPrintedWidth C (2 * δ) δ 1 = 0`. I also proved that `truncLap α 0 B` has total mass zero.

Consequently, extending the formal DP inequality to that parameter by direct evaluation would give a meaningless privacy result about a zero measure.

The file avoids that problem through its strict hypothesis. The opening sentence must preserve it.

**Replacement for lines 14 to 15 and 163**

> In dimension one the printed guarantee holds whenever \(0<\epsilon<2\delta\). At equality the printed width is undefined. The limiting ordinary Laplace law satisfies pure \(\epsilon\)-DP. The finite-width theorem in this file excludes that endpoint.

**The least-width theorem.** The set in `truncLapCorrectedWidth_isLeast` contains every positive half-width of the normalized product distribution at the prescribed fixed rate. It quantifies over all the intended vocabularies and all vector observations.

The competing widths need no concavity hypothesis. The condition is imposed on the proposed optimum. This is a genuine minimum among all positive competing widths.

Its hypotheses include

\[
0<\delta<1,\quad
A_*\geq2C,\quad
2\alpha C\sqrt m\leq\epsilon,
\]

and the concavity condition at \(A_*\).

The specialized theorem discharges these requirements using \(2\epsilon\leq\sqrt d\) and \(6\sqrt m\,\delta\leq1\).

The word “wider” in line 14 is too strong. For example, take \(d=m=C=1\) and \(\epsilon=\delta=0.1\). The sufficient conditions hold. The printed half-width is approximately \(13.86294\). The corrected minimum is approximately \(8.45109\).

**Replacement for lines 14 to 15 and 98 to 102**

> At a fixed positive rate \(\alpha\), use the displayed half-width \(A_*\) with its own normalizer. Assume \(0<\delta<1\), \(A_*\geq2C\), \(2\alpha C\sqrt m\leq\epsilon\), and the concavity condition at \(A_*\). Then \(A_*\) is the least positive half-width that gives the required vector guarantee for all admissible vocabularies. With the printed rate, \(2\epsilon\leq\sqrt d\) and \(6\sqrt m\,\delta\leq1\) suffice.

### 2.7. Proof description and limits

**Lines 113 to 120.** The diagnosis of Appendix B is correct. The exceptional region is a union of coordinate exit events. For an axial shift its volume is \(2C(2A)^{d-1}\), assuming \(2C<2A\).

The phrase about counting points for which all coordinates leave is slightly imprecise. The product gives an upper bound on that intersection's volume.

**Replacement for lines 113 to 116**

> Appendix B bounds the support difference by \((2C)^d\). Multiplying the coordinate exit lengths controls simultaneous exits. The support difference also contains points leaving through a single coordinate. For an axial displacement of length \(2C<2A\), its volume is \(2C(2A)^{d-1}\).

**Lines 36 to 38.** The projection-existence theorem uses `Fin n` with `NeZero n`.

**Replacement**

> For every nonempty finite vocabulary, a measurable nearest-word rule exists. The counterexamples hold for every measurable nearest-word rule, including every measurable treatment of ties.

**Lines 158 to 168.** The statements about ordinary Laplace, Gaussian noise, the common-support argument and post-processing agree with the report.

The variance statement needs the reference point specified. The report explicitly calculates variance around the clipped center.

**Replacement for line 164**

> For finite support and \(\delta\leq e^{-d}\), the comparison of noise variances around the clipped center remains valid.

**Lines 176 to 178.** The report's projection equality uses \(A>2C\), the common-support likelihood condition and arbitrary additional projection sites. See the report, lines 780 to 814.

**Replacement**

> The report also gives unit-norm examples for all eight settings. For \(A>2C\) and \(\alpha\|s\|_1\leq\epsilon\), it realizes the exact vector loss after projection by allowing additional unrestricted public sites. These constructions are outside this Lean file.

The numerical warning in lines 179 to 180 checks. I reproduced the report's example with \(d=3\), \(\delta^{1/d}=0.9\), \(\epsilon=C=1\). The diagonal gives approximately \(0.8037682015\). The alternative displacement gives \(0.8074809981\).

### 2.8. Earlier work

**Lines 183 to 194.**

The scalar formula agrees with [Privacy and Utility Tradeoff in Approximate Differential Privacy](https://arxiv.org/html/1810.00877). The original submission and revision dates in the docstring are correct.

I also checked the HTML of [arXiv 2403.01435v1](https://arxiv.org/html/2403.01435v1). Its adjacency condition explicitly requires a parameter difference with zero-norm count one. Its independent truncated noise therefore has a different displacement class.

The discrete antecedent is [arXiv 2106.07094v1](https://arxiv.org/html/2106.07094v1). Its 13 June 2021 date is correct. Appendix B of the audited paper explicitly credits that work.

| Result | Prior-art verdict |
|---|---|
| Scalar truncated Laplace calibration | KNOWN |
| Exact exceptional mass for a fixed vector displacement | FOLLOWS EASILY |
| Validity in dimension one | FOLLOWS EASILY |
| Counterexample to Theorem 3 at the eight settings | NOT FOUND |
| Diagonal optimality under the stated concavity condition | NOT FOUND |
| Least half-width under the stated vector hypotheses | NOT FOUND |
| Released-word constructions | NOT FOUND |

The renewed search on 24 December 2026 did not reveal an earlier public treatment of the specific counterexamples or the diagonal criterion.

**Replacement for lines 190 to 194**

> The scalar calculation is known from arXiv 1810.00877v2. The fixed-displacement product formula and the dimension-one guarantee follow easily from the scalar argument. Earlier independent vector noise appears in arXiv 2403.01435v1 under single-coordinate adjacency. The discrete mechanism in arXiv 2106.07094v1 motivated the proof in Appendix B. We did not find an earlier public counterexample to Theorem 3, the stated diagonal criterion, or the resulting sharp vector calibration.

## 3. T2. `DPLean/Selection/BucketExponential.lean`

### 3.1. Comparison with both arXiv versions

**Lines 6 to 38, 176 to 197, 277 to 287 and 451 to 505.**

I checked [arXiv 2505.05922v2](https://arxiv.org/html/2505.05922v2) and [v1](https://arxiv.org/html/2505.05922v1). The [version history](https://arxiv.org/abs/2505.05922) gives 9 May and 15 May 2025.

The two versions have the same relevant mathematical content.

| Paper passage | Lean treatment | Verdict |
|---|---|---|
| Definition 3.1 and Appendix C | Any two distinct input tokens | OK |
| Equations (3) to (6) | `capeUtility`, `normDist` | OK for the example |
| Equation (7) | `L` is supplied after clipping | Scope qualification |
| Equation (8) | Ordinary exponential weights | OK |
| Equations (9) and (10) | Motivation concerning vocabulary size | Outside the formal result |
| Algorithm 1 | `IsEqualWidth`, `widthBucket`, `occupied` | OK under stated conventions |
| Equation (11) | `bucketMean`, `bucketProb`, `bucketMech` | OK |
| Algorithm 2 | Replacement token sampled from the selected bucket | OK for one sensitive position |
| Theorem 4.1 | `printedEps` | OK under the global size-ratio reading |
| Equation (12) | Sentence cosine similarity | Outside the formal result |

I could find no numbered Equation (13) in either HTML version. Equation (12) is the last numbered equation. Appendix C contains unnumbered probability-ratio calculations.

**The normalization question has a definite answer.**

Algorithm 1 skips empty buckets. The surrounding description explicitly confirms this behavior. Algorithm 2 samples a bucket using the exponential mechanism and then a uniformly distributed member.

Equation (11) gives a proportional token probability. Summing it over the tokens of one bucket cancels the bucket-size divisor. Therefore the normalization is

\[
Z_x=\sum_{b\in\mathcal B_x}
\exp\left(\frac{\epsilon}{2\Delta}\mu_x(b)\right),
\]

where \(\mathcal B_x\) contains the occupied buckets.

This is exactly the sum used by `bucketMech`, lines 185 to 191.

Appendix C instead sums representative weights over vocabulary tokens. Its denominator equals

\[
\sum_{b\in\mathcal B_x}|b|
\exp\left(\frac{\epsilon}{2\Delta}\mu_x(b)\right).
\]

The proof later also switches from representative scores to individual utilities.

The first probability-ratio equality in that proof fails for the specified sampler.

Equation (2) displays linear proportionality. Equations (8) and (11), the description and Appendix C support exponential weights. The file selects the appropriate reading.

### 3.2. Sensitivity and modelling choices

**Lines 24 to 38 and 116 to 144.**

The sensitivity description following Equation (11) does not define the neighboring-bucket relation fully.

Reading A is a common upper bound on each row's utility range.

Reading B is a common upper bound on the change in representative score for each fixed output.

Both are reasonable. The file preserves this distinction.

`rangeSens` and `scoreSens` maximize over the complete finite table. The general repair theorems often require only the relevant adjacent comparisons. The complete-mechanism repair theorems use the stronger global hypotheses.

`sizeRatio` takes the largest ratio of occupied bucket sizes over all inputs and outputs. This is a conservative interpretation of the comparison used in Appendix C.

The paper's theorem does not specify the scope of that maximum as precisely as the Lean definition. The example attains \(V-1\) within a single row. A smaller interpretation would also fail.

Several conventions need explicit documentation.

1. Equation (7) supplies a clipping operation. The Lean mechanism receives its result as an argument.
2. Constant logits equal to one require a clipping threshold that admits one.
3. Sorting must preserve token identities.
4. An internal boundary permits either adjacent interval in `IsEqualWidth`.
5. The predicate permits different treatments of tied boundary scores.
6. `widthBucket` chooses the upper interval at an internal boundary and closes the final interval.
7. The constant-row convention is explicit in `widthBucket`. The general predicate permits more label assignments.
8. Zero distance range gives zero through Lean's division convention.
9. Fractional real powers require an appropriate domain for ordinary real-valued interpretation. The counterexample uses positive logits.
10. Section 4.2 preserves designated nonsensitive tokens. The two compared inputs must both undergo the sensitive-token sampler.

The example satisfies the required nondegeneracy conditions. None of these omissions invalidates its counterexample.

**Replacement for lines 21 to 32**

> We analyze one sensitive position with its context fixed across the two inputs. Both input tokens undergo the randomized replacement step. The full vocabulary supplies the candidates. The observer sees the replacement token. The function `capeRelease` takes a public embedding table and an already clipped logit vector as inputs. The counterexample uses positive logits equal to one and a clipping threshold admitting that value.

**Replacement for lines 34 to 38**

> The sensitivity expression following Equation (11) leaves the neighboring-bucket relation unspecified. We consider two readings with a common positive public \(\Delta\). Reading A bounds each row's utility range. Reading B bounds the representative-score change of each fixed output token across neighboring inputs.

**Replacement for lines 127 to 135**

> Sorting preserves token identities. Empty buckets are skipped. The equal-width predicate permits either adjacent interval at an internal boundary. The concrete rule uses half-open intervals, closes the final interval and assigns a constant row to label zero. Lean assigns normalized distance zero when the distance range vanishes. The counterexample has positive distance range in every row. We use the largest occupied-bucket size ratio over all inputs.

### 3.3. A helper definition with a domain restriction

**Lines 182 to 191.**

The documentation of `bucketProb` calls it the probability of selecting bucket \(c\). That interpretation requires \(c\in\texttt{occupied}\ b\).

For an unoccupied label, `bucketMean` evaluates to zero. Its exponentiated weight is one.

I checked the following concrete case in Lean. A vocabulary contains one token, with utility zero and label zero. Label one is unoccupied. Nevertheless, `bucketProb 1 u b 1 = 1`.

The full sampler is correct. It sums only over occupied labels. All uses in the privacy theorems respect this restriction.

**Replacement for line 184**

> For an occupied label \(c\), this is the probability that the exponential mechanism selects bucket \(c\). The sampler evaluates this expression only on occupied labels.

### 3.4. The default counterexample

**Lines 42 to 67, 757 to 766, 892 to 898, 988 to 1059 and 1437 to 1490.**

The embedding construction is realizable in the Euclidean plane.

For

\[
P(a)=\left(\frac{a^2}{2},
\sqrt{a^2-\frac{a^4}{4}}\right),
\]

direct calculation gives

\[
\|P(a)\|=a,\qquad \|P(a)-(1,0)\|=1.
\]

The input row of token 1 has two occupied buckets. The input row of token 0 has \(N\) occupied buckets when \(2\leq N\leq V\).

All intermediate levels lie strictly within their intervals. The counterexample therefore survives every allowed boundary convention.

At the default vocabulary size, the group with indices 50 through 30521 contains exactly **30472 tokens with the same embedding**. The lowest bucket in row zero also contains token 1. Its size is 30473.

The largest size ratio is 30521.

Both exact sensitivities equal

\[
1-e^{-1}\approx0.6321205588.
\]

The docstring identifies the artificial nature of the example at lines 11 and 140. The precise multiplicity would make the practical qualification clearer.

The paper's Section 5 gives the default weights and bucket count. Appendix A supplies the BERT and GPT-2 vocabulary sizes. The primary budget grid contains \(1,2,3,6,10,14,20\). The ablation includes 200 buckets.

Thus \(\epsilon=1\) is a reported budget. The examples at \(4,5,7\) are additional mathematical settings within the broader experimental range. The example at zero is a mathematical extension beyond the positive-budget assumption of Algorithm 2.

**Replacement for lines 8 to 14**

> Under the occupied-bucket sampler of Algorithms 1 and 2 and Equation (11), the inequality as printed fails for \(V=30522\), \(N_b=50\), \(\epsilon=1\), \(\lambda_L=1/2\) and \(\lambda_D=1\). These are the BERT vocabulary size, default bucket and utility settings, and one experimental budget. The planar embedding table is artificial. Exactly 30472 tokens share one embedding. All clipped logits equal one. Both sensitivity readings give the same violation.

**Replacement for lines 42 to 48**

> Assume \(2\leq N\leq V\), \(\lambda_D>0\), and clipped logits equal to one. The following probability formulas use \(\Delta=1-e^{-\lambda_D}\). They hold for every real \(\lambda_L\) and every boundary convention satisfying `IsEqualWidth`.

**Replacement for lines 59 to 65 and 105 to 107**

> For 50 buckets, the example covers the tabulated budgets 1, 2 and 3, and also every positive budget through 5. For 200 buckets, the example covers every positive budget through 7. The mathematical inequalities extend to zero. The eight-token example is a small mathematical illustration.

### 3.5. Recomputed numerical values

**Lines 47 to 67, 1175 to 1195 and 1478 to 1483.**

Writing \(E=e^{\epsilon/2}\), the log probability ratio is

\[
\log(V-N+1)+\frac{\epsilon}{2}
+\log S-\log(1+E).
\]

I evaluated the complete sum \(S\) directly.

| \(V\) | \(N\) | \(\epsilon\) | Printed bound, numerical | Witnessed loss, numerical | Excess, numerical |
|---:|---:|---:|---:|---:|---:|
| 8 | 5 | 0.5 | 2.445910 | 2.563147 | 0.117236 |
| 30522 | 50 | 1 | 11.326170 | 14.027683 | 2.701513 |
| 30522 | 50 | 2 | 12.326170 | 14.474242 | 2.148071 |
| 30522 | 50 | 3 | 13.326170 | 14.891676 | 1.565506 |
| 30522 | 50 | 4 | 14.326170 | 15.290434 | 0.964264 |
| 30522 | 50 | 5 | 15.326170 | 15.679989 | 0.353819 |
| 30522 | 50 | 6 | 16.326170 | 16.067450 | −0.258720 |
| 50257 | 50 | 1 | 11.824885 | 14.527016 | 2.702131 |
| 50257 | 50 | 5 | 15.824885 | 16.179323 | 0.354437 |
| 30522 | 200 | 6 | 16.326170 | 17.427042 | 1.100871 |
| 30522 | 200 | 7 | 17.326170 | 17.813359 | 0.487189 |

The two rounded pairs in the docstring are correct. Both are labelled numerical.

The strict bounds \(11.4\), \(14\) and \(5/2\) are formal results.

At \(V=1000,N=50,\epsilon=1\), the excess is approximately \(2.65384609\). At \(\epsilon=5\), it is approximately \(0.30615230\).

The four-token equal-count construction, lines 1566 to 1595, also checks.

* Every row occupies three intervals.
* The largest same-output change is exactly \(0.01\).
* The largest size ratio is two.
* The numerical log ratio is \(7.10227750\).
* The printed bound is \(6+\log2\approx6.69314718\).

The Lean statement proves that \(0.01\) is a sufficient same-output sensitivity. Inspection of the table establishes equality.

The example uses \(\lambda_D=\log(100/99)\approx0.01005034\) in the report's Euclidean realization. This is far from the default value one.

I independently reproduced the report's larger equal-count example. The numerical loss is \(16.73526781\) against \(16.32613749\).

I also reproduced the separate default-weight example in report Section 2.12. At sensitivity \(0.4\), its numerical loss is \(17.12032251\) against \(16.32594087\). The docstring correctly excludes that construction from the formalized results.

### 3.6. Repair theorems

**Lines 71 to 85, 339 to 440, 595 to 736 and 1504 to 1520.**

The repaired theorems have the advertised mathematical content.

| Theorem | Actual sufficient hypothesis | Additional term |
|---|---|---:|
| `capeMech_dp_of_score` | Representative-score sensitivity and at most \(N\) occupied buckets | \(\log N\) |
| `capeMech_dp_equalWidth_raw` | Raw sensitivity \(\Delta_u>0\), range \(H\geq0\), sampling sensitivity \(\Delta_u+2H/N\) | \(\log N\) |
| `capeMech_dp_of_range` | Representative-score range at most \(\Delta\), counts in \([M_0,M_1]\), \(M_0>0\) | \(\log(M_1/M_0)\) |
| `capeMech_dp_of_equal_counts` | Equal positive occupied counts and representative-score range bound | \(0\) |
| `capeMech_dp_equalWidth_range` | Raw row range at most \(\Delta\) | \(\log N\) |
| `capeMech_dp_log_half` | Nonconstant rows, equal-width intervals, raw range bound, \(N\geq2\) | \(\log(N/2)\) |
| `capeMech_dp_printed_of_large` | Equal-width intervals, raw range bound and displayed exponential inequality | \(0\) |

The representative-score range hypothesis is potentially weaker than the raw row range hypothesis. `score_sub_le_of_range` supplies the implication needed for reading A.

At \(N=50,\epsilon=6\), the sufficient large-budget expression evaluates numerically to

\[
e^3(1-e^{-0.06})=1.1696906109>1.
\]

Its monotonicity gives the stated range \(\epsilon\geq6\).

These theorems hold for arbitrary adjacency relations. The examples instantiate the full unequal-token relation on nonempty finite types. The generic measure inequalities also cover degenerate empty types. The probabilistic interpretation requires a nonempty output vocabulary, as recorded in `isProbabilityMeasure_bucketMech`, line 244.

The required sensitivity hypotheses carry genuine content. The general repairs do not establish the sensitivity of an arbitrary trained model. The example-specific sensitivity calculations discharge the hypotheses explicitly.

**Replacement for lines 71 to 79**

> Assume a nonempty finite candidate vocabulary, a common public \(\Delta>0\), and a positive number of intervals. Under reading B, at most \(N\) occupied buckets suffice for an additional \(\log N\). Under reading A, occupied counts between positive bounds \(M_0\) and \(M_1\) suffice for an additional \(\log(M_1/M_0)\). A bound on every raw row range also bounds every representative-score range.

**Replacement for lines 89 to 93**

> After removing the common exponential factor, the two normalizers are \(1+E\) and \(S\). Appendix C sums representative weights over tokens, which weights each occupied bucket by its size. The sampler sums one weight per occupied bucket. The proof also changes from representative scores to individual scores. The Lean comparison retains the two endpoint weights and applies an exponential tangent bound to the intermediate weights.

### 3.7. `printed_bound_fails_any_sensitivity`

**Lines 61 to 62 and 1377 to 1406.**

Verdict on the theorem is **OK**.

The quantifiers permit every common \(\Delta>0\), every \(V\geq1000\), every \(0\leq\epsilon\leq3\), every positive \(\lambda_D\), and every allowable equal-width boundary choice.

The theorem does not require \(\Delta\) to equal either canonical sensitivity.

There is a short independent argument. The probability of token 1 under input 1 is at least \(1/2\). Its probability under input 0 is at most

\[
\frac{1}{50(V-49)}.
\]

Therefore the probability ratio after division by the size factor \(V-1\) is at least

\[
25\frac{V-49}{V-1}
\geq25\frac{951}{999}
\approx23.798799.
\]

This exceeds \(e^3\approx20.085537\).

The result is independent of the magnitude of the common positive sensitivity. It even survives the limit of increasingly large sensitivity.

**Prior-art verdict: FOLLOWS EASILY.**

I did not find this statement in the published sources searched. It follows immediately from the two-row construction and the sampling probabilities in report Sections 2.5 to 2.7.

**Replacement for lines 61 to 62**

> For the 50-bucket example with \(V\geq1000\) and \(0\leq\epsilon\leq3\), the inequality as printed fails for every common positive sensitivity in the exponent. This follows easily from the two occupied buckets of one row and the 50 occupied buckets of the other.

### 3.8. `log_half_optimal`

**Lines 79 to 85, 645 to 651 and 1522 to 1559.**

Verdict on the theorem is **OK**.

The upper bound follows because every nonconstant row occupies at least two intervals. There are at most \(N\) occupied intervals. The count repair gives \(\log(N/2)\).

The lower bound has the correct quantifier order.

For every \(N\geq2\) and every \(c<\log(N/2)\), there exist a strictly positive budget and a vocabulary size \(V\geq N\). Every admissible equal-width assignment on the example table then violates the printed parameter plus \(c\).

The universal label quantifier is nonvacuous. `widthBucket_isEqualWidth`, line 470, provides a label assignment. `row_facts`, lines 892 to 895, establishes nonconstant rows. The two exact sensitivity results are at lines 1041 and 1053.

The excess ratio before taking logarithms is

\[
\frac{V-N+1}{V-1}
\frac{S}{e^{\epsilon/2}(1+e^{\epsilon/2})}.
\]

As \(\epsilon\) tends to zero from above and \(V\) increases without bound, it tends to \(N/2\).

This proves optimality of a constant uniform in both vocabulary size and budget. It establishes no fixed-budget or fixed-vocabulary optimality.

The sharpness construction can require very small budgets and very large vocabularies. This distinction matters for practical interpretation.

Under reading B, the theorem supplies the same lower bound. The file supplies the upper bound \(\log N\). It leaves the exact constant open.

**Prior-art verdict: FOLLOWS EASILY.**

I did not find an earlier explicit statement of the sharp constant. The upper bound follows from the occupied-count repair. The lower bound follows by taking the above limit in the example from the report.

**Replacement for lines 79 to 85**

> For reading A, equal-width intervals and nonconstant rows, \(\log(N/2)\) is the least additional constant valid uniformly over all positive budgets and vocabulary sizes. Sharpness follows by taking small positive budgets and increasing vocabulary sizes in the example family. For reading B, the same examples establish the lower bound \(\log(N/2)\), and the proved upper bound is \(\log N\).

### 3.9. Earlier work

**Lines 146 to 157.**

I checked the discussion of Cape in [PrivRewrite](https://www.mdpi.com/2076-3417/15/22/11930). Its publication date is 10 November 2025. The journal information in the docstring is correct. The relevant passage describes the bucketized method without identifying the normalization issue.

The [DP3 ACL entry](https://aclanthology.org/2026.findings-acl.924/) confirms a two-stage bucketed exponential mechanism. I could verify the abstract and publication record. I could not verify its full theorem in HTML.

The [ICML proceedings record](https://proceedings.mlr.press/v267/wu25g.html) confirms PMLR volume 267 and July 2025. Its mathematical text remains outside this comparison.

The renewed search did not identify an earlier public counterexample to Theorem 4.1 or an earlier explicit theorem giving the sharp \(\log(N/2)\) constant.

**Replacement for lines 148 to 157**

> We did not find an earlier public counterexample to Theorem 4.1. PrivRewrite describes Cape's bucketized sampler. DP3 describes a related two-stage mechanism in its abstract. We did not verify the full DP3 theorem. The \(\log N\) repair follows easily from Cape's sampling probabilities. The arbitrary-sensitivity violation and the sharp \(\log(N/2)\) constant follow easily from the counterexample family and the occupied-count calculation. We did not find these last two statements explicitly in the searched literature.

## 4. S1. `DPLean/Extraction/SecretComposition.lean`

### 4.1. The published game and the formal game

**Lines 6 to 36 and 92 to 135.**

I checked [SecPE, arXiv 2510.10990v1](https://arxiv.org/html/2510.10990v1), including Definition 3.1, Theorems 1 and 2, the experimental budget description, and the complete statement and proof of Theorem 3 in Appendix C.1.

The [submission history](https://arxiv.org/abs/2510.10990) lists one version, submitted 13 October 2025.

There is a genuine ambiguity in the published definition.

Definition 3.1 uses a fixed secret \(s_j\) as the reconstruction target. Appendix C.1 explicitly makes the attacker guess the sampled candidate index \(i\).

A literal fixed known target allows a constant successful guess.

The indexed interpretation is independently supported by [Hush!, Definition 3.1](https://arxiv.org/html/2506.00201v1). That definition uses a capped prior over candidate indices and requires reconstruction of the sampled index.

The file identifies the indexed reading in its first paragraph. This is important and correct.

| Lean definition | Mathematical meaning | Verdict |
|---|---|---|
| `AdmissiblePrior` | Probability law with every atom at most \(p\) | OK |
| `recon` | Average probability of correct index reconstruction | OK |
| `SecretProtected` | Bound for every admissible prior and every randomized decoder | OK |
| `seqComp` | Adaptive second channel with both outputs observed | OK |
| `adaptComp` | Full transcript of the adaptive releases | OK |
| `NaiveCompositionRule` | Universal finite version of the printed composition implication | OK |

`IsLaw` in `DPLean/Sampling/PrivateSampler.lean`, line 36, requires nonnegative entries and total mass one.

`SecretProtected` itself does not require channel rows to be laws. The composition theorems and optimization sets supply the law hypotheses separately. The deterministic examples use `detCh`, whose law theorem is at line 144.

The formalization treats the candidate space abstractly. It does not encode dataset contents or a secret-specific adjacency predicate. This is sufficient for testing a universal composition implication in the indexed game.

The statement that one secret has many possible values is an interpretation of the indexed game. The literal presence-based language in Definition 3.1 is less precise.

**Replacement for lines 19 to 23 and 27 to 34**

> We use the indexed guessing game of Appendix C.1, also specified in Definition 3.1 of Hush!. A finite candidate family represents possible values of one protected secret with the remaining information fixed. We require the reconstruction bound for every prior whose atoms are at most \(p\). The attacker knows the prior and the channels and observes the complete released transcript. Channel rows are required separately to be probability laws. The second channel must satisfy its guarantee for every fixed first output. The theorem supplies no guarantee for a posterior that exceeds the prior cap.

### 4.2. Is the universal finite rule fair?

**Lines 130 to 135.**

Yes.

The printed Theorem 3 gives a coordinatewise implication for composition. Fixing one protected coordinate and considering finite candidate and output spaces is a legitimate specialization.

`NaiveCompositionRule` universally quantifies over finite `X`, `Y` and `Z` in `Type`. It includes arbitrary randomized channels. The second channel may depend on the first output. Both releases are observed.

Each finite alphabet can be represented in `Type`. The universe restriction causes no mathematical loss for the claimed finite result.

A false universal statement can be disproved by a finite example. The finite restriction therefore suffices for the printed counterexample.

The theorem's proof explicitly invokes protection for each fixed first output. This supports the file's choice.

The universal quantifier over priors is essential for the positive composition results. The examples at \(p=1/m\) on exactly \(m\) candidates also work with a single prescribed uniform prior.

### 4.3. Vacuity and the optimization sets

**Lines 94 to 135, 185 to 229, 736 to 776 and 867 to 943.**

For \(p>0\), an admissible prior on a finite set exists precisely when

\[
|X|\geq\left\lceil\frac1p\right\rceil.
\]

When this fails, `SecretProtected` is vacuously true. This is a natural consequence of the definition.

The general upper bounds remain legitimate. The exact maximum theorems explicitly impose the cardinality hypothesis needed to avoid vacuity.

| Statement | Set being optimized | Assessment |
|---|---|---|
| `isGreatest_recon` | All randomized decoders for fixed \(\pi,A\) | Correct. A deterministic maximizing decoder exists. |
| `isGreatest_recon_uniform` | All decoders for a fixed uniform prior and deterministic surjection | Correct. The supplied right inverse witnesses attainment. |
| `digit_releases` | Three decoder sets for the two fixed digit channels and their joint release | Correct. Positive digit sizes and the product condition ensure the intended images. |
| `isGreatest_recon_seqComp` | All lawful adaptive pairs, all finite output types, all admissible priors and all joint decoders | Correct. Requires \(|X|\geq m\). |
| `isGreatest_recon_adaptComp` | All lawful finite adaptive transcript channels, all admissible priors and all transcript decoders | Correct. Requires \(|X|\geq m\) and positive integer ratios. |
| `isGreatest_two_candidates` | The complete two-release set on `Fin 2` | Correct. |
| `ten_releases` | The complete ten-release set on `Fin 10000` | Correct. |

`isGreatest_recon` is an algebraic optimization identity even for arbitrary real arrays. Its probability interpretation uses valid priors and channel laws.

`twoReleaseValues` fixes the candidate type. It varies the two finite output alphabets, both component channels, the prior and the decoder. The second-stage guarantee holds at every first output.

`releaseValues` uses a common finite alphabet for all stages. Different finite stage alphabets can be embedded into one finite alphabet. The law requirement extends to unused times. A deterministic constant continuation satisfies that extension.

Both maximum theorems construct actual elements of their optimization sets. Neither relies on taking a limit.

I found no `IsLUB` statement in the three files.

**Replacement for lines 50 to 55**

> Let \(p=1/m\), where \(m\geq1\) is an integer, and fix a finite candidate set with at least \(m\) elements. For two releases with \(r_1,r_2\in[p,1]\), the displayed value is the greatest reconstruction probability over all lawful adaptive channel pairs, admissible priors and randomized joint attacks. For \(T\) releases with positive integer ratios \(r_t/p\), the capped product bound is attained.

### 4.4. Additive counterexamples and numerical checks

**Lines 8 to 11, 40 to 45 and 957 to 1076.**

The deterministic digit channels are

\[
i\longmapsto i\bmod c_1,\qquad
i\longmapsto\lfloor i/c_1\rfloor\bmod c_2.
\]

Under the uniform prior on \(m\) candidates, with \(c_1c_2\leq m\), they have optimal individual success probabilities \(c_1/m,c_2/m\). Their joint success is \(c_1c_2/m\).

The cap \(p=1/m\) forces the uniform prior on exactly \(m\) candidates. This simplification is legitimate. The component protection statements still quantify over every admissible prior.

| Example | Component bounds | Printed sum | Attained success |
|---|---:|---:|---:|
| Nine candidates | \(1/3,1/3\) | \(2/3\) | \(1\) |
| 10000 candidates, ratios 10 | \(1/1000,1/1000\) | \(1/500\) | \(1/100\) |
| 10000 candidates, ratios 50 | \(1/200,1/200\) | \(1/100\) | \(1/4\) |
| Unequal caps \(1/100,1/10\) | \(1/10,1/10\) | \(1/5\) | \(1\) |

All values reproduce exactly.

The unequal-cap example is particularly useful. It has 100 candidates. The first channel reveals the last decimal digit. The second channel is constant. Each channel has a nonempty class of admissible priors.

The joint attack uses a prior uniform on the first ten candidates. It is admissible under the larger cap and reconstructs perfectly.

The paper's experimental section explicitly fixes \(p=10^{-4}\) and uses ratios \(2,10,50,\infty\). The file correctly identifies the ratios 10 and 50 with numerical experimental choices.

These are artificial deterministic mechanisms. The nine-candidate and unequal-cap examples have prior caps far larger than the experimental cap.

The ten-release example is also illustrative. The paper uses ratio two, but the Lean example's sequence of ten digit releases is a separate construction.

**Replacement for lines 40 to 45**

> At the experimental cap \(10^{-4}\), two artificial digit releases with ratios 10 and 50 give the stated violations. More generally, positive integer digit sizes \(c_1,c_2\) with \(c_1c_2\leq m\) give optimal successes \(c_1/m,c_2/m,c_1c_2/m\) under the uniform prior. The nine-candidate and unequal-cap examples illustrate the two proof failures at larger prior caps.

**Replacement for lines 44 to 45**

> The unequal-cap example also disproves the use of \(\max(p_1,p_2)\). A valid composition theorem uses \(p=\min(p_1,p_2)>0\) and reconstruction bound \(\min(1,r_1\lceil1/p\rceil r_2)\).

### 4.5. General composition

**Lines 46 to 49, 248 to 305 and 334 to 445.**

`secretProtected_seqComp` proves the advertised general bound

\[
\min\left(1,r_1\left\lceil\frac1p\right\rceil r_2\right)
\]

for every \(p>0\).

The proof is sound. For a fixed joint attack, move the prior to its best \(k=\lceil1/p\rceil\) candidates. This preserves admissibility and cannot reduce success.

The uniform prior on those \(k\) candidates is admissible because \(1/k\leq p\). For each first output, the second channel's summed conditional successes are therefore at most \(kr_2\).

The largest first-stage weighted likelihood in each column gives the factor \(r_1\).

The bound requires no claim that the actual posterior continues to satisfy the original cap.

For \(p=1/m\), the result reduces to the product bound \(r_1r_2/p\), capped at one.

**The prose for multiple releases is incorrect.** Line 48 gives a single formula for two different theorem statements.

For \(T\geq1\), the general theorem gives

\[
\min\left(1,r_0\prod_{t=1}^{T-1}
\left(\left\lceil1/p\right\rceil r_t\right)\right).
\]

The reciprocal-cap theorem gives

\[
\min\left(1,p\prod_{t=0}^{T-1}\frac{r_t}{p}\right).
\]

The latter also covers zero releases.

**Replacement for lines 46 to 48**

> For each \(p>0\), two adaptive releases have reconstruction bound \(\min(1,r_1\lceil1/p\rceil r_2)\). For \(T\geq1\), the general bound is \(\min(1,r_0\prod_{t=1}^{T-1}(\lceil1/p\rceil r_t))\). When \(p=1/m\) for a positive integer \(m\), the bound becomes \(\min(1,p\prod_{t<T}(r_t/p))\).

**The nonreciprocal example.** Lines 1103 to 1132 give a binary channel that reports the correct bit with probability \(2/3\).

For prior \((2/3,1/3)\), the specified attack succeeds with probability

\[
\frac23\frac89+\frac13\frac49
=\frac{20}{27}>\frac{18}{27}.
\]

This disproves the unrestricted product rule. It establishes failure at a particular nonreciprocal cap. It does not characterize every nonreciprocal cap.

**Replacement for line 49**

> The product formula \(r_1r_2/p\) fails in general without the reciprocal-integer hypothesis. At \(p=r_1=r_2=2/3\), two independent binary releases admit an attack with success \(20/27\), exceeding \(2/3\).

The same qualification applies to the theorem comment at lines 1101 to 1102.

### 4.6. Exact optimum for arbitrary real budgets

**Lines 50 to 53, 468 to 469, 508 to 557 and 656 to 776.**

Let \(p=1/m\), \(a=r_1/p\), \(b=r_2/p\), \(k=\lfloor b\rfloor\).

The formalized expression is exactly

\[
F_m(a,b)=
\frac{\min\{m,ab,ka+(b-k)(m-ka)\}}m.
\]

The expression agrees with the referee report's Section 1.8.

The upper-bound proof uses three genuine constraints.

* The total reconstruction probability is at most one.
* The first-stage column maxima sum to at most \(a\).
* At each fixed first output, second-stage conditional success weights lie in \([0,1]\) and sum to at most \(b\).

The last constraint yields the fractional-knapsack term.

The attainment proof chooses \(m\) candidates in the fixed candidate type. It constructs a cyclic first channel, a dependent second channel, an admissible uniform prior on the chosen candidates and a lawful decoder.

Additional candidates are assigned existing labels. The component bounds continue to hold for priors on the full candidate set.

The theorem proves a maximum over all adaptive pairs. It does not require the two component guarantees to be attained with equality.

**Proof-description qualification.** Lines 65 to 66 describe the second release as separating the first \(k\) candidates. In the construction at lines 668 to 670, undisclosed cases also use label zero. One label therefore remains ambiguous.

**Replacement for lines 64 to 66**

> For the exact value, a fractional-knapsack bound limits the second-stage success weights at each first output. Cyclic shifts of one profile attain the first-stage constraint. The second channel reports the first \(k\) labels deterministically and reports the next label with probability \(b-k\). All remaining probability is assigned to label zero. The decoder guesses the candidate corresponding to the reported label.

### 4.7. Equality with the product and the additive criterion

**Lines 52 to 57 and 776 to 845.**

`exactValue_eq_product_iff` is correct.

For the relevant budget domain,

\[
F_m(a,b)=\min(1,ab/m)
\]

holds precisely when at least one of the following conditions holds:

\[
b\in\mathbb N,\qquad
(k+1)a\leq m,\qquad
m\leq ka.
\]

The algebra is transparent. Write \(f=b-k\). The third numerator in the optimum is \(ka+f(m-ka)\). Its difference from \(ab\) is

\[
f(m-(k+1)a).
\]

Its difference from \(m\) is

\[
(1-f)(ka-m).
\]

These give the three alternatives, including equality at the boundaries.

`naiveCompositionRule_iff` is also correct. It states

\[
\operatorname{NaiveCompositionRule}(p,r_1,p,r_2)
\iff F_m(a,b)\leq r_1+r_2.
\]

Necessity uses an attained witness on `Fin m`. Sufficiency uses the exact upper bound on arbitrary finite candidate types.

**The simplified prose is ambiguous.** The file previously defines the product bound with a cap at one. A capped product is always at most one.

For \(m=4,a=b=3\), the exact optimum and the capped product both equal one. The additive rule holds because \(r_1+r_2=3/2\). Yet

\[
(a-1)(b-1)=4>1.
\]

I verified this case independently in Lean.

The actual theorem `naiveCompositionRule_iff_of_small` explicitly requires \(ab\leq m\) and the appropriate exactness condition. Its statement is correct.

**Replacement for lines 56 to 57 and 822 to 823**

> For \(p=1/m\) and \(r_1,r_2\in[p,1]\), the additive rule holds universally exactly when \(F_m(a,b)\leq r_1+r_2\). If \(ab\leq m\) and either \(b\) is an integer or \((\lfloor b\rfloor+1)a\leq m\), this condition reduces to \((a-1)(b-1)\leq1\).

### 4.8. Order and additional numerical results

**Lines 52 to 55, 839 to 845 and 1078 to 1108.**

All examples reproduce exactly.

| Parameters | Exact optimum | Product expression |
|---|---:|---:|
| \(m=2,\ a=b=7/5\) | \(41/50\) | \(49/50\) |
| \(m=3,\ a=3/2,\ b=5/2\) | \(1\) | \(5/4\) before capping |
| \(m=3,\ a=5/2,\ b=3/2\) | \(11/12\) | \(5/4\) before capping |
| \(m=10000,\ T=10,\ c_t=2\) | \(1024/10000\) | \(1024/10000\) |

The order example is a valid statement about optimization over adaptive mechanisms with assigned stage budgets. It follows from `exactValue_order` together with `isGreatest_recon_seqComp`.

It does not assert that exchanging the display order of an already generated pair changes the information available to an observer.

The ten-release sum is exactly \(10\cdot2/10000=20/10000\).

The exact success values in the docstring are formal results. The simplified printed sums \(1/500\), \(1/100\) and \(2/3\) are elementary exact arithmetic consequences of the parameter choices. They are not numerical approximations. The first two appear in the theorem statements through their unsimplified sums and strict comparisons. `nine_candidates` states the component budgets and joint success directly.

### 4.9. Diagnosis of the published proof and pipeline scope

**Lines 13 to 15 and 61 to 64.**

The report identifies two independent proof problems. Both appear in [Appendix C.1 of SecPE](https://arxiv.org/html/2510.10990v1).

First, simultaneous prior admissibility requires both cap inequalities. Their conjunction gives the smaller cap.

Second, the proof applies the second guarantee after observing the first output and conditioning on failure of an intermediate guess.

These operations change the prior. In the nine-candidate example the posterior maximum becomes \(1/3\) after the first digit. Conditioning on an incorrect feasible intermediate guess can raise it to \(1/2\). The original cap is \(1/9\).

Lines 61 to 62 currently describe only part of this argument.

**Replacement for lines 61 to 64**

> The two prior constraints together require the smaller cap. The printed proof also applies the second guarantee after observing the first output and conditioning on an unsuccessful intermediate guess. The resulting prior can exceed the cap. The proof here instead moves the original prior to the \(\lceil1/p\rceil\) candidates with the largest conditional success probabilities and applies the second guarantee to a uniform prior on that set.

**Pipeline scope.** The current statement in lines 13 to 15 is correct and prominent.

Theorem 2 invokes a dominating pair of Gaussian experiments for the iterative pipeline. It does not invoke Theorem 3. This counterexample alone establishes no failure of the pipeline or measured experiments.

The [ICLR 2026 proceedings entry](https://proceedings.iclr.cc/paper_files/paper/2026/hash/9a940e858b17f01c402e164835140c4a-Abstract-Conference.html) confirms the publication. I could verify its abstract. The proceedings theorem remains outside the checked mathematical text.

### 4.10. Earlier work and the new search

**Lines 73 to 79.**

This is the most important prior-art finding of the audit.

The earlier referee report missed two closely related exact composition results.

**Binary inputs.** Issa and Wagner, [An Adaptive Composition Theorem for Maximal Leakage for Binary Inputs](https://ieeexplore.ieee.org/document/9834392/), ISIT 2022, establish a sharp adaptive composition result for binary secrets. Their abstract identifies independently applied binary erasure channels as extremizers.

For the uniform binary prior, the relationship is

\[
e^{\mathcal L(X\to Y)}
=2S_{\mathrm{uniform}}(A).
\]

A stage with success bound \(r_i\) corresponds to an erasure probability \(2(1-r_i)\). Two independent erasure channels leave both observations erased with probability \(4(1-r_1)(1-r_2)\). The resulting optimum is

\[
1-2(1-r_1)(1-r_2).
\]

At \(r_1=r_2=0.7\), this gives \(0.82=41/50\).

Thus the two-candidate exact example is an immediate specialization of earlier work.

**More general two-stage composition.** Issa, Shkel and Cung, [Adaptive Composition Theorems, Degeneracy Conditions and Leakage Growth](https://infoscience.epfl.ch/entities/publication/2b05d016-fda7-4d1f-b0b3-752702658d1a), ISIT 2026, DOI [10.1109/ISIT62367.2026.11653869](https://doi.org/10.1109/ISIT62367.2026.11653869), report exact closed-form results for two-stage adaptive maximal leakage in the nondegenerate regime. They also report a phase transition for ternary inputs.

I verified the EPFL HTML record and abstract. I could not obtain the full mathematical theorem in HTML. The precise overlap with the arbitrary-\(m\) formula, unequal stage budgets and the order example remains unresolved.

The relationship to S1 is direct. On exactly \(m\) candidates with \(p=1/m\), the only admissible prior is uniform. Consequently,

\[
e^{\mathcal L(X\to Y)}
=\sum_y\max_x A(y\mid x)
=mS_{\mathrm{uniform}}(A).
\]

The hypothesis on each fixed second-stage channel is exactly the corresponding maximal-leakage constraint after exponentiation.

This establishes overlap in the mathematical optimization problem. It makes the unrestricted novelty statement in line 75 unsafe.

The existing citations remain appropriate.

* [ArXiv 1903.01777v1](https://arxiv.org/html/1903.01777v1), Equation (8), Lemmas 3 and 5, give the column-maximum formula and adaptive composition.
* [ArXiv 1807.07878v1](https://arxiv.org/html/1807.07878v1), Lemma 6, gives composition with conditional independence.
* [On the Compositionality of Quantitative Information Flow](https://arxiv.org/html/1611.00455v4) gives the relevant multiplicative \(g\)-leakage framework.
* [ArXiv 2307.03928v1](https://arxiv.org/html/2307.03928v1) analyzes reconstruction robustness through composition of hypothesis-testing trade-off curves.

The general ceiling bound has a short connection to these precedents. Restrict to the best \(k=\lceil1/p\rceil\) candidates. Apply the second guarantee to their uniform prior. Its exponentiated maximal leakage is at most \(kr_2\). The weighted first-stage guessing probability contributes at most \(r_1\).

This gives the general bound directly. A literal statement with the ceiling was absent from the sources I could check.

| S1 result | Prior-art verdict | Basis |
|---|---|---|
| Counterexample to SecPE Theorem 3 | NOT FOUND | No earlier explicit published critique located in the renewed search. |
| Reciprocal-cap product upper bound | FOLLOWS EASILY | Adaptive maximal leakage and the capped-prior reduction. |
| General ceiling bound | FOLLOWS EASILY | The same column-maximum argument on a support of size \(\lceil1/p\rceil\). |
| Integer-ratio attainment | FOLLOWS EASILY | Deterministic digit channels and the standard guessing-probability formula. |
| Binary real-budget optimum | PARTLY KNOWN | The exact binary result is covered by the ISIT 2022 theorem. |
| General real-budget two-stage optimum | PARTLY KNOWN | ISIT 2022 and ISIT 2026. The complete extent of the overlap is unresolved. |
| `exactValue_eq_product_iff` | FOLLOWS EASILY | Algebraic comparison of the three terms in the exact optimum. |
| `naiveCompositionRule_iff` | FOLLOWS EASILY | Direct consequence of the attained maximum. |
| `naiveCompositionRule_iff_of_small` | FOLLOWS EASILY | Exactness of the uncapped product and elementary algebra. |
| `exactValue_order` | FOLLOWS EASILY | Direct evaluation of the optimum. The 2026 ternary result is a relevant precedent. |
| Product failure at \(p=2/3\) | NOT FOUND | I found no earlier explicit example under this capped-prior formulation. |

**Replacement for lines 75 to 79**

> We did not find an earlier public counterexample to the additive inequality in SecPE Theorem 3 under the indexed interpretation. The product upper bound follows easily from adaptive composition of maximal leakage and a reduction to a finite prior support. The ceiling bound follows from the same column-maximum argument. Exact adaptive composition is partly known. Issa and Wagner established the binary-input result in 2022. Issa, Shkel and Cung reported exact two-stage bounds in the nondegenerate regime in 2026, including a ternary phase transition. We have not established the complete overlap between that result and the formula here. The product-equality criterion, the additive criterion and the order example follow easily from the attained optimum.

## 5. Publication qualifications common to the three files

**T1, lines 17 to 21. T2, lines 16 to 17.**

The existing sentences describe how the formalization agents obtained their source formulas. That provenance is accurate for the original work. The mathematical statements have now also received a direct HTML comparison.

**Replacement for T1**

> The formalization uses the mathematical analysis in Sections 1 and 6 of the referee report. An independent audit compared the definitions and claims with arXiv 2410.08027v1. The EMNLP proceedings abstract and bibliographic record were checked. The proceedings theorem and proof remain unchecked.

**Replacement for T2**

> The formalization uses the mathematical analysis in Section 2 of the referee report. An independent audit compared the definitions, sampling probabilities and proof with both arXiv versions. The mathematical claims here concern those versions.

**T1, lines 122 to 133. T2, lines 101 to 111.**

The verdict tables combine formalized results with results established only in the referee report. The distinction is visible in T1. T2 needs an explicit qualification, particularly for the linear-weight reading and the alternate default-weight example.

**Replacement for the introductory sentence of each verdict table**

> The following verdicts concern the specified arXiv versions and mathematical readings. A confirmed failure means that the inequality as printed fails for these parameters. The entries identify which results have Lean proofs and which rely on the separate referee analysis.

**Numerical status.**

The T1 loss decimals and corrected widths, and the T2 probability-ratio decimals, are correctly rounded. The four T1 printed-width decimals need the explicit numerical label identified above.

The experimental budgets, vocabulary sizes, citation dates and proceedings identifiers are source facts. The mathematical examples use these values as parameters. Their status as experimental choices comes from the papers.

The S1 success fractions are exact. The T2 sensitivity \(\log(100/99)\) and the larger equal-count embedding realization belong to the referee analysis. The T1 unit-vector construction and the projected-word optimum also belong to the referee analysis. Those distinctions should remain explicit in the public text.