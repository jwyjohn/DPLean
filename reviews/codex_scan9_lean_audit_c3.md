# codex review (lean audit c3: private choice of the number of keywords, dominating pairs in the box), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review; they differ from the line numbers in this repository. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Finding |
|---|---|---|
| A4. Algorithm 3 and `findBestK` | OK | The score, Gumbel scale and softmax law agree. |
| A4. Candidate domain | PROBLEM | Lean permits additional ranks. The docstring omits the distinction between \(N\) and vocabulary size. Both counterexamples survive the printed restriction. |
| A4. Adjacency and modelling table | PROBLEM | The table needs the precise response relation, the retrieval assumption and the observer distinction. |
| A4. `findBestKCost` | OK | The formula agrees exactly with A.9, which A.11 invokes. The attribution in the prose needs a small correction. |
| A4. `findBestK_example` | OK | The two histograms are realizable by one response replacement. |
| A4. `findBestK_printed_scale_fails` | OK | The inequality as printed fails for these parameters. The violation is strict. |
| A4. `findBestK_printed_scale_event` | OK | The selected-index event also violates pure \(2\)-DP. |
| A4. Repaired DP and RDP | OK | All three calibration theorems have the intended mathematical content. |
| A4. `ksaEps` | OK | It implements the conversion obtained from A.12 and A.6. |
| A4. `ksaAnswer_not_dp` | OK | A measurable final-answer event violates the converted guarantee. The quantile hypothesis is satisfiable. |
| A4. Published wording and limitations | PROBLEM | The opening needs the quantile qualification. The text needs an explicit exclusion of the literal CDF calculation and a qualification of the experimental comparison. |
| A4. Prior art | PROBLEM | The earlier literature already states both repaired selection guarantees. The novelty wording should distinguish that precedent from the counterexamples. |
| A4. Numerical values | OK | All five quoted decimal approximations round correctly. |
| K4. `IsBoxDominatingPair` | OK | The quantifiers cover the entire ordered box class and all positive multipliers. |
| K4. Connection to `Dominates` | OK | The finite and measure definitions agree, including negative real thresholds. |
| K4. Classification and equality conditions | OK | The existence theorem, both exclusions and the complete binary classification are correct. |
| K4. Interpretation of the classification | PROBLEM | The prose about prompts is too broad. Restricting to nonnegative privacy parameters changes the answer. I verified this in Lean. |
| K4. Randomized response explanation | PROBLEM | The precise relation is common stochastic post-processing. |
| K4. Prior art and scope | OK | The FOLLOWS EASILY assessment is justified. The module makes no composition claim. |
| K4. Numerical grid statement | PROBLEM | The counts reproduce. The text needs to specify that the numerical check used finitely many multipliers. |
| Both files. Axioms and compilation | OK | All 34 public theorems use only the three standard Lean axioms. Both private numerical lemmas pass the same check. |

## 1. `DPLean/Selection/FindBestK.lean`

### 1.1. Published source and opening qualification

**Lines 9 to 22, 89 to 102.**

I checked the [HTML of arXiv 2602.14374v1](https://arxiv.org/html/2602.14374v1), including Algorithms 1 through 3, Theorem 5.1, Section 6 and Appendix A. The [submission history](https://arxiv.org/abs/2602.14374) lists v1, dated 16 February 2026.

The opening correctly identifies the printed scale, the repaired scale and the uncertainty about the experiments.

The final-answer theorem additionally uses a particular interpretation of the Gaussian shift. That qualification currently appears much later.

The reference report distinguishes the two readings in Sections 5.1 and 5.7. The distinction matters for publication.

**Replacement for lines 9 to 20**

> The inequality as printed in Theorem A.11 of arXiv 2602.14374v1 fails for the parameters below when Algorithm 3 uses independent Gumbel noise of scale \(2/\epsilon\). Under the Gaussian quantile interpretation of Algorithm 2, a separate final-answer event violates the guarantee obtained by the conversion in the proof of A.12. The scale \(4/\epsilon\) agrees with Definition A.7 and earlier FindBestK algorithms. At that scale the A.11 bound holds. We have not verified the scale used in the reported experiments. We did not find an official implementation or an author statement establishing whether the printed scale was intentional.

### 1.2. Mechanism, adjacency and candidate set

**Lines 26 to 36, 104 to 126, 169 to 211.**

Algorithm 3 computes

\[
d_k=H_{(k)}-H_{(k+1)},\qquad 1\le k<N,
\]

and maximizes

\[
d_k+r(k)+G_k.
\]

The paper permits a data-independent regularizer, including exclusions by negative infinity. The printed Gumbel parameter is \(2/\epsilon\). These details agree with the [paper's Section 4.2](https://arxiv.org/html/2602.14374v1).

The following definitions are faithful.

* `kwCount` in `KeywordStability.lean`, line 263, counts responses containing a token. Repeated occurrences within one response contribute once.
* `kthCount` and `kwGap` in that file, lines 114 to 117, implement the required order statistics and gaps.
* `findBestK`, lines 174 to 175, assigns weights proportional to \(\exp((d_k+r(k))/s)\).
* `findBestK_apply`, lines 183 to 186, gives the normalized formula.
* `findBestK_eq_integral`, lines 191 to 194, establishes the winner integral for \(s>0\).
* `findBestK_pos` and `sum_findBestK`, lines 197 to 203, establish positivity and normalization.

The Gumbel CDF in `LimitedDomainVote.lean`, lines 901 to 904, uses the ordinary scale convention. The interpretation through independent noise draws is the standard conditioning argument. The limitation at line 145 describes its formal status accurately.

There are three qualifications.

**First, adjacency permits zero changes.**

`ReplaceDocs 1` in `KeywordStability.lean`, line 266, means that at most one response position differs. The explicit witnesses have exactly one changed position. This distinction causes no problem for the guarantees or counterexamples.

**Second, the formal model begins after retrieval and response generation.**

The proof of A.12 assumes that replacing one database document changes at most one retrieved document after matching common documents. It then passes to one changed generated response.

Lean takes the resulting response collections as inputs. It does not formalize the retriever or the initial generator.

Both examples admit the required preceding construction. Retrieve the common documents and one changing document. Assign their responses deterministically from their contents. The initial generation prompts and the final keyword prompts can be distinguished by one fixed generator.

**Third, the candidate restrictions differ.**

The hypotheses at lines 342, 362, 370, 380 and 387 require

\[
1\le k<V,\qquad V=\operatorname{card}(\iota).
\]

Algorithm 3 requires \(1\le k<N\).

The Lean repair is more general with respect to the permitted ranks. The printed algorithm is covered whenever its retained ranks satisfy the Lean restriction.

Both examples use \(K=\{1,3\}\). Both satisfy \(k<N\). Taking \(V\ge N\) also makes every gap computed before regularization available.

I instantiated the counterexamples with \(V=N=40\) and \(V=N=80\) in Lean. Both checks succeeded.

There is one genuine degenerate case. `findBestK_repair_dp` permits \(K=\varnothing\). Its event inequality then reduces to \(0\le0\). An empty candidate type has no normalized selection law. The RDP theorems explicitly require `K.Nonempty`. This does not undermine the substantive pure-DP theorem.

**Replacement for lines 26 to 36**

> Fix a public query and a public number \(N\) of responses. Represent each response by its set of present tokens. The relation `ReplaceDocs 1` permits at most one changed response. The proof of A.12 supplies the preceding reduction from database adjacency. Lean begins with the response collections. Let \(V\) be the vocabulary size. For \(s>0\), use a fixed nonempty candidate set \(K\) with \(1\le k<V\) and a fixed public regularizer \(r\). Algorithm 3 also requires \(k<N\). Both examples use \(K=\{1,3\}\), with regularizer zero on these ranks and exclusion elsewhere. Taking \(V\ge N\) defines every gap computed by Algorithm 3.

**Replacement entries for the modelling table at lines 108 to 126**

| Choice | Verdict | Replacement sentence |
|---|---|---|
| Database adjacency | MATCHES THE PAPER | Appendix A considers a replacement of one database document. Lean starts after the reduction to response adjacency. |
| Response adjacency | MATCHES THE PAPER | After matching the common responses, at most one response position changes. |
| Candidate ranks | MORE GENERAL IN LEAN | Algorithm 3 uses \(1\le k<N\). The Lean bounds allow \(1\le k<V\). Both examples satisfy both restrictions. |
| Candidate exclusions | MATCHES THE PAPER | Both examples assign zero regularization to ranks 1 and 3 and exclude every other rank. |
| Vocabulary | MATCHES THE PAPER | Padding to \(V\ge N\) with zero-count tokens defines all printed gaps and preserves the retained scores. |
| Independent Gumbel draws | STANDARD INTERPRETATION | We use independent draws per candidate and interpret the printed parameter \(2/\epsilon\) as the Gumbel scale. |
| Final observer | MATCHES THE PAPER | The observer receives the final answer and knows the fixed generator. The selected index and the intermediate keyword set remain internal. |
| Generator | PERMITTED SPECIAL CASE | The witness uses a deterministic generator that returns one Boolean. |

The remaining entries agree with Section 5.3 of the reference report.

### 1.3. Sensitivity and the printed cost

**Lines 38 to 39, 78 to 83, 177 to 179, 205 to 211, 219 to 329.**

`ReplaceDocs.count` in `KeywordStability.lean`, line 286, bounds each count change by one. Its order-statistic argument gives the gap bound at lines 251 to 257.

Consequently,

\[
|d_k-d'_k|\le2.
\]

The common regularizer cancels. The example attains changes of \(+2\) and \(-2\). Thus the sensitivity bound is sharp on this input class.

The Lean definition is exactly

\[
C_\alpha(\epsilon)=
\min\left\{
\frac{\alpha\epsilon^2}{2},
\frac{\log\left(
\frac{\sinh(\alpha\epsilon)-\sinh((\alpha-1)\epsilon)}
{\sinh\epsilon}
\right)}{\alpha-1}
\right\}.
\]

There is a small attribution issue. [Theorem A.9](https://arxiv.org/html/2602.14374v1) displays the expression. Theorem A.11 refers to the named cost.

The two conversion lemmas require positive, normalized finite laws, \(\alpha>1\), \(\epsilon>0\), and likelihood-ratio bounds in both directions. Those ratio bounds are substantive hypotheses of the conversion lemmas. The selection proof derives them independently.

`FinRenyiLE` in `FixedOrderMixing.lean`, lines 86 to 94, includes the support condition and moment bound. `renyiLE_finMeasure_iff`, line 174, supplies the measure connection.

The hyperbolic identity at lines 255 to 264 concerns the ratio inside the logarithm. The inequality `sinh_le_mul_cosh` requires \(y\ge0\). The prose omits that domain.

**Replacement for lines 38 to 39**

> For \(\alpha>1\) and \(\epsilon>0\), `findBestKCost` is the cost displayed in Theorem A.9 and invoked in Theorem A.11.

**Replacement for line 61**

> `finRenyiMoment_le_sinh` and `finRenyiLE_of_ratio` establish the conversion for strictly positive, normalized finite laws satisfying the pure-DP likelihood-ratio bounds in both directions.

**Replacement for lines 81 to 83**

> The chord bound for \(x^\alpha\) gives the hyperbolic ratio inside the logarithm. This ratio equals \(\cosh((\alpha-1/2)\epsilon)/\cosh(\epsilon/2)\). The inequality \(\sinh y\le y\cosh y\) for \(y\ge0\) gives the quadratic bound.

### 1.4. The 40-response example

**Lines 45 to 54, 398 to 504, 506 to 582.**

The construction is realizable exactly as stated.

The 39 common responses have counts \((30,19,19,9)\). The last response changes from \(\{B,C\}\) to \(\{A,D\}\).

| Quantity | First input | Second input |
|---|---:|---:|
| Counts | \((30,20,20,9)\) | \((31,19,19,10)\) |
| First three gaps | \((10,0,11)\) | \((12,0,9)\) |
| Retained gaps | \((10,11)\) | \((12,9)\) |
| Probability of rank 1 | 0.268941421370 | 0.952574126822 |
| Probability of rank 3 | 0.731058578630 | 0.047425873178 |

The probabilities in this table are numerical evaluations of the exact formulas in `findBestK_example`.

`fourDocs` constructs the responses. `replaceDocs_embed` establishes adjacency after vocabulary enlargement. `kwGap_embed` establishes invariance of the retained gaps. The private lemma `gaps_example40` verifies the counts and gaps.

The public existential theorem specifies the four gaps and all four selection probabilities. The exact raw counts and last-response construction are verified within its proof.

At \(\epsilon=2\), the printed scale is one. I independently obtained the following numerical values.

| Quantity | Recomputed value | Lean certificate |
|---|---:|---|
| \(P_3^2/Q_3\) | 11.26909447481349 | \(>10\) |
| \(D_2(P\Vert Q)\) | 2.428779325026414 | \(>\log 10\) |
| \(C_2(2)\) | 1.875547674094758 | \(<\log 7\) |
| \(\exp(C_2(2))\) | 6.524391382167263 | \(<7\) |
| \(P_3-e^2Q_3\) | 0.380626141180194 | \(>0.35\) |
| \(D_2(P\Vert Q)\) at scale 2 | 0.832149043915089 | Covered by the general repaired bound |

The auxiliary inequalities \(2.7<e<2.72\) are correct. The exact moment contribution is

\[
\frac{e^2(1+e^3)}{(1+e)^2}.
\]

The exact printed moment is \(e^2+e^{-2}-1\).

`findBestK_printed_scale_fails`, lines 534 to 561, explicitly proves the negation of `FinRenyiLE`. Positivity rules out any support or division artifact.

`findBestK_printed_scale_event`, lines 565 to 582, independently proves the event inequality.

**Verdict.** The inequality as printed fails for these parameters. The observer in this result sees the selected rank.

### 1.5. The repairs

**Lines 56 to 61, 339 to 390.**

For \(s>0\), each unnormalized weight changes by a factor of at most \(e^{2/s}\). The sum of weights satisfies the same bound. Therefore every probability ratio is bounded by \(e^{4/s}\).

| Theorem | Actual conclusion |
|---|---|
| `findBestK_le` | Pointwise ratio bound \(e^{4/s}\). |
| `findBestK_rdp` | RDP cost \(C_\alpha(4/s)\). |
| `findBestK_repair_dp` | The pure-DP inequality for every event at scale \(4/\epsilon\). |
| `findBestK_repair_rdp` | RDP cost \(C_\alpha(\epsilon)\) at scale \(4/\epsilon\). |
| `findBestK_printed_scale_rdp` | RDP cost \(C_\alpha(2\epsilon)\) at scale \(2/\epsilon\). |

All the results have the correct orientation. The reverse bounds follow by symmetry of `ReplaceDocs`.

The event theorem uses `Finset K`. Every event on a finite candidate type has this representation.

Definition A.7 uses exponent \(\epsilon q/(2\Delta)\). Substituting \(\Delta=2\) gives \(\epsilon q/4\). The conventional Gumbel scale is therefore \(4/\epsilon\).

The proofs establish valid upper bounds. They make no optimality claim.

### 1.6. The final-answer mechanism and A.12

**Lines 63 to 71, 85 to 87, 592 to 759.**

`ksaRelease` is the mixture over selected ranks. It calls `kwPTR 2 σ z k R`.

`kwPTR` in `KeywordStability.lean`, lines 483 to 485, implements the test

\[
\max(2,d_k)+2\sigma Z-2\sigma z>2,
\qquad Z\sim N(0,1).
\]

This agrees with Algorithm 2 under the quantile interpretation. The Gaussian variance is \(4\sigma^2\).

`ksaAnswer` applies a deterministic generator. This is a permissible special case of final generation. `saysThree` returns true exactly when three keywords were released. It returns false upon failure and upon receiving one keyword.

The observer needs only the Boolean answer. The measurable event is \(\{\mathrm{true}\}\).

`answer_three`, lines 610 to 634, proves that the selected rank 1 cannot contribute to this event. The proof uses the actual cardinality of the released keyword set.

I additionally proved in scratch Lean that `ksaAnswer` has total mass one for every nonempty \(K\) and every deterministic generator of the stated type.

**The quantile hypothesis is nonvacuous.**

Both public counterexample theorems assume

\[
\Phi(-z)=10^{-6}.
\]

`Curve.exists_stdNormalCDF_eq` in `Core/NormalCDF.lean`, line 114, establishes existence. I used it to construct a witness and discharge the quantile hypothesis in an existential scratch theorem.

**The conversion is correct.**

[Theorem A.12 and its proof](https://arxiv.org/html/2602.14374v1) give the intermediate approximate-RDP cost. The proof then invokes A.6. Combining these displays yields

\[
\epsilon_{\rm out}
=C_\alpha(\epsilon)
+\frac{\alpha}{2\sigma^2}
+\frac{\log(1/\delta_2)}{\alpha-1},
\qquad
\delta_{\rm total}=\delta_1+\delta_2.
\]

`ksaEps`, line 713, implements exactly this expression.

The theorem statement itself omits the parameter mapping. That distinction belongs explicitly in the docstring. The same qualification applies to Theorem 5.1.

The example satisfies the relevant parameter restrictions. In particular, \(\alpha=10>1\), \(\sigma=2>0\), \(0<\delta_2<1\), and the total delta is below one.

The 79 common responses have counts \((61,30,30,1)\). The same last-response replacement yields the following counts.

| Quantity | First input | Second input |
|---|---:|---:|
| Counts | \((61,31,31,1)\) | \((62,30,30,2)\) |
| First three gaps | \((30,0,30)\) | \((32,0,28)\) |
| Retained gaps | \((30,30)\) | \((32,28)\) |
| Rank 3 selection probability | \(1/2\) | \(1/(1+e^{10})\) |
| PTR success probability at rank 3 | 0.987666421414 | 0.959644516543 |
| Final true probability | 0.493833210707 | 0.0000435658157630 |

I independently recomputed the following numerical quantities.

| Quantity | Value |
|---|---:|
| \(z=\Phi^{-1}(1-10^{-6})\) | 4.753424308822899 |
| \(C_{10}(5)\) | 4.999253850167876 |
| \(10/(2\cdot2^2)\) | 1.25 |
| \(\log(1/0.000099)/9\) | 1.024487856425520 |
| Converted epsilon | 7.273741706593396 |
| Total delta | 0.0001 |
| \(P-e^{\epsilon_{\rm out}}Q\) | 0.431014106877955 |
| \(P-e^8Q\) | 0.363965344246130 |

The formal proof uses weaker elementary bounds, sufficient for the strict violation.

* \(z<7\).
* The first input selects rank 3 with probability \(1/2\).
* Its conditional success probability is at least \(1/2\).
* The second input selects rank 3 with probability at most \(e^{-10}\).
* Consequently \(P>e^8Q+0.1\).
* `ksaEps_lt_eight` establishes \(\epsilon_{\rm out}<8\).

The orientation in lines 752 to 759 is correct. `Indist` in `Core/Indist.lean`, line 106, bounds its second measure using its first. Applying `hR.symm` gives precisely the inequality contradicted by the witness.

**Verdict.** The converted inequality in the proof of A.12 fails for these parameters. This is a final-answer violation with an explicit permissible generator.

**Replacement for lines 65 to 71**

> The final-answer example uses \(N=80\), internal selection parameter \(\epsilon=5\), \(\sigma=2\), \(\delta_1=10^{-6}\), \(\delta_2=0.000099\) and \(\alpha=10\). The generator returns true exactly when it receives three keywords. It returns false on failure. The observer sees only this answer. The statement of A.12 omits the parameter mapping. Its proof invokes A.6, which gives `ksaEps` and total delta \(10^{-4}\). Lean proves that the converted epsilon is below 8 and that \(P>e^8Q+0.1\). The converted inequality fails for these parameters.

### 1.7. A.10, omitted examples and practical relevance

**Lines 93 to 102, 119, 128 to 145.**

The intended quantile interpretation agrees with the probability calculation in A.10. It also agrees with the explicit inverse CDF in [arXiv 2511.04332v1, Theorem 7](https://arxiv.org/html/2511.04332v1).

There is a formal qualification concerning approximate RDP.

`ApproxRenyiLE` in `KeywordStability.lean`, lines 639 to 643, is a fixed-order definition. Definition A.5 in the paper chooses conditioning events before quantifying over orders.

The proof of `kwPTR_approxRenyi`, lines 716 to 743, uses the same events for every order above one. It conditions on the full space when the selected sets agree. Otherwise it conditions on failure. The theorem statement itself covers each fixed \(\alpha>1\). It does not include order one.

The docstring correctly says that Section 5.5 is outside the Lean proof. It needs an equally explicit statement about the literal CDF interpretation in Section 5.7.

I independently recomputed the report-only examples.

| Report location | Numerical check | Result |
|---|---|---:|
| Section 5.5 | Ordinary three-outcome \(D_2\) | 5.765125613360353 |
| Section 5.5 | Accounting expression | 4.231856216275668 |
| Section 5.5 | Advantage at total \(\delta=0.400001\) | 0.461538967410807 |
| Section 5.5 | Advantage at total \(\delta=0.300001\) | 0.325407390548380 |
| Section 5.7 | Literal Gaussian CDF shift | 0.598706229015892 |
| Section 5.7 | Unstable-gap success probability | 0.440509902200763 |
| Section 5.7 | Small-delta example advantage at 8 | 0.364670860709503 |

The ordinary divergence calculation alone does not establish failure of approximate RDP. The explicit events establish the converted DP violations.

The Section 5.5 total deltas are far from the paper's reported experimental delta. The formalized Section 5.6 example avoids that limitation.

[Section 6.1 of the paper](https://arxiv.org/html/2602.14374v1) reports 80 ensembles, total delta \(10^{-4}\) and total epsilon values \(1,2,3,5,8\). The example matches the ensemble count and total delta. Its violation persists at total epsilon 8. The internal parameter allocation and actual generator behavior remain unverified.

**Replacement for lines 101 to 102**

> This file formalizes the A.11 example in Section 5.4, the small-delta final-answer example in Section 5.6 and the repaired selection bound in Section 5.8. The original Section 5.5 example, the contiguous-candidate variant and the literal Gaussian CDF calculation in Section 5.7 are outside this formalization. The original example uses unusually large total deltas of 0.400001 and 0.300001.

**Replacement for lines 130 to 132**

> Each histogram coordinate changes by at most one. Each gap changes by at most two. For unordered keyword sets and the intended quantile shift, the threshold-two stability argument and the Gaussian Rényi calculation remain valid. `kwPTR_approxRenyi` proves the conditional guarantee for each fixed order above one. Its proof uses conditioning events independent of the order.

**Replacement for line 136**

> Theorem 5.1 relies on the accounting in Appendix A. At the printed sampling scale, the same qualification applies to the privacy parameters obtained from that accounting.

**Replacement for lines 142 to 144**

> These are worst-case examples. The small-delta example matches the reported ensemble count and total delta, and its violation persists at total epsilon 8. We did not find the complete allocation of the experimental privacy budgets to the selection and PTR steps. We have not established that any evaluated generator realizes these response collections or this final-answer event.

### 1.8. Prior art

**Lines 149 to 155.**

The reference report assigns PARTLY KNOWN to the A.11 finding and NOT FOUND to the final-answer counterexample. The calibration precedent is stronger than the current paragraph makes clear.

* [arXiv 2203.16100](https://arxiv.org/abs/2203.16100), March 2022, introduces adaptive private selection through a large histogram gap and subsequent PTR.
* [arXiv 2305.01639v2](https://arxiv.org/html/2305.01639v2), September 2023, gives \(4/\epsilon\) in Algorithm 6. Its Theorem 10 explicitly states pure DP and the same RDP guarantee. Theorem 8 displays the same cost function.
* [arXiv 2511.04332v1](https://arxiv.org/html/2511.04332v1), November 2025, gives \(4/\epsilon\) in Algorithm 3 and Theorem 8. It also specifies the inverse Gaussian CDF in Theorem 7.

I searched again on 24 December 2026 for the scale discrepancy, an explicit A.11 counterexample, a final-answer violation, corrections and public implementation evidence. I did not find an earlier public presentation of either explicit counterexample or confirmation of the experimental scale.

The phrase “the failure ... is PARTLY KNOWN” could be read as evidence that an earlier publication already identified this particular failure.

**Replacement for lines 151 to 155**

> The selection result is partly known. Algorithm 6 and Theorems 8 and 10 of arXiv 2305.01639v2 already give the scale \(4/\epsilon\) and the corresponding pure and Rényi privacy guarantees. Algorithm 3 and Theorem 8 of arXiv 2511.04332v1 also give this scale. The repaired selection guarantee follows easily from the standard exponential-mechanism argument. We did not find an earlier public report of the explicit A.11 violation at the printed scale or of the converted final-answer violation in A.12. Our search was not exhaustive.

### 1.9. Numerical labelling

**Lines 45 to 87.**

All quoted rounded numerical evaluations are correct.

| Lines | Quoted value | Status |
|---|---:|---|
| 50 | 2.42878 | Numerical, identified as a script result. |
| 51 | 1.87555 | Numerical, identified as a script result. |
| 53 | 0.38063 | Numerical, identified as a script result. |
| 67 | 0.36397 | Numerical, identified as a script result. |
| 70 | 7.27374 | Numerical, identified as a script result. |

The strict bounds involving \(10\), \(7\), \(0.35\), \(8\), \(0.1\), \(1/2\), \(2.7\), \(2.72\) and \(e^{-10}\) have Lean certificates.

The experimental numbers in lines 142 to 144 are sourced empirical settings. The original example in lines 94 to 95 is explicitly attributed to the report.

The rounded equality at line 67 should use an approximation symbol.

**Replacement for the parenthetical at line 67**

> Numerical evaluation gives \(P-e^8Q\approx0.36397\).

## 2. `DPLean/Selection/BoxNoDominatingPair.lean`

### 2.1. Domain and observer

**Lines 10 to 17, 80 to 108, 163 to 180.**

`BoxAdj` in `BoxSoftmax.lean`, lines 59 to 60, requires exactly

\[
s,s'\in[0,a]^V,\qquad |s_i-s'_i|\le b.
\]

`IsBoxDominatingPair` requires the proposed pair itself to satisfy this relation. It then quantifies over every ordered pair satisfying the same relation, on the same vocabulary, and every \(c>0\).

The class is nonempty. Identical zero vectors are admissible. The sharp ratio witnesses are also present.

The observer sees one sampled token. The event space consists of every subset of the finite vocabulary.

`finHockeyStick`, line 81, computes

\[
H_c(P,Q)=\sum_i\max(P_i-cQ_i,0).
\]

`le_finHockeyStick` and `finHockeyStick_eq_sum` prove both sides of the variational characterization. The maximizing event is

\[
S=\{i:P_i>cQ_i\}.
\]

The empty event is included. This matters when every summand is nonpositive.

`finHockeyStick_swap`, lines 100 to 108, proves the correct exchange identity for \(c>0\) and normalized laws.

No hidden observer restriction or missing mechanism class appears in these definitions.

### 2.2. Agreement with the library

**Lines 134 to 155, 169 to 180.**

`hockeyStick` in `OneDirection/RandomShift.lean`, lines 21 to 23, is the supremum over measurable events.

`Dominates` in `OneDirection/Dominate.lean`, lines 18 to 20, quantifies over every real \(\epsilon\).

`PrintedLabelDP.itemLaw` in `PostTraining/LabelDPPrintedBound.lean`, line 201, places the specified mass on each individual token.

The bridge theorem correctly assumes measurable singletons. On a finite type, every subset is then measurable.

The two conversions are

\[
c=e^\epsilon>0,\qquad \epsilon=\log c.
\]

They cover precisely the desired multiplier domain. The direction of the inequality in `isBoxDominatingPair_iff_dominates` is correct.

The equivalence does not depend on an implicit restriction to nonnegative \(\epsilon\).

### 2.3. Equality conditions

**Lines 192 to 286.**

The exact ratio bound from `BoxSoftmax.lean`, lines 67 to 68, is

\[
M=
\frac{1+(V-1)e^a}
     {1+(V-1)e^{a-2b}}.
\]

`softmax_le_of_boxAdj`, line 150 of that file, proves the bound. `softmax_attains`, line 193, supplies admissible witnesses.

`IsBoxDominatingPair.exists_softmax_eq` has genuine content. If a proposed dominating pair has maximum ratio \(c<M\), its divergence at \(c\) vanishes. The sharp witness has positive divergence at that same multiplier.

For `scores_of_softmax_eq`, define

\[
X=\sum_{j\ne i}e^{s'_j-s'_i},\qquad
Y=\sum_{j\ne i}e^{s_j-s_i}.
\]

Then

\[
\frac{P_i}{Q_i}=\frac{1+X}{1+Y},
\qquad X\le(V-1)e^a,\qquad Y\ge e^{-2b}X.
\]

For \(b>0\), the resulting upper bound is strictly increasing in \(X\). Equality forces equality in both sums. The coordinatewise inequalities must therefore all be tight.

The conclusion is exactly

\[
s_i=b,\quad s'_i=0,\quad
s_j=a-b,\quad s'_j=a\quad(j\ne i).
\]

The assumption \(V\ge2\) ensures the existence of another coordinate. The assumption \(b>0\) supplies strictness.

The theorem proves the necessary equality conditions. Direct substitution and `softmax_attains` establish attainability in the intended domain.

### 2.4. Classification and exceptional pairs

**Lines 288 to 367.**

`IsBoxDominatingPair.symm` uses the exchange identity and closure of the box under reversing neighbouring inputs.

`IsBoxDominatingPair.scores` then forces both directional extremizers. Their distinguished coordinates must differ.

The second distinguished coordinate gives \(a-b=0\). A third coordinate would give \(a-b=a\), contradicting \(b>0\).

This establishes both negative theorems.

For \(V=2\) and \(a=b\),

\[
M=\frac{1+e^b}{1+e^{-b}}=e^b.
\]

The endpoint pair has laws

\[
P=\left(\frac{e^b}{1+e^b},\frac1{1+e^b}\right),
\qquad
Q=\left(\frac1{1+e^b},\frac{e^b}{1+e^b}\right).
\]

`finHockeyStick_le_of_ratio` supplies comparison against every admissible pair.

For two labelled coordinates, `isBoxDominatingPair_iff` gives precisely these two ordered score pairs.

| First score vector | Second score vector |
|---|---|
| \((b,0)\) | \((0,b)\) |
| \((0,b)\) | \((b,0)\) |

The existential formulation does not permit additional coordinates. The hypothesis `Fintype.card ι = 2` and the two distinct indices exhaust the type.

`exists_isBoxDominatingPair_iff`, lines 357 to 367, has exactly the classification requested in Section 11.1 of the reference report.

The hypotheses \(V\ge2\) and \(0<b\le a\) are essential domain restrictions. Neither carries the classification as an assumption.

### 2.5. The interpretation for all privacy parameters

**Lines 12 to 17, 36 to 38, 54 to 57.**

This is the most important publication issue in K4.

The theorem concerns the full class of ordered score pairs. A particular decoder may realize a strict subclass through its prompts. A decoder with constant scores is an immediate example.

There is also a substantive difference between every real \(\epsilon\) and every nonnegative \(\epsilon\).

I verified the following additional counterexample in scratch Lean.

Take

\[
V=3,\qquad a=b=\log 2,
\]

and

\[
s=(\log 2,0,0),\qquad
s'=(0,\log 2,\log 2).
\]

The laws are

\[
P=(1/2,1/4,1/4),\qquad
Q=(1/5,2/5,2/5).
\]

Every coordinate probability in this box lies in \([1/5,1/2]\).

For an arbitrary admissible pair and \(c\ge1\), a singleton event has advantage at most

\[
\frac12-\frac c5.
\]

A two-element event has advantage at most

\[
\frac45-\frac c2
\le\frac12-\frac c5.
\]

The full event has advantage \(1-c\le0\). The empty event gives zero.

The displayed score pair reaches

\[
\max\left(0,\frac12-\frac c5\right)
\]

for every \(c\ge1\).

Thus one ordered pair maximizes the full nonnegative-\(\epsilon\) directional profile in this three-item box.

The same pair fails `IsBoxDominatingPair`, as the classification requires. Its absence of domination appears for smaller positive multipliers.

I proved admissibility, domination for every \(c\ge1\), and failure of full domination in `scratch/night9/codex_l9_c3/Multipliers.lean`, lines 12 to 60.

The current phrase about a single worst pair of prompts can therefore lead to a false public claim.

The references to `NucleusProfile` and `TopKProfile` also concern different sampling classes. Their principal profile statements use nonnegative thresholds.

**Replacement for lines 12 to 13**

> For every real \(\epsilon\), set \(c=e^\epsilon\). The divergence \(H_c(P,Q)\) is the smallest nonnegative additive term in the directional inequality \(P(S)\le cQ(S)+\delta\) for all events \(S\).

**Replacement for lines 36 to 38**

> For the full class of ordered neighbouring score vectors with \(V\ge2\) and \(0<b\le a\), a single pair attains the directional profile at every real \(\epsilon\) exactly when \(V=2\) and \(a=b\). The quantification includes negative \(\epsilon\). Restricting the thresholds to \(\epsilon\ge0\) can change the classification. A particular decoder may realize a smaller class of score pairs.

**Replacement for lines 54 to 57**

> The classification concerns one sampled token and assumes \(V\ge2\). Outside the binary equal-width exception, no admissible pair dominates the full box class at every positive multiplier. External dominating pairs remain possible. For \(V=1\), the output is constant and every admissible pair dominates.

I also verified the \(V=1\) assertion in scratch Lean.

### 2.6. Randomized response

**Lines 30 to 31, 49 to 50, 110 to 132.**

The comparison theorem assumes \(M>1\), normalized laws and both coordinatewise ratio inequalities.

Its coefficients are

\[
u_i=\frac{Mp_i-q_i}{M-1},
\qquad
v_i=\frac{Mq_i-p_i}{M-1}.
\]

Both collections are nonnegative. Each sums to one across output coordinates.

These are the two rows of a stochastic post-processing map. In general, \(u_i+v_i\) need not equal one for an individual coordinate.

The current mixture description is imprecise. The proof is correct.

**Replacement for lines 30 to 31 and 49 to 50**

> For \(M>1\), every pair of normalized laws satisfying \(p_i\le Mq_i\) and \(q_i\le Mp_i\) is a common stochastic post-processing of binary randomized response with odds \(M\). Its hockey-stick divergence is therefore bounded by that of randomized response. In the binary box with \(a=b\), the endpoint swap realizes randomized response with odds \(e^b\).

### 2.7. Prior art

**Lines 59 to 64.**

The attribution is accurate.

[ArXiv 2610.17249v1, Appendix A.1](https://arxiv.org/html/2610.17249v1), dated 12 October 2026, explicitly uses the two directional privacy-loss endpoints to exclude a dominating experiment within the unrestricted bounded-range class.

The earlier [arXiv 1909.13830, Section 3.1](https://arxiv.org/html/1909.13830) develops the generalized randomized-response comparison for bounded-range mechanisms. It also describes the ordinary randomized-response extremizer for pure DP.

I searched again for a finite-vocabulary softmax classification, an internal dominating pair for clipped logits, and the exact binary exception. I did not find an earlier explicit statement of this finite-box classification.

The FOLLOWS EASILY assessment is justified by an additional short argument.

Every admissible softmax pair has log-likelihood-ratio range at most \(2b\). An internal dominating pair must reach both \(\log M\) and \(-\log M\). Consequently,

\[
2\log M\le2b.
\]

Using the exact box value of \(M\), this is equivalent to

\[
(V-1)e^a\le e^b.
\]

Since \(V\ge2\) and \(a\ge b\), equality requires \(V=2\) and \(a=b\).

The Lean proof gives the stronger coordinatewise equality conditions as well.

The existing prior-art paragraph is suitable for publication. A more precise attribution is available.

**Replacement for lines 61 to 64**

> The classification follows easily from the two-direction endpoint argument in Appendix A.1 of arXiv 2610.17249v1 and the sharp softmax likelihood-ratio bound for the finite box. The randomized-response comparison has precedents in arXiv 1909.13830, Section 3.1. To our knowledge, the precise finite-box exception \(V=2,\ a=b\) has no earlier explicit statement in the sources we examined.

The module correctly limits itself to one sampled token. Section 11.2 of the reference report contains an additional composition argument. The module makes no claim about that argument.

### 2.8. Numerical grid check

**Lines 66 to 67.**

I located the working calculation in `scratch/night9/k4_pair/check.py` and independently reproduced its grids.

The check compares all admissible ordered score pairs on each grid at seven selected multipliers. I also independently checked simultaneous attainment of the two directional ratio endpoints.

| \(V\) | \(a\) | \(b\) | Admissible ordered pairs | Simultaneous numerical maximizers |
|---:|---:|---:|---:|---:|
| 2 | 1 | 1 | 194481 | 2 |
| 2 | 0.5 | 0.5 | 194481 | 2 |
| 2 | 1 | 0.5 | 109561 | 0 |
| 2 | 2 | 0.7 | 67081 | 0 |
| 3 | 1 | 1 | 117649 | 0 |
| 3 | 1 | 0.5 | 226981 | 0 |
| 3 | 2 | 0.5 | 59319 | 0 |

The numerical counts are correct. The script checks finitely many multipliers. The universal quantifier comes from the Lean proof.

The statement about \(V=1\) is an elementary mathematical consequence. The main module contains no separate theorem for it. The scratch proof establishes it directly.

The classification's numbers \(V=2\), \(V\ge3\), the two ordered endpoint pairs and the odds \(e^b\) are all supported by the formal results.

**Replacement for lines 66 to 67**

> A numerical check enumerated the admissible ordered pairs on seven score grids with \(V=2\) or \(V=3\). It compared seven positive multipliers on each grid. Exactly two pairs maximized every tested divergence on each binary grid with \(a=b\). No pair did so on the other tested grids. The Lean classification covers every positive multiplier.

## 3. Extremum statements and vacuity

Neither audited file contains an `IsGreatest`, `IsLUB` or `IsLeast` statement.

The relevant extremum constructions have the following domains.

| Construction | Quantification and nonemptiness |
|---|---|
| FindBestK normalization | Every retained candidate in the fixed finite set \(K\). Normalization requires `K.Nonempty`. |
| FindBestK pure-DP event bound | Every `Finset K`. The empty candidate case is trivial. |
| FindBestK RDP witnesses | Every candidate receives strictly positive mass. The example has two candidates. |
| Final-answer violation | One measurable Boolean event under a specified permissible generator. |
| Finite hockey-stick maximum | Every token subset, including the empty set. The positive-difference event attains the maximum. |
| Internal dominating pair | One admissible ordered score pair must dominate every admissible ordered score pair at every \(c>0\). |
| Maximum likelihood ratio | Every individual token. Finiteness and nonemptiness give a maximizing coordinate. The existing sharpness theorem supplies an admissible extremizer. |

No main counterexample or classification is vacuous. No hypothesis assumes the desired failure or the desired classification.

## 4. Compilation and axiom audit

I checked both original files individually using the prescribed Lean flags. Both completed successfully. I also imported both modules together in the scratch audit.

I ran `#print axioms` on every public theorem in the two files.

| Group | Theorems checked | Axioms |
|---|---:|---|
| FindBestK law, integral and sensitivity | 5 | `propext`, `Classical.choice`, `Quot.sound` |
| Finite Rényi conversion | 2 | Same three |
| General and repaired calibration | 5 | Same three |
| Selection counterexample | 4 | Same three |
| Final-answer counterexample and conversion | 3 | Same three |
| Finite hockey-stick results and measure bridge | 5 | Same three |
| Dominating-pair results and classification | 10 | Same three |

I also queried the private declarations directly through Lean's `collectAxioms`, the operation underlying `#print axioms`.

| Private lemma | Lines | Axioms |
|---|---|---|
| `gaps_example40` | 447 to 452 | `propext`, `Classical.choice`, `Quot.sound` |
| `gaps_example80` | 454 to 459 | `propext`, `Classical.choice`, `Quot.sound` |

Both `decide +kernel` proofs introduce no additional axiom. No audited declaration depends on `sorryAx` or a native evaluation axiom.

The additional scratch proofs of quantile existence, the two \(V=N\) instances, final-answer normalization, singleton domination and the three-item threshold distinction also passed with the same three standard axioms.

All audit files are under `scratch/night9/codex_l9_c3/`. The two reviewed source files remain unchanged. I did not run `lake build`.