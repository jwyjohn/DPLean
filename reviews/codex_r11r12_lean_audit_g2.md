# codex review (audit of rounds 11 and 12, part g2: theorems U1, U2, V3 of round 11), 29 December 2026

> Note for this repository: this is the original text of the review. The reviewer's own check files (the paths that start with `work/`), the files in `scratch/` and other working files are not in this repository. After the review, an independent instance of another model (Claude Opus 5.6) checked each finding again, and the text of the Lean files and of the documents was corrected; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files and documents at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. This audit had eight parts. The sixth part (theorems I1, I2, I3 of round 12) did not finish, so it has no report.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

> Correction (29 December 2026, added by the coordinator): the value 0.02184012658 in Section 2.8 ("Smaller graph event probability, lower bound") is not a valid lower bound. It counts only one kind of collision; the true value is at most 0.02148 (`opus_scan13_graphmech_check.md`, Section 2.4). The conclusion of Section 2.8 does not depend on this number: `DPLean/MultiAttribution/FrequencyClippingMechanism.lean` now proves the example in Lean.

| Item | Verdict | Severity | Finding |
|---|---|---|---|
| U1, Proposition 4.1 | OK | | The constructed batches refute the stated sensitivity bound under recomputation. |
| U1, Algorithm 1 | OK | | The six-tuple example gives exactly \(3C/2\). |
| U1, sampling and observation | PROBLEM | moderate | The document confuses the intermediate noisy sum with the published model. It also overstates the sampling constraints. |
| U1, general sensitivity theorems | OK | | The maxima are attained. The removal relation and total frequency cap are essential. |
| U1, harmonic rule and optimality | PROBLEM | moderate | The comparison at equal noise needs \(K\ge2\). Some prose also needs a positive scale or a unit-scale convention. |
| U1, replacement and noise | PROBLEM | moderate | The examples establish larger sensitivity. They do not establish a necessary increase in noise for every privacy analysis. |
| U1, Corollary 4.1 | PROBLEM | serious | The prose misidentifies the privacy guarantee and omits the mechanism-level argument needed for the claimed violation. |
| U2 A, exact maxima | OK | | Both formulas are correct for the specified free logits and gradients. |
| U2 A, attribution to Lemma 4.5 | PROBLEM | serious | The docstring confuses the printed hypotheses of Theorem 4.2 with quantities used in its appendix. |
| U2 A, smooth cosine embeddings | PROBLEM | moderate | The claimed suprema are mathematically defensible. The text omits essential restrictions and the construction. |
| U2 A, fixed-size sampling | PROBLEM | moderate | Fixed batch size alone does not imply the claimed coupling. |
| U2 B, counterexample | OK | | The one-step failure holds for constants uniform in batch size. The example uses the actual two-direction loss. |
| U2 B, model and quantifiers | PROBLEM | moderate | `PrintedOneStep` differs from the paper in several directions. The counterexample survives those differences. |
| U2 B, sufficient noise | OK | | The one-step theorem has meaningful hypotheses and the stated constant. |
| U2 B, sensitivity at batch size one | PROBLEM | moderate | The stated \(2c\) change is impossible for the singleton contrastive loss. |
| U2 B, prior work | PROBLEM | moderate | The cited earlier lemma prints the formula for particular algorithms. The text attributes a broader theorem to it. |
| V3, printed guarantee | OK | | The paper's user-level upper bound is valid for the specified observation model. |
| V3, exact pure parameter | OK | | The least parameter is exactly \(N\min(B,m-B)\varepsilon\). |
| V3, exact curves | OK | | The reversal and polynomial formulas have the intended quantifiers. |
| V3, general mechanisms | PROBLEM | moderate | The document presents sufficient conditions as necessary. It omits restrictions on the other mechanisms. |
| V3, strict improvement | PROBLEM | minor | Two document summaries omit conditions on \(N\) and \(\varepsilon\). |
| V3, prior work | PROBLEM | moderate | A classical rearrangement theorem directly gives the reversal result for the paper's mechanism, even for independent products. Adaptive composition of dominating pairs is also known. |
| Numerical checks | OK | | All displayed numerical examples were reproduced, including the two approximate privacy curves. |
| Publication and review metadata | PROBLEM | minor | Several historical assertions cannot be verified from the supplied material. One assertion about the availability of code conflicts with the paper's text. |

## 1. Scope and references

I use the following abbreviations for file locations.

| Abbreviation | File |
|---|---|
| U1 | `DPLean/MultiAttribution/FrequencyClipping.lean` |
| U2 | `DPLean/Noise/LogitLossSensitivity.lean` |
| V3 | `DPLean/PostTraining/ReversedRanking.lean` |
| D | `docs/数据处理、误差反馈、模型合并与推测解码.md` |

I read the specified HTML versions of all four main papers. I also read the relevant passage of the first version of the Dp-CLIP paper.

I used the supplied compilation and axiom facts. I did not run Lean or consult earlier reviews. I wrote and ran `work/check.py` for independent calculations. I did not change the library or documents.

The replacement sentences below are in English. Each is intended to replace the indicated passage in the public text.

## 2. U1 — Frequency clipping

### 2.1 Proposition 4.1 and Algorithm 1

**U1 lines 7–26, 93–110, 1183–1264 and 1289–1375. D lines 26, 54 and 206–225.**

The source is [arXiv 2506.08347v3, Sections 4.1 and 4.2 and Appendix A](https://arxiv.org/html/2506.08347v3).

I verified the following details.

- Proposition 4.1 uses the maximum frequency without the factor two.
- Algorithm 1 explicitly computes frequencies from its input batch. Its clipping expression includes the factor two.
- The proposition's right side is \((1+|\mathcal B_-(u)|)C\).
- The final comment in Algorithm 1 gives the bound \(C\).
- Section 4.1 removes positive tuples and replaces occurrences of the removed node in surviving negative positions.
- Equation (4) of Appendix A omits changes to the clipped contributions of surviving tuples that do not contain the removed node.

The reading that frequencies are recomputed is well supported. The docstring and D both identify it near the beginning.

`freqClip` and `algorithmOne` use the library's radial clipping operation, defined in `Core/Sensitivity.lean:78`. The gradient is a function of the tuple. A surviving unchanged tuple keeps its original raw gradient.

The finite examples are genuine.

| Example | Original maximum frequency | Surviving maximum frequency | Proposition change | Algorithm change |
|---|---:|---:|---:|---:|
| Three tuples, \(k=1\) | 2 | 1 | \(3C/2\) | \(3C/4\) |
| Six tuples, \(k=4\) | 2 | 1 | \(3C\) | \(3C/2\) |

The removed node has negative count zero in both examples. The positive degree cap can be one. Both examples satisfy every larger positive degree cap.

In the six-tuple example, give the deleted tuple a sufficiently long positive gradient. Give the five surviving tuples sufficiently long negative gradients. All six changes then have the same sign.

The three-tuple example refutes Proposition 4.1 alone. The prose correctly distinguishes this.

`not_algorithmOneSensitivity` and `not_propositionFourOne` require \(C>0\) and a nontrivial real normed space. Neither theorem is vacuous.

**Publication wording**

U1 lines 14–23 and D lines 208–220 are substantively correct. The following wording makes the scope explicit.

> For arbitrary tuple gradients, \(C>0\), \(k=4\), and any positive degree cap \(K_+\ge1\), the inequality as printed fails for these parameters and this reading, in which each batch recomputes its frequencies.

For the additional proposition example at \(k=1\):

> Proposition 4.1 also fails under the same reading with one negative node and three tuples.

### 2.2 Sampling constraints and the observer

**U1 lines 97–106, 1183–1187 and 1215–1230. D lines 208 and 215.**

`ValidBatch` requires exactly \(k+2\) distinct nodes in each tuple. It requires distinct unordered positive edges and restricts negative nodes across the batch.

The paper's Algorithm 2 draws negative nodes without replacement from the graph's node set. It then pairs each one with a randomly chosen endpoint of the positive edge. The sampling instructions do not explicitly exclude draws equal to an endpoint of the same tuple. Section 4.2 even acknowledges that negative sampling can produce true positive edges.

`EdgeTuple` also omits the choice of endpoint for each negative edge. The representation retains the information used to compute frequencies. It does not retain every input to the paper's loss.

These differences do not invalidate the examples. They use a restricted class of possible batches. Suitable endpoint choices can realize them.

D line 208 says that the observer sees the noisy sum. Algorithm 3 adds noise, divides by the batch-size parameter, updates the model and returns the final model. The sensitivity statements concern a deterministic quantity before these operations.

**Replacement for U1 lines 97–106 and D line 215**

> The examples use a restricted class of batches with distinct positive edges, distinct nodes within each tuple, the stated positive degree cap, and negative nodes sampled without replacement. The representation omits the choice of positive endpoint used to form each negative edge.

**Replacement for D line 208, observer sentence**

> The sensitivity statements concern the clipped sum before noise. Algorithm 3 uses a scaled noisy sum internally and releases the final model.

### 2.3 What remains valid with fixed radii

**U1 lines 28–29 and 1377–1459. D lines 54, 208 and 221.**

`fixedNorms_change_le` uses the original batch \(S\) and original tuple map \(T\) to compute both sets of radii. This includes the radius of a tuple whose negative node changes.

`fixedNorms_algorithmOne_le` additionally uses `ValidBatch` for the original batch to get `negCount ≤ 1`.

The inequalities are correct. There is a qualification concerning their use as a privacy mechanism. Computing both radii from the original batch is a comparison between two inputs with a shared reference. A mechanism run separately on two inputs needs a well-defined way to obtain that reference.

**Replacement**

> Both bounds hold when the two sums use the radii computed from the original batch, including the original radii of tuples whose negative nodes change. These comparison inequalities do not establish privacy for a procedure that computes the reference radii from private data.

### 2.4 General removal model and exact values

**U1 lines 35–72, 139–156, 197–249, 379–439, 628–656, 891–981, 1548–1559 and 1609–1625. D lines 227–240.**

The general removal model is coherent.

`removalChanges` quantifies over finite batches, entity assignments, gradient assignments and the removed entity. It requires exactly \(r\) different entities per record and frequency at most \(K\) across all positions.

The indices distinguish different records with identical entity sets. This is appropriate for the stated general problem.

`removeEntity` deletes every record containing the entity. It never replaces a negative node. The same gradient function is used on the remaining records.

The set allows an absent entity, which gives change zero. The tree examples establish attainment for entities that are present. The allowed zero change creates no problem.

For a nontrivial real normed space, the following maxima agree with the Lean statements.

| Rule | Maximum change | Conditions |
|---|---|---|
| `maxRule` | \((1+K(r-1)/2)C\) | \(r\ge1,\ K\ge2\) |
| `halfMaxRule` | \((1+K(r-1)/2)C/2\) | \(r\ge1,\ K\ge2\) |
| `harmonicRule` | \(C\) | \(r\ge2,\ K\ge1\) |
| `mixRule` | \(C\) | Same conditions, \(0\le\lambda\le1\) |
| Constant rule | \(C\) | The case \(\lambda=0\) |

The upper bounds for the specified rules allow at most \(r\) entities. The exact sets require exactly \(r\).

`exists_gradient_change_eq` is important. It requires nonnegative weights on both batches. It constructs gradients independently for the records and uses a common unit direction. The upper bound on the weight change therefore gives an actual maximum for the specified rules.

The paper model and the general removal model are distinguished correctly in D lines 246–249. The overview in D line 26 could convey this distinction more directly.

**Replacement for D line 26, second part**

> In a separate removal model with exactly \(r\) distinct entities per record and a total occurrence cap \(K\), the reciprocal maximum rule has sensitivity \((1+K(r-1)/2)C\) for \(K\ge2\), and the harmonic rule has sensitivity \(C\) for \(K\ge1\), with \(r\ge2\).

**Replacement for D line 227, definition of \(t\)**

> Here \(t\) counts the entities of the record whose frequency in the entire batch is at least two.

### 2.5 Optimality, calibration and zero scale

**U1 lines 49–76, 987–1102, 1483–1498, 1520–1524, 1564–1607 and 1627–1636. D lines 227–239.**

There are three distinct issues.

**First, the equal-noise comparison needs \(K\ge2\).**

U1 lines 74–75 state the strict comparison for \(r\ge3\). The introductory range permits \(K=1\).

At \(K=1\), every feasible frequency is one. Both the constant rule and the reciprocal maximum rule equal one. Their actual sensitivities are equal.

`maxRule_calibrated_lt` remains a correct numerical inequality at \(K=1\). Its divisor is then larger than the actual sensitivity of `maxRule`. The theorem comment at lines 1594–1595 explains this. D line 237 correctly adds \(K\ge2\).

**Replacement for U1 lines 74–75**

> For \(r\ge3\) and \(K\ge2\), rescaling each rule to unit sensitivity makes the reciprocal maximum rule strictly smaller than the constant rule at every feasible frequency multiset.

**Second, optimality uses unit scale.**

`IsUnitRule` requires nonnegativity on `PossibleFreqs` and a change at most one at \(C=1\). The prose in D line 238 permits rules merely satisfying a bound at the previously introduced \(C\ge0\).

At \(C=0\), every rule gives a zero clipped sum. A sensitivity constraint at that single scale imposes no useful restriction on its weights.

The table headings also divide by \(C\), while permitting zero.

**Replacement for U1 lines 49–52 and D lines 227–229**

> The change formulas hold for \(C\ge0\). The table gives the coefficients multiplying \(C\). Optimality compares rules at \(C=1\).

**Replacement for D line 238**

> We compare symmetric rules that are nonnegative on feasible frequency multisets and have sensitivity at most one at \(C=1\).

**Third, the optimality domain needs to remain explicit.**

The result for \((a,1,\ldots,1)\) is unconditional within the unit-rule class. The comparison at all feasible frequency multisets requires equality at the isolated record.

`not_exists_largest_unitRule` proves nonexistence of a pointwise greatest feasible rule. It does not assert that no optimal rule exists for a particular utility criterion.

The floor theorem `IsUnitRule.le_mixRule_ones` also quantifies only over `PossibleFreqs`.

**Replacement for U1 lines 63–69**

> All comparisons concern multisets of exactly \(r\) frequencies between one and \(K\). Every unit rule is bounded by the harmonic rule on \((a,1,\ldots,1)\). A unit rule attaining the harmonic value at the isolated record is bounded by it on every feasible multiset. For \(K\ge2\), no unit rule is pointwise greatest on the entire feasible domain.

U1 line 62 and D line 239 use the example \((K,2,\ldots,2)\). It is feasible only for \(K\ge2\).

**Replacement**

> For \(K\ge2\), the harmonic weight is zero at \((K,2,\ldots,2)\). For \(0\le\lambda<1\), the mixture has weight at least \((1-\lambda)/K\).

Two local docstrings also need small qualifications.

**U1 line 447**

> Passing to a smaller batch cannot increase the load of a record.

**U1 line 1063**

> On feasible frequency multisets, for \(r\ge2\), \(K\ge1\) and \(t\ge0\), the mixture has weight at least \((1-t)/K\).

### 2.6 Removal of one record

**U1 lines 70–72 and 1644–1828. D line 240.**

`recordChanges` requires the particular deleted record to belong to the batch. It quantifies over the same fixed entity assignments and gradient assignments as the general model.

Both sets are nonempty.

The harmonic maximum is

\[
\frac{1+H_{K-1}/(r-1)}K C.
\]

One isolated record attains it. The stated upper bound \(C\) follows for \(r\ge2,\ K\ge1\).

The reciprocal maximum rule has maximum \((r+1)C/2\) for \(K\ge2\). A record with \(r\) distinct entities, each shared with one additional record, attains it.

These statements match the text.

### 2.7 Replacement examples and noise

**U1 lines 112–116. D lines 246–247, 313 and 644.**

I constructed valid batches independently.

For five positive occurrences of \(u\) and one negative occurrence, use fresh other entities. Delete the five positive tuples. Replace \(u\) in the remaining tuple with a fresh entity.

The six original harmonic weights are each \(1/6\). The new isolated record has weight

\[
\frac{1+H_5/5}{6}=\frac{437}{1800}.
\]

The change with suitable opposite gradients is

\[
1+\frac{437}{1800}
=\frac{2237}{1800}
=1.2427777778.
\]

For the 31-tuple example, give each of the five positive tuples five other entities. Give each of those 25 entities an additional record. Add the tuple with \(u\) as a negative node.

The change under Algorithm 1 is

\[
\frac5{12}+\frac{25}{4}+\frac1{12}+\frac12
=\frac{29}{4}.
\]

Both numerical assertions are correct. The examples also distinguish total cap six from positive degree cap five.

The claim that noise must be larger is broader than either result. These calculations disprove a sensitivity bound \(C\) for that relation. A necessary noise lower bound depends on the mechanism, observer and privacy criterion.

**Replacement for U1 lines 112–116 and D lines 246–247 and 313**

> Under negative-node replacement, a positive degree cap of five and four negative nodes permit a harmonic-rule change of approximately \(1.243C\) with total cap six. A separate valid batch of 31 tuples gives an Algorithm 1 change of \(29C/4\). These are numerical examples outside Lean. They rule out using \(C\) as a global sensitivity bound for the harmonic rule under this relation.

### 2.8 Corollary 4.1 and the sampling-rate claim

**U1 lines 28–31 and 118. D lines 26, 54, 208, 248, 312 and 644.**

This is the most consequential U1 publication issue.

[Corollary 4.1 and Equation (3)](https://arxiv.org/html/2506.08347v3) give a Rényi privacy bound. Section 5.1 subsequently uses composition and conversion to approximate DP.

The text calls the corollary the final \((\varepsilon,\delta)\) bound. It also infers failure of that bound from a deterministic change of \(7C/4\).

A large change in a particular pair of batches does not suffice. The output laws average over sampling. In addition, Algorithm 3 defines its positive sampling rate using the number of capped edges. With the same supplied batch-size parameter, neighbouring graphs can have different rates.

The numerical \(7C/4\) change is reproducible. Use five edges \((u,v_i)\) and five edges \((v_i,w_i)\). Give every tuple fresh negative nodes. With appropriately signed gradients, the change is

\[
5\left(\frac1{10}\right)+5\left(\frac12-\frac14\right)
=\frac74.
\]

I also checked a separate mechanism-level example. It supports a qualified claim about the printed Rényi bound.

#### Independent numerical check of the corollary

Use one update, public fixed initialization and a known positive learning rate. Assume arbitrary gradients determined by the positive edge. Start with already capped graphs. Take \(C=1,\ \sigma=1/2,\ k=4,\ K_+=5\).

Use the ten edges above. Add 9,995 disjoint edges of gradient zero. Set the total number of nodes to \(10^7\), including isolated nodes. Use batch-size parameter \(b=10,000\).

The larger graph has 10,005 edges. The smaller graph has 10,000. Their sampling rates are \(10000/10005\) and one.

Assign gradient \(+1\) to the five deleted edges and \(-1\) to the five surviving special edges.

The observer can recover the noisy sum from the one-step model. Consider the event that this sum is below \(-3.5\).

On the smaller graph, the probability that none of the 40,000 negative draws contains one of the ten special surviving nodes is at least

\[
1-\frac{40000\cdot10}{9999999}.
\]

On that event the deterministic sum is \(-2.5\).

On the larger graph, let \(s\) be the number of sampled edges incident to \(u\). Conditional on \(s\), the deterministic sum is at least

\[
\frac{s}{2\max(s+1,3)}-\frac{s}{4}-\frac{5-s}{2}.
\]

This bound allows all possible negative draws. Averaging the corresponding Gaussian tails over the binomial law of \(s\) gives the following numerical bounds.

| Quantity | Numerical value |
|---|---:|
| Smaller graph event probability, lower bound | 0.02184012658 |
| Larger graph event probability, upper bound | \(5.0097860\cdot10^{-8}\) |
| Lower bound on \(\log(P(A)^2/Q(A))\) | 9.16127489 |
| Upper bound from Equation (3) at order two | 4 |

The event lower bound follows from Cauchy–Schwarz. Even dividing the log moment by two, as in the paper's displayed Definition 3.3, gives more than four.

This calculation uses a particular reading of the update, already capped graphs and constructed gradients. It is outside Lean. The rates are far from the default \(10^{-5}\).

I did not reproduce the earlier search at the default sampling rate. The text supplies neither its tested family nor its computational procedure.

**Replacement for U1 lines 28–31 and D line 248**

> Corollary 4.1 gives a Rényi privacy bound. The Lean file establishes no result about this bound or its conversion to \((\varepsilon,\delta)\)-DP. A constructed batch gives a change of \(7C/4\). A separate numerical comparison of the one-step output laws gives a violation of the printed Rényi bound for already capped graphs, arbitrary tuple gradients and sampling rates close to one. The default rate \(10^{-5}\) remains unresolved.

The mechanism-level calculation must accompany that sentence.

**Replacement for D lines 26, 54, 208, 312 and 644, concerning the final guarantee**

> The sensitivity counterexamples alone do not settle the sampled privacy guarantee. The guarantee at the paper's default sampling rate remains unresolved.

### 2.9 U1 prior work

**U1 lines 120–127. D lines 242 and 626.**

The cited precedents are relevant.

- [Calibrating Data to Sensitivity in Private Data Analysis, Section 1](https://arxiv.org/html/1203.3453) explicitly gives reciprocal maximum degree weighting for triangles under edge privacy.
- [Efficiently Estimating Erdős–Rényi Graphs with Node Differential Privacy, Section 3.1](https://arxiv.org/html/1905.10477) defines vertex weights using degree deviations.
- [Scalable Private Partition Selection via Adaptive Weighting, Definition 3.1](https://arxiv.org/html/2502.08878) compares weights computed on neighbouring datasets.
- [It's My Data Too, Section 3.1](https://arxiv.org/html/2503.03622) discusses multi-user records and fixed-graph privacy.
- [Scalable Contribution Bounding to Achieve Privacy, Sections 1 and 2](https://arxiv.org/html/2507.23432) gives another relevant precedent for limiting multiple owners' contributions.

Appendix F of the tested paper explicitly discusses more general functions of occurrence frequency.

My searches on 2026-12-29 did not find the exact harmonic formula, its isolated-record optimality theorem, the stated exact removal sensitivities, or an earlier public account of the two failed inequalities.

**Replacement for the novelty sentences**

> Degree-dependent weighting and contribution bounding are known, including reciprocal maximum degree weighting for triangles in wPINQ. We did not find these exact removal sensitivities, the harmonic rule, its isolated-record optimality result, or an earlier public account of these two sensitivity counterexamples. The search was incomplete.

## 3. U2 A — Clipped logit gradients

### 3.1 Exact extrema and their domains

**U2 lines 40–56, 175–207, 369–446, 450–475 and 614–645. D lines 256–277.**

The two `IsGreatest` statements are substantive.

The fixed batch \(S\) contains the distinguished record \(r\). The ambient space is nontrivial. The temperature is positive and the clipping radius is nonnegative.

For removal, the set quantifies over one logit matrix and one vector matrix. Both are restricted to \(S\setminus\{r\}\) on the smaller batch. The softmax denominators are recomputed.

For replacement, the set quantifies over two logit matrices and two vector matrices. They must agree outside row \(r\) and column \(r\). There is no requirement that they arise from a common underlying encoder.

The bounds on all ambient indices are harmless. Values outside the finite batch can be extended by zero.

The maxima are

\[
D=2B\left(1-p_{\min}+(n-1)p_{\max}\right),
\]

\[
R=2B\left(2(1-p_{\min})+(n-1)p_{\max}\right).
\]

The difference is \(2B(1-p_{\min})\).

The corner matrices give explicit witnesses. The largest values are attained as claimed. `cornerLogit_eq_inner` realizes the logits as inner products of unit vectors. It does not simultaneously realize the prescribed gradients as derivatives of those vectors.

`norm_clippedGrad_sub_le` correctly passes from raw vectors to clipped vectors. `hasDerivAt_rowLoss` establishes the derivative with respect to one logit. Neither theorem identifies the entire vector matrix with gradients of a specified encoder.

**Replacement for D lines 267–272, introductory sentence**

> Fix a nonempty batch and a distinguished record. Let \(\tau>0\), \(B\ge0\), and let the vector space be nontrivial. The following maxima are over arbitrary bounded logits and gradient vectors. Removal preserves the surviving entries. Replacement allows changes only in the distinguished row and column.

### 3.2 Theorem 4.2, Corollary 4.3 and Lemma 4.5

**U2 lines 14–25, 79–80, 202–203, 664–708 and 141–142. D lines 27, 55, 256, 274–276, 288, 304 and 627.**

The relevant source is [arXiv 2310.03104v2, Section 4.1 and Appendix A](https://arxiv.org/html/2310.03104v2).

The formula in `printedSens` at \(\tau=1\) matches Equation (6) multiplied by \(B\).

The attribution needs correction.

**Theorem 4.2's displayed Equation (4) defines \(G_2\) with an upper summation index of \(n\).** The proof of Lemma 4.5 uses \(n-1\) in Equation (9).

For a common logit vector, the printed sum over all \(n\) rows is

\[
\sum_{i=1}^{n}|p_n-\mathbf1_{\{i=n\}}|
=1+(n-2)p_n.
\]

Its maximum is \(1+(n-2)p_{\max}\).

For the sum over the surviving \(n-1\) rows, the maximum is \((n-1)p_{\max}\).

For independent row vectors, the corresponding full-column maximum would be \(1-p_{\min}+(n-1)p_{\max}\).

Consequently, U2 line 25 incorrectly labels \((n-1)p_{\max}\) as the maximum of the printed \(G_2\) quantity.

There is a second discrepancy. The HTML statement of Theorem 4.2 displays a bound on \(\|Z_X^{ij}\|_2\). The intended proof uses a bound on gradients. **Corollary 4.3 and Equation (5) explicitly state the clipped-gradient construction.** They are the appropriate direct references for the Lean quantity.

Lemma 4.5 states an inequality involving the constants in the theorem. Lean compares a sensitivity with the numerical expression obtained by substituting that inequality. It does not define Equation (4) and negate the existence of all possible triples \(G_1,G_2,L\).

The distinction matters for publication.

**Replacement for U2 lines 14–18 and D lines 256 and 274**

> In arXiv 2310.03104v2, Corollary 4.3 gives a sensitivity bound for the clipped-gradient sum in Equation (5). Combining it with Lemma 4.5, Equation (6), gives \(2B(1+(n-2)p_{\max})\) at temperature one. We test this resulting sensitivity inequality for deletion of one record.

**Replacement for U2 lines 20–25 and D lines 27, 55 and 304**

> For every \(n\ge2\) and \(B>0\), the inequality as printed fails for these parameters and this reading, which permits different similarity profiles in different rows. The three separate contributions in the appendix's deletion decomposition are bounded by \(2(1-p_{\min})\), \((n-1)p_{\max}\), and \(p_{\max}\). The printed Equation (4) includes an additional row in its definition of \(G_2\).

**Replacement for D line 627**

> We compared the clipped-gradient sum with Corollary 4.3, the combined numerical bound in Lemma 4.5, and the sensitivity formula in Algorithm 1 of arXiv 2310.03104v2.

### 3.3 The role of different rows

**U2 lines 74–80 and 141–142. D lines 288 and 303.**

The mathematical explanation is correct with a qualification.

For different rows, the deleted row can have \(p_{rr}=p_{\min}\), while all other rows have \(p_{ir}=p_{\max}\).

If the relevant probabilities in the deleted column are identical across rows, the deletion bound becomes

\[
2B(1-p+(n-1)p)=2B(1+(n-2)p).
\]

This is bounded by the printed expression.

Identical similarity vectors are a sufficient condition. They are stronger than needed.

The paper's proof uses one generic vector \(z\) to combine the bounds. The paper's model itself allows a different similarity profile for each row.

**Replacement for U2 lines 141–142 and D line 303, common-row sentence**

> The printed numerical deletion bound holds when the probability assigned to the deleted column is the same in every row. The appendix combines its three contributions using one common logit vector. The model in Equation (1) permits different row profiles.

### 3.4 Algorithm 1

**U2 lines 22–24 and 705–708. D line 276.**

Algorithm 1 uses \(nL\). This is verified in the paper's pseudocode.

The statement

\[
\texttt{printedSens}(n,1,B)+Bp_{\max}<D
\]

is correct for the indicated parameter range. It results from substituting the common-vector expressions in the appendix and maximizing their combined value.

Algorithm 1 accepts sensitivity constants as inputs. Its formula can also be evaluated using other valid constants. The Lean theorem does not show that every choice of Algorithm 1's constants fails.

**Replacement for the theorem comment at U2 lines 705–706 and D line 276**

> Substituting the common-vector expressions from the proof of Lemma 4.5 into Algorithm 1's formula and maximizing their sum gives \(\texttt{printedSens}(n,1,B)+Bp_{\max}\). This value is below the exact deletion sensitivity for every \(n\ge2\) and \(B>0\).

### 3.5 Smooth cosine embeddings

**U2 lines 20–21, 52–53 and 137–140. D lines 303 and 645.**

The stated supremum claim is stronger than the Lean theorem. I checked it independently.

For \(n\ge2\), \(B>0\) and \(\tau>0\), consider unrestricted smooth unit embeddings with arbitrarily large parameter derivatives.

Use planar angles. Let \(u>0\) be small. At the evaluation point let the ordinary image angles be zero, the distinguished image angle be \(\pi\), the ordinary report angles be \(\pi+u\), and the distinguished report angle be \(u\).

The similarities are exactly the corner sign matrix multiplied by \(\cos u\).

Choose ordinary image and report angular velocities \(2v\) and \(v\). Give the distinguished image and report the same respective velocities. The derivative of each similarity has the required sign and magnitude \(v\sin u\).

For replacement, change the distinguished image velocity to zero and the distinguished report velocity to \(3v\). This reverses the required signs in the distinguished row and column and preserves all other gradients.

Choose \(v\) sufficiently large for clipping. Let \(u\) tend to zero. Both sensitivities approach the Lean maxima. The construction can be implemented on distinct inputs of one encoder.

At an exact cosine value \(1\) or \(-1\), a differentiable cosine has zero derivative. The nonzero extrema therefore cannot be attained in this smooth model.

There are exceptions omitted by the text. At \(B=0\) both maxima are zero and attained. At \(n=1\) both are also zero and attained. A fixed encoder family with bounded derivatives need not approach the extrema.

**Replacement for U2 lines 137–140 and D line 303**

> For \(n\ge2\), \(B>0\) and \(\tau>0\), the same values are suprema over unrestricted smooth planar unit embeddings with arbitrarily large parameter derivatives. They are unattained because the cosine derivative vanishes at similarity \(1\) and \(-1\). This argument is outside Lean. It gives no tightness claim for a fixed encoder family.

**Replacement for D line 645**

> The smooth cosine supremum has no Lean proof here. The library also leaves the effect of a fixed encoder family, sampling and noise unresolved.

### 3.6 Fixed-size batches and observation

**U2 lines 58–59. D lines 256, 279 and 307.**

The statement that fixed-size sampling gives batches differing by a replacement is too broad.

Under a common-index coupling for replacement adjacency, the batches are identical if the changed index is absent. Otherwise they differ by one replacement. Independent draws can differ at many indices.

The source paper defines dataset adjacency by addition of a record in Section 2.1. Its Algorithm 1 samples a fixed-size batch and returns a model. A comparison of the two sampled batches requires a sampling law and a coupling.

**Replacement for U2 lines 58–59 and D line 279**

> For fixed-size sampling under dataset replacement, a common-index coupling gives identical batches when the changed index is absent and one replacement when it is present. The replacement maximum applies to the latter case. A privacy guarantee for the sampled mechanism requires a separate analysis.

**Replacement for D line 256, observer sentence**

> The calculation concerns the deterministic clipped-gradient sum before noise. Algorithm 1 uses the noisy gradient internally and returns an embedding model.

D line 307 says that the reviewers did not find the code. [Section 5 of the specified HTML version](https://arxiv.org/html/2310.03104v2) contains an explicit code link. I did not open that repository.

**Replacement for D line 307**

> Section 5 gives a code link. This analysis does not verify which sensitivity constants were used by the implementation or establish a privacy budget for the experiments.

### 3.7 Numerical verification

**U2 lines 61–72. D lines 27, 256, 275, 279–286, 304 and 314.**

For \(B=\tau=1\), my independent calculations give the following values.

| \(n\) | Printed | Removal | Replacement | Removal excess over printed |
|---:|---:|---:|---:|---:|
| 2 | 2.0000 | 3.5232 | 5.2848 | 76.1594% |
| 16 | 11.2408 | 11.8830 | 13.8651 | 5.7129% |
| 400 | 16.4730 | 16.5087 | 18.5081 | 0.2166% |
| 1,000 | 16.6549 | 16.6693 | 18.6691 | 0.08654% |
| 10,000 | 16.7657 | 16.7672 | 18.7671 | 0.00865% |

The displayed values all round correctly.

Writing \(a=e^{2/\tau}\), the relative deletion excess simplifies to

\[
\frac{D-P}{P}=\frac{a-1}{1+(n-1)a}.
\]

This establishes the stated \(0.1\%\) threshold at temperature one for every \(n\ge1000\). The Lean bound \(1/(n-1)\) alone does not establish it at \(n=1000\).

The limiting excess of replacement over either printed or removal sensitivity is approximately \(11.9203\%\) at temperature one.

At \(\tau=0.1,\ B=1\), I obtained:

| \(n\) | Removal |
|---:|---:|
| 1,024 | 2047.995686 |
| 10,000 | 19999.587860 |

The experimental batch sizes reported in Appendix B.1 are 10,000 and 1,000. Appendix B.2 also reports 400. The phrase “large batches” in D line 314 should give a threshold.

**Replacement for D line 314**

> At temperature one, the deletion excess is numerically below \(0.1\%\) for \(n\ge1000\). The limiting replacement sensitivity exceeds the limiting deletion sensitivity by about \(11.92\%\). These percentages are outside Lean.

The temperature rescaling sentence in D line 304 is valid when the logit is similarity divided by a fixed positive temperature and the same numerical clipping threshold is applied to similarity gradients. It does not describe clipping after rescaling the gradients.

**Replacement**

> With a fixed positive temperature, clipping the similarity gradient to \(B\) before multiplying it by \(1/\tau\) introduces an additional factor \(1/\tau\) in these sensitivity formulas.

## 4. U2 B — One clip for the batch gradient

### 4.1 The printed statement

**U2 lines 27–38, 103–127 and 1128–1196. D lines 27, 55, 257 and 290–306.**

I verified [arXiv 2306.08173v2, Equation (2), Algorithm 1, Proposition 3.1 and Proposition C.3](https://arxiv.org/html/2306.08173v2).

The paper uses:

- A uniform subset of \(b\) indices.
- The mean of the row losses plus the mean of the column losses.
- One clipping operation on the whole batch gradient.
- Gaussian noise of standard deviation \(\sigma c\).
- A positive learning rate and a final parameter vector.
- A sensitivity argument comparing replacement of one image-text pair.

The appendix explicitly bounds the difference of two clipped batch gradients by \(2c\).

The printed noise lower bound and range of \(\varepsilon\) agree with the Lean formula.

I also verified [arXiv 2306.08173v1, Lemma 3.1](https://arxiv.org/html/2306.08173v1/). The constants precede the batch-size restriction there. Version two places the choice of batch size before the existence of universal constants.

The distinction is genuine. Both main texts disclose it.

The failure result applies to constants independent of the batch size. It also requires uniformity in the dataset size and the privacy parameters.

**Replacement for U2 lines 32–35 and D lines 257 and 292**

> For constants \(C_\varepsilon,C_\sigma>0\) independent of \(n,b,\varepsilon,\delta\), the inequality as printed fails for these parameters and this reading. Take one step, \(n=11b\), \(\delta=1/100\), \(\varepsilon=C_\varepsilon/121\), and the smallest permitted noise multiplier. The failure occurs for every sufficiently large \(b\).

### 4.2 Is the counterexample a genuine instance?

**U2 lines 858–872, 978–993, 1013–1055 and 1115–1189.**

Yes.

The batch law is a uniform mixture over all size-\(b\) subsets of `Fin n`.

`clipLoss` uses the correct two directions and normalization at \(\kappa=1\). Unit embeddings make the inner products equal to cosine similarities.

`turnImage` is differentiable in the scalar model parameter. `fixedText` is constant. The changed input selects the angular velocity of one image embedding.

The gain is

\[
g_b=\frac{\kappa}{b\tau}
\left(1-\frac{b}{1+(b-1)e^{1/\tau}}\right).
\]

It is strictly positive for \(b\ge2\). The speeds \(\pm c/g_b\) give batch gradients \(\pm c\). Batches missing the distinguished record give gradient zero.

The data model `Option ℝ` can be represented by ordinary numerical input features with a presence indicator and velocity. The text encoder needs no access to private image features. The construction can also be embedded into a larger parameter space by projecting onto its active coordinate.

The actual counterexample therefore survives the differences between the formal model and the paper.

The sampling probabilities are \(10/11\) and \(1/11\). The two noisy-gradient laws are

\[
\frac{10}{11}N(0,\sigma^2c^2)
+\frac1{11}N(\pm c,\sigma^2c^2).
\]

The observer in `dpClipOne` sees the updated parameter. The inverse affine transformation in lines 1166–1174 recovers the noisy gradient. The assumption \(\eta>0\) carries real content here.

The event in `halfspace_test` is \(x>c/2\). Its probability bounds and the limiting argument are correct.

### 4.3 The formalized proposition has a different domain

**U2 lines 111–124 and 1128–1138.**

The sentence that every restriction makes the printed claim weaker is inaccurate.

The paper has two encoders for separate modalities and separate parameter blocks. `PrintedOneStep` permits two functions of the same scalar parameter. Each function can read the entire record. It also quantifies over every positive normalization \(\kappa\).

Some of these changes broaden the class of inputs. Other changes restrict it.

`not_printedOneStep` uses \(\kappa=1\), a fixed text embedding, and a changing image embedding. That particular witness resolves the issue for the negative result.

**Replacement for U2 lines 115–121**

> `PrintedOneStep` uses differentiable unit embeddings in a plane and a single real parameter. It permits both encoders to read the complete record and allows every positive loss normalization. The counterexample uses the printed normalization, a constant text encoder, and one active image parameter. It therefore has a realization with separate image and text inputs.

**Replacement for U2 lines 1128–1131**

> This is a one-step formulation of the printed parameter condition for scalar models with unit embeddings. The witness used below specializes to the printed loss and separate image and text inputs.

### 4.4 The singleton-batch error

**U2 lines 87–89 and 100–101. D line 297.**

The claim that the batch gradient can change by \(2c\) at every batch size fails for \(b=1\).

Each of the two softmax probabilities is one. The loss is identically zero. Its derivative and clipped gradient are zero.

The code already records the correct restriction in `turnGain_pos` at line 1055 and `batchClipStep_turn` at line 1116.

For a generic arbitrary gradient function, \(2c\) is a valid upper bound at every positive batch size. The specific contrastive loss attains it in the construction for \(b\ge2\).

**Replacement for U2 lines 87–89**

> A batch without the distinguished record has gradient zero. A batch of size \(b\ge2\) containing it has gradient \(v\,\texttt{turnGain}(\kappa,\tau,b)\), with strictly positive gain for \(\kappa,\tau>0\).

**Replacement for U2 lines 100–101 and D line 297**

> One clipping operation bounds the distance between two batch gradients by \(2c\). For every \(b\ge2\), the constructed contrastive model attains this distance. A singleton batch has zero contrastive loss.

### 4.5 The sufficient noise theorem

**U2 lines 91–98, 1207–1283 and 1299–1315. D lines 293 and 305.**

`batchClipStep_indist` assumes:

- \(0<b\) and \(10b\le n\).
- \(c>0,\ \varepsilon>0,\ \delta>0\).
- \(\varepsilon\le2b/n\).
- \(\sigma\ge4\sqrt2\,b\sqrt{\log(1/\delta)}/(n\varepsilon)\).
- Agreement of the two gradient functions on batches without the distinguished record.

Its gradient space can be any finite-dimensional real inner product space.

`dpClipOne_dp` uses the stronger restriction \(\varepsilon\le20b^2/n^2\). This implies the required bound because \(b/n\le1/10\). It establishes DP for the scalar-model update.

The positive result is sound. The case \(\delta\ge1\) is trivial, as the local theorem comment states.

I checked the imported definitions:

- `Core/Grouping.lean:40,80–81,116` gives fixed-size record replacement.
- `Core/Curve.lean:103–108` gives the standard approximate and pure curves.
- `Core/Indist.lean:104–110,172–176` gives the directed event inequality. Quantification over the symmetric adjacency gives both directions.
- `Noise/TokenDependentNoise.lean:242–247,1042–1048` gives the intended Gaussian and classical calibration.
- `Literature/ReplaceSampling.lean:121–127` gives the required mixture amplification bound.

The one-step proof uses real sampling amplification. It is not relying solely on the deterministic \(2c\) bound.

D line 305 and U2 line 123 broadly state that the one-step printed proposition holds under the batch-dependent reading. The named theorem concerns scalar models. The more general noisy-gradient theorem supports a vector extension by post-processing.

**Replacement**

> If \(C_\sigma\) may depend on \(b\), the choice \(C_\varepsilon=20\) and \(C_\sigma=4\sqrt2\,b\) suffices for one step in the formalized model. The noisy-gradient bound also holds in every finite-dimensional real inner product space.

### 4.6 The numerical example

**D line 295. U2 lines 84–98 and 146–148.**

For \(C_\varepsilon=C_\sigma=1\) and \(b=64\), I obtained

\[
n=704,\qquad
\varepsilon=1/121,\qquad
\sigma=0.3688379108.
\]

I computed the hockey-stick divergence directly from the intersection of the two scaled mixture densities.

The optimal threshold in units of \(c\) is approximately \(0.1726730966\). The resulting divergence is

\[
0.0872970185.
\]

Thus \(0.369\) and \(0.087\) are correctly rounded.

Calling this the “true \(\delta\)” is ambiguous. This calculation gives the least \(\delta\) for the two displayed laws at that \(\varepsilon\). It supplies a lower bound on the privacy parameter of the entire mechanism.

The sentence saying an observer can distinguish the two values whenever the record is present also needs qualification. Gaussian distributions overlap at every positive scale.

**Replacement for D line 295, final sentences**

> As the noise tends to zero, an event separates the two mixture laws with a probability difference tending to \(1/11\). For \(C_\varepsilon=C_\sigma=1\) and \(b=64\), numerical integration gives \(\sigma\approx0.369\) and a least \(\delta\approx0.087\) for this pair of output laws. This is a lower bound for the mechanism's required \(\delta\).

At the paper's experimental choice \(\delta=1/(2n)\), the constructed sequence has

\[
\sigma=\frac{11C_\sigma\sqrt{\log(22b)}}{bC_\varepsilon}.
\]

For unit constants I obtained \(0.4627852,\ 0.0531216,\ 0.0059179\) at batch sizes \(64,\ 640,\ 6400\). The limit is zero. This extension is correctly identified as outside Lean.

The paper's Section 4.1 confirms its use of an RDP accountant. Its Section 4.2 describes training over multiple epochs. The constructed one-step sequence with \(n=11b\) is far from that experimental regime. The example at \(b=64\) uses illustrative constants that the proposition does not specify.

The library makes no claim about the experimental privacy budgets or Theorem 5.4. This limitation is appropriate.

### 4.7 Prior work and the missing batch factor

**U2 lines 34–35, 123–124, 144–160. D lines 27, 55, 65, 293, 299, 315, 628 and 646.**

[arXiv 2206.13033, Lemma 3.1](https://arxiv.org/html/2206.13033) does print

\[
\sigma\ge c_2\frac{b\sqrt{T\log(1/\delta)}}{n\varepsilon},
\qquad
b<n/10,\quad
\varepsilon<c_1b^2T/n^2.
\]

Its statement concerns DP-SGD and DP-NSGD. Algorithm 1 averages individually normalized gradients. Appendix E analyzes a Gaussian mechanism with uniform sampling without replacement. Proposition E.3 and the proof of Lemma 3.1 give the accounting argument.

The earlier lemma does not expressly state a theorem for the Dp-CLIP loss with one clipping operation on the whole batch. Its proof supplies a relevant precedent for that noise scale. The proof of Proposition C.3 refers to a similar argument.

The following sources further narrow the novelty claim.

- [Generalizing DP-SGD with Shuffling and Batch Clipping](https://arxiv.org/html/2212.05796), the discussion following Equation (10), gives the \(2C\) sensitivity bound for one round.
- [arXiv 2604.26467v2, Section II-B2, Equation (6)](https://arxiv.org/html/2604.26467v2) explicitly discusses whole-batch clipping, the \(2C\) sensitivity bound and the fixed signal ceiling \(C\).
- [arXiv 2612.19012, Lemma S1](https://arxiv.org/html/2612.19012) gives the corresponding argument for one affected clipped group under identity addition.
- [Privacy Amplification by Subsampling, Theorem 9](https://arxiv.org/html/1807.01647) gives amplification for sampling without replacement under substitution.
- [Improving the Gaussian Mechanism for Differential Privacy, Theorem 1](https://arxiv.org/html/1805.06530) records the classical Gaussian calibration.

The fixed signal ceiling is known explicitly. The claim that a larger batch cannot increase the signal is too broad. Its actual norm can increase until it reaches the ceiling.

My searches did not find an earlier public report of the missing batch factor in Proposition 3.1 or the two exact Part A sensitivity formulas.

**Replacement for U2 lines 144–157 and D lines 299 and 628**

> The noise scale with a factor \(b\) is partly known. Lemma 3.1 of arXiv 2206.13033 prints it for DP-SGD and DP-NSGD under the stated sampling and privacy restrictions. Appendix E gives the relevant Gaussian accounting argument. The proof of Dp-CLIP Proposition C.3 cites that argument. The present one-step sufficient bound follows easily from replacement amplification and classical Gaussian calibration.

**Replacement for the signal claim**

> Section II-B2 of arXiv 2604.26467v2 already observes that whole-batch clipping bounds the signal norm by \(C\), independently of batch size, and bounds sensitivity by \(2C\).

**Replacement for D lines 65 and 315**

> The batch-dependent noise scale has published precedents. We did not find an earlier report that the uniform-constant reading of Proposition 3.1 fails.

## 5. V3 — Reversed rankings

### 5.1 Match with the source

**V3 lines 9–21, 81–92, 761–796 and 973–1015. D lines 32, 63 and 569–581.**

I verified [arXiv 2610.37682v3, Section 4.3, Appendix A and Theorem B.2](https://arxiv.org/html/2610.37682v3). The HTML gives the version date as 18 December 2026.

The mechanism releases a binary vector with exactly \(B\) ones. Identifying this vector with its selected subset is exact.

The utility, including the \(1/2\) constant, is faithfully represented. Lean adds one to its zero-based ranks. The normalizer is independent of the input permutation.

The printed scale is

\[
\eta=\frac{\varepsilon}{\max(B,m-B)}.
\]

The paper's Definition 4.1 permits relocating one item while preserving the relative order of all others. Definition A.3 permits arbitrary changes to an annotator's complete profile.

Appendix A.3 explicitly gives the bound \(N(m-1)\varepsilon\) for the latter comparison. It discusses independent applications to the different lists.

The server sees the prompt, the candidate responses and the privatized binary vector. Lean treats the first two as fixed context. It compares the full vector of released subsets. This matches the intended observation model when that context is the same across neighbouring profiles.

The assumption of a fixed observable list count is important. A mechanism that publishes a variable number of lists can disclose that number directly.

**Replacement for D line 571, opening description**

> We use Definition A.3 with the same publicly known number of lists, prompts and candidate sets on both inputs. Every ranking may change. The observer receives the complete sequence of independently randomized binary selections.

### 5.2 The exact pure parameter

**V3 lines 656–685, 800–825, 920–1015. D lines 581 and 587.**

`isGreatest_ratio` fixes the true ranking and maximizes over the other ranking and a common output subset. It assumes \(0<q\le1\) and \(B\le m\).

The largest probability ratio is \(q^{-B(m-B)}\). A best-\(B\) subset and the reversed ranking attain it.

`isLeast_pureDP_lists` quantifies over every ordered pair of complete profiles. It requires nonnegative \(\eta_k\), feasible subset sizes and measurable singletons. It uses independent product laws.

Its least real parameter is

\[
\sum_k\eta_k B_k(m_k-B_k).
\]

The proof uses a positive-probability singleton to establish the lower bound. This rules out any accidental weakening caused by the observable event space.

`isLeast_pureDP_printed` specializes the result to the paper's scale. `printed_bound_valid` gives the printed upper bound for all profile pairs.

`pure_lt_printed` has the right strictness conditions.

There are two prose problems.

The paper's Theorem B.2 assumes \(m\ge2\) and \(1\le B\le m-1\). Lean extends the formula to \(m=1\), \(B=0\) and \(B=m\), when feasible. These extensions are mathematically correct.

D line 32 omits \(N\ge1\) and \(\varepsilon>0\) in the strict comparison. D line 613 omits all strictness conditions. When \(N=0\) or \(\varepsilon=0\), both bounds are zero. For \(m=2,\ B=1\), the two bounds agree.

**Replacement for D lines 32 and 613**

> For the independent rank-aware releases, the printed bound \(N(m-1)\varepsilon\) is valid. The least pure parameter is \(N\min(B,m-B)\varepsilon\). The improvement is strict when \(m\ge3\), \(N\ge1\), and \(\varepsilon>0\).

**Replacement for D line 581, range qualification**

> The paper's Theorem B.2 assumes \(m\ge2\) and \(1\le B\le m-1\). The Lean formula also covers the feasible boundary cases with \(m\ge1\) and \(0\le B\le m\).

**Replacement for D line 577**

> The paper calibrates \(\varepsilon\) for relocation of one item in one list. The least pure parameter for arbitrary replacement of that entire ranking is \(\min(B,m-B)\varepsilon\).

### 5.3 General reversal theorems

**V3 lines 25–49, 126–143, 210–240, 283–336 and 345–448. D lines 582–585.**

The direction of submodularity is correct. Pairing similarly ordered values gives the smaller sum.

`SwapEquivariant` provides an output bijection for each transposition. `SwapCoherent` adds the same-sign condition whenever the two rankings agree on the relative ordering of the two items.

The second assumption carries essential content. The three-item example demonstrates that equivariance alone does not suffice.

The main sets have the intended scope.

| Theorem | Set being maximized |
|---|---|
| `isGreatest_hockey` | All second rankings for a fixed first ranking and fixed multiplier \(c\ge0\). |
| `isGreatest_hockey_pairs` | All ordered pairs of rankings. |
| `isGreatest_fDiv` | All second rankings, for a fixed first ranking and convex function on positive numbers. |
| `isGreatest_hockey_lists` | All second profiles for a fixed first profile and fixed product laws. |
| `isGreatest_fDiv_lists` | The same profiles, with strictly positive individual weights. |
| `isGreatest_kl_lists` | The corresponding KL sums. |
| `isGreatest_renyi_lists` | The corresponding power sums for \(\alpha\ge1\). |

Each set has a reversal witness. The rankings themselves always exist. The sets include comparisons with the same ranking. This does not affect the maximum.

The generic finite-sum theorems accept functions that need not be normalized probabilities. Some do not require nonnegativity. Their algebraic statements are consequently more general than their probabilistic descriptions.

For the paper's mechanism, `rankAwareLaw_pos` and `sum_rankAwareLaw` supply the missing probability conditions. There is no vacuity in the application.

At \(\alpha=1\) the Rényi power sum is one for normalized laws. The text correctly calls it a power sum.

There are two issues in the explanation of (E) and (C).

First, D line 585 describes both conditions as necessary. Lean proves sufficiency.

Second, the word “orbit” in V3 lines 31, 69–71 and 215 suggests an involution on the output space. The definition assumes only a bijection. `SwapEquivariant.apply_apply` proves equality of the law values after two applications. It does not prove equality of the output points themselves.

**Replacement for D line 585, opening**

> The following two conditions are sufficient for the general reversal theorem. Each item exchange acts through a fixed output bijection. Whenever two rankings agree on the order of the exchanged items, their preferences between an output and its image under that bijection have compatible signs.

**Replacement for V3 lines 31, 69–71 and 215**

> Compare \(o\) and \(t_{ij}(o)\). Equivariance implies that applying \(t_{ij}\) twice preserves each law value. The sign condition and submodularity give the desired inequality after summing over all outputs.

**Replacement for V3 lines 41–47 and D line 582, probability qualification**

> For normalized finite laws satisfying `SwapCoherent`, reversal maximizes every hockey-stick divergence. It also maximizes every finite convex \(f\)-divergence when all probabilities are positive. The corresponding product results assume fixed laws and independent outputs.

### 5.4 The exact privacy curve and adaptive releases

**V3 lines 48–58, 478–519, 725–756, 826–904 and 1017–1098. D lines 582–584.**

The interpretation of the polynomial is correct.

For a subset \(z\), `crossings` counts pairs consisting of a selected item and a better unselected item. The statistic lies between zero and \(B(m-B)\).

Reversal maps \(j\) to \(B(m-B)-j\).

`crossPoly` counts subsets by this statistic. The recurrence agrees with the Gaussian binomial recurrence.

For \(q=e^{-\eta}\), \(K=NB(m-B)\), and \(a_j=[X^j]P(X)^N\), the maximum is

\[
\frac{\displaystyle\sum_{j=0}^{K}a_j
  \max\{q^j-e^{s}q^{K-j},0\}}
 {P(q)^N}.
\]

Here \(s\) is the privacy-curve argument. It need not equal the per-list calibration parameter \(\varepsilon\).

`isGreatest_rankAware_lists` uses this expression and quantifies over all second profiles for any fixed first profile. It includes all real \(s\).

The adaptive theorem uses actual probability kernels. At every history, each conditional law must equal the specified fixed mechanism applied to some history-dependent ranking. The output is the complete transcript.

The generic adaptive theorem allows different predetermined mechanisms at different steps. The rank-aware closed-form adaptive theorem fixes \(m,B,\eta\) across steps.

The text should keep these two scopes separate.

**Replacement for D lines 583–584**

> For common fixed \(m,B,\eta\), the exact independent-release curve is the finite sum determined by the coefficients of `crossPoly m B` raised to the \(N\)th power. The same sum bounds the complete adaptive transcript when only the rankings depend on earlier outputs. The generic adaptive theorem also permits different predetermined laws at different steps.

### 5.5 Mallows laws, successive sampling and public scores

**V3 lines 59–65, 96–100, 1161–1175 and 1213–1333. D lines 585 and 603–605.**

The Kendall Mallows theorem assumes \(0<q\le1\).

The ordered-list theorem uses scores that are nonincreasing in rank. Sampling is without replacement, with weights equal to exponentiated scores. Normalization requires \(k\le m\).

`topListLaw` is defined on all functions from positions to items. Repeated items receive probability zero. The positive-probability \(f\)-divergence theorem is consequently unavailable on that full space for \(k\ge2\). It could be applied after restricting to injective lists, with an additional argument.

D line 585 omits these qualifications.

**Replacement**

> Kendall-distance Mallows laws with \(0<q\le1\) satisfy both conditions. Ordered sampling of \(k\le m\) distinct items with nonincreasing rank scores also satisfies them. The ordered-list law gives zero probability to repeated items, so the positive-probability \(f\)-divergence theorem requires a restriction to its support.

V3 line 96 excludes every mechanism using public scores. The actual theorem concerns equivariance and coherence. Public scores can preserve these properties, for example when all scores coincide.

**Replacement for V3 line 96 and D line 603**

> Additional public scores may break equivariance or coherence. The general theorem applies when both properties can still be established for the resulting fixed laws.

### 5.6 Numerical verification

**V3 lines 63–65 and 97–102. D lines 585 and 589–605.**

I enumerated the subsets directly and computed the convolution of the integer coefficients. I then inverted the hockey-stick function by bisection.

For \(m=8,\ B=4,\ \varepsilon=1\), the coefficients of the one-list polynomial are

\[
(1,1,2,3,5,5,7,7,8,7,7,5,5,3,2,1,1).
\]

They sum to 70.

| Lists | Printed pure bound | Exact pure parameter | Numerical parameter at \(\delta=10^{-5}\) |
|---:|---:|---:|---:|
| 10 | 70 | 40 | 32.4351766472 |
| 100 | 700 | 400 | 206.9142445763 |

Both displayed approximate values round correctly.

I also enumerated all six rankings of three items.

| Mechanism | Multiplier \(c\) | Reversal | Maximum | Excess |
|---|---:|---:|---:|---:|
| Best item moves uniformly | 1 | \(1/3\) | 1 | \(2/3\) |
| Hamming Mallows, \(q=1/2\) | 4 | 0 | \(1/4\) | \(1/4\) |
| Cayley Mallows, \(q=1/2\) | 2 | 0 | \(1/6\) | \(1/6\) |

For both non-Kendall examples, a three-cycle attains the larger value. At \(c=1\), reversal is tied for the maximum in both examples. The multiplier matters.

**Replacement for D line 604**

> Numerical enumeration with three items and \(q=1/2\) gives a three-cycle whose hockey-stick divergence exceeds reversal by \(1/4\) for Hamming distance at multiplier \(4\), and by \(1/6\) for Cayley distance at multiplier \(2\).

D line 589 introduces ten lists, while the table gives both ten and one hundred lists.

**Replacement**

> Consider one annotator with either 10 or 100 lists. Each list has eight candidates, four selected answers and item-level parameter one.

### 5.7 Prior art for reversal and composition

**V3 lines 104–115. D lines 32, 464, 598 and 633.**

The prior-art discussion needs a significant addition.

#### A direct earlier result for the paper's mechanism

[Puccetti and Wang, *Extremal Dependence Concepts*, Theorem 3.1(d), Equation (3.3)](https://arxiv.org/html/1512.03232) states the extremal expectation property of oppositely ordered random variables for supermodular functions.

It applies directly to the rank-aware mechanism.

Let \(O\) be uniform on the finite output space. For any two input profiles, the two random variables

\[
X=M_\sigma(O),\qquad Y=M_{\sigma'}(O)
\]

have fixed marginal distributions. This follows from output relabeling.

For the reversed profile,

\[
M_\sigma(o)M_{\mathrm{rev}\,\sigma}(o)
=\frac{q^{B(m-B)}}{P(q)^2}
\]

for every output of one list.

The product is constant. Thus the two probabilities are oppositely ordered.

For independent lists, the corresponding product remains constant, even when the fixed \(m_k,B_k,\eta_k\) differ.

The negative of a submodular function is supermodular. The cited theorem therefore makes reversal maximize the submodular sum directly. The argument applies to hockey-stick divergence and the relevant positive-probability \(f\)-divergences.

This is a short derivation of the main rank-aware reversal property for any fixed number of independent lists. It does not establish the entire general `SwapCoherent` result.

The Kendall Mallows example has a similar constant-product property because reversal complements the inversion count.

#### Composition

[Zhu, Dong and Wang, *Optimal Accounting of Differential Privacy via Characteristic Function*, Theorem 10](https://arxiv.org/html/2106.08567) gives adaptive composition of dominating pairs. Once one-list domination is established, this directly gives the adaptive product upper bound.

The library's `OneDirection/Dominate.lean:18–20,165–228` develops precisely this type of result. V3 invokes it at lines 491–494.

The polynomial recurrence is classical. [DLMF Equation 17.2.32](https://dlmf.nist.gov/17.2) gives the recurrence. [DLMF Equation 26.9.6](https://dlmf.nist.gov/26.9) gives the restricted-partition generating function.

#### The 1977 source

I could read the [abstract of the 1977 decreasing-in-transposition paper](https://scispace.com/papers/functions-decreasing-in-transposition-and-their-applications-2aiuroyeuo), and a secondary discussion in [*Partial Orderings on Permutations*, Section 3](https://www.academia.edu/58745623/Partial_orderings_on_permutations).

I also found the related finite-reflection-group composition result in [*G-Ordered Functions, with Applications in Statistics, I. Theory*, Lemma 3.11](https://www.academia.edu/169948021/G_Ordered_Functions_with_Applications_in_Statistics_I_Theory).

I could not read the full original 1977 paper through Project Euclid. I cannot verify the precise original theorem number or the full claimed extension to all output spaces carrying permutation actions. The abstract establishes that composition properties are developed there. A permutation action by itself does not establish the required monotonicity.

The 1994 paper [*A Stochastic Comparison for Arrangement Increasing Functions*](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/stochastic-comparison-for-arrangement-increasing-functions/CD69244A06B2000319D109CA33984134) is relevant background. I read its abstract.

I also verified [*Ranking Differential Privacy*, Definition 2 and Lemma 1](https://arxiv.org/html/2301.00841). It studies a different adjacency involving removal of one item from the comparison of partial orders.

I did not find an earlier explicit publication of the same rank-aware user-level polynomial curve or of the general `SwapCoherent` theorem in this formulation.

**Replacement for V3 lines 106–115 and D lines 598 and 633**

> The reversal result for the rank-aware mechanism is partly known. It follows easily from the countermonotonicity result of Puccetti and Wang, Theorem 3.1(d), because the probabilities under a ranking and its reversal have constant product. This also applies to independent products. Related composition results for decreasing-in-transposition functions appear in Hollander, Proschan and Sethuraman (1977). We could verify the latter source only through its abstract and secondary sources. The adaptive upper bound follows from the composition theorem of Zhu, Dong and Wang, Theorem 10, once one-list domination is established. We did not find the same explicit user-level polynomial formula or the general reversal theorem under the stated bijection hypotheses.

**Replacement for D lines 32 and 464, prior-art qualification**

> Reversal for the rank-aware law follows easily from a classical rearrangement theorem, including for independent products. We did not find the same explicit privacy-curve formula in the sources examined.

## 6. Cross-file differences and publication wording

### 6.1 Differences between docstrings and D

| Location | Difference | Assessment |
|---|---|---|
| U1 lines 74–75 versus D 237 | D adds \(K\ge2\) to equal-noise calibration. | D has the correct restriction. |
| U1 lines 63–68 versus D 238 | The docstring explicitly uses unit scale. D allows a reading at \(C=0\). | D needs correction. |
| U1 lines 101–106 versus D 215 | The docstring identifies additional restrictions on batches. | D should retain this qualification. |
| U1 lines 29–31 versus D 248 | The docstring uses a collective claim about a numerical search. D attributes it to an earlier check that was not repeated. | Neither supplies reproducible evidence for the default-rate search. |
| U2 lines 14–25 versus D 256–276 | The docstring distinguishes the paper's cosine model and the free-gradient calculation. | Both need the Corollary 4.3 reference and the Equation (4) qualification. |
| U2 lines 111–121 versus D 257–293 | D omits shared parameters, full-record access, the plane and normalization. | D should identify the actual witness and formal domain. |
| U2 lines 61–72 versus D 279–286 | The numerical tables agree exactly. | OK. |
| U2 lines 70–72 versus D 314 | The docstring gives a threshold. D uses an unspecified large batch. | D should retain \(n\ge1000\). |
| U2 lines 91–92 versus D 293 | The docstring separates generic finite-dimensional gradients and the scalar update. | D gives only the scalar-model theorem. This narrower claim is correct. |
| V3 lines 19–21 versus D 32 and 613 | The summaries omit strictness conditions. | D needs correction. |
| V3 lines 59–62 versus D 585 | D omits the rank-score restriction for ordered sampling. | D needs correction. |
| V3 lines 97–98 versus D 604 | D omits the multipliers and exact numerical excesses. | Retaining them prevents overreading. |
| V3 lines 106–109 versus D 598 | D omits the restricted scope of the proposed 1977 derivation. | Both need the additional prior art. |

### 6.2 General wording in Sections 0, 2.4, 4.5, 5, 6 and 7

**D line 15**

Removing an individual can change another record's clipped contribution while keeping its raw gradient unchanged. The text says it changes other gradients categorically.

**Replacement**

> Removing one person can change the clipped contributions of surviving training items. U1 studies shared occurrence counts. U2 studies shared softmax probabilities and whole-batch clipping.

**D line 55**

The first source's reading and the surviving guarantee are too compressed.

**Replacement**

> For the clipped-gradient sum in Corollary 4.3, we allow different row profiles and compare the resulting deletion sensitivity with Equation (6). Separate bounds on the three contributions in the appendix give a valid sensitivity bound. For Dp-CLIP, the failure concerns constants uniform in batch size, and the sufficient batch-dependent scale has published precedents.

**D line 63**

The heading says that this group does not test published guarantees. V3 has an explicit `printed_bound_valid` theorem.

**Replacement**

> U4 and V2 address questions formulated here. V3 verifies a published upper bound and determines the least pure parameter for the specified release mechanism.

**D line 311**

A categorical claim about underestimating sensitivity is too broad. Some data and gradients produce no additional change.

**Replacement**

> Shared occurrence counts and softmax denominators allow one record to affect surviving contributions. Ignoring those changes can underestimate sensitivity.

**D line 313**

The harmonic rule also has a valid bound for removal of one record. Its \(C\) bound can therefore be used as an upper bound in that setting.

**Replacement**

> The harmonic rule has exact sensitivity \(C\) for removal of one entity and an upper bound \(C\) for removal of one record. Negative-node replacement can exceed \(C\).

**D lines 644–646 and 651**

The heading describes open problems generally. Several entries establish only absence from this formalization. Some have published partial answers or straightforward special cases.

**Replacement for the heading and introductory scope**

> Questions left unresolved by these Lean files

**Replacement for D line 644**

> The exact sensitivity under simultaneous positive-tuple deletion and negative-node replacement is not established in this Lean file. The sampled guarantee at the default rate, stable enforcement of the occurrence cap and optimal rules with different entity caps also remain outside its results.

**Replacement for D line 646**

> This file proves a one-step sufficient condition with an explicit constant. It does not establish the optimal constant, the general \(T\)-step guarantee, or the conclusions of Dp-CLIP Theorem 5.4.

**Replacement for D line 651**

> The file leaves open the exact approximate-privacy curve for single-item relocation and the general analysis of history-dependent mechanism parameters. It also leaves open the general worst-neighbour problem for Hamming and Cayley Mallows laws.

### 6.3 Numerical labels and historical claims

The following numerical statements require a distinction between proved formulas, calculated examples and reported metadata.

| Location | Number or claim | Status |
|---|---|---|
| U1 17–18, D 208 | \(K_+=5,\ k=4\) | Verified source parameters. |
| U1 20–23, D 219–223 | Three and six tuples, \(3/2,3\) | Lean theorems. |
| U1 30–31, D 248 | \(10^{-5},1,7/4\) | Default rate verified from source. The batch example is numerical. The privacy inference requires the separate analysis above. |
| U1 55, 75–76, D 237, 247 | \(27/4,17/60,1/5,2/27\) | Lean theorems. |
| U1 114–116, D 246–247 | \(1.243,29/4,31\) | Correctly identified as numerical. |
| U2 61–72, D 256, 279–286, 304 | All displayed decimals and percentages | Reproduced. The numerical qualification is present. |
| D 314 | \(0.1\%\) | The first sentence lacks a clear numerical qualification and threshold. |
| U2 32–35, D 257, 292–293 | \(11b,121,1/100,20,4\sqrt2\) | Lean theorem parameters. |
| D 295 | \(64,0.369,0.087\) | Numerical and correctly rounded. The scope of \(\delta\) needs correction. |
| U2 146–148, D 306 | \(1/(2n)\) | Verified experimental setting. The asymptotic extension is outside Lean. |
| V3 63–65, D 585 | \(1/3,1\) | Lean theorems. |
| V3 97–98, D 604 | \(q=1/2,\ 1/4,\ 1/6\) | Numerical, reproduced exactly. |
| V3 101–102, D 589–594 | \(32.435,206.914\) | Numerical, reproduced. |
| D 593–594 | \(70,40,700,400\) | Exact substitutions into proved formulas. D does not label the individual substitutions as calculations. |
| D 662–663, 668 | 1,838, 1,319, 1,402 lines | Independently verified. |
| D 672–673 | 9,217 build tasks and 19,968 checked theorems | Historical counts. No logs were supplied. |

**Replacement for the V3 example table caption**

> The pure parameters are direct evaluations of the proved formulas. The approximate-privacy parameters are numerical inversions of the finite sum.

I verified all theorem names listed for U1, U2 and V3 in D lines 662, 663 and 668. The three files are imported together in `DPLean.lean:288–290`.

No target file contains a main `IsLUB` theorem. In particular, the smooth-cosine least-upper-bound assertion is outside the formalization. The `iff` statements in the three target files concern elementary membership, relabeling and ordering relations. I found no additional equivalence that silently weakens a main result.

D lines 36, 59, 204, 250, 307, 614, 621, 676 and 685 contain historical claims about previous reviewers and their work. Those reports are absent. I could not verify their coverage, conclusions, numerical programs or independence.

D lines 36 and 685 also describe the independent audit as future work. That wording is stale once this audit is included.

**Replacement for review-status claims**

> The mathematical statements were checked against the supplied Lean sources. Comparisons with published papers and the independent numerical calculations are separate from Lean verification. The scope and limitations of each comparison are stated with the result.

**Replacement for D lines 672–673**

> The supplied build completed successfully. The supplied axiom check reports only `propext`, `Classical.choice` and `Quot.sound`. The historical build-task and theorem counts were not independently reproduced in this audit.

## 7. Lean tests requested

The following test checks the singleton-batch issue in the actual contrastive-loss definitions. I could not run it in this environment.

Suggested test filename `AuditSingleton.lean`.

```lean
import DPLean.Noise.LogitLossSensitivity

open DPLean.LogitLoss

example (κ τ : ℝ) : turnGain κ τ 1 = 0 := by
  simp [turnGain]

example {X : Type} {n : ℕ}
    (κ τ θ : ℝ)
    (f h : ℝ → X → ℂ)
    (D : Fin n → X)
    (i : Fin n) :
    clipGrad κ τ f h θ D {i} = 0 := by
  have hz :
      (fun t : ℝ =>
        clipLoss κ τ ({i} : Finset (Fin n))
          (fun j => f t (D j))
          (fun j => h t (D j))) =
      (fun _ : ℝ => (0 : ℝ)) := by
    funext t
    simp [clipLoss, rowLoss, Real.exp_ne_zero]
  rw [clipGrad, hz, deriv_const]
```

The next test checks the concrete V3 pure-privacy value using the actual measurable output law and both directions of profile replacement.

Suggested test filename `AuditRanking.lean`.

```lean
import DPLean.PostTraining.ReversedRanking

open DPLean DPLean.ReversedRanking Equiv

example
    [MeasurableSpace (Fin 10 → SubsetOut 8 4)]
    [MeasurableSingletonClass (Fin 10 → SubsetOut 8 4)] :
    IsLeast
      {ε' : ℝ |
        ∀ σ σ' : Fin 10 → Perm (Fin 8),
          Indist (Curve.pureDP ε')
            (itemLaw
              (listsLaw
                (fun _ => rankAwareLaw (printedEta 8 4 1) 4)
                σ))
            (itemLaw
              (listsLaw
                (fun _ => rankAwareLaw (printedEta 8 4 1) 4)
                σ'))}
      40 := by
  have h :=
    isLeast_pureDP_printed
      (m := 8) (B := 4) (N := 10) (ε := 1)
      (by decide) (by decide) (by norm_num)
  norm_num at h ⊢
  exact h
```

The third test checks the calibration boundary at \(K=1\). It demonstrates equality of the original rules on the isolated feasible multiset.

Suggested test filename `AuditFrequency.lean`.

```lean
import DPLean.MultiAttribution.FrequencyClipping

open DPLean.FrequencyClipping

example :
    PossibleFreqs 3 1 ({1, 1, 1} : Multiset ℕ) := by
  norm_num [PossibleFreqs]

example :
    maxRule ({1, 1, 1} : Multiset ℕ) =
      mixRule 0 3 1 ({1, 1, 1} : Multiset ℕ) := by
  rw [mixRule_zero]
  norm_num [maxRule]
```

## 8. Limits of this audit

I could read the four specified primary paper versions and the earlier Dp-CLIP version in HTML. I could also read the relevant passages of the numbered arXiv precedents discussed above.

I could not read the complete original 1977 paper or the complete 1994 paper. I did not establish an exhaustive citation history. The novelty findings are limited to the sources examined on 2026-12-29.

I did not inspect implementations, experimental checkpoints, external repositories or previous review reports. I did not verify the historical build counts.

The independent numerical calculations establish the displayed values and the stated constructed examples. They do not establish privacy failures for trained experimental models. The main outstanding publication risks are the attribution of the Logit-DP constants, the inference from sensitivity to the sampled U1 guarantee, and the incomplete attribution of the ranking reversal result.