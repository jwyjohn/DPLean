# codex review (audit of rounds 11 and 12, part g1: theorems Q1, Q2, Q3 of round 11), 29 December 2026

> Note for this repository: this is the original text of the review. The reviewer's own check files (the paths that start with `work/`), the files in `scratch/` and other working files are not in this repository. After the review, an independent instance of another model (Claude Opus 5.6) checked each finding again, and the text of the Lean files and of the documents was corrected; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files and documents at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. This audit had eight parts. The sixth part (theorems I1, I2, I3 of round 12) did not finish, so it has no report.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Severity | Finding |
|---|---|---|---|
| Q1. Proposition 3, replacement | OK | | The constructed pair gives eight changes against a printed bound of six. |
| Q1. Footnote 5, addition | OK | | The constructed examples violate the bound under both readings of the removal rule. Different examples are needed. |
| Q1. Reading of the removal rule | PROBLEM | serious | Section 4.1 contains affirmative wording about removing other points. The main reading comes from the example and proof. |
| Q1. Choice of representative | PROBLEM | serious | A rule that always selects a good centre cannot generally make its choice from the cluster alone. This affects the interpretation of the exact bounds and training guarantee. |
| Q1. Packing bounds and maxima | OK | | The formal maxima are attained. Their domains and choice rules matter. |
| Q1. Explanation of cluster destruction | PROBLEM | moderate | Destroying a good centre need not destroy its cluster. |
| Q1. Replacement example in the document | PROBLEM | minor | Each dataset has 13 records. Twelve records are common. |
| Q1. Euclidean results and earlier work | PROBLEM | moderate | The prose overlooks known packing constants and an elementary extension of the construction. |
| Q1. Clipped sum and Gaussian privacy | OK | | The sensitivity and GDP statements hold for the specified member rule, adjacency and release. |
| Q1 and Q2. General privacy theorem | PROBLEM | serious | The claim that substitution of a correct sensitivity suffices is unsupported. There are additional domain and mechanism hypotheses. |
| Q2. Proposition 6, formula and example | OK | | Both variance divisors give the stated strict inequalities. |
| Q2. Domain of standard scaling | PROBLEM | moderate | The scaled records leave the unit ball. This matters for the paper's general preprocessing framework. |
| Q2. Earlier work and open questions | PROBLEM | moderate | The paper's own cited source gives the variance sensitivity needed for a corrected general upper bound. |
| Q3. Equations (31) and (32) | OK | | The maximum, noise scale and addition adjacency match the stated reading. |
| Q3. Interpretation of the guarantee | PROBLEM | serious | The prose needs to identify the joint release as an interpretation of the guarantee. The paper gives no explicit composition argument. |
| Q3. Universal fresh-noise results | OK | | The main Lean lower bounds are substantive. The theorems for every encoder assume infinitely many possible targets. |
| Q3. Target hypotheses in the document | PROBLEM | serious | Several statements omit domain assumptions or confuse equal similarities with almost equal similarities. |
| Q3. Experimental parameters | PROBLEM | moderate | The paper does not establish that the complete counterexample configuration was used in an experiment. |
| Q3. Numerical privacy losses | OK | | All four rounded values reproduce. The two directional losses differ slightly. |
| Q3. Larger privacy parameters | PROBLEM | moderate | The assertion that the file has no useful bound at five and ten is too broad. |
| Q3. Shared noise | PROBLEM | moderate | The replacement result is for singleton target sets. |
| Q3. One score with a public target count | OK | | The Gaussian upper bound follows by post-processing. It does not verify the printed calibration over the full experimental range. |
| Q3. Earlier work | PROBLEM | moderate | The Laplace precedents are real. The claim about the paper's analysis and the reference to the Gaussian winner result need narrower wording. |
| Section 7. File lengths and theorem names | OK | | All three line counts and all 36 listed theorem names match. |
| Section 7. Review and build reporting | PROBLEM | minor | Some historical assertions cannot be verified from the supplied material. |

## Files and evidence

I use these abbreviations for line references.

| Abbreviation | File |
|---|---|
| A | `DPLean/DataPipeline/NearDuplicateRemoval.lean` |
| B | `DPLean/DataPipeline/ScalingSensitivity.lean` |
| C | `DPLean/DataPipeline/NoisyMaxScores.lean` |
| D | `docs/数据处理、误差反馈、模型合并与推测解码.md` |

I read the specified arXiv HTML versions of both papers. I independently searched for earlier work on 29 December 2026. I ran the numerical checks in `work/check.py`.

I used the supplied facts about compilation and axioms. I did not run Lean. I did not consult earlier audits, the project repository, or another copy of the project.

The replacement sentences below are in English, including those for the Chinese document.

## Q1. Removal of near duplicates

### 1. What Proposition 3 and footnote 5 say

**A7 to 29, A883 to 889, D23, D51, D83 to 101.**

The source is [arXiv 2403.13041v4, Sections 3.2 and 4.1](https://arxiv.org/html/2403.13041v4). The [version history](https://arxiv.org/abs/2403.13041v4) confirms 21 June 2024.

Definition 4 compares the preprocessing functions on the common records of two neighbouring datasets. Its \(\Delta_\infty\) uses Hamming distance. Proposition 3 gives

\[
\Delta_\infty(\mathcal L,\pi_\eta^d)
=\max_{S\in\mathcal L}\max_{B\in B(S)}2|B|.
\]

Footnote 5 gives the bound \(\max_{S\in\mathcal L,B\in B(S)}|B|\) for addition or deletion.

The following correspondence is sound.

| Lean definition | Interpretation |
|---|---|
| A143 to 151, `nbhd`, `IsGoodCentre`, `IsGoodCluster` | Closed balls, centre in the dataset, equality of the two balls restricted to the dataset. |
| A155 to 164, `IsOutput`, `IsCentreOutput` | One member or one good centre per cluster. Both retain points outside all good clusters. |
| A168, `changed` | Count changes of membership on the specified common set. |
| A175, `maxCluster` | Maximum good-cluster size, with zero for no good cluster. |
| A884, `printedAddRemove` | Maximum cluster size over the two datasets. |
| A888, `printedReplace` | Twice that maximum. |

A collection containing just the two neighbours is permitted. No sampling is involved.

The Hamming interpretation requires a retained or removed status for each common record. It treats removal as a distinguished missing value. This agrees with the use of removal in Definition 4 and Appendix C.1.

There are two qualifications.

First, the paper prints an equality in Proposition 3. Footnote 5 describes a reduced sensitivity bound. Testing its upper-bound interpretation is sufficient.

Second, Lean uses finite sets of distinct points. The paper also uses indexed datasets in \(\mathcal X^n\). The counterexamples have distinct points. They therefore avoid the ambiguity about repeated equal records. The upper bounds do not automatically count repeated records with multiplicity.

**Replacement for A14 to 16 and D90 to 91**

> We compare the retained or removed status of each common record. We test the upper-bound direction of Proposition 3 and the addition or deletion bound in footnote 5. Our datasets consist of distinct points, and our collection consists of the two neighbouring datasets.

**Replacement for A98**

> A dataset is a finite set of distinct points. The examples also define indexed datasets with distinct records. The bounds do not address repeated records counted with multiplicity.

### 2. The treatment of points outside good clusters

**A10 to 12, A36 to 43, A101 to 104, A1631 to 1642, D51, D83, D89, D121. Serious.**

The wording that Section 4.1 says nothing about these points is inaccurate.

[Section 4.1](https://arxiv.org/html/2403.13041v4) says that the process retains only the centre of each good cluster, “removing all other points.”

Read literally, this removes points outside good clusters too.

There is also strong evidence for the main Lean reading. Section 5.1 describes a dataset without good clusters as unchanged. Appendix C.1, Case I, keeps uncovered points. Case II describes a previously removed point becoming retained after its cluster is disrupted.

The paper therefore supports competing readings. That is important enough to appear at the beginning of the module.

The distinction does not invalidate the counterexamples.

* `IsOutput` is weaker than a rule requiring a good centre. A counterexample for every `IsOutput` includes the centre rule.
* `IsLiteralOutput` likewise permits an arbitrary member. Its counterexamples include the literal centre rule.
* A326 and A1645 establish existence of the respective outputs.
* The star constructions make every member of every original arm a good centre.

The claim about processing order at A104 also needs a condition. Disjointness establishes order independence for selecting representatives from a fixed collection of good clusters. It does not establish equivalence to an algorithm that recomputes the clusters after individual deletions.

**Replacement for A10 to 12, A36 to 38, A101, D51, D83 and D121**

> Our main reading retains every point outside the good clusters. Section 5.1 and Appendix C.1 support this reading. Section 4.1 also admits a literal reading that removes every point except one good centre per good cluster. We examine both readings.

**Replacement for A18 and the corresponding finding in D23 and D83**

> The inequality as printed fails for these parameters and this reading of the removal rule.

**Replacement for A38 to 40, A1631 to 1637 and the corresponding sentence in D121**

> For the literal reading, we allow one arbitrary member of each good cluster and remove every uncovered point. This larger class includes the rule that retains one good centre.

**Replacement for A104**

> We determine the good clusters on the original dataset. Their disjointness makes the order of processing these fixed clusters immaterial. We do not analyse repeated recomputation after deletions.

### 3. The line examples

**A23 to 27, A40 to 43, A899 to 905, A1054 to 1105, A1149 to 1156, D98 to 103, D121.**

I enumerated the clusters and every allowed choice of representative. I used exact rational arithmetic for the scaled examples.

| Example | Sizes of the datasets | Largest cluster | Printed bound | Common records changed |
|---|---:|---:|---:|---:|
| Main reading, addition | 6 and 7 | 3 | 3 | 4 |
| Main reading, replacement | 13 and 13 | 3 | 6 | 8 |
| Literal reading, six-point example | 6 and 7 | 3 | 3 | 2 |
| Literal reading, replacement | 5 and 5 | 1 | 2 | 4 |

For the six-point example, the centres are \(-20\) and \(20\). Each cluster has three points. Adding zero leaves no good centre.

The translated six-point block is

\[
171,\ 180,\ 189,\ 211,\ 220,\ 229.
\]

The replacement example has twelve common records. Each dataset includes an additional record, either zero or 200. The count of twelve in D99 is misleading.

The scale \(1/300\) works. The largest absolute coordinate of the replacement construction is \(229/300\).

For the literal replacement example, the common records are \(-20,20,180,220\). The retained records before replacement are \(180,220\). Afterwards they are \(-20,20\). Scaling coordinates and radius by \(1/300\) places this example in the unit ball too.

The last scaling qualification is missing from A41 to 43. The unscaled example alone lies outside the paper's input domain.

**Replacement for D99**

> On the line, the two datasets have 13 records each and 12 common records. Replacing one record changes the status of eight common records. The printed bound is six.

**Replacement for A41 to 43 and the final sentence of D121**

> Numerical check outside Lean. Under the literal reading, take the common points \(-20,20,180,220\), replace zero by 200, and use \(\eta=10\). Divide all coordinates and the radius by 300. The resulting datasets lie in the unit ball. Four common records change against a printed bound of two.

**Replacement for A23 to 27**

> For each \(u>0\), use the listed coordinates multiplied by \(u\) and take \(\eta=10u\). Both examples lie in the paper's unit ball when \(u\le 1/300\).

### 4. A centre can disappear while its cluster survives

**A45 to 47, A380 to 386, A1713 to 1782, D105. Moderate.**

`not_isGoodCentre_insert` has the correct statement. It concerns a particular centre \(c\).

If

\[
\eta<d(z,c)\le 3\eta,
\]

then \(c\) ceases to be a good centre.

D105 goes further. It says the affected clusters cease to be good. That inference can fail.

The library itself contains a counterexample. With radius ten, consider the pair \(\{29,31\}\). Both points are initially good centres. After adding zero, 29 ceases to be a good centre. The point 31 remains a good centre of the same pair.

The endpoint \(3\eta\) is included. The endpoint \(\eta\) is excluded.

Appendix C.1 does claim that the difference is contained in the radius-\(\eta\) neighbourhood. This is a fair description of the proof. The six-point example has an empty radius-\(\eta\) neighbourhood around zero, yet four records change.

**Replacement for D105**

> A new record at a distance greater than \(\eta\) and at most \(3\eta\) from a good centre destroys that centre. A cluster can survive through another good centre. In the six-record example every good centre disappears, so all previously removed records return.

### 5. A member rule and a centre rule have different scope

**A58 to 75, A105 to 107, A184 to 192, A286 to 308, A434 to 454, A790 to 830, D109 to 113, D182. Serious.**

This is the most important distinction in Q1.

`dedup rep` selects a member using the cluster alone. The hypothesis is

```lean
∀ B, B.Nonempty → rep B ∈ B
```

It does not require a good centre.

`dedupCentre sel` chooses from the set of current good centres.

`IsLocalRule` permits dependence on both the cluster and its set of good centres. It requires agreement only when both are unchanged.

These are genuinely different rules. There is no universal cluster-only selector on the real line that always selects a good centre.

Here is a witness within the unit ball. Let \(\eta=1/4\) and \(B=\{0,1/4\}\).

| Dataset | Good cluster | Its only good centre |
|---|---|---|
| \(B\cup\{-3/4\}\) | \(B\) | \(1/4\) |
| \(B\cup\{1\}\) | \(B\) | \(0\) |

I checked both configurations by direct enumeration.

A function of \(B\) alone must select the same point in both cases. The paper's centre condition forces different points.

The hypothesis `hrep` is consistent. The stronger interpretation that combines it with a universal centre requirement is impossible in this example.

The document introduces the centre rule at D89. It then presents the sharper member-rule bound at D109 and D110 without clearly announcing the change of rule. D113 carries this problem into the privacy guarantee.

The distinction has numerical consequences. With the data of `real_centreRule_two`, \(N=2\), \(M=2\) and \(\eta=10\), a local centre rule changes four common records. The member-rule bound is two.

**Replacement for A58 to 62 and D109**

> We distinguish two deterministic rules. A member rule selects one member from the cluster alone and may select a point that is not a good centre. Its addition bound is \(N(M-1)\). A local rule may also use the set of current good centres. Its addition bound is \(N\max(M-1,2)\). Both bounds double for replacement. For \(M\ge3\), the two addition bounds coincide.

**Replacement for A66 to 69, A119, D110 and D182**

> For each fixed member rule and \(M\ge1\), the exact addition maximum is \(2(M-1)\) on the line and \(2^d(M-1)\) for the sup norm in dimension \(d\ge1\). The same maxima hold for every local rule when \(M\ge3\).

**Replacement for A107**

> The upper bounds require the specified consistency of representative choices. Without this condition, a change elsewhere in the dataset can switch representatives in arbitrarily many unchanged clusters. This observation is outside Lean.

The last observation has a direct example. Place arbitrarily many separated pairs on the line. Select the smaller or larger point of every pair according to the parity of the dataset size. A distant insertion switches every pair.

### 6. The exact maximum statements

**A1391 to 1419, A1498 to 1519, A1547 to 1553, A1777 to 1792.**

The set `changeCounts out η M` has the right quantifiers for the claims about a fixed rule.

It ranges over:

* Every finite set \(S\) of points in the ambient space.
* Every \(z\notin S\).
* A size bound \(M\) on all good clusters before and after insertion.
* The number of changed records belonging to \(S\).

The mechanism `out` is fixed before the existential quantifiers.

There is no restriction on the number of records. There is no unit-ball restriction in `changeCounts`. There is no maximization over different rules inside the set.

| Theorem | Exact scope | Verdict |
|---|---|---|
| `isGreatest_dedup`, A1404 | Fixed member rule, nonempty star frame attaining the packing bound, \(M\ge1\), \(\eta>0\). | OK |
| `isGreatest_localRule`, A1413 | Fixed local rule under the same geometric assumptions, \(M\ge3\). | OK |
| `real_isGreatest`, A1498 | Fixed member rule on the full real line. | OK |
| `real_isGreatest_localRule`, A1504 | Fixed local rule on the line, \(M\ge3\). | OK |
| `sup_isGreatest`, A1509 | Fixed member rule, positive dimension, full sup-norm space. | OK |
| `sup_isGreatest_localRule`, A1515 | Fixed local rule, positive dimension, \(M\ge3\). | OK |
| `real_centreRule_two`, A1780 | There exists a valid centre selector with maximum four at \(\eta=10,M=2\). | OK |

The witnesses establish nonemptiness. No maximum is obtained by reasoning over an empty set.

For \(M=1\), every point is retained on the main reading. The member-rule maximum zero is meaningful. The general local-rule upper bound is loose there.

The proof of `real_centreRule_two` constructs a selector minimizing absolute value. Its statement establishes existence of a selector. The minimization property is internal to the proof.

`euclidean_mem_changeCounts` establishes membership of a particular count. It gives a lower bound on the maximum for each valid rule. It is not an extremum theorem.

The other equivalences also have the expected meaning.

* A196 to 210 characterize membership and the existence of centres.
* A263 characterizes the least natural size bound, including the no-cluster case.
* A269 to 299 characterize membership under the two selection functions.
* A369 requires an existing point of the original dataset.
* A423 requires consistent choices and membership in both inputs. Equality of centre sets alone does not ensure equal output status under arbitrary choices.

There are no `IsLUB` or `IsLeast` declarations in the three audited files.

**Replacement for A422**

> A common point has the same status in both outputs if the outputs agree on unchanged clusters and every possible cluster containing that point has the same set of good centres in both datasets.

**Replacement for A1777 to 1778**

> At \(\eta=10\) and \(M=2\), some local centre rule has addition maximum four. The proof constructs a selector that minimizes absolute value among the good centres.

### 7. The geometry and its limits

**A20 to 34, A55 to 72, A116 to 128, A1195 to 1224, A1427 to 1548, D97 to 101, D107 to 112, D117, D122 to 123, D623, D641.**

The packing hypothesis is precise. It uses the closed unit ball and pairwise distances strictly greater than one.

The star construction uses radial factors

\[
1-\frac{j}{4M},\qquad 0\le j<M.
\]

They belong to \((3/4,1]\). The arm diameter is less than \(3\eta/4\). Cross-arm distances exceed \(3\eta\).

I checked the coordinate and sign-vector constructions for dimensions one through five and \(M=1,2,3,4\). They give the stated counts.

For Euclidean dimension \(d\ge2\) and \(M\ge2\),

\[
2d(M-1)>M.
\]

The boundary \(\eta=1/3\) is valid. The outermost points have norm one.

The sup-norm counterexample is an extension to another geometry. The paper specifies Euclidean distance. The unrestricted real-line and sup-norm parameter ranges in the document need this distinction.

**Replacement for A28 to 29 and D100 to 101**

> For every \(\eta>0\), the line and sup-norm constructions give the stated counts in their ambient spaces. For \(\eta\le1/3\), their points lie in the corresponding unit balls. The sup-norm construction extends the question to a metric different from the paper's Euclidean metric.

#### The pentagon example

The numerical claim is correct.

| \(M\) | Pentagon changes | Coordinate-axis changes in the plane |
|---:|---:|---:|
| 2 | 5 | 4 |
| 3 | 10 | 8 |
| 4 | 15 | 12 |

The closest possible inter-arm distance with radii from \(0.9\) to \(1\) is at least

\[
1.8\sin(\pi/5)=1.0580134541\ldots>1.
\]

The arm diameter is at most \(0.1<1/3\). This gives an elementary proof for every finite \(M\ge2\). The number of points along an arm can be arbitrarily large.

For \(d>2\), add the positive and negative coordinate directions orthogonal to the pentagon's plane. The minimum cross-distance between these directions and the planar arms is at least \(0.9\sqrt2>1\). This gives \((2d+1)(M-1)\) changes.

These deductions are outside the supplied Lean files.

The statement that the coordinate-axis bound is not maximal therefore holds for \(d\ge2,M\ge2\). A31 to 32 and D111 to 122 do not state those restrictions consistently. On the line, the coordinate-axis construction is maximal for the member rule.

#### Earlier packing results

The geometric constants have established precedents.

[Low-degree minimal spanning trees in normed spaces, Section 1, final paragraph](https://arxiv.org/html/math/0603394) gives the strict Hadwiger numbers of the Euclidean disk, the three-dimensional Euclidean ball and the \(d\)-cube. They are respectively five, twelve and \(2^d\).

[Node-Differentially Private Estimation of the Number of Connected Components, Lemma 1.7 and the geometric-graph discussion in Section 1](https://arxiv.org/html/2304.05890) already uses induced stars and the impossibility of six points in a unit disk with pairwise distances strictly greater than one.

There is a further elementary consequence. Given an optimal finite set of unit directions with pairwise distances greater than one, place the \(M\) points of each arm sufficiently close to its outer endpoint. The strict separation persists by continuity. Each arm can be made narrower than \(\eta\). This attains the packing upper bound times \(M-1\) for the member rule.

For the plane, this gives exactly \(5(M-1)\). In three-dimensional Euclidean space it gives \(12(M-1)\). The same conclusion applies to local rules for \(M\ge3\).

The special `IsStarFrame` condition in A1222 requires separation across a particular, relatively long radial interval. It is stronger than the separation needed for this argument.

Thus the assertion that the Euclidean exact value remains open needs qualification. Its formalization is absent. Some exact values follow easily from known geometry and the supplied upper bound.

**Replacement for A31 to 34, D111 and D122**

> In Euclidean dimension at least two and for \(M\ge2\), the coordinate-axis construction is not maximal. Outside Lean, a regular pentagon with arm radii in \([0.9,1]\) gives \(5(M-1)\) changes in the plane at \(\eta=1/3\). The same construction works for every finite \(M\ge2\).

**Replacement for A116 to 120, D182 and D641**

> The file proves Euclidean lower bounds and a conditional packing upper bound. Exact Euclidean maxima are not formalized here. Outside Lean, sufficiently short arms and known strict packing numbers give \(5(M-1)\) in the plane and \(12(M-1)\) in three dimensions for the member rule, and for local rules when \(M\ge3\).

**Replacement for A119 to 120 and D123**

> The sup-norm bound grows exponentially with dimension. In high dimensions it can exceed the number of common records. For a particular dataset, the radius-\(4\eta\) count can give a smaller bound.

### 8. The local repair and the privacy mechanism

**A70 to 75, A463 to 508, A1853 to 1975, D23, D112 to 113.**

The radius-\(4\eta\) bound is correct. It requires `IsLocalRule`. The formal theorem even permits a pseudometric and \(\eta=0\).

For replacement, A489 sums the two neighbourhood counts in the common set. A504 gives \(2(m-1)\) when the corresponding balls in the complete datasets contain at most \(m\) points each. The hypotheses exclude the inserted points from the common set.

The training mechanism has a narrower scope than ordinary training.

* `BoundedAdj`, A1859, restricts both endpoints to datasets satisfying `ClustersLE`.
* The adjacency is symmetric addition or deletion.
* `dedupClipSum`, A1854, uses a fixed per-record vector function \(g\).
* The clipping radius is nonnegative.
* The observer receives one noisy sum.
* The output space is a finite-dimensional real inner product space with its Borel measurable structure.
* The noise is isotropic Gaussian with \(\sigma>0\).

The definition of clipping in `DPLean/Core/Sensitivity.lean:78` caps the norm at \(C\). It does not force every vector to have norm \(C\).

The sensitivity proof includes one additional contribution for the new record. This accounts for the \(+1\).

`training_gdp_iff`, A1953, assumes \(C>0\), \(\sigma>0\), \(M\ge1\), a valid member selector and a frame attaining the packing bound. Its fixed vector \(u\) satisfies \(\|u\|=C\).

`real_training_gdp_iff`, A1967, specializes the packing number to two. The exact parameter is therefore

\[
\frac{(2(M-1)+1)C}{\sigma}.
\]

The lower-bound adjacency is exhibited in the proof. These equivalences are nonvacuous in any output space containing the required vector.

The underlying Gaussian equivalence is `DPLean/Core/GaussianTight.lean:264 to 269`. The observable mechanism is defined in `DPLean/Core/Noise.lean:50 to 51`.

The conclusion does not cover an iterative optimizer, data-dependent gradients that change on common records, a released deduplicated dataset, or a general centre selector at \(M=2\).

**Replacement for D23, final sentence about the repair**

> Under a local choice of representative, each changed common record is within \(4\eta\) of the inserted point.

**Replacement for A73 to 75 and D113**

> For a fixed member rule, let each retained record contribute a fixed vector clipped to norm at most \(C\ge0\). Release their sum with independent isotropic Gaussian noise of standard deviation \(\sigma>0\). Under addition or deletion with the cluster-size bound \(M\) at both endpoints, this single release is \((N(M-1)+1)C/\sigma\)-GDP. On the line, this parameter is optimal for constant vectors of norm \(C>0\) and \(M\ge1\).

### 9. What the paper's general privacy theorem establishes

**A49 to 51, A114, D51, D115, D124, D184. Serious.**

The equal-or-disjoint result and existence of outputs are supported.

The statement that the paper's general theorem remains usable simply by substituting a correct bound goes beyond this audit and the Lean development.

[Theorem 2 and its proof](https://arxiv.org/html/2403.13041v4) require RDP and smooth RDP. The proof invokes these guarantees on preprocessed and intermediate datasets. The intermediate dataset need not belong to the original collection of raw datasets.

There is also a domain issue. Deduplication removes records. The paper introduces its smooth distance on equal-length datasets. A missing-record representation and corresponding mechanism guarantees must be specified.

For Q2, standard scaling can produce points outside the declared unit ball. I discuss that below.

The general argument can be applied when all the necessary hypotheses hold on the actual inputs used in the proof. Establishing those hypotheses is separate work.

Theorem 17 is a collection of specific pipeline guarantees. Its proof explicitly substitutes the preprocessing sensitivities. The three Lean files do not verify those guarantees.

**Replacement for A49 to 51, D51, D115 and D184**

> Good clusters are equal or disjoint, and the removal rule has a valid output for every dataset. The paper's Theorem 2 uses sensitivity parameters together with RDP and smooth RDP hypotheses. We have not verified those hypotheses on all preprocessed and intermediate datasets, or the resulting pipeline guarantees.

**Replacement for A114 and D124**

> Theorem 17 and its mechanism-specific privacy bounds are outside this formalization. The quantization rule that replaces cluster members by their centroid is also outside this formalization.

### 10. Q1 novelty

**A124 to 128, D117, D623.**

The earlier hub construction is real. [Privacy Side Channels in Machine Learning Systems, Section 3.1.1 and Figure 2](https://arxiv.org/html/2309.05610) places many points near one target while keeping them far from each other.

The graph result cited above gives a precise induced-star characterization for a different graph statistic.

The comparison with Section 5.1 of the audited paper needs care. Its stated separation condition permits equality at \(\eta\). With closed balls, two points exactly \(\eta\) apart can themselves form a good cluster. For example, take \(\{-\eta/2,\eta/2\}\).

Thus the assertion that the dataset is necessarily unchanged before insertion does not follow from the non-strict separation condition alone.

With strict separation and at least two leaves, the intended example works. The largest cluster after insertion contains the new point and all leaves. Its size is \(n+1\). The \(n\) common changes respect the footnote's upper bound.

I did not find an earlier statement of the specific two-radius counterexamples or the full choice-dependent sensitivity results.

**Replacement for A124 to 128, D117 and D623**

> The hub construction is partly known from arXiv 2309.05610, Section 3.1.1 and Figure 2. Induced-star sensitivity appears in arXiv 2304.05890, Lemma 1.7. The relevant packing constants are known from arXiv math/0603394, Section 1. Section 5.1 of the audited paper gives a related example that respects the footnote's bound when the leaves are strictly more than \(\eta\) apart. We did not find an earlier statement of these two-radius counterexamples or the full sensitivity results for the specified choice rules.

## Q2. Standard scaling

### 11. The printed expression and the Lean theorem

**B6 to 18, B45 to 68, B126 to 155, D24, D52, D128 to 132.**

[Proposition 6](https://arxiv.org/html/2403.13041v4) prints

\[
\Delta_2=\frac{2}{\sigma_{\min}^3 n}
+\frac{2}{n\sigma_{\min}}.
\]

Here \(\sigma_{\min}\) is the minimum standard deviation over the collection. B57 reproduces this formula correctly.

Definition 4 measures the change of a common record. B129 uses precisely such a record.

The dataset type has 100 elements in its left summand, one in the distinguished summand and 899 in the final summand.

The distinguished record changes from \(1\) to \(-1\). The left summand is unchanged and contains the observed record.

The theorem's explicit conjunction asserts agreement away from the distinguished index. It does not separately assert inequality at that index. B63 to 67 give that inequality by evaluation. The positive change in the scaled common record also rules out identical inputs.

Its only explicit parameter assumption is \(r=1000\) or \(r=999\). Both cases are inhabited. The example is substantive.

Appendix C.4, equations (43) and (44), uses sample variances without specifying the divisor in its own calculation. The cited variance source uses \(n-1\). Checking both divisors is appropriate.

### 12. Numerical reconstruction

I computed the means and sums of squares from all 1,000 indexed entries.

| Quantity | Before | After |
|---|---:|---:|
| Records at \(-1\) | 100 | 101 |
| Records at \(1\) | 900 | 899 |
| Mean | 0.8 | 0.798 |
| Sum of squared deviations | 360 | 363.196 |

| Quantity | Divisor 1000 | Divisor 999 |
|---|---:|---:|
| Smaller standard deviation | 0.6000000000 | 0.6003002252 |
| Larger standard deviation | 0.6026574483 | 0.6029590032 |
| Common scaled value before | −3.0000000000 | −2.9984996248 |
| Common scaled value after | −2.9834527144 | −2.9819606149 |
| Absolute change | 0.0165472856 | 0.0165390099 |
| Printed bound | 0.0125925926 | 0.0125770401 |

All the rounded values in B17 to 18 reproduce.

The strict inequalities \(0.0126\) and \(0.0162\) are Lean results. The rounded six-place values are numerical calculations.

The number \(0.6003\) in B13 is an accurate approximation. It is not a separately stated Lean theorem. The word “about” describes its precision. It lacks the explicit numerical label used elsewhere.

**Replacement for B12 to 15 and the main finding in D24 and D128**

> The inequality as printed fails for these parameters and this reading of standard scaling. The input consists of 1,000 one-dimensional records in \([-1,1]\), with one record replaced. For both variance divisors, the printed bound is below \(0.0126\), and a common record changes by more than \(0.0162\) after scaling.

**Replacement for B13, concerning the smaller deviation**

> The smaller standard deviation is exactly \(0.6\) for divisor 1,000. For divisor 999, its numerical value is approximately \(0.6003002252\).

D130 also suggests that all records necessarily change when a patient changes the mean and standard deviation. An unchanged record can lie at the intersection of the two affine scaling functions.

**Replacement for D130, explanatory sentence**

> Changing one record can change the mean and standard deviation, which can change the scaled values of many common records.

### 13. The output domain of standard scaling

**B6 to 10, B17, B24 to 28, D52, D128, D132, D184. Moderate.**

The paper defines preprocessing in Section 3.2 using a map from the instance space back into the instance space, with a convention for removed records. Section 4 declares the instance space to be the Euclidean unit ball.

In the example, the scaled value before replacement is exactly \(-3\) for divisor 1,000. This is outside \([-1,1]\).

The input condition is satisfied. The ordinary standard-scaling formula in Appendix C.4 is faithfully represented. The example does not establish failure for a procedure that additionally clips scaled values back to the unit ball.

Indeed, clipping this particular common record to \([-1,1]\) makes both its scaled values equal to \(-1\).

This is a genuine qualification on the reading of Proposition 6.

**Replacement for B9 to 10, B24, D52 and D128**

> The input records lie in the closed unit ball. We use the ordinary standardization formula in Appendix C.4, with no clipping after scaling. The resulting records can leave the unit ball, so the output-domain condition in Section 3.2 requires separate treatment.

**Replacement for B17 and D132, statement about what stays valid**

> The example concerns ordinary standard scaling with positive standard deviations. It does not address rescaling followed by clipping, zero standard deviations, or the privacy of a subsequent training algorithm.

### 14. Prior work already supplies the variance calculation

**B26, B34 to 36, D132, D183, D624, D642. Moderate.**

The source cited in Appendix C.4 is [arXiv 1607.08554, Section 2.2 and Appendix E, equation (E.1)](https://arxiv.org/html/1607.08554).

For replacement and sample variance with divisor \(n-1\), it gives the exact sensitivity

\[
\frac{(c_1-c_0)^2}{n}.
\]

On \([-1,1]\), this is \(4/n\).

Appendix C.4 of the audited paper uses \(2/n\) for the variance sensitivity. Equation (44) therefore lacks the factor needed for this interval.

The numerical example confirms the discrepancy directly.

| Divisor | Actual variance change | \(2/n\) | Correct global variance sensitivity |
|---|---:|---:|---:|
| 1000 | 0.0031960000 | 0.002 | 0.003996 |
| 999 | 0.0031991992 | 0.002 | 0.004 |

For divisor \(n\), the variance sensitivity follows by multiplying the sample-variance sensitivity by \((n-1)/n\).

There is an immediate general repair in one dimension. Let \(s>0\) be a lower bound on both standard deviations.

For either divisor,

\[
|\sigma-\sigma'|
\le \frac{|\sigma^2-\sigma'^2|}{2s}
\le\frac{2}{ns}.
\]

For a common \(x\in[-1,1]\),

\[
\begin{aligned}
\left|\frac{x-\mu}{\sigma}
-\frac{x-\mu'}{\sigma'}\right|
&\le
\frac{|x-\mu|\,|\sigma-\sigma'|}{\sigma\sigma'}
+\frac{|\mu-\mu'|}{\sigma'}\\
&\le \frac{4}{ns^3}+\frac{2}{ns}.
\end{aligned}
\]

This is my deduction from the earlier variance result and the paper's equation (43). It is outside Lean. I make no claim of optimality.

At the two smaller standard deviations in the example, this repaired upper bound is approximately \(0.02185185\) and \(0.02182241\).

There is also a minor algebraic issue in equation (43). Separating the maximum of a norm of a sum into the sum of two maxima requires an inequality in general. The upper-bound argument only needs that inequality.

I did not find the exact 1,000-record example in earlier work.

**Replacement for B34 to 36, D132 and D624**

> We did not find this particular counterexample in earlier work. The variance sensitivity needed to repair the calculation is already given in arXiv 1607.08554, Section 2.2 and Appendix E, equation (E.1). A corrected one-dimensional upper bound follows easily from that result.

**Replacement for D183 and D642**

> The Lean file proves one counterexample. Outside Lean, the earlier variance result gives the upper bound \(4/(ns^3)+2/(ns)\) for inputs in \([-1,1]\) and standard deviations at least \(s>0\). The exact maximum and a formal proof of a general bound remain outside this file.

The 1,000-record size is ordinary. The distribution concentrated at the two endpoints is deliberately constructed. The paper's reported synthetic experiments concern PCA and training. This example does not reproduce those experiments.

## Q3. Release of noisy maximum scores

### 15. The printed mechanism, observer and neighbouring datasets

**C9 to 24, C43 to 49, C115 to 129, C157 to 187, D25, D41, D53, D134 to 143, D181. Serious.**

I read [arXiv 2603.00811v1, Sections 3.1 and 5 and Appendix D.1.1](https://arxiv.org/html/2603.00811v1). The [version history](https://arxiv.org/abs/2603.00811v1) gives 28 February 2026 for v1.

Equation (31) defines the noisy maximum score of a pool image. Equation (32) gives

\[
\sigma=\frac{2}{\varepsilon}
\sqrt{2\log(1.25/\delta)}.
\]

The accompanying claim uses addition or removal of one target.

C159 to 174 and C187 correctly implement the maximum and scale for the two stated readings. The Gaussian parameter in `gaussianReal` is the variance \(\sigma^2\).

The paper describes adding noise to individual similarities. Its noise variable in equation (31) has only a target index. The independence structure over different pool images is not explicitly specified.

Section 3.1 and Table 1 distinguish three observations.

* The complete vector of scores.
* The binary selection mask.
* Black-box access to the trained model.

The strongest observer is real. The scope of the privacy claim still needs interpretation. Equation (31) defines one score. The paper states a privacy guarantee but gives no explicit joint-law calculation or composition argument for all pool scores.

The main Lean finding addresses a joint guarantee at the same \((\varepsilon,\delta)\) for the entire vector.

That is a reasonable reading of the paper. It should be identified as a reading at the first occurrence of the finding. The distinction is material. The 1,000-target theorem does not establish that a single score violates the same printed guarantee at those parameters.

The mechanism does not subsample the fixed input target set before scoring. Random target subsets appear in the paper's attack and experimental design. Lean treats the two adjacent target sets as inputs to the scoring mechanism. It makes no amplification claim.

**Replacement for C9 to 18, D25 and D136**

> We read the privacy claim following equations (31) and (32) as a guarantee for the joint release of all pool scores. We assume independent Gaussian noise for every image and target pair, and addition or deletion of one target. For an infinite domain of possible targets, \(m=12{,}800{,}000\), 1,000 against 1,001 targets, \(\delta=10^{-5}\), and \(0<\varepsilon\le2\), the inequality as printed fails for these parameters and this reading. The paper does not specify the joint noise law or give an explicit composition calculation for this release.

**Replacement for C45 to 49, C120, C165 to 172 and D143**

> We study two readings of equation (31). Reading A uses independent Gaussian draws for all image and target pairs. Reading B uses independent draws for the targets and reuses each target's draw across all pool images. The paper does not explicitly specify the dependence across pool images.

**Replacement for C124 and D53**

> The observer receives the full vector of pool scores. The paper includes such an observer in Section 3.1. Our joint-release interpretation requires one privacy budget for this vector. We draw no conclusion about observing only the selection mask or querying the final model.

**Replacement for D41 and D134, concerning larger noise**

> With the stated addition or deletion adjacency and the full score vector, increasing the independent noise scale cannot restore the specified worst-case privacy guarantee.

### 16. Experimental parameters

**C20 to 24, C32 to 36, D136, D149, D176, D181. Moderate.**

The following are established by the HTML text.

| Parameter | Place in the paper |
|---|---|
| Public pool of approximately 12.8 million | Section 3.2 and Section 4, Experimental Setup |
| \(\delta=10^{-5}\) | Appendix D.1.3 |
| \(\varepsilon=0.1,0.5,1,2,5,10\) | Appendix D.1.3 |
| Additional \(\varepsilon=100,1000\) | Tables 4 and 5 |
| Target count 1,000 | Figure 8 caption |
| Target count 100 | Section 4.3, end-to-end experiments |

The description of Figure 8 gives the target count and an attack-success comparison over privacy parameters. Its caption does not identify which noisy image-scoring method was used.

The paper also distinguishes the overall target dataset \(\mathcal T\) from the subset \(\mathcal T_{\rm sel}\) actually used in a curation run. Section 3.2 and Appendix B describe experiments with random subsets.

There is no textual verification that the experiment scored exactly 1,000 targets with fresh pairwise noise, used exactly 12,800,000 pool rows, and evaluated the adjacent 1,001-target dataset.

The 1,001-target neighbour belongs to the mathematical construction. The numerical experiments are not adjacent-dataset privacy proofs.

The count 100 appears in the non-private end-to-end discussion. I could not establish the stronger claim that this count occurred exclusively in experiments without noise.

**Replacement for C20 to 24, D136 and D181**

> The paper reports a pool of about 12.8 million samples, \(\delta=10^{-5}\), and the stated privacy parameters. Figure 8 labels the target dataset size as 1,000. Its caption does not identify the noisy scoring method or establish the number of targets used in each scoring run. We use exactly 12,800,000 pool rows and construct a 1,000 versus 1,001 target comparison.

**Replacement for C23 to 24 and D149, concerning 100 targets**

> Section 4.3 reports a target dataset size of 100 in the end-to-end attack experiments. I did not verify a noisy-maximum experiment with 100 scored targets.

**Replacement for D176**

> The paper reports the pool size as 12.8 million. The Lean theorems use the exact integer 12,800,000.

The one-versus-two case is far from the reported 1,000-target setting. The 100-versus-101 case is also substantially smaller. The equal-similarity and opposite-similarity examples are constructed extremes.

### 17. The actual privacy relation in Lean

**C176 to 184, C311 to 331, C405 to 448, C590 to 619, C963 to 1054, C1228 to 1264.**

The central convention appears in `DPLean/Core/Indist.lean:106 to 107,175 to 177,216 to 219`.

`Indist c P Q` means

\[
Q(A)\le c(P(A))
\]

for every measurable event \(A\).

The first distribution appears on the right side of the approximate DP inequality.

For \(S\subset S'\), the fresh-noise lower bounds use

```lean
Indist ... (freshScores σ sim S') (freshScores σ sim S)
```

Their event inequalities therefore have the form

\[
P_S(A)-e^\varepsilon P_{S'}(A)\le\delta.
\]

The common event is a low-score event. It is more probable under the smaller target set.

The shared-noise lower bound in C1234 uses the other order. Its event has positive probability for the larger set and zero probability for the smaller set.

The symmetric adjacency in `AddRemoveTarget` ensures that a DP guarantee requires both inequalities. The distinction does not invalidate any of the principal contradictions.

The expressions “direction from” in the docstrings can be misunderstood. They follow the order of `Indist` arguments. Many readers use the direction of the privacy-loss ratio instead.

**Replacement for C122 and the direction descriptions at C405 to 408, C507 to 508, C590 to 593, C612 to 614, C963 to 965 and C1033 to 1035**

> For the fresh-noise lower bound, the required inequality is \(P_S(A)\le e^\varepsilon P_{S'}(A)+\delta\), where \(S'\) contains the additional target.

**Replacement for C1228 to 1230**

> For the shared-noise lower bound, the required inequality is \(P_{S'}(A)\le e^\varepsilon P_S(A)+\delta\), where \(S'\) contains the additional target.

### 18. Fresh noise and quantifiers

**C53 to 74, C157 to 169, C209 to 210, C239 to 305, C405 to 448, C612 to 723, C1033 to 1075, C1340 to 1428, D147 to 151, D173.**

The score-law definitions are faithful.

`noisyMax_le_iff` requires a nonempty finite target set. The equivalence is then correct. The maximum of the empty set is assigned zero by the definition. The positive-size results do not depend on this convention.

The single-score law is

\[
P(Y_x\le a)=\prod_{t\in S}
\Phi\left(\frac{a-c_{xt}}{\sigma}\right).
\]

`freshScores_eq_pi` and `iIndepFun_freshScores` establish independence across pool rows.

`AddTarget n` requires exactly \(n\) original targets and a genuinely new target. `AddRemoveTarget n` takes the symmetric closure. The smaller set is nonempty in the substantive lower bounds.

`dp_of_dp_all_sizes` correctly restricts an all-positive-sizes DP guarantee to a fixed value of \(n\).

The main theorem families have distinct quantifiers.

| Theorem | Actual requirement |
|---|---|
| `quarter_exp_le_delta`, C428 | Finite nonempty pool and at least two possible targets. Arbitrary similarity function. |
| `not_dp_one_two`, C446 | The same domain assumptions, positive noise, \(0\le\varepsilon\le10\). |
| `oneScoreBound_le_delta`, C690 | Finite nonempty pool, bounded similarities, infinite target domain, \(n\ge1,\varepsilon\ge0\). |
| `poolBound_le_delta`, C718 | Finite nonempty pool, bounded similarities, infinite target domain, \(n\ge1\). |
| `chernoffBound_le_delta`, C1051 | Finite pool, bounded similarities, infinite target domain, \(n\ge1\), and \(n/(n+1)<a<1\). |
| `allTargets_le_of_indist`, C615 | A specified adjacent pair, nonempty finite pool and a uniform width bound over the whole similarity table. |
| `not_dp_cosine_thousand`, C1342 | Exactly 12,800,000 pool rows and an infinite domain of possible targets. |
| `not_indist_thousand`, C1370 | A specified adjacent pair with equal old similarities at each image. The new similarities are at least as large. |
| `not_indist_of_alike`, C1421 | A specified adjacent pair with all 101 similarities equal at each image. |

The infinite-domain condition carries real content in the proof. `exists_close_targets`, C658, partitions the bounded similarity vectors into finitely many cells. Infinitely many possible targets supply arbitrarily many distinct targets in a common cell. The limiting argument yields the lower bound.

This proves a worst-case failure over adjacent pairs for every encoder satisfying the stated domain assumptions. It does not state that every particular pair fails.

The finite-domain pair-specific result is also useful. A constant encoder on a set of 1,001 distinct target identifiers satisfies its hypotheses. Thus the principal counterexample is not dependent on an impossible target configuration.

The set of mathematically possible embeddings may be infinite even when an actual digital image domain is finite. C1300 establishes that the unit sphere is infinite in dimension at least two. This alone does not establish that a particular encoder has an infinite domain of admissible image records.

**Replacement for C14 to 18, C62 to 65 and D147**

> For every pool of exactly 12,800,000 images and every encoder on an infinite domain of possible targets, the joint release under reading A fails \((\varepsilon,1/10)\)-DP for \(0\le\varepsilon\le2\) and \((\varepsilon,3/10)\)-DP for \(0\le\varepsilon\le1\), for every \(\sigma>0\). These are worst-case statements over adjacent target sets.

**Replacement for C69 to 74 and D173**

> The general lower bounds for \(n\) against \(n+1\) targets use an infinite domain of possible targets and bounded similarities. The one-versus-two result only needs two possible targets. The results for specified pairs use explicit similarity conditions and need no infinite-domain assumption.

**Replacement for D148**

> For every finite nonempty pool, every similarity function on a domain containing at least two targets, every \(\sigma>0\), and every \(\varepsilon\ge0\), privacy for all one-versus-two target neighbours requires \(\delta\ge e^{-\varepsilon}/4\).

**Replacement for C126**

> Targets are distinct records in a finite set. Distinct identifiers may have identical embeddings. The general encoder theorems assume infinitely many admissible target records. The specified-pair theorems state their similarity assumptions directly.

### 19. Equal and almost equal similarities

**C26 to 30, C38 to 41, C73 to 74, C87 to 93, C301 to 304, C1033 to 1039, C1367 to 1373, D141, D151 to 159. Serious.**

For exactly equal similarities \(s_x\),

\[
P(Y_x\le s_x+\sigma u)=\Phi(u)^n.
\]

For almost equal similarities, this equality need not hold. The paper-specific proof obtains lower bounds by a limit over successively closer targets.

In particular, `not_indist_thousand` requires exact equality of all old similarities at each pool image. It permits the added target to have larger similarities.

D151 describes almost equal similarities and immediately presents a noise-independent table of the true privacy loss. That table is justified for exact equality across all targets, including the added target. Almost equality alone does not imply those numerical values or noise independence.

There is a second issue. Multiple copies of one image must have distinct target identifiers. Inserting the same element into a `Finset` does not change its cardinality.

A high noisy score also need not imply that a private image is genuinely similar. Noise can produce a high score without any close match.

**Replacement for D141**

> A high score can be caused by a high cosine similarity, a large noise draw, or both.

**Replacement for C26 to 30 and D151**

> The general encoder proof uses distinct targets whose similarity vectors can be arbitrarily close. The theorem `not_indist_thousand` treats a specified pair in which the old similarities are exactly equal at each pool image and the added similarity is at least as large. The numerical privacy-loss table assumes exact equality for all targets, including the additional target.

**Replacement for C38 to 41 and D159**

> Suppose that every target has exactly the same similarity \(s_x\) to each pool image \(x\). Adding a target increases the maximum in stochastic order. For every positive noise scale, the probability of a score at most \(s_x+\sigma u\) is \(\Phi(u)^n\). Independent pool scores allow these small probability differences to accumulate.

**Replacement for C1034 and C1368, concerning copies**

> Distinct target records with identical embeddings satisfy the equality condition.

### 20. Verification of the analytical bounds and numerical values

**C54 to 67, C189 to 194, C336 to 359, C555 to 564, C754 to 760, C772 to 827, C1080 to 1170, D147 to 159.**

#### One score

For \(n\ge1\) and \(\varepsilon\ge0\), maximizing

\[
p^n-e^\varepsilon p^{n+1}
\]

gives \(p=n/((n+1)e^\varepsilon)\). The maximum is

\[
\frac1{n+1}
\left(\frac{n}{(n+1)e^\varepsilon}\right)^n.
\]

For \(n=1\), this is \(e^{-\varepsilon}/4\).

At \(\varepsilon=10\), the result is approximately \(0.00001134998244\). It exceeds \(10^{-5}\).

`quarter_exp_le_delta` chooses the more similar of two possible targets as the added target at a chosen pool image. It does not assert this lower bound for every specified ordered pair.

The module's optimization lemma establishes an upper bound for all \(p\ge0\). The existence of an attaining normal quantile uses \(\varepsilon\ge0\), as stated in C345.

#### Printed noise scales

For \(\delta=10^{-5}\), I obtained the following.

| \(\varepsilon\) | Numerical \(\sigma\) |
|---:|---:|
| 0.1 | 96.89610525 |
| 0.5 | 19.37922105 |
| 1 | 9.68961053 |
| 2 | 4.84480526 |
| 5 | 1.93792211 |
| 10 | 0.96896105 |
| 100 | 0.09689611 |
| 1000 | 0.00968961 |

`printedSigma_pos` requires \(0<\varepsilon\) and \(0<\delta\le1\). The `Real.toNNReal` conversion does not alter the intended value in that domain.

#### Chebyshev bound

The expression in C194 is correct.

\[
1-\frac{(1+e^\varepsilon)e^2(n+1)^2}{m}.
\]

For \(m=12{,}800{,}000\), I obtained these checks.

| \(n\) | \(\varepsilon\) | Numerical lower bound |
|---:|---:|---:|
| 1 | 10 | 0.949136819 |
| 100 | 2 | 0.950599102 |
| 1000 | 0 | −0.156850250 |

The first two establish the numerical margins behind C1087 and C1113. C1099 correctly states that the third bound remains nonpositive for every nonnegative \(\varepsilon\).

The nonpositive case is genuinely uninformative. It is explicitly identified in the module.

#### Chernoff bound

The logarithmic transform and moment-generating function are correctly stated. For exact equality,

\[
L_x=-\log\Phi((Y_x-s_x)/\sigma)
\]

has exponential rate \(n\). Its moment-generating function is \(n/(n-t)\) for \(t<n\).

C772 and C824 formalize the uniform transform and the moment-generating function. They do not formally identify the transformed law with a named exponential distribution.

The Chernoff expression in C757 is

\[
1-(ae^{1-a})^m-e^\varepsilon(be^{1-b})^m,
\qquad b=\frac{n+1}{n}a.
\]

| \(n\) | \(\varepsilon\) | \(a\) | Numerical result | Lean threshold |
|---:|---:|---:|---:|---:|
| 1000 | 2 | 0.99974 | 0.128225214 | \(>0.1\) |
| 1000 | 1 | 0.99965 | 0.360809259 | \(>0.3\) |

Both parameters lie strictly inside the required interval.

For five and ten, I bounded the expression over the entire interval by dividing it into 10,000 intervals and separately using the monotonicity of its two exponential terms. The resulting numerical upper bounds were below \(-0.2476\) and \(-36.75\), respectively.

The claim that this particular Chernoff expression is empty at five and ten is supported.

#### Every specified target pair

For cosine similarities, C1384 correctly specializes the width to two. I independently optimized

\[
g(u)=\Phi(u)^n\bigl(1-\Phi(u+2/\sigma)\bigr).
\]

| Targets | \(\varepsilon\) | Numerical optimizing \(u\) | Numerical lower bound |
|---|---:|---:|---:|
| 100 against 101 | 1 | 2.304613 | 0.932522 |
| 100 against 101 | 2 | 2.280025 | 0.492670 |
| 1000 against 1001 | 1 | 3.073889 | −7.94841 |
| 1000 against 1001 | 2 | 3.057844 | −89.50111 |

The rounded \(0.93\) and \(0.49\) reproduce.

For 1,000 targets, one can also see why this bound is always empty at the stated pool size. Since \(2/\sigma>0\),

\[
g(u)\le p^{1000}(1-p)
\le \frac{(1000/1001)^{1000}}{1001}.
\]

Even using this upper bound for \(g\) at \(\varepsilon=0\), the resulting privacy lower bound is approximately \(-0.155695\). This covers all nonnegative privacy parameters.

That last deduction is outside Lean.

#### The elementary count example

For \(p=1000/1001\), my calculation gives

\[
p^{1000}=0.3680633043,\qquad
p^{1001}=0.3676956087.
\]

The mean count difference is \(4706.5038\). The two binomial standard deviations are \(1725.4526\) and \(1725.0922\).

D159's approximations are accurate. They are already labelled as hand-calculated approximations. Their applicability requires exact equality of the similarities.

### 21. The numerical privacy-loss table

**C28 to 30, C133 to 136, D151 to 157.**

I computed both directional privacy losses directly.

For \(m\) independent scores with equal similarities, the sum \(T=\sum_x L_x\) has a gamma distribution. Its shape is \(m\). Its rate is \(n\) or \(n+1\).

The log likelihood ratio of the smaller-set law to the larger-set law is

\[
T-m\log(1+1/n).
\]

I evaluated the two gamma tails through their integer-shape Poisson representations. I normalized the Poisson sums around their modes to avoid factorial overflow.

For \(m=12{,}800{,}000\) and \(n=1000\), I obtained the following numerical results.

| \(\varepsilon\) | \(P_S-e^\varepsilon P_{S'}\), maximized over events | \(P_{S'}-e^\varepsilon P_S\), maximized over events |
|---:|---:|---:|
| 1 | 0.88170735 | 0.88168351 |
| 2 | 0.82056438 | 0.82049448 |
| 5 | 0.54482839 | 0.54448388 |
| 10 | 0.10669355 | 0.10624651 |

The document's values \(0.88,0.82,0.54,0.11\) reproduce. The symmetric privacy loss is the larger entry in each row.

The result is independent of \(\sigma>0\) under exact equality because a common invertible location and scale transformation removes \(\sigma\).

The word “exact” in D151 needs a specified pair and direction. It could otherwise mean the worst-case profile over all target datasets.

**Replacement for C133 to 135 and D151 to 155**

> Numerical calculation outside Lean. For 12,800,000 independent scores and exactly equal similarities across all targets, the minimum symmetric \(\delta\) for this particular 1,000 versus 1,001 target pair is approximately \(0.88,0.82,0.54,0.11\) at \(\varepsilon=1,2,5,10\), respectively. These values are independent of \(\sigma>0\). They do not give the worst-case profile over all similarity patterns.

#### Opposite similarities

I also independently verified the claim exceeding \(0.99\).

Take all old similarities equal to \(-1\), and the new similarity equal to \(1\), at every pool image. This is realizable with a constructed pool having a common unit embedding, old targets with the opposite embedding, and the new target with the pool embedding.

At \(\varepsilon=2\), use the printed noise scale and the threshold determined by \(p=1000/1001\).

The two probabilities of a small score are approximately

\[
0.3680633043,\qquad 0.3666991499.
\]

Applying the standard bounded-sum exponential tail inequality to the count and its midpoint gives a numerical lower bound of approximately \(0.99994359\) on \(\delta\).

This verifies the stated strict numerical comparison. It does not identify a maximizing similarity pattern.

**Replacement for C28 to 30 and D157**

> Numerical calculation outside Lean. In a constructed pool with all old similarities equal to \(-1\) and the new similarity equal to \(1\), the printed scale at \(\varepsilon=2\) requires \(\delta>0.99\). The maximizing similarity pattern has not been established.

### 22. The claim about five and ten is too broad

**C135 to 138, D174 and D643. Moderate.**

`chernoffBound` is nonpositive at five and ten for the stated \(m,n\). `poolBound` is also nonpositive there.

The file has a more general result. C509, `pool_gap_sub`, accepts any positive lower bound on the per-image probability difference.

For the constructed opposite-similarity pair above, the difference at the same fixed quantile is

\[
g=p^{1000}
\left[1-\Phi\left(\Phi^{-1}(p)-2/\sigma\right)\right].
\]

Substituting this into `pool_gap_sub` gives the following numerical results.

| \(\varepsilon\) | Per-image gap | Lower bound on \(\delta\) |
|---:|---:|---:|
| 5 | 0.00727708 | 0.77957319 |
| 10 | 0.05606958 | 0.45260600 |

Thus the file contains a general inequality that gives useful bounds for particular similarity patterns at both values. These numerical substitutions are not evaluated in Lean.

The shared-noise lower bound also applies at both values.

The unresolved question is narrower. It concerns a formal numerical contradiction for the general fresh-noise encoder theorem at these larger privacy parameters.

**Replacement for C135 to 138 and D174**

> For 1,000 against 1,001 targets and 12,800,000 pool images, the stated uniform Chernoff bound is nonpositive at \(\varepsilon=5\) and \(10\), according to numerical calculation. The file has no corresponding numerical contradiction formalized for every encoder at those parameters. Its general event bounds can still give useful results for particular similarity patterns.

**Replacement for the corresponding part of D643**

> A Lean proof of a useful uniform fresh-noise lower bound at \(\varepsilon=5\) and \(10\) for 1,000 against 1,001 targets remains outside this file.

### 23. Shared noise

**C76 to 83, C1188 to 1192, C1228 to 1278, C1311 to 1338, D161 to 164.**

`shared_delta_lower` requires:

* A nonempty original target set of size \(n\).
* A genuinely new target.
* Two pool coordinates.
* A common old similarity difference \(d\).
* A different difference for the new target.
* A new similarity at least as large as every old similarity at both coordinates.

The event is that the difference of the observed scores is unequal to \(d\). This has probability zero before addition. The added target simultaneously wins both coordinates whenever its shared noise is largest.

The probability is at least \(1/(n+1)\), including possible ties. The result even permits zero noise.

The examples in the texts give

\[
1/101=0.0099009901\ldots,\qquad
1/1001=0.0009990010\ldots.
\]

Both exceed \(10^{-5}\).

The 1,000-target hypotheses are realizable. Use two orthonormal pool embeddings \(e,f\). Give 1,000 distinct old identifiers the embedding \(-(e+f)\). Give the added target embedding \(e\). The old similarity difference is zero. The added difference is one.

`shared_cosine` formally constructs the one-versus-two version. The 1,000-target construction above is an independent specialization outside Lean.

`shared_replace_one` is specifically a result about `ReplaceTarget 1`.

For larger target sets, the common targets can win. The subtraction argument no longer forces the observed difference to be a single deterministic value under each neighbouring dataset.

C78 to 79 is ambiguous. D164 initially states the result too broadly and only later explains the singleton condition.

**Replacement for C78 to 79, C82 to 83 and D164**

> Under shared noise, consider two singleton target sets related by replacement. If the two targets have different similarity differences across two pool images, the two observed score differences are distinct deterministic values. Every valid guarantee then requires \(\delta\ge1\).

**Replacement for D163, numerical specialization**

> Under these similarity conditions, `shared_delta_lower` gives \(\delta\ge1/(n+1)\). Substituting \(n=1000\) gives \(1/1001>10^{-5}\). The file's explicit cosine example uses one original target.

### 24. What remains valid for a single score

**C109 to 113, C182 to 184, C1433 to 1491, D53 and D166.**

`oneScore_dp` is correct.

Its assumptions are positive Gaussian noise, similarities bounded in absolute value by one, a fixed number of targets, and replacement adjacency.

The common targets contribute a random maximum with the same law under both neighbours. It is independent of the changed target's noise. The changed similarity moves by at most two. The final maximum is a measurable post-processing.

This gives the upper bound

\[
\delta_G(\varepsilon;2/\sigma)
=\Phi(-\varepsilon/\mu+\mu/2)
-e^\varepsilon\Phi(-\varepsilon/\mu-\mu/2),
\qquad\mu=2/\sigma.
\]

The definition is `DPLean/Core/GaussianProfile.lean:28 to 30`.

The standard Gaussian result is [Improving the Gaussian Mechanism for Differential Privacy, Theorem 8](https://arxiv.org/html/1805.06530). The GDP formulation appears in [Gaussian Differential Privacy, Theorem 2.7 and Corollary 2.13](https://arxiv.org/html/1905.02383).

There are two small domain qualifications.

First, `ReplaceTarget n` allows the replacement to be the same target. This adds reflexive pairs. It does not weaken the required comparisons between distinct neighbours.

Second, `oneScore_dp` permits \(n=0\). In that case no `ReplaceTarget 0` pair exists. The theorem is vacuous for that parameter alone. Its positive-size conclusions are substantive.

The profile is exact for a Gaussian shift of size two. For a maximum over multiple targets, it is an upper bound.

The source calibration is not verified by `oneScore_dp`. My independent numerical comparison at the printed noise scales produced these values.

| \(\varepsilon\) | Numerical \(\delta_G(\varepsilon;2/\sigma)\) |
|---:|---:|
| 0.1 | \(2.636\times10^{-9}\) |
| 0.5 | \(1.608\times10^{-8}\) |
| 1 | \(4.114\times10^{-8}\) |
| 2 | \(1.336\times10^{-7}\) |
| 5 | \(1.349\times10^{-6}\) |
| 10 | \(2.265\times10^{-5}\) |
| 100 | Approximately 0.99999997 |
| 1000 | Approximately 1 |

In particular, at ten the Gaussian profile already exceeds \(10^{-5}\). With one target and replacement between similarities \(-1\) and \(1\), that Gaussian profile is attained.

This is a different adjacency from the paper's addition or deletion claim. It illustrates why the valid single-score result must not be presented as verification of the printed calibration throughout the experimental range.

**Replacement for C109 to 111, C1472 to 1473, D53 and D166**

> With a public target count \(n\ge1\), replacement adjacency, similarities in \([-1,1]\), and \(\sigma>0\), one released score satisfies \((\varepsilon,\delta_G(\varepsilon;2/\sigma))\)-DP for every \(\varepsilon\ge0\). This is the Gaussian upper bound. The file does not establish that the printed noise scale makes this bound at most the printed \(\delta\).

**Replacement for C182**

> The two target sets have a common remainder and one designated target in each set. The two designated targets may coincide.

**Replacement for C157 to 158**

> The definition assigns zero to the empty maximum. The positive-size privacy results concern nonempty target sets.

### 25. Q3 novelty and prior art

**C140 to 145, D168 and D625.**

Both cited Laplace precedents can be verified in HTML.

* [Detecting Violations of Differential Privacy, Section 5.1, Algorithm 7 and Figure 2(c)](https://arxiv.org/html/1805.10277) studies a Laplace noisy maximum that releases the numerical value.
* [CheckDP, Appendix D.1, subsection “Bad Noisy Max”](https://arxiv.org/html/2008.07485v2) describes the corresponding modification and reports a counterexample.

These are good precedents for the distinction between releasing a winning index and releasing a noisy value.

They concern fixed lists of queries with bounded changes. The current mechanism changes the number of noisy candidates under the stated adjacency. That additional source of leakage is important.

It is too strong to say the audited paper supplied an analysis applicable only to the index. Appendix D.1.1 gives a sensitivity argument and a calibration. It does not contain a proof establishing an index-release guarantee for its changing target domain.

Some mathematical components of the Q3 argument are also established techniques. For example, [Fast Distributed Algorithms for Computing Separable Functions, Property 1 and Lemma 1](https://arxiv.org/html/cs/0504029) gives the exponential minimum law and concentration for independent exponential observations. These are closely related to the equal-similarity logarithmic transform here.

The single-score replacement upper bound follows easily from the Gaussian results cited above and post-processing.

I did not find an earlier analysis giving the specific counterexample to equations (31) and (32), the stated arbitrary-encoder lower bound, or the stated shared-noise counterexample for this mechanism.

I could not read the OpenReview discussion. The site returned a browser-verification page. I verified the existence of the [ICLR 2026 proceedings entry](https://proceedings.iclr.cc/paper_files/paper/2026/hash/bf11e0bb868b6735afcdb35ff39ea831-Abstract-Conference.html). Its HTML abstract does not establish whether the detailed equations changed in the proceedings version.

The reference to `DPLean/Selection/GaussianWinnerSup.lean` is also too broad. Its introductory statements at lines 20 to 66 distinguish several adjacency relations. Its theorems at lines 1046, 1053, 1106, 1178, 1242, 1256 and 1303 distinguish fixed candidate counts, suprema over counts, and attained maxima.

It does not give a single exact attained worst case for every Gaussian index-release problem. In particular, `oneCountValues_isLUB` concerns a supremum over all candidate counts.

**Replacement for C142 to 145, D168 and D625**

> The distinction between releasing a noisy maximum value and releasing its index is partly known from arXiv 1805.10277, Section 5.1, Algorithm 7, and arXiv 2008.07485v2, Appendix D.1. Those examples use Laplace noise and fixed query lists. Here addition or deletion changes the number of noisy candidates. We did not find an earlier statement of these counterexamples for the specified Gaussian scoring mechanism. The OpenReview discussion was inaccessible.

**Replacement for the Gaussian winner sentence in C144 to 145 and D625**

> `GaussianWinnerSup.lean` studies release of the winning index for noisy count vectors under several specified adjacency relations. It proves exact maxima in some cases and least upper bounds in others. Those results concern different mechanisms and adjacency relations.

## Numerical labelling

The independent numerical checks reproduced the document's principal numerical claims. The following distinctions matter for publication.

| Location | Number or claim | Status |
|---|---|---|
| A20 to 29, D97 to 101 | Star counts, printed values, four and eight changes | Formal Lean statements, with the stated domains. |
| A25 to 27, D103 | Scaling by \(1/300\) | Covered by the formal line theorems. |
| A32 to 33, D111 | Pentagon radii \(0.9\) to \(1\), counts \(5(M-1)\) for \(M=2,3,4\) | Correct and explicitly numerical. |
| A41 to 43, D121 | Literal line counts two and four | Correct and explicitly numerical. The replacement example needs the unit-ball scaling. |
| A61 to 62 | Four changes at \(M=2\) | Formal. |
| A62 | Zero changes for \(M=1\) for general valid output rules | Elementary deduction. Explicitly identified as outside Lean. |
| B13 | \(0.6003\) | Correct approximation. Missing an explicit numerical label. |
| B17 to 18 | \(0.016547,0.012593,0.016539,0.012577\) | Correct and explicitly numerical. |
| B69 to 105 | 1,000 records, means \(0.8,0.798\), sums \(360,363.196\), deviation \(0.6\) | Formal. |
| B126 to 135, D24, D130 | \(0.0126,0.0162\) | Formal strict inequalities. |
| C20 to 24, D136 | Experimental parameters | Source claims. Their joint occurrence is insufficiently established. |
| C28 to 36, D149 to 157 | \(0.49,0.93,0.82,0.99\) and the four-value table | Correct numerical claims once the similarity conditions are stated precisely. |
| C54 to 65, C1086 to 1170, D147 to 148 | \(10^{-5},1/10,3/10,9/10,0.99974,0.99965\) | Formal statements or parameters of formal statements. |
| C81, D163 | \(1/101,1/1001\) | Direct substitutions into a formal general inequality. No separately named numerical theorem. |
| C135 to 136, D174 | Empty Chernoff expression at five and ten | Numerically verified. The general claim about all useful bounds is too broad. |
| D159 | \(0.3681,0.3677,4700,1700\) | Correct and labelled as approximations. |
| D659 to 661 | 1,979, 157 and 1,495 lines | Independently verified. |

For the fractions in C81 and D163, the arithmetic is exact. They need a description as substitutions into the general theorem. Describing them as numerical approximations would be inaccurate.

**Replacement for C81, final sentence**

> Substituting \(n=100\) into the general bound gives \(1/101\).

The date, arXiv identifiers, proposition numbers, equation numbers, dimension restrictions and section references are source metadata or theorem parameters. They are not numerical estimates.

## Differences between the module docstrings and the document

| Location | Difference |
|---|---|
| A36 to 43 and D121 | Both understate the affirmative wording in Section 4.1. A supplies the literal replacement coordinates. D omits them. |
| A26 to 27 and D99 | A describes twelve common points plus one replacement. D calls it a twelve-record example. |
| A45 to 47 and D105 | A correctly describes loss of centres. D incorrectly concludes loss of the corresponding clusters in general. |
| A58 to 62 and D109 to 110 | A explicitly identifies two selection rules. D introduces the centre rule and then uses the member-rule results without clearly identifying the change. |
| A61 to 62 and D110 | The sharp four-change centre example at \(M=2\) is absent from the document. |
| A66 to 69 and D110 | Both omit the separately formalized local-rule maxima for \(M\ge3\). |
| A73 to 75 and D113 | The equal-vector optimality statement is absent from D113. The upper bound agrees. |
| A119 and D123 | Both overgeneralize the practical uselessness of the exponential bound. |
| B13 to 18 and D130 | D omits the rounded deviations and exact numerical changes. The strict inequalities agree. |
| C14 to 18 and D147 | Both defer the infinite-domain condition until later. D147 reads as universal without that condition. |
| C54 to 56 and D148 | C explicitly requires at least two possible targets. D omits this condition. |
| C69 to 74 and D151 | C distinguishes limiting near-equality from the fixed-pair assumptions. D conflates them. |
| C78 to 83 and D163 to 164 | C uses \(n=100\) for the addition example. D uses \(n=1000\). Both substitutions are correct. The singleton replacement restriction needs earlier placement. |
| C109 to 111 and D166 | C explicitly leaves the printed calibration unchecked. D omits that limitation. |
| C133 to 135 and D151 to 155 | C states a directional numerical value. D calls it the true privacy loss without specifying a pair and direction. Both directions round to the displayed numbers. |
| C140 to 145 and D625 | Both give an overly general description of the Gaussian winner result. |

I found no reversal of a principal formal inequality, no incorrect coefficient in the three definitions of the printed expressions, and no incorrect principal theorem name in D659 to 661.

## Sections 0, 5, 6 and 7

**D13, D23 to 25, D38, D41, D45 to 65.**

The count of four tested statements in the first group is consistent with counting Proposition 3, footnote 5, Proposition 6, and the combined guarantee following equations (31) and (32).

D47 has the appropriate publication standard. The individual entries must carry their reading and parameter restrictions.

The following sentences can replace the Q1 to Q3 entries in the opening table.

**D23**

> Under the reading that retains uncovered points, the inequality as printed fails for these parameters and this reading of Proposition 3 and footnote 5 of arXiv 2403.13041v4. In the Euclidean unit ball, the constructed addition example has \(2d(M-1)\) changes against \(M\) for \(d\ge2\), \(M\ge2\), and \(0<\eta\le1/3\). The line replacement example has eight changes against six. The radius-\(4\eta\) repair requires a local selection rule.

**D24**

> For ordinary standard scaling without subsequent clipping, the inequality as printed fails for these parameters and this reading of Proposition 6 of arXiv 2403.13041v4. In the constructed 1,000-record example, the printed bound is below \(0.0126\) and a common scaled record changes by more than \(0.0162\), for either variance divisor.

**D25**

> For the joint release of 12,800,000 scores with independent noise for each image and target pair, the inequality as printed fails for these parameters and this reading of the guarantee following equations (31) and (32) of arXiv 2603.00811v1. The general encoder theorem assumes infinitely many possible targets. It uses addition or deletion, 1,000 against 1,001 targets, \(\delta=10^{-5}\), and \(0<\varepsilon\le2\).

**D59 to 61 and D185**

A distinction between the formal definitions and their interpretation in the papers is necessary. The earlier review assertions are not evidence for this correspondence.

**Replacement**

> Lean checks the mathematical statements under the definitions in the code. Correspondence with the cited papers requires a separate reading of the specified versions. The counterexamples concern constructed datasets and specified observations. They do not establish a privacy violation by a trained model in a reported experiment.

**D621 to 625.**

The historical references to review reports can remain as attribution if their provenance is independently established. They do not establish novelty. The replacement wording for each Q item appears in the corresponding prior-work discussion above.

**D641 to 643.**

The open questions need a distinction between missing formalizations and unresolved mathematics. The planar packing maximum and a corrected scaling upper bound have elementary derivations. The full fresh-noise profile with a fixed public count, the maximizing similarity patterns, the mask-only guarantee, and the noisy-mean mechanism are not settled by the audited files.

**Replacement for D643**

> The file does not determine the privacy profile of the selection mask, the full score vector with a public target count and fresh noise, or the noisy-mean mechanism. It does not identify the worst similarity pattern. The uniform fresh-noise numerical results for 1,000 against 1,001 targets at \(\varepsilon=5\) and \(10\) are not formalized.

**D659 to 661.**

I checked the three file lengths with `wc -l`. I matched all nineteen Q1 names, the Q2 name and all sixteen Q3 names to their declarations. All match.

**D672 to 676, D685.**

The supplied facts establish the successful build, absence of `sorry`, and permitted theorem axioms. I independently checked the three audited source files for the listed prohibited declarations and tactics.

The supplied material does not establish the historical counts of 9,217 build tasks and 19,968 checked theorems. Those are build-log claims. I also could not verify authorship, earlier reviewer independence, or the claim that all previously identified prose problems had been corrected.

D36 and D685 describe the absence of a Codex review as a current condition. That wording becomes stale after this audit.

**Replacement for D672 to 676**

> The supplied build information reports a successful whole-library build. The theorem axiom check reports only `propext`, `Classical.choice` and `Quot.sound`. The three data-processing files contain no `sorry`, `axiom`, `native_decide` or `admit`. These checks establish proof acceptance under the formal definitions.

**Replacement for D36 and the final sentence of D685**

> The original document records an earlier review by separate model instances. A separate audit of Q1, Q2 and Q3 examined the formal statements, paper correspondence and numerical claims on 29 December 2026.

## Lean tests requested

The following is one complete test file. I could not execute it in this environment.

The first example tests the incompatibility between universal centre selection and cluster-only selection. The second checks the standardization output domain. The third instantiates the Q3 result using exactly 1,001 possible target identifiers with identical embeddings.

```lean
import DPLean.DataPipeline.NearDuplicateRemoval
import DPLean.DataPipeline.ScalingSensitivity
import DPLean.DataPipeline.NoisyMaxScores

open DPLean
open scoped NNReal

section NearDuplicateAudit

open DPLean.NearDuplicateRemoval

example (rep : Finset ℝ → ℝ) :
    ¬ (∀ S : Finset ℝ,
      IsCentreOutput S (1 / 4) (dedup rep S (1 / 4))) := by
  classical
  intro h
  let B : Finset ℝ := {0, 1 / 4}
  have force (S : Finset ℝ)
      (hc : IsGoodCluster S (1 / 4) B) :
      rep B ∈ B ∧ IsGoodCentre S (1 / 4) (rep B) := by
    obtain ⟨c, hk, hg, he⟩ := (h S).centre B hc
    have hm : c ∈ B := by
      rw [← he]
      exact hg.self_mem (by norm_num)
    have eq : c = rep B :=
      (mem_dedup_of_mem (by norm_num) hc hm).mp hk
    rw [← eq]
    exact ⟨hm, hg⟩
  have leftCluster :
      IsGoodCluster (insert (-3 / 4) B) (1 / 4) B := by
    refine ⟨1 / 4, ?_, ?_⟩ <;>
      norm_num [IsGoodCentre, nbhd, B, Finset.filter_insert,
        Finset.filter_singleton, Real.dist_eq]
  have rightCluster :
      IsGoodCluster (insert 1 B) (1 / 4) B := by
    refine ⟨0, ?_, ?_⟩ <;>
      norm_num [IsGoodCentre, nbhd, B, Finset.filter_insert,
        Finset.filter_singleton, Real.dist_eq]
  obtain ⟨hm, hl⟩ := force _ leftCluster
  have hr := (force _ rightCluster).2
  have cases : rep B = 0 ∨ rep B = 1 / 4 := by
    simpa [B] using hm
  rcases cases with h0 | h1
  · rw [h0] at hl
    exact not_isGoodCentre_insert
      (S := B) (z := -3 / 4) (c := 0) (η := 1 / 4)
      (by norm_num [Real.dist_eq])
      (by norm_num [Real.dist_eq]) hl
  · rw [h1] at hr
    exact not_isGoodCentre_insert
      (S := B) (z := 1) (c := 1 / 4) (η := 1 / 4)
      (by norm_num [Real.dist_eq])
      (by norm_num [Real.dist_eq]) hr

end NearDuplicateAudit

section ScalingAudit

open DPLean.ScalingSensitivity

example :
    standardScale 1000 scalingData (Sum.inl 0) = -3 := by
  rw [standardScale, scalingMean_before, scalingSd_before_thousand]
  norm_num [scalingData]

example :
    1 < |standardScale 1000 scalingData (Sum.inl 0)| := by
  rw [standardScale, scalingMean_before, scalingSd_before_thousand]
  norm_num [scalingData]

example :
    scalingData (Sum.inr (Sum.inl ())) ≠
      scalingData' (Sum.inr (Sum.inl ())) := by
  norm_num [scalingData, scalingData']

end ScalingAudit

section NoisyMaxAudit

open DPLean.NoisyMaxScores

example (pool : Fin 12800000 → ℝ)
    (σ : ℝ≥0) (hσ : 0 < σ) :
    ¬ DP (AddRemoveTarget 1000)
      (Curve.approx 2 (ENNReal.ofReal (1 / 10)))
      (freshScores σ
        (cosTable pool (fun _ : Fin 1001 => (1 : ℝ)))) := by
  classical
  let b : Fin 1001 := 0
  let S : Finset (Fin 1001) := Finset.univ.erase b
  have hb : b ∉ S := by
    simp [S]
  have hc : S.card = 1000 := by
    unfold S
    rw [Finset.card_erase_of_mem (Finset.mem_univ b),
      Finset.card_univ, Fintype.card_fin]
  have ha : AddTarget 1000 S (Finset.cons b S hb) :=
    ⟨hc, b, hb, rfl⟩
  intro hDP
  have bad := not_indist_thousand
    (sim := cosTable pool (fun _ : Fin 1001 => (1 : ℝ)))
    hσ ha
    (s := fun x => cosSim (pool x) (1 : ℝ))
    (fun _ _ _ => rfl)
    (fun _ _ _ => le_rfl)
  exact bad.1 (hDP (Or.inr ha))

end NoisyMaxAudit
```

The mathematical configurations in these tests were checked independently. Their Lean syntax and elaboration remain unverified.