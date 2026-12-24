# codex review (lean audit d2: contribution caps, tuning for a patient, many local steps), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Finding |
|---|---|---|
| H1. Selection mechanism | OK | The independent runs, hidden positive count, winning output and tie rule have the intended laws. |
| H1. Parameter ranges | PROBLEM | The introduction omits `ε₀ > 0`. Several strict results and the asymptotic result require it. |
| H1. Exact universal parameter | OK | Both `IsLeast` statements have the intended quantifiers. The three-output construction supplies genuine lower bounds. |
| H1. Integer-valued mechanism | OK | One fixed noisy-count mechanism has exactly the claimed patient-level parameter. |
| H1. Nonattainment | PROBLEM | The mathematics is correct. The prose needs to distinguish event ratios, individual mechanisms and uniform bounds over mechanisms. |
| H1. Numerical examples | OK | All displayed values agree with independent calculations. |
| H1. Prior art | OK | Partly known remains the appropriate verdict. I found no earlier group-level sharpness result of this form. |
| O1. Greedy algorithm | OK | Sorting, identifier ties, capacity consumption and deletion agree with the intended algorithm. |
| O1. Nested extrema | OK | All three sets contain genuine instances. Both clinician endpoints are attained. |
| O1. Nonuniform capacities | PROBLEM | The clinician bound needs the capacity of the specific hospital containing that clinician. |
| O1. Signed sums | PROBLEM | The signed construction is partly known. The library sensitivity theorem also has stronger global hypotheses. |
| O1. Crossing ownership | PROBLEM | The maximum is correct. The set permits arbitrary ownership, including nested ownership. |
| O1. Sequential caps | OK | Both exact norm sensitivities hold, including `N < s`. The unboundedness statement needs `C > 0` and a nontrivial space. |
| O1. Prior art | PROBLEM | A public HTML abstract now permits a more precise comparison with the multi-attribution submission. |
| P5. Printed variance | OK | `fedaskVar` reproduces Theorem 1 of arXiv 2507.09990v1. |
| P5. Uniform interpretation | PROBLEM | This is a reasonable reading. The conditional verdict and the written reduction must appear together at the beginning. |
| P5. Scalar counterexamples | OK | Both constructions genuinely violate the corresponding approximate-DP inequalities. |
| P5. High-privacy conditions | PROBLEM | The many-step construction satisfies them. The explanation of the one-step example misidentifies which condition fails. |
| P5. LoRA reduction | PROBLEM | The reduction works after specifying the separate scaling parameters and completing the QR and SVD argument. |
| P5. Corrected GDP theorem | OK | The composition argument is substantive. Neither `hm` nor `hs` assumes the conclusion. |
| P5. Publication wording | PROBLEM | The title, the claim about surviving Gaussian noise, the modelling table and the version table require qualifications. |
| All three files. Lean verification | OK | All three copies elaborated successfully. All 93 axiom queries reported only standard Lean axioms. |

## 1. Verification record

I checked the files on 24 December 2026. I used copies under `scratch/night10/codex_l10_d2/`. I compared their original portions against the three source files after checking them.

I ran one Lean process at a time with `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false`. I did not run `lake build`. I made no changes outside the designated scratch directory.

| File | Axiom queries | Result |
|---|---:|---|
| `BestOfKPatient.lean` | 41 | Passed |
| `NestedCaps.lean` | 27 | Passed |
| `LocalStepsAggregation.lean` | 25 | Passed |

Every queried declaration depends only on `propext`, `Classical.choice` and `Quot.sound`. There were no `sorryAx` dependencies or additional axioms.

The queries cover every main theorem named in the request, every extremum theorem, and the principal auxiliary results supporting them.

I also checked concrete Lean examples for the zero-budget boundary, an inhabited Boolean grouping, the 511-note example, the seven-note patient count, the rational counterexample bound, the strict comparison with \(\delta\), and a two-client instance of `FedAlg.run_gdp` with a nonlinear server computation.

There are no `IsLUB` declarations in these three files. Some least-upper-bound conclusions follow from the combination of other theorems.

## 2. H1. `DPLean/Selection/BestOfKPatient.lean`

### 2.1. The mechanism and the published algorithm

**Lines 11–23, 149–169, 1956–1962 and 2052–2092.**

`tunedLaw` is a genuine construction from the experiment.

* The summand indexed by `k` represents \(K=k+1\).
* `Measure.pi` gives independent executions with the same law.
* `winner` selects a maximal score and takes the least execution index among maximizers.
* The pushforward releases the winning output.
* The mixture hides the repetition count.

`uniformTieLaw_eq` establishes equality of the released-output laws under uniform selection among the maximizing executions. This does not establish equality of the winning-index laws. The index is outside the observer's output.

The relevant passages of [Papernot and Steinke v2](https://arxiv.org/html/2110.03620v2) are Sections 3.1–3.4, Definition 1 and Theorem 2. I found no numbered Algorithm 1 in that version's HTML.

The paper samples a hyperparameter index uniformly and executes the corresponding algorithm. It packages this operation into a single base algorithm \(Q\). Lean starts from its law \(P\). This is faithful. The arbitrary base-law formulation also covers more general mechanisms.

The paper assumes an ordered output space. Lean uses a measurable real score and explicitly resolves score ties. A fixed total order that refines tied scores can produce a different winner. Lean's tie theorem concerns the two particular rules it defines.

The formulas for `tnbMass` agree with Definition 1, including the logarithmic distribution at \(\eta=0\). The geometric specialization at \(\eta=1\) is proved at line 1737. Nonnegativity, normalization and the probability law of the selected output are proved at lines 379, 450 and 1069.

**Replacement for lines 11–19**

> We study the positive-repetition selection procedure of Papernot and Steinke, arXiv 2110.03620v2, Sections 3.1–3.4. One run includes the hyperparameter choice, the trained model and any private information used to determine its score. Its law is \(P\). We release only the winning output. For tied scores we select the earliest maximizing execution. Uniform selection among maximizing executions gives the same released-output law.

### 2.2. Missing parameter restrictions

**Lines 11–29, 41–63 and 95–96.**

The strict results require

\[
n\ge1,\qquad \varepsilon_0>0,\qquad 0<\gamma<1,\qquad \eta>-1.
\]

The upper bounds also permit \(\varepsilon_0=0\).

At zero budget, \(A=1\), every breakpoint satisfies \(u_j=v_j=1/2\), and \(R_n=1\). Hence

\[
T_n=T(n\varepsilon_0)=nT(\varepsilon_0)=0.
\]

An identical pair of probability laws realizes the full event ratio \(1\). Finite mechanisms can have exact parameter zero. The additive cost converges to zero.

I checked the equality of the two simple orders at zero in Lean.

The strict comparison theorems at lines 1636 and 1647 and the limit theorem at line 1675 have the necessary positivity hypotheses.

**Replacement for lines 11–15**

> Throughout the exactness, strictness and limiting results, assume \(n\ge1\), \(\varepsilon_0>0\), \(0<\gamma<1\) and \(\eta>-1\). The upper bounds also hold for \(\varepsilon_0=0\). One patient has at most \(n\) records. We protect simultaneous changes within one publicly fixed group.

### 2.3. Adjacency and the universal optimum

**Lines 879–963, 1466–1555 and 1817–1835.**

The underlying definition is `DPLean/Core/Grouping.lean`, lines 28–30 and 78–81.

A grouping is an arbitrary membership relation. Membership need not form a partition. Patient adjacency permits changes within one group and requires equality outside it.

This includes changing fewer than all the records of a patient. Replacement is unrestricted on the chosen coordinates. The exact model has fixed record positions.

`exists_recordChain` constructs a chain of length \(n\). Reflexivity permits padding when fewer changes are needed. Symmetry supplies the reverse inequalities.

`isLeast_tunedEps` fixes the following objects before taking the least number.

* The grouping and Boolean record positions.
* A group containing exactly \(n\) records.
* The upper bound \(n\) for all groups.
* The repetition law and record privacy budget.

Its set contains real numbers \(\varepsilon\) satisfying the patient-level guarantee simultaneously for every output space in `Type`, every measurable-space structure, every probability-valued record mechanism satisfying the record guarantee, and every measurable real score.

This is the intended universal set. Its membership proof gives the upper bound. Its lower-bound proof uses the integer-valued noisy count.

The mechanism class is inhabited. `exists_pair` at line 1493 constructs genuinely adjacent datasets with counts \(n\) and zero. The lower-bound argument therefore has an actual protected pair.

`isLeast_tunedEps_fin_three` restricts the output type to `Fin 3`. Every score on this space is measurable. The theorem uses the family of coarsenings at lines 1212–1262.

The family varies with the approximation index. Each member has the record-level guarantee by post-processing. Its middle mass at count zero is

\[
\frac{A^{-m}}{1+A}.
\]

These masses approach zero. This suffices for the universal lower bound.

No hypothesis assumes the desired patient-level parameter or a maximizing mechanism.

**Replacement for lines 22–23 and modelling-table lines 102–103**

> Record positions and their group memberships are public and fixed. Adjacency permits changing any subset of the records of one group while keeping all other records unchanged. The exactness results use Boolean records and replacement. The general upper bounds permit any reflexive symmetric record relation. Groups may overlap.

### 2.4. The two meanings of attainment

**Lines 44–53, 1084–1210, 1308–1455 and 1503–1517.**

The four main conclusions are mutually consistent.

| Question | Answer |
|---|---|
| Is \(T_n\) the least universal parameter? | Yes. |
| Does some fixed mechanism have exact parameter \(T_n\)? | Yes. |
| Can a positive-probability event realize \(e^{T_n}\)? | No. |
| Can a mechanism with finite output and finite dataset spaces have exact parameter \(T_n\)? | No. |

`noisyCount_tuned_iff` and `geometric_noisyCount_iff` have the important quantifier order

\[
\exists j<n,\quad \forall\varepsilon,\quad
\operatorname{DP}(M_j,\varepsilon)\iff T_n\le\varepsilon.
\]

A single maximizing score is selected before the privacy budget is quantified. This rules out the concern that the witness changes with the proposed budget.

The construction uses

\[
\Pr(N=x)=\frac{A-1}{A+1}A^{-|x|}.
\]

At counts zero and \(n\), the upper tails above \(j\) have probabilities \(u_j\) and \(v_j\). Each nonpositive integer has base likelihood ratio \(A^n\). Going towards negative infinity makes the remaining intermediate-score mass vanish.

`count_sharp` proves the lower bound by taking a limit of inequalities. The convergence of the individual selected likelihood ratios is a valid mathematical explanation. The file does not expose that convergence as a separate `Tendsto` theorem.

`tuned_event_lt` quantifies over measurable events of positive selected probability under the first endpoint. The reverse statement follows by reversing the chain.

The proof at lines 1322–1393 handles two cases. On the set where the first rank inequality is saturated, the base endpoint domination improves by \(A^2\). Outside that set, the selection-density comparison is strict.

`finite_not_attained` requires a finite output type with measurable singletons. `finite_mechanism_not_attained` additionally requires a finite dataset type.

The dataset condition matters. With infinitely many Boolean positions, one can partition datasets into countably many classes invariant under finite changes. On class \(m\), use the \(m\)-th three-output coarsening. The class can depend on the infinitely many positions outside the protected patient. Each adjacent pair stays inside one class. The resulting single three-output mechanism can have universal parameter \(T_n\).

Thus the phrase “no finite mechanism” needs an explicit definition.

**Replacement for lines 46–53**

> There is one integer-valued base mechanism and one fixed score for which the least patient-level privacy parameter is \(T_n\). No measurable event of positive probability realizes the ratio \(e^{T_n}\). The integer-valued mechanism has singleton ratios approaching this value. Every fixed pair of finite output laws with measurable singletons has a strictly smaller parameter. A uniform strict improvement for one mechanism follows when both its output space and its dataset space are finite. The least bound over all three-output mechanisms is still \(T_n\).

**Replacement for lines 92–93**

> Equality in the rank comparison requires saturation of the first-step bound on the relevant upper-score set. On that set, the endpoint domination factor is at most \(A^{n-2}\). On the remaining scores, the selection-density comparison is strict.

### 2.5. The two calculation orders and all numerical claims

**Lines 55–73 and 1565–1945.**

The two orders are proved separately as valid privacy bounds at lines 1708 and 1721. Their strict ordering for \(n\ge2\) follows from the theorems at lines 1636 and 1647.

I checked the factorization in the proof at lines 1597–1599. The cross-product difference equals

\[
\frac{1-\gamma}{(1+A)ab}
\left[a(Ab-1)(b-1)+\gamma b(Aa-1)(a-1)\right].
\]

The displayed factor is correct.

For the rational example, \(A=2,\gamma=1/4,n=2\). The two breakpoint ratios are \(7/4\) and \(2\). Hence \(R_2=2\).

| Quantity | Recomputed value | Lean status |
|---|---:|---|
| Exact multiplier | \(4\cdot2^2=16\) | `example_values` |
| Group then tune | \(4(17/8)^2=289/16\) | `example_values` |
| Tune then group | \((2(3/2)^2)^2=81/4\) | `example_values` |
| Three-output ratio | \(16(1+b/4)/(1+2b)\) | `example_witness` |
| Allowed middle mass | \(0<b\le1/3\) | `example_witness` |

The three probability vectors are valid throughout the stated interval. Their entries are in descending score order. In `triLaw`, the corresponding output identifiers are \(2,1,0\).

For \(\gamma=0.01,\varepsilon_0=0.5,n=10\), I independently obtained the maximizing index \(j=8\).

| Quantity | Recomputed value |
|---|---:|
| Tune then group | 14.7938842477 |
| Group then tune | 13.1802884782 |
| Exact parameter | 12.6531371600 |

All three rounded values are correct. Lines 72–73 already label them as numerical.

The strict additive bound and the limiting constant at lines 62–63 agree with lines 1666 and 1675.

### 2.6. Prior art

**Lines 116–136.**

The verdict agrees with `reviews/codex_scan9_tuning_check.md`, lines 3–6 and 603–620.

I repeated searches for group privacy, private selection, private repetition, hyperparameter tuning, geometric repetition, best-of-\(K\), \(f\)-DP and trade-off curves.

The closest results remain the following.

* [Dong, Roth and Su, Theorem 2.14](https://arxiv.org/html/1905.02383v3) gives the exact trade-off-function group operation \(1-(1-f)^{\circ n}\).
* [Xiang et al., Theorem 3](https://arxiv.org/html/2402.13087v2) gives the generating-function derivative ratio for private selection. Substitution of the group trade-off function gives the upper-bound calculation.
* [Xiang et al., v3, Example 1](https://arxiv.org/html/2402.13087v3) also gives a three-output pure-DP tightness example for geometric repetition. This deserves explicit mention.
* [Che et al., Lemma 4.4 and Appendix B.5](https://arxiv.org/html/2608.27782) analyze the group orbit and the noisy-count mechanism for total variation.
* [Papernot and Steinke, Appendix D.3](https://arxiv.org/html/2110.03620v2) give the small-middle-outcome construction.
* [Liu and Talwar, proof of Theorem 3.2](https://arxiv.org/html/1811.07971v1) give the geometric two-denominator identity.

I did not find an earlier source establishing the simultaneous group-chain sharpness, the exact three-output supremum for every group size, or the distinction between event nonattainment and attainment by a fixed integer-valued mechanism.

The claim that the upper bound follows easily is reasonable. Xiang et al. use score-density calculations and discuss injective score functions. The measurable-space proof with explicit tie handling in Lean supplies additional technical detail.

**Replacement for lines 120–130**

> The exact group-level result is partly known. Its upper-bound calculation follows easily from Dong, Roth and Su, Theorem 2.14, and Xiang et al., Theorem 3. Liu and Talwar give the geometric selection identity in the proof of Theorem 3.2. Papernot and Steinke, Appendix D.3, and Xiang et al., Example 1, give related three-output constructions. Che et al., Lemma 4.4 and Appendix B.5, analyze the group trade-off orbit and a geometric noisy count for total variation. We did not find an earlier proof of sharpness for every group size or of the attainment distinction established here.

## 3. O1. `DPLean/Sampling/NestedCaps.lean`

### 3.1. The selection algorithm

**Lines 12–22, 181–212 and 625–713.**

`NoteTable` assigns owner identities and a real weight to each note identifier. The dataset is a finite set of identifiers. Repeated ownership triples are permitted.

`Before` orders by decreasing weight and then increasing identifier. `scan` sorts by that relation. The common notes retain their relative order under deletion.

`greedy` tests all three residual capacities. It decrements them only after accepting a note. `accepted` and `cappedSum` compute the selected set and its scalar sum.

The deletion functions remove every note incident to the chosen owner. Both executions use the same table. Recomputing the selection is part of the definition.

`accepted_eq_iff`, lines 972–979, is a useful noncircular certificate. It requires feasibility and an earlier saturated owner for every rejected note.

The algorithm agrees with the intended deterministic greedy rule in the referee report.

### 3.2. Nested ownership and extrema

**Lines 26–34, 712–770 and 1020–1333.**

`Nested E` requires equal hospitals for notes in \(E\) with the same clinician. It imposes no restriction outside \(E\).

`nestedCaps_clinician` additionally fixes a hospital \(x\) and assumes

\[
\forall e\in E,\quad d(e)=d\Longrightarrow H(e)=x.
\]

Its actual bound is

\[
\left|F(E)-F(E-d)\right|
 \le \min\{s(d),h(x)\}C.
\]

The hospital's identity matters for heterogeneous capacities. The patient and hospital bounds use \(r(p)\) and \(h(x)\), respectively.

The three extremum sets quantify over identifier and owner types in `Type`, their order and equality structures, tables, finite datasets and the protected owner. They require nesting on \(E\) and weights in \([0,C]\).

Each extremum theorem fixes the capacities before considering the set. The capacities are uniform within each owner category.

| Set | Least value | Greatest value | Witness |
|---|---:|---:|---|
| `patientChanges` | \(0\) | \(rC\) | Empty dataset and `onePatient` |
| `hospitalChanges` | \(0\) | \(hC\) | Empty dataset and `oneHospital` |
| `clinicianChanges` | \(-\min(s,h)C\) | \(\min(s,h)C\) | `exchangeTable` and `oneClinician` |

The sets allow removal of owners with no incident notes. The zero endpoints use this possibility. They can also be realized by present owners with zero-weight notes.

The patient theorem permits \(r=0\) when \(s,h>0\). The hospital theorem permits \(h=0\) when \(r,s>0\). The clinician theorem requires all three capacities positive. The public restriction to positive capacities is safe.

The negative clinician construction at lines 1122–1330 is substantive. With \(k=\min(s,h)\), the protected clinician supplies \(k\) accepted notes. Removing that clinician admits \(2k\) replacements. The difference is \(-kC\).

**Replacement for lines 26–34**

> Assume that all notes of each clinician in \(E\) belong to one hospital. For arbitrary capacity functions, removing patient \(p\) changes the sum by an amount in \([0,r(p)C]\). Removing hospital \(x\) changes it by an amount in \([0,h(x)C]\). For clinician \(d\) whose notes in \(E\) belong to hospital \(x\), the absolute change is at most \(\min\{s(d),h(x)\}C\). For each fixed choice of positive uniform capacities \(r,s,h\), all stated endpoints are attained over finite nested datasets.

### 3.3. Signed sums

**Lines 35–39, 1346–1414 and 1525–1610.**

The two scans use fresh capacities. Zero weights are omitted. The negative scan uses absolute values through `T.neg`.

For patients and hospitals, both component differences lie in a common nonnegative interval. Subtraction gives the original constant. For clinicians, either component difference can have either sign. The factor two is necessary.

`signedChanges_isGreatest` takes extrema of absolute differences. It fixes positive capacities and \(C>0\). The signed exchange construction realizes \(2\min(s,h)C\).

The `Sens` theorem has a stronger scope restriction. At lines 1582–1584 it assumes nesting and the weight bound for **every identifier in the table**. This is needed because the resulting `Sens` relation ranges over all finite datasets drawn from that table.

**Replacement for lines 38–39**

> For \(C>0\) and positive uniform capacities, all three signed sensitivity constants are attained. The individual deletion bounds require nesting and bounded weights on \(E\). The library theorem `signedSum_sens` assumes these conditions throughout the identifier table and gives sensitivity bounds for all finite datasets drawn from it.

### 3.4. Crossing ownership

**Lines 41–49, 1706–1770 and 1774–1924.**

The unit-capacity and unit-weight restrictions are stated prominently. The maximum needs two further qualifications.

`crossingChanges n` takes the absolute change in the scalar sum under deletion of **one patient**. It ranges over all ownership maps. It does not require an actual violation of nesting.

This distinction matters at \(n=1\). A one-note dataset cannot contain a clinician working in two hospitals. The set is nevertheless inhabited and its maximum is one.

The upper bound uses

\[
x\le2y+1,\qquad y\le2x,\qquad x+y\le n.
\]

For \(x\ge y\), these imply \(3(x-y)\le n+2\). For \(y\ge x\), they imply \(3(y-x)\le n\). Integrality gives \(\lceil n/3\rceil\).

The lower-bound construction sets \(k=\lfloor(n-1)/3\rfloor\). It adds up to two unaffected notes to the \(3k+1\) construction. The difference is \(k+1=\lceil n/3\rceil\).

The upper and lower bounds agree for every positive \(n\).

**Replacement for lines 41–49**

> Allow arbitrary ownership, including clinicians with notes in several hospitals. All three capacities and every note weight equal one. Among datasets with exactly \(n\ge1\) notes, the largest absolute change in the greedy scalar sum under deletion of one patient is \(\lceil n/3\rceil\). A family with one note belonging to the deleted patient attains this bound.

### 3.5. Sequential caps

**Lines 51–63, 1935–1940, 2053–2149, 2163–2173 and 2302–2527.**

`firstNotes` counts earlier identifiers belonging to the same owner. `sequentialCaps` applies the clinician prefix rule to the result of the patient prefix rule.

The patient removal theorem bounds the symmetric difference by \(2r\). The clinician removal theorem uses the raw count \(N\) in the original dataset. Its bound is

\[
\min(N,s)+2N.
\]

The two norm theorems follow by cancellation and the triangle inequality.

`seqPatientChanges` ranges over all finite datasets and all bounded assignments into the fixed normed space \(V\). `seqClinicianChanges` additionally requires exactly \(N\) raw records for the removed clinician.

The witnesses use vectors with norms \(C\), arranged in opposite directions. The constructions work in every nontrivial real normed space.

The clinician witness covers \(N=0\), \(0<N<s\), and \(N\ge s\). The exact formula also holds at \(C=0\).

Unboundedness requires \(C>0\), positive capacities and a nontrivial space. These hypotheses occur at line 2520. Without them, the prose at lines 60–61 is too broad.

**Replacement for lines 58–63**

> In every nontrivial real normed space, for fixed \(r,s\ge1\) and \(C\ge0\), the largest patient sensitivity is \(2rC\). For each raw clinician count \(N\), the largest clinician sensitivity is \((\min(N,s)+2N)C\). For \(C>0\), the latter has no finite bound as \(N\) increases. Reversing the passes exchanges the two owner roles.

**Replacement for lines 85–86**

> If \(A\subseteq B\), every member of \(A\) selected among the first \(k\) elements of \(B\) belongs to the first \(k\) elements of \(A\). Adding \(n\) elements can introduce at most \(n\) selections and displace at most \(n\) selections.

### 3.6. Numerical checks

The seven-note example agrees with Section 7.5 of the earlier report after subtracting one from each identifier.

With patient zero present, the accepted identifiers are \(\{0,3,4,5,6\}\). After deletion they are \(\{1,2\}\). The sums are five and two. The change is three.

For 511 notes,

\[
511=3\cdot170+1,\qquad
341-170=171=\lceil511/3\rceil.
\]

The file proves the general formula through `crossing_family`. It does not contain a separate theorem for the displayed 511-note numerical instance. I checked that specialization in the scratch copy.

The seven-note theorem explicitly states the two accepted sets and sums. Its displayed difference and the protected patient's single note follow by direct arithmetic and evaluation. I checked both separately in Lean.

**Replacement for lines 43–47**

> The seven-note example has accepted sums five and two, giving a change of three. The removed patient has one note. More generally, `crossing_family` proves that \(3k+1\) notes can give a change of \(k+1\). The numerical specialization \(k=170\) gives 511 notes and a change of 171.

The \(\sqrt d\) factor at lines 90–93 is correct for coordinatewise composition. It is already identified as outside Lean.

### 3.7. Prior art and the newly accessible abstract

**Lines 104–126.**

The earlier report explicitly gives **PARTLY KNOWN** for the signed construction at `reviews/codex_scan9_units_check.md:5`. The module's broad opening novelty statement obscures this distinction.

The relevant published procedures differ in identifiable ways.

* [Aden-Ali et al., Algorithm 3, Theorem 4.2 and Corollary 4.3](https://arxiv.org/html/2611.33672v1#S4) use decreasing edge weights, consistent tie resolution and residual degree caps. Their main analysis concerns simple graphs. The paper identifies hypergraph extension as an open question.
* [Bobocea and Smith, Theorem 4 and Appendix A](https://arxiv.org/html/2611.38585v1) establish graph monotonicity and the signed two-scan construction. Their discussion explicitly identifies the hypergraph difficulty.
* [Ganesh et al., Algorithm 2](https://arxiv.org/html/2503.03622v1) already use the all-owners capacity test in a single greedy pass. They order by attribution cardinality. Their contribution-bounding privacy setting keeps the attribution graph fixed.
* [Jain, Smith and Wagaman](https://arxiv.org/html/2403.04630v2) distinguish degree checks in the original stream from checks in the projected stream. The latter is closely related to residual-capacity greedy acceptance.
* [Hierarchical b-Matching](https://arxiv.org/abs/1904.10210) studies nested feasibility and maximum cardinality. Its abstract does not establish the deletion-sensitivity result audited here.
* [Hu, Ding and Dong, Section 4.2](https://arxiv.org/html/2511.20125v1#S4.SS2) intersect the original endpoint prefixes. Their cycle example already establishes linear instability for that procedure.
* [Cohen-Addad et al., Algorithm 1](https://arxiv.org/html/2507.23432v1) use distributed proposals requiring agreement among owners. [The synthetic-data guide, Section 7.2](https://arxiv.org/html/2512.03238v2#S7.SS2) discusses related multi-attribution preprocessing.

I located an [HTML abstract and public reviews of the stable contribution-bounding submission](https://acceptodds.com/papers/iclr2027-33858). OpenReview presented a browser-verification challenge. I stopped there. I found no arXiv abstract under the submission title.

The accessible abstract is material prior art. It reports a characterization using the number of selected examples that change after deletion. It also reports linear instability for exact contribution bounding even at degree two. Its positive construction uses quadratic regularization and randomized rounding.

The visible discussion identifies maximum-cardinality selection on odd cycles as a lower-bound setting.

This overlaps with the general warning about unstable contribution bounding. A large change in the selected set can coexist with almost equal selected cardinalities. The crossing theorem here proves a large change in the scalar cardinality itself.

I found no evidence in the accessible abstract or discussion of the nested clinician constant, the signed clinician factor two, the exact crossing scalar bound, or the sequential constants. Full-text overlap remains unresolved.

**Replacement for lines 106–118**

> The signed construction is partly known. Bobocea and Smith, Theorem 4 and Appendix A, give the separate positive and negative scans for graph queries. Aden-Ali et al., Section 4, provide the closely related weighted greedy graph projection. Ganesh et al., Algorithm 2, use an all-owner greedy capacity test for multi-attribution data with a fixed attribution graph. We did not find the nested three-owner sensitivity bounds, their sharp clinician constants, or the exact scalar instability bound for this greedy rule under arbitrary ownership.

**Replacement for lines 120–126**

> The instability of contribution-bounding procedures is partly known. Hu, Ding and Dong, Section 4.2, give a linear example for simultaneous endpoint-prefix selection. The public abstract of “Node-Private Learning from Multi-Attribution Data via Stable Contribution Bounding” reports linear changes in the selected set for exact contribution bounding and describes a regularized randomized selector. We did not find the exact two-pass constants or their order dependence in the material we examined. We could access the submission's abstract and public discussion, but its full text remains unchecked.

## 4. P5. `DPLean/Sampling/LocalStepsAggregation.lean`

### 4.1. Exact published statement and interpretation

**Lines 6–24, 867–875 and 97–105.**

I checked [arXiv 2507.09990v1](https://arxiv.org/html/2507.09990v1), including Definition 1, Algorithm 1, Equation (7), Theorem 1, Lemma 7 and Appendix A.2.

The [version history](https://arxiv.org/abs/2507.09990) lists v1 submitted on 14 July 2025.

Theorem 1 assumes gradient sensitivity \(C=1\). Its protected dataset is the joint collection of client data. Its stated output is the final pair of global LoRA matrices.

The displayed variance expression is

\[
\sigma^2=
O\left(
\frac{q_D^2m q_KT
\log(2/\delta)\log(2Tq_K/\delta)}
{\varepsilon^2K}
\right).
\]

`fedaskVar` at lines 869–870 agrees exactly after replacing the \(O\) expression by a positive multiplier \(C_0\).

The theorem does not spell out the asymptotic variables, the dependency of the constant, or a restricted range for the number of local steps. Reading it as a uniform sufficient calibration is reasonable. It is also essential to the verdict.

The displayed \(O\) notation alone does not identify a particular sufficient constant. The Lean construction rules out every fixed positive constant under the stated reading.

There is a stronger consequence of the scalar lower bound. Throughout the many-step family, every variance bounded by \(16C_0\) satisfies the same lower-bound argument. This includes smaller choices within the proposed order. This observation follows from `hockeyStick_family_ge` and elementary monotonicity of its right-hand side.

The first paragraph already explains the uniform reading and the distance from experiments. The distinction between the formal scalar result and the written reduction only appears in the third paragraph.

The title at line 6 is too categorical.

**Replacement title**

> Limits of joint noise scaling for adaptive private local steps

**Replacement opening paragraph**

> We examine Theorem 1 of FedASK, arXiv 2507.09990v1, under the reading that one positive universal multiplier of the displayed variance expression suffices. Under this reading, the inequality as printed fails for these parameters. The counterexample uses one-record replacement and observes only the final global factors. Its parameters are asymptotic and far from the reported experiments. Lean proves the scalar counterexample. The reduction from the final LoRA factors to its observable scalar sum is a written argument, with one projection identity verified in Lean. We draw no conclusion about the privacy budgets of the reported checkpoints.

### 4.2. The modelling choices

**Lines 26–32 and 83–95.**

The table covers the principal choices in Section 6.3 of the earlier report. Several entries need a more precise classification.

| Choice | Audit finding |
|---|---|
| One record replaced | Compatible with Definition 1. The definition also uses presence-and-absence language, so the precise adjacency interpretation needs disclosure. |
| Fixed client and record counts | Explicit in `FedAdj`. |
| Disjoint client datasets | Used by Appendix A.2. Record positions can carry distinct identities even when losses coincide. |
| Private branch and fixed \(A\) | Explicit in Algorithm 1 and Section 3.2. |
| Rank one | Permitted by Theorem 1. |
| Dimension | The construction embeds in any square dimension \(d_l\ge2\). |
| Initial factors and \(W_0\) | Algorithm 1 leaves the initialization law unspecified. These are particular admissible choices under the stated reading. |
| Scaling | Specify \(\alpha=r=\gamma=1\) separately. |
| All clients, one round | Theorem 1 states no strict restriction excluding \(q_K=1,T=1\). |
| One uniform record per step | A fixed-size sampling interpretation. The paper does not fully specify the sampling distribution in Algorithm 1. |
| Independent sampling across steps and clients | An explicit modelling assumption compatible with the local procedure. |
| Fresh independent Gaussian noise | Required by the scalar reduction. |
| Gradient clipping | The chosen losses have gradient norms at most \(1/2\). Clipping at one is inactive. |
| Sensitivity one | Attained on the allowed record domain. The many-step witnessing pair has individual gradient difference \(1/2\). |
| \(p=0\) | Permitted by the privacy statement and used in Section 5.3. |
| Gaussian sketch | The Gaussian law is specified in the aggregation analysis. Algorithm 1 only instructs generation of the projection. |
| Sum and average | Algorithm 1 displays sums. Other passages discuss averages. Both permit recovery of the chosen statistic up to a known nonzero scale. |
| Observer | Final global factors alone suffice. |
| Reported training configurations | Different losses, ranks, sample sizes and schedules. |

**Replacement for the modelling-table introduction and the ambiguous rows**

> We use the following explicit interpretation of the private branch of Algorithm 1. Definition 1 permits the one-record replacement reading used here. Client datasets have fixed sizes and disjoint record positions. Each local step independently selects one uniform record and adds fresh independent Gaussian noise. We set \(r=\alpha=\gamma=1\), \(A^0=e_1^\top\), \(B^0=0\), \(W_0=0\) and \(p=0\). We use a shared standard Gaussian sketch independent of the local randomness. These choices specify details that Theorem 1 and Algorithm 1 leave open. The observer receives only the final global factors.

### 4.3. The scalar model and its witnesses

**Lines 147–188, 322–340, 431–575, 752–776, 837–864 and 1271–1276.**

`LocalLoss` represents a continuously differentiable scalar function with derivative bounded in absolute value by \(1/2\).

The sensitivity extremum is

\[
\max_{\ell,\ell',x}|\ell'(x)-{\ell'}'(x)|=1,
\]

where the derivatives are evaluated at a common state. The witness consists of linear losses with slopes \(1/2\) and \(-1/2\). The set is inhabited.

`lsaNoise` draws the index and Gaussian noise independently. `localRun` uses successive kernel binds. `fedAggregate` takes a product of client laws and maps it to their sum.

`FedAdj` permits equality and changes at one fixed client-record position. Both counterexamples supply a pair with a genuine change.

The ordinary-client loss is

\[
\ell(x)=
\begin{cases}
x^2/2,& |x|\le1/2,\\
|x|/2-1/8,& |x|>1/2.
\end{cases}
\]

The values and derivatives agree at the two breakpoints. Its derivative gives the soft-threshold recursion exactly.

The moment theorem proves integrability and the bound

\[
\mathbb E|X_j|\le v+\frac14.
\]

The energy argument uses

\[
F(x)^2\le x^2-|x|+\frac14.
\]

The monotonicity argument establishes the required nondecrease of the second moment from the zero initial state. There is no assumed moment bound carrying the conclusion.

The distinguished client has one slope \(-1/2\) record in the first dataset. Its remaining records have zero slope. In the second dataset all its slopes are zero.

The expected final signal is \(m/(2N)\). The variance is bounded by \(m(v+1/4)\).

The test event is exactly

\[
E=\left\{S>\frac{m}{4N}\right\}.
\]

The proof at lines 852–863 uses that event. Both errors are bounded by

\[
r=(K-1)(v+1/4)\frac{8N}{m}
   +m(v+1/4)\left(\frac{8N}{m}\right)^2.
\]

`hockeyStick_fedAggregate_ge` gives the claimed directed divergence for the explicit pair. The bound can be trivial for small \(m\) or large \(v\). Its substantive application is the family at lines 930–989.

### 4.4. The high-privacy regime and recomputation

**Lines 13–16, 40–48 and 888–1045.**

I checked [Assumption 1 of arXiv 2111.09278v3](https://arxiv.org/html/2111.09278v3). Its conditions translate to

\[
q_D=o(1),\qquad \varepsilon<1,\qquad
\sigma=\Omega\left(q_D\sqrt{\frac{m}{\log(2Tq_K/\delta)}}\right).
\]

FedASK Lemma 7 explicitly invokes small subsampling and the third condition of that assumption.

For the many-step family,

\[
K=N=n^3,\quad m=n^7,\quad
q_K=T=1,\quad q_D=n^{-3},\quad
\varepsilon=\frac12,\quad\delta=e^{-n}.
\]

The printed scale becomes

\[
v=4C_0\left(\frac{n+\log2}{n}\right)^2
\le16C_0.
\]

The required standard-deviation scale is

\[
q_D\sqrt{\frac{m}{\log(2/\delta)}}
=\sqrt{\frac{n}{n+\log2}}.
\]

The ratio of the actual standard deviation to that scale is

\[
2\sqrt{C_0}\left(1+\frac{\log2}{n}\right)^{3/2}.
\]

For every fixed \(C_0>0\), this is bounded below by \(2\sqrt{C_0}\). The Lean theorem `fedask_family_regime` proves the required inequality.

The error calculation gives

\[
r=\left(\frac{72}{n}-\frac8{n^4}\right)(v+1/4)
\le \frac{72(v+1/4)}n.
\]

Since \(1+e^{1/2}<3\),

\[
H_{1/2}\ge1-\frac{216(v+1/4)}n.
\]

The threshold \(n\ge50000\max(1,C_0)\) implies a lower bound strictly above \(9/10\).

For \(C_0=1,n=50000\),

\[
1-\frac{216(16+1/4)}{50000}
=1-\frac{3510}{50000}
=\frac{4649}{5000}=0.9298.
\]

This numerical specialization is correct. The source file does not declare the exact rational equality as a theorem. I verified it separately in Lean.

The source proof at lines 986–990 establishes \(e^{-n}\le9/10\). The stronger strict inequality in the prose is true. I verified that separately as well.

At the smallest displayed \(n\), the construction already requires \(125\,000\,000\,000\,000\) clients and \(7.8125\times10^{32}\) local steps. These are numerical consequences of the family.

The experimental numbers match [FedASK Section 5.1](https://arxiv.org/html/2507.09990v1). The 7B configuration uses rank 64, batch size 8 and 4000 rounds. The 13B configuration uses rank 128, batch size 6 and 8000 rounds. The paper reports ten local steps and budgets 1, 3 and 6. These are reported experimental settings, outside the Lean theorems.

**Replacement for lines 43–46**

> For every fixed \(C_0>0\) and integer \(n\ge50000\max(1,C_0)\), the scalar aggregate satisfies \(H_{1/2}>9/10>e^{-n}\). The family satisfies the cited small-sampling and high-privacy asymptotic conditions. As a numerical specialization, \(C_0=1\) and \(n=50000\) give the rational lower bound \(4649/5000=0.9298\).

### 4.5. The one-step example

**Lines 47–51 and 1049–1175.**

The one-step witness in Lean uses slopes \(1/2\) and \(-1/2\). The earlier report uses slopes zero and \(-1\).

The two scalar experiments differ by a common translation. The Lean choice keeps every record inside `LocalLoss`.

The observed event in Lean is \(S>0\). The corresponding event in the report is \(S>1/2\). Their probabilities agree after translation.

The variance is

\[
v=C_0\frac{\log^2(8n)}{n^2}.
\]

The lower bound

\[
H_1\ge\frac1n-4v(1/n+e)
\]

eventually exceeds \(1/(4n)\) for every fixed multiplier.

The explanation at line 48 contains a substantive error. Vanishing noise alone does not violate the cited asymptotic noise condition.

For these parameters,

\[
q_D\sqrt{\frac{m}{\log(2Tq_K/\delta)}}
=\frac1{n\sqrt{\log(8n)}}.
\]

Consequently,

\[
\frac{\sigma}{q_D\sqrt{m/\log(2Tq_K/\delta)}}
=\sqrt{C_0}\log^{3/2}(8n)\longrightarrow\infty.
\]

The example satisfies the noise lower-order condition. It also satisfies \(q_D=o(1)\). The condition it fails in the full cited Assumption 1 is \(\varepsilon<1\), because it sets \(\varepsilon=1\).

This also qualifies the wording of the earlier report at `reviews/codex_scan9_peft_check.md:1828`.

**Replacement for lines 47–51**

> The unrestricted variance expression also fails for one client and one local step with \(q_D=1/n\), \(\varepsilon=1\) and \(\delta=1/(4n)\), for every fixed positive multiplier and all sufficiently large \(n\). The noise tends to zero. This example satisfies the cited asymptotic noise lower bound and falls outside the strict condition \(\varepsilon<1\). Since \(K=1\), it concerns the local sampling dependence. The many-step construction establishes the separate failure of uniform joint noise scaling.

### 4.6. The written LoRA reduction

**Lines 73–81 and 1603–1610.**

The reduction is mathematically sound with explicit choices. The following steps matter.

1. Choose a square dimension \(d_l\ge2\). Set \(r=\alpha=\gamma=1\), \(A^0=e_1^\top\), \(B^0=0\) and \(W_0=0\).

2. The local weight matrix is
   \[
   W=W_0+\frac{\alpha}{r}BA=Be_1^\top.
   \]
   Therefore \(W_{11}=B_1\).

3. For a record loss \(W\mapsto\ell(W_{11})\), the gradient is \(\ell'(B_1)E_{11}\). Its Frobenius norm is at most \(1/2\). Clipping at one leaves it unchanged.

4. [Equation (7)](https://arxiv.org/html/2507.09990v1) subtracts the noisy gradient multiplied by \(A^\top\). The first coordinate satisfies
   \[
   B_{1,j+1}=B_{1,j}-\ell'_i(B_{1,j})-Z_{11,j+1}.
   \]
   The negative Gaussian noise has the same law as the positive Gaussian noise in `lsaStep`.

5. Other coordinates cannot influence this derivative. The independent client experiments therefore yield exactly the scalar aggregate in Lean.

6. With \(p=0\), write \(b=\sum_kb_k\) and \(w=e_1^\top\Omega\). The first aggregate is \(bw\). A standard Gaussian sketch gives \(w\ne0\) almost surely.

7. For \(b\ne0\), a thin QR decomposition supplies a unit column \(Q\) satisfying \(wb=Qr\) for some scalar \(r\). Hence \(QQ^\top b=b\). When \(b=0\), the same identity holds for any unit completion.

8. The second aggregate before transposition is \(e_1b^\top Q\). The matrix passed to the SVD is \(Q^\top be_1^\top\). Its rank is at most one.

9. Retaining one singular component reconstructs that matrix exactly. The factor update gives
   \[
   B^1A^1=QQ^\top be_1^\top=be_1^\top.
   \]

10. The \((1,1)\) entry of the product is the scalar sum. Averaging introduces a known nonzero rescaling. The distinguishing event is measurable from the final factors alone.

The hypothesis \(\gamma\alpha/r=1\) in the current text is insufficient by itself for step 2. The separate condition \(\alpha/r=1\) ensures the scalar loss receives exactly the intended state.

The current text also omits the transpose in step 8 and the zero-column QR case.

`rankOne_reconstruction` proves step 7 under its unit-vector and collinearity hypotheses. It does not construct a Gaussian sketch, a QR routine, an SVD or the full federated output distribution.

**Replacement for lines 75–81**

> Choose \(d_l\ge2\), \(r=\alpha=\gamma=1\), \(A^0=e_1^\top\), \(B^0=0\), \(W_0=0\) and \(p=0\). For the record loss \(W\mapsto\ell(W_{11})\), we have \(W_{11}=B_1\). The full gradient equals \(\ell'(B_1)E_{11}\), so clipping at one is inactive. Equation (7) gives the scalar recursion because negating a centered Gaussian preserves its law. Let \(b=\sum_k b_k\). The first aggregate is \(b(e_1^\top\Omega)\), with a nonzero Gaussian multiplier almost surely. Thin QR gives \(QQ^\top b=b\), including the zero-column case with a unit completion. After transposition, the second aggregate is \(Q^\top be_1^\top\). Its rank is at most one, so the rank-one SVD reconstructs it exactly. Thus \(B^1A^1=be_1^\top\). The first entry of the final product reveals the scalar sum, up to a known scale under averaging. This reduction is a written argument. Lean verifies the projection identity in `rankOne_reconstruction`.

### 4.7. Equation (21) and what remains valid

**Lines 18–19, 69–71 and 107–113.**

[Appendix A.2, Step 2, Equation (21)](https://arxiv.org/html/2507.09990v1) divides the local Rényi cost by the number \(K_s\) of participating clients.

Disjointness gives parallel composition for the joint client output conditional on common previous history. An improvement by \(K_s\) requires additional properties of the aggregate mechanism.

The current description of the noise at lines 70–71 is too strong. In the scalar model, the last step of every client contributes an independent fresh Gaussian. Those \(K\) final noises survive in the sum even when the previous steps are adaptive.

The lower bound establishes that the complete historical noise accumulation cannot be assumed to survive with the proposed uniform privacy benefit.

The one-step theorem proves \(1/(\sigma\sqrt K)\)-GDP for positive \(K,N,\sigma\). The general scalar theorem proves \(\sqrt m/\sigma\)-GDP. These are sufficient bounds. Neither statement asserts the exact GDP parameter.

The two sketches are jointly obtainable from the private local factors, previous state and public randomness. The second sketch's dependence on the first sketch does not prevent this joint post-processing argument.

**Replacement for lines 69–71**

> Appendix A.2, Equation (21), divides the local Rényi cost by the number of participating clients. Disjointness alone establishes a parallel-composition bound. The final Gaussian noise of each client survives in the scalar sum. Adaptive gradients can substantially reduce the effect of earlier noises. The counterexample rules out the stated uniform variance scaling for the final-factor observer.

**Replacement for lines 109–113**

> Conditional on a common previous history, disjoint client datasets permit parallel composition for the joint private client output. Its privacy cost is bounded by the largest local cost. Subsequent aggregation and both sketches are joint post-processing of the private local factors and public information. For a sum of bounded queries with fresh independent final Gaussian additions, the aggregate noise variance is \(K\sigma^2\). This gives the corresponding \(1/K\) improvement in required per-client variance for that aggregate-only observation.

### 4.8. The corrected theorem

**Lines 49–56 and 1426–1597.**

`FedAlg.run_gdp` has no hypothesis that already assumes the claimed GDP guarantee.

The structure distinguishes the following operations.

* `init` is a common probability law.
* `select` is a common Markov kernel on the current state.
* `query` accesses the current client's dataset.
* `upd` receives the state and noisy query.
* `server` is a common Markov kernel on the state.

The underlying `noisyStep` at `DPLean/Core/Training.lean:35–37` explicitly adds fresh isotropic Gaussian noise before applying the update.

`hm` requires measurability of the composite update with a fixed client dataset. This ensures that the resulting local step is a Markov kernel. It imposes no privacy inequality.

`hs` requires

\[
\forall t,j,\omega,\quad
\|q_{t,k_0,j}(\omega,D_{k_0})
-q_{t,k_0,j}(\omega,D'_{k_0})\|\le1.
\]

This is a substantive sensitivity assumption. Both queries are evaluated at the same state. It does not compare the actual random trajectories or assume any GDP property.

`hD` requires equality of every other client's dataset. The changed client's dataset can differ arbitrarily, subject to `hs`. This is more general than record replacement.

The implementation processes clients in `List.finRange K` order. Each client receives \(m\) local stages. Unselected clients can leave the state unchanged.

The proof charges \(1/\sigma^2\) to the squared GDP parameter for each affected step. Other clients have identical conditional kernels at the same state. Their additional cost is zero. The sum for a round is \(m/\sigma^2\). The result for \(T\) rounds is

\[
\mu=\frac{\sqrt{mT}}{\sigma}.
\]

The caller does not provide this composition bound.

The server can adapt to the entire preceding state. Selection can also depend on that state. The kernels have no direct access to the raw datasets. This is more precise than unconditional data-independent scheduling.

The theorem permits arbitrary state interactions in the specified sequential order. Identifying the sequential execution with a parallel implementation additionally requires local operations that preserve the other clients' independent state. The comment at lines 1502–1503 omits that update restriction.

`FedAlg.run_gdp` is a pairwise `Indist` theorem. Reversing the pair supplies the other direction. Applying it to every adjacent pair establishes the DP statement.

`FedAlg.final_approx` requires positive \(\sigma\), positive \(mT\), nonnegative \(\varepsilon\), a measurable final function and the Gaussian profile inequality. The prose omits several of these conditions.

For `fedAggregate_gdp` and `fedAggregate_one_gdp`, \(N>0\) and \(\sigma>0\) are explicit. At \(K=0\), `FedAdj` has no witnesses. Those specializations are vacuous. This has no effect on the positive-client results.

I independently instantiated `FedAlg.run_gdp` in Lean with two clients, scalar `LocalLoss` queries, a subtractive noisy update and the nonlinear server function \(x\mapsto x^2\). The measurability and sensitivity hypotheses were discharged directly.

**Replacement for lines 49–56**

> For \(K,N\ge1\) and \(\sigma>0\), the scalar aggregate is \(\sqrt m/\sigma\)-GDP. For one local step it is \(1/(\sigma\sqrt K)\)-GDP. The general theorem processes clients in a fixed order, using fresh isotropic Gaussian noise at each local query. The two datasets agree outside one client. At every fixed state, each query of that client has sensitivity at most one. State updates are measurable. Selection and server computations may adapt to the current state through common Markov kernels. Raw client data enter only through the noisy queries. The final state is \(\sqrt{mT}/\sigma\)-GDP. For \(mT>0\), \(\varepsilon\ge0\) and \(G_\varepsilon(\sqrt{mT}/\sigma)\le\delta\), every measurable function of the final state satisfies the corresponding approximate-DP bound.

### 4.9. Version and prior-art wording

**Lines 97–105 and 120–133.**

The version table needs to preserve the uniform interpretation in each failure verdict.

The [NeurIPS 2025 proceedings abstract](https://proceedings.neurips.cc/paper_files/paper/2025/hash/a686ddca183f72ee9f3f04896eb11bcb-Abstract-Conference.html) confirms the publication and DOI. I did not inspect the proceedings PDF or supplement. The failure verdict applies to the arXiv text examined here.

The [Pith machine review dated 6 August 2026](https://pith.science/paper/2507.09990) already questions Equation (21) and discusses the individual-message observer. Its discussion includes inconsistent statements about summing privacy costs. Its objection to obtaining the division solely from disjointness is prior art. I found no comparable explicit final-factor lower bound there.

[Theorem 4.1 of arXiv 2111.09278v3](https://arxiv.org/html/2111.09278v3) uses a closely related aggregation scaling. Its stated calibration uses a lower-order condition on the standard deviation and an \(O(\varepsilon)\) privacy conclusion. These details distinguish its statement from the FedASK expression.

[Theorems 4.6 and 4.7 of arXiv 2407.19286v2](https://arxiv.org/html/2407.19286v2) explicitly address several local steps, aggregate release, sum-dominating mechanisms and auxiliary states. The version date of 24 March 2025 is correct. The source at 2111.09278v3 is dated 5 January 2023.

I assign no failure verdict to either earlier paper.

I repeated the search for counterexamples involving multiple local steps, joint noise scaling, secure aggregation and adaptive local noise. I also examined the relevant passages in [SeFoRA](https://arxiv.org/html/2608.10144v1), [FedGSA](https://arxiv.org/html/2608.03267v1), [From Bilinear to Linear](https://arxiv.org/html/2609.26091v1), [Stable-Plastic Subspace Construction](https://arxiv.org/html/2610.17904v1) and [On the Observability of Heterogeneous Federated LoRA](https://arxiv.org/html/2612.17976v2). I found no earlier matching final-factor counterexample in those passages.

The last title is the title of v2. The earlier referee report links to v1, which has a different title.

**Replacement for lines 101–105**

> For arXiv 2507.09990v1, under the stated uniform-multiplier reading, the inequality as printed fails for the one-step unrestricted family and the many-step family satisfying the cited asymptotic conditions. The latter violation is observable from the final factors alone. Individual-message observation is a stronger observation model. The one-step independent Gaussian aggregate retains the usual joint noise benefit. We checked the NeurIPS 2025 abstract and give no verdict on its full proceedings text.

**Replacement for lines 120–133**

> The objection to the aggregation argument is partly known. A public Pith machine review dated 6 August 2026 questions the division in Equation (21) and discusses the distinction between individual messages and aggregate release. Related joint noise scaling appears in Theorem 4.1 of arXiv 2111.09278v3 and Theorems 4.6 and 4.7 of arXiv 2407.19286v2. We give no verdict on those theorems. To our knowledge, the material examined does not contain the explicit bounded-gradient construction above or its final-factor lower bound.

## 5. Numerical claims requiring explicit labels

| File and lines | Claim | Status |
|---|---|---|
| `BestOfKPatient.lean:65–70` | \(16,\ 289/16,\ 81/4\), three probability vectors and middle ratio | Lean theorems. |
| `BestOfKPatient.lean:72–73` | \(14.794,\ 13.180,\ 12.653\) | Correct. Already labelled numerical. |
| `NestedCaps.lean:43–44` | Seven notes, sums five and two, change three, one removed note | The sums and accepted sets are explicit Lean conclusions. The difference and raw degree are direct calculations, separately checked in Lean. |
| `NestedCaps.lean:46` | 511 notes and change 171 | Correct numerical specialization. Currently unlabelled. Separately checked in Lean. |
| `NestedCaps.lean:90–93` | Coordinatewise factor \(\sqrt d\) | Correct analytical consequence. Already identified as outside Lean. |
| `LocalStepsAggregation.lean:13–14,40–47` | Family exponents, \(50000,\ 216,\ 16,\ 9/10,\ 2\sqrt{C_0}\) | Supported by the Lean family theorems. |
| `LocalStepsAggregation.lean:15–16` | Experimental ranks, batch sizes, local steps, rounds and privacy budgets | Correct published experimental settings. Label them as reported settings. |
| `LocalStepsAggregation.lean:44` | \(4649/5000=0.9298\) | Correct numerical specialization. Currently unlabelled. Separately checked in Lean. |
| `LocalStepsAggregation.lean:43` | \(9/10>e^{-n}\) | Correct. The source uses a weak inequality sufficient for its contradiction. Strictness was separately checked in Lean. |
| `LocalStepsAggregation.lean:75–81` | Rank, initialization and scaling constants in the reduction | Parameters of the written construction. The separate choices \(\alpha=r=\gamma=1\) are needed for the stated derivation. |

