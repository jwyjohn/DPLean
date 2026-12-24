# codex review (lean audit b2: top-k, min-p, adaptive truncation, top-k release), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review; they differ from the line numbers in this repository. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Finding |
|---|---|---|
| K1. Upper bound and sharpness | OK | The Lean statements establish the envelope in Section 8, including the finite attainment qualifications. |
| K1. Cutoff convention | PROBLEM | Replacing a negative cutoff by zero can change the value at zero. |
| K1. Relation to nucleus sampling | PROBLEM | The formula identity is correct. The novelty paragraph omits the earlier top-k plateau and the regime restriction on the nucleus interpretation. |
| K1. Proof description | PROBLEM | The empty shared-event case and the endpoint argument need clarification. |
| K1. Numerical example | OK | Both decimals are correct. The finite grid alone does not establish strictness over continuous scores. |
| K2. Adaptive model | OK | Earlier tokens can determine a new ordered score pair at every history. |
| K2. Generic composition | PROBLEM | The module description omits the essential hypothesis for sharpness. |
| K2. Nucleus attainment | OK | The vocabulary and box quantifiers are correct. The formal result is weaker than Section 9.5. |
| K2. Min-p nonattainment | OK | The least upper bound and strictness results establish exactly the intended conclusion. |
| K2. Early stopping | PROBLEM | Both decoder classes can contain identical point masses. I confirmed this in Lean. |
| K2. Numerical statements | PROBLEM | All numerical inequalities are correct. The prose confuses a limiting floor with the positive-sensitivity plateau. |
| K2. Composition precedents | OK | Theorem 3.3 and `approx_composes_sharp` support the attribution. The one-direction version deserves a qualification. |
| K5. Gumbel model | OK | The sequential law is correct. The module explicitly identifies the external equivalence theorem. |
| K5-S. Universal sharp cost | OK | The universal quantifiers, logarithmic ratio set and strict nonattainment are correct. |
| K5-S. Counterexample | OK | The exact rational calculation reproduces Section 12.4. The conjecture belongs to the research note. |
| K5-U. Exact finite cost | OK | The formula, attainment, endpoint cases and strict improvement are correct. |
| K5. Prior art and limits | PROBLEM | The contribution relative to private top-k selection needs greater precision. The blanket statement about releasing the set is too broad. |
| K6. Complete profile | OK | The formulas, witnesses and least upper bound agree with Section 13. |
| K6. Attainment | OK | The equivalence is exactly the criterion in Section 13.5, including equality. |
| K6. Parameter ranges | PROBLEM | The description of the other regimes omits necessary hypotheses. The stationary-point description needs a qualification. |
| K6. Numerical examples and prior art | OK | All displayed decimals reproduce correctly. The novelty claim is appropriately limited. |
| Published inequality failures | OK | None of these four modules challenges an inequality printed in a published paper. |
| Lean verification | OK | All four source files passed individual checks. All 73 axiom checks returned only the three standard axioms. |

## 1. Verification and common definitions

I checked each source file with `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false`. All four commands exited successfully.

I also imported the four modules together and ran 73 `#print axioms` commands. These covered the main results, the supporting numerical theorems and `approx_composes_sharp`.

Every result depended exclusively on:

```lean
[propext, Classical.choice, Quot.sound]
```

I found no `sorryAx`, additional mathematical axioms or assumptions encoding the desired conclusions.

The common definitions are faithful to the reference report.

| Definition | Location | Finding |
|---|---|---|
| `softmax` | `BoxSoftmax.lean:35` | Normalized exponential weights. |
| `BoxAdj` | `BoxSoftmax.lean:59–60` | Both vectors lie in `[0,a]`. Every coordinate changes by at most `b`. |
| `boxEps` | `BoxSoftmax.lean:67–68` | The exact ordinary softmax box parameter in its stated regime. |
| `IsNucleus` | `Nucleus.lean:90–91` | Ranked support, sufficient mass and minimality under deletion. |
| `IsTopK` | `Nucleus.lean:126–127` | Exactly `k` items, with arbitrary admissible boundary ties. |
| `truncLaw` | `Nucleus.lean:130` | Renormalization on the retained set. |
| `truncValues` | `MinP.lean:241–243` | All ordered adjacent score pairs and all events. |
| `minPSet` | `MinP.lean:313` | Inclusive score threshold relative to the maximum. |

The adjacency relation is symmetric. Taking all ordered pairs therefore includes both directions of differential privacy.

For a finite alphabet, the maximum over event differences equals the hockey-stick divergence. For pure privacy, pointwise probability inequalities imply the corresponding event inequalities by summation.

I found no `IsLeast` declaration in the four audited files. The two equivalences for pure privacy in K5 establish the corresponding least-parameter characterizations directly.

## 2. K1. `DPLean/Selection/TopKProfile.lean`

### 2.1. Main mathematical statements

Reference: `reviews/codex_scan8_infer_check.md:1859–2260`.

The definitions at lines 65–80 give

\[
E=e^b,\qquad \lambda=\frac{V-k}{k},\qquad
D=1+(E^2-1)\lambda.
\]

The raw cutoff is \(2\log(E/D)\). The two expressions are

\[
\frac{(E-e^{\epsilon/2})^2}{E^2-1}
+\lambda e^\epsilon
\quad\text{and}\quad
\frac{\lambda E^2}{D}.
\]

Both agree with Section 8.

| Declaration | Lines | Verdict |
|---|---:|---|
| `topKDelta_eq_nucleusDelta` | 110–116 | Correct algebraic identity. |
| `topKDelta_cut` | 124–130 | Equality at the raw cutoff. |
| `continuous_topKDelta`, `antitone_topKDelta` | 146–156 | Correct for the stated parameter range. |
| `topKCut_share_nonpos_iff` | 164–174 | Correct coarse-truncation criterion. |
| `trunc_profile_le_topKDelta` | 509–554 | All events and all admissible tie choices. No width assumption. |
| `exists_topK_witness` | 607–672 | Genuine adjacent inputs with the claimed event probabilities. |
| `isGreatest_topKPlateau` | 737–744 | Correct finite maximum for sufficiently wide boxes. |
| `exists_eq_topKPlateau_tieOrder` | 748–760 | Correct for every fixed public ranking. |
| `isGreatest_topKDelta_of_integer` | 764–780 | Correct sufficient integrality condition. |
| `isGreatest_topKPlateau_of_card` | 784–793 | Correct constant-profile regime. |
| `isLUB_topKValues` | 853–862 | Correct union over positive integer multiples. |
| `tendsto_topKProfile` | 868–881 | Correct convergence of finite-vocabulary suprema. |

The Lean development also covers \(k=V\). This extension agrees with ordinary softmax sampling.

### 2.2. Extremal sets and nonvacuity

`topKValues`, lines 564–566, quantifies over both score vectors, both retained sets and the event. It permits independent admissible choices inside ties.

This is the intended class in Section 8.

The witness at lines 607–672 works for every integer \(V-k\le n\le k\). Its event probabilities are

\[
P(S)=\frac{nE^2}{nE^2+k-n},
\qquad
Q(S)=\frac{n+k-V}{k}.
\]

Consequently all three `IsGreatest` statements have genuine members.

The tie-order result is stronger than the qualification in Section 8.4, line 2219. It supplies exact attainment for every fixed public ranking.

I also checked the integrality theorem on a concrete instance in Lean:

\[
V=7,\quad k=6,\quad b=\log2,\quad a=2b,\quad
\epsilon=0,\quad n=2.
\]

The integrality hypothesis holds. The resulting `IsGreatest` statement was accepted.

The union at line 854 uses `m + 1`. It therefore excludes the zero multiple. All its components have the same \(\lambda\). The limit proof explicitly supplies nonempty bounded sets for sufficiently large indices.

There is no vacuity issue.

### 2.3. Problem. The cutoff convention

**Lines 18–19.**

The sentence claiming equivalence after replacing the cutoff by `max 0 ε₀` is ambiguous and potentially false.

Take

\[
V=3,\quad k=2,\quad E=2,\quad\lambda=1/2.
\]

Then \(D=5/2>E\). At \(\epsilon=0\), the first expression gives \(5/6\). The plateau gives \(4/5\).

I verified both values in Lean.

The implementation correctly returns \(4/5\). A literal substitution of the clipped cutoff into the `if ε ≤ ...` definition would return \(5/6\).

Section 8.1, lines 1881–1887, explicitly requires \(D<E\) for the first branch.

**Replacement sentence**

> For nonnegative ε, the first branch applies when D < E and ε ≤ 2 log(E/D). The plateau applies for ε ≥ max(0, 2 log(E/D)), including ε = 0 whenever D ≥ E.

### 2.4. Problem. Width and tie qualifications

**Lines 27–34 and 46–48.**

The width assumption appears in the limits paragraph. It is essential to the integrality, least-upper-bound and convergence theorems as well.

The tie-order theorem specifically quantifies over a fixed total ranking. The final sentence at line 29 could be read more broadly.

**Replacement sentences**

> For every fixed public ranking used to resolve ties, the plateau is attained when a ≥ 2b.

> Assume a ≥ 2b. Below the cutoff, the envelope is attained whenever the displayed optimizer is an integer. For every ε ≥ 0, it is the supremum over positive integer multiples of (V,k), and the corresponding finite-vocabulary profiles converge to it.

The earlier disjoint-support result cited at lines 9–10 is `Nucleus.lean:433–435`. Its explicit hypotheses include \(0<b\le a\).

**Replacement sentence**

> For 0 < b ≤ a and 1 ≤ k ≤ V/2, the earlier disjoint-support theorem gives a worst-case value of one for every ε.

### 2.5. Problem. The proof description

**Lines 36–42.**

There are two omissions.

First, the mean \(u\) is undefined when the event contains no shared item. Lines 419–422 explicitly choose \(u=E^2\) in that case.

Second, the endpoint explanation is incomplete. Section 8.3, lines 2086–2102, analyzes a quasiconcave ratio and includes the possible feasibility endpoint \(x=d\).

The Lean proof at lines 307–350 uses a direct weighted algebraic identity. It avoids that endpoint analysis.

Also, the \(P,Q\) in `two_transforms` are scalar probability bounds. Lines 377–383 and 482–494 explain their relationship to the actual event probabilities.

**Replacement sentences**

> Let u be the mean scaled second weight of the shared items in the event. Set u = E² when there are none. The reduction gives an upper bound P on the first event probability and a lower bound Q on the second. For 1 ≤ u ≤ E², a weighted algebraic identity shows that at least one of the two stated inequalities holds. For u ≥ E², the second inequality follows directly.

### 2.6. Numerical example

**Lines 47–49.**

I independently enumerated the score grid \(\{0,b,2b\}^4\), with \(E=3/2\), including all admissible tie choices.

There were 2,401 ordered adjacent score pairs and 7,820 combinations of retained sets.

| Quantity | Independent result | Docstring |
|---|---:|---:|
| \(D\) | \(17/12\) | Consistent |
| Raw cutoff | 0.114316827680 | Consistent |
| Grid maximum | \(9/17=0.529411764706\) | 0.529412 |
| Envelope | \(8/15=0.533333333333\) | 0.533333 |

Both displayed decimals are correct and explicitly identified as numerical.

The strict finite-vocabulary conclusion is also mathematically true for these parameters. It requires an argument beyond grid enumeration.

The proof in Section 8.5 adapts directly. With different supports and exactly one shared item in the event, its upper bound becomes

\[
\frac{2E-1}{2E+1}=\frac12.
\]

With zero or two shared items, the lost-mass bound is \(9/17\). With identical supports, the bounded-range bound is \(1/5\). The plateau witness attains \(9/17\).

This establishes the continuous finite maximum on paper. The audited file contains no theorem proving that particular strict example.

**Replacement sentence**

> In a numerical enumeration of the grid {0,b,2b}⁴ with V = 4, k = 3, eᵇ = 3/2 and ε = 0, including every admissible tie choice, the largest tested value was 0.529412 and the envelope was 0.533333. The finite-grid calculation is separate from the Lean theorems.

### 2.7. Problem. Novelty relative to nucleus sampling and the earlier plateau

**Lines 23–24 and 51–55.**

The formula identity is exact:

\[
\operatorname{topKDelta}(b,\lambda,\epsilon)
=(1-\lambda)\operatorname{nucleusDelta}
(b,1-\lambda,\epsilon).
\]

The distinction between the formula and the mechanism matters.

`NucleusProfile.lean:367` and `866` impose the nucleus threshold condition

\[
\pi>\frac{E}{1+E}.
\]

For \(\pi=1-\lambda\), this is equivalent to \(D<E\). Outside that regime, the nucleus formula can exceed one. It cannot then represent an actual privacy profile.

The algebraic identity remains valid throughout the top-k regime.

The earlier internal report, `reviews/codex_scan6_decode_check.md:676–744`, already proves the large-\(\epsilon\) top-k plateau

\[
\frac{(V-k)e^{\min(2b,a)}}
{(V-k)e^{\min(2b,a)}+2k-V}
\]

for \(\epsilon\ge\texttt{boxEps}\).

The current novelty paragraph omits this precedent. The reference report expressly acknowledges it at lines 15 and 3838.

The external citations are accurate, with one modelling qualification:

* [InvisibleInk v3, Section 4](https://arxiv.org/html/2507.02974v3) discusses support loss for a private union of top-k candidate sets under replace-by-null adjacency.
* [Decoder stability v3, Appendix B.2](https://arxiv.org/html/2402.05864v3) gives an explicit top-2 instability example with three candidates.
* [Bounded-range accounting v1, Theorem 3.1](https://arxiv.org/html/2610.17249v1) gives the tight bounded-range profile. Substitution of \(\nu=2b\) yields the first term, including the endpoint by continuity.

**Replacement sentences**

> The functional form is inherited from `NucleusProfile` through the identity `topKDelta b λ ε = (1 − λ) * nucleusDelta b (1 − λ) ε`. The identity holds algebraically even outside the regime where the nucleus formula describes its privacy profile. The large-ε top-k plateau was already established in our earlier analysis. The contribution here is the top-k upper bound for every ε ≥ 0, the transition point, the finite attainment results and sharpness under vocabulary scaling. We did not find these results together in the published literature surveyed through 24 December 2026.

**Prior-art verdict:** the complete envelope agrees with the reference report's **NOT FOUND** verdict. The plateau and scalar formula have explicit internal precedents.

## 3. K2. `DPLean/Selection/AdaptiveTruncation.lean`

### 3.1. The adaptive model

Reference: `reviews/codex_scan8_infer_check.md:2262–2512`.

`transcriptLaw`, lines 90–92, splits off the first token and passes it into the history used by the continuation.

`transcriptLaw_eq_prod`, lines 96–105, proves precisely

\[
P(y)=\prod_{t=0}^{T-1}
P(y_0,\ldots,y_{t-1})(y_t).
\]

The history is chronological. Each factor can depend on every earlier token.

`isFinLaw_transcriptLaw`, lines 141–150, proves normalization under valid conditional laws.

`adaptiveValues`, lines 341–343, requires a pair of conditional laws at every history. The two laws use the same observed history. The choice of pair can vary freely between histories.

This matches Section 9.1.

The definition requires membership even for histories of length at least \(T\). Such histories never contribute to the probability. For a nonempty conditional class, every finite strategy extends to those histories by choosing any class member.

`nucleusPairs`, lines 425–427, permits separate valid nuclei on the two inputs. `truncPairs`, lines 566–567, uses the same deterministic truncation function on both inputs.

Both are faithful to their intended models.

### 3.2. Problem. The generic sharpness hypothesis

**Lines 23–28.**

Platform-independent composition gives the upper bound. Sharpness for a particular class requires additional information about that class.

At lines 363–367, `isGreatest_adaptiveValues` assumes an actual conditional pair with a \(Q\)-null event of \(P\)-mass \(\Lambda\).

At lines 394–398, `isLUB_adaptiveValues` assumes such null-event masses can approach \(\Lambda\) arbitrarily closely.

These hypotheses carry the lower-bound argument. They are essential.

A class containing only equal laws satisfies any positive one-step upper bound at nonnegative \(\epsilon_0\). Its actual privacy profile is zero.

The module's short description of the generic exact theorem does not disclose this distinction sufficiently.

**Replacement sentences**

> Suppose every conditional pair consists of probability laws and has one-step hockey-stick value at most Λ ≤ 1 at ε₀. For ε ≥ Tε₀, the transcript value is at most 1 − (1 − Λ)ᵀ. This bound is attained if the class contains a pair with a Q-null event of P-mass Λ. It is the least upper bound if such masses can approach Λ arbitrarily closely.

The lower-bound theorem `le_transcript_value`, lines 310–314, permits the mass to be **at least** \(\Lambda\). The prose at lines 26–27 states a valid special case.

### 3.3. Extremal sets and nonvacuity

| Declaration | Lines | Finding |
|---|---:|---|
| `isGreatest_adaptiveValues` | 363–371 | An actual conditional witness guarantees nonemptiness and attainment. |
| `isLUB_adaptiveValues` | 394–401 | Approximate null-event witnesses guarantee nonemptiness and sharpness. |
| `isGreatest_adaptiveNucleus` | 481–486 | One finite vocabulary and one width threshold work for every horizon and permitted ε. |
| `isLUB_adaptiveNucleus` | 517–527 | The union covers all finite vocabulary sizes at fixed `a,b,π,T,ε`. |
| `isLUB_adaptiveTrunc` | 577–584 | Correct transfer of the one-step least upper bound to deterministic truncation. |
| `isLUB_adaptiveMinP` | 589–595 | Fixed vocabulary, fixed box and the intended intermediate regime. |
| `not_isGreatest_adaptiveMinP` | 615–619 | Excludes attainment of the specified bound. Combined with the preceding `IsLUB`, it excludes a maximum. |

The generic truncation theorem is particularly useful. Its one-step `IsLUB` hypothesis is substantive. The proof derives the needed lost-mass witnesses using `truncValues_isLUB_iff`.

The application to min-p discharges this hypothesis with `MinP.minP_isLUB` in the shared `DPLean` namespace.

The `Fin 0` component of the nucleus union contributes no admissible probability pair for positive target mass. Other components provide genuine witnesses. Including this empty component is harmless.

### 3.4. Nucleus attainment and the narrower formal result

**Lines 30–36, 481–527.**

The Lean statements are correct.

`isGreatest_adaptiveNucleus` proves

\[
\exists n,a_0,\ \forall a\ge a_0,\ \forall T,\
\forall\epsilon\ge T\epsilon_0,\quad
\operatorname{IsGreatest}(\ldots).
\]

The vocabulary is `Fin n ⊕ Unit ⊕ Fin n`, of size \(2n+1\).

`isLUB_adaptiveNucleus` proves a supremum over all finite vocabularies for each \(a\ge2b\).

Section 9.5, lines 2405–2469, proves more on paper. Its construction gives finite attainment whenever \(a>b\), with strict ordering between the relevant groups.

That stronger width result is absent from this Lean file. The module accurately limits its attainment claim.

The fixed-vocabulary theorem, lines 533–539, also requires

\[
k=\lceil\pi V\rceil,\qquad V\le2k.
\]

It proves the lower bound \(1-(1-(V-k)/k)^T\) for every history-dependent choice of admissible nuclei.

**Replacement sentence for line 36**

> For a fixed vocabulary, let k = ⌈πV⌉ and assume 1 ≤ k ≤ V ≤ 2k. For every a,b > 0, the theorem gives the lower bound 1 − (1 − (V − k)/k)ᵀ for every admissible choice inside ties and every real ε.

### 3.5. Min-p nonattainment

**Lines 38–41 and 589–630.**

For \(V\ge2\) and \(0<b\le m<a\), write

\[
X=(V-1)e^{2b-m},\qquad
\Lambda=\frac{X}{1+X}.
\]

The Lean statements give the exact least upper bound

\[
1-(1-\Lambda)^T
\]

for every \(\epsilon\ge T\,\texttt{boxEps}(V,a,b)\).

`adaptiveMinP_lt` proves strict inequality for every actual transcript value when \(T\ge1\).

Its proof uses strictness of the first conditional pair. The later conditional pairs require only the ordinary upper bound.

This is a valid strengthening of the proof technique in Section 9.6, which takes a maximum over the entire finite transcript tree.

The hypotheses of `adaptiveMinP_lt` and `not_isGreatest_adaptiveMinP` allow \(b=0\) and omit \(m<a\). In that wider regime these theorems establish strict inequality against the displayed number. Calling that number the least upper bound requires the stronger assumptions of `isLUB_adaptiveMinP`.

**Replacement sentence for the declaration comment at line 597**

> For T ≥ 1, every adaptive min-p value is strictly below the displayed bound. In the regime 0 < b ≤ m < a, `isLUB_adaptiveMinP` identifies this bound as the least upper bound.

For \(T=0\), the transcript is empty and its profile at nonnegative \(\epsilon\) is zero. The nonattainment theorem correctly excludes this case.

### 3.6. Problem. Early stopping

**Lines 61–63.**

The assertion that `nucleusPairs` and `truncPairs` do not contain identical point masses is false.

I proved the following counterexample in Lean, in `Examples.lean:7–50` under the permitted scratch directory.

Take a two-token vocabulary and identical score vectors

\[
s=s'=(0,\log4).
\]

Choose

\[
a=\log4,\quad b=\log2,\quad
m=\log2,\quad\pi=3/4.
\]

The ordinary probabilities are \(1/5\) and \(4/5\).

The nucleus consists of the second token alone. The min-p rule also keeps only the second token.

Both conditional classes therefore contain the same pair of identical point masses. The parameters satisfy both advertised regimes:

\[
\frac{e^b}{1+e^b}=\frac23<\frac34,
\qquad 0<b=m<a.
\]

The presence of a particular absorbing pair depends on the alphabet, the box and the truncation parameters.

The generic padding argument is sound when stopping is determined by the public history, or when the stopping mechanism itself satisfies the required conditional guarantee.

**Replacement sentences**

> A fixed horizon can represent early stopping by padding the remaining positions with a common absorbing symbol. After a public stopping decision, both conditional laws are the same point mass, which has hockey-stick value zero at every ε₀ ≥ 0. The generic theorem applies to the enlarged conditional class. Membership of that point-mass pair in the original decoder class depends on its parameters.

### 3.7. Numerical verification

**Lines 43–45 and 640–687.**

All the displayed numerical inequalities are Lean theorems.

The limiting one-token floor is

\[
\frac{1-19/20}{19/20}=\frac1{19}.
\]

My independent exact-rational recomputation gives:

| \(T\) | \(1-(18/19)^T\), rounded | Lean inequality |
|---:|---:|---|
| 100 | 0.995513678271 | \(>0.99\) |
| 13 | 0.504839772323 | \(>0.5\) |
| 12 | 0.477330870785 | \(<0.5\) |

All three inequalities are correct.

For the fixed vocabulary,

\[
\lceil0.95\cdot50257\rceil=47745,\qquad
50257-47745=2512.
\]

Hence

\[
1-\left(1-\frac{2512}{47745}\right)^{100}
=0.995504795177412\ldots>0.9955.
\]

This agrees with Section 9.7 and `exists_adaptiveNucleus_50257`.

The number \(1/19\) requires careful wording. It is the limiting uniform plateau as \(b\downarrow0\). For every positive admissible sensitivity, the actual uniform plateau is strictly larger.

`floor_tokens_lt`, lines 649–653, proves this strict inequality for every positive horizon.

`exists_adaptiveNucleus_nineteen_twentieths`, lines 658–672, supplies values **above** the stated thresholds. It does not assert equality with the limiting-floor calculation.

The condition on \(b\) is exactly \(0<b<\log19\).

**Replacement sentences**

> For π = 19/20, the uniform one-token plateau tends to 1/19 as b decreases to zero. The corresponding limiting lower bounds exceed 99/100 at T = 100 and 1/2 at T = 13, and are below 1/2 at T = 12. For every 0 < b < log 19, a finite vocabulary and sufficiently wide boxes admit transcript values above the first two thresholds for every real ε.

The \(T=12\) calculation concerns the limiting floor only. It supplies no general upper bound on actual 12-token privacy loss.

### 3.8. Composition and prior art

**Lines 69–75.**

I checked [arXiv 1311.0776v4, Theorem 3.3, equations (5) and (6)](https://arxiv.org/html/1311.0776v4).

The paper assumes \(\varepsilon\ge0\), \(\delta\in[0,1]\) and homogeneous adaptive composition. Its guarantee is

\[
\left((k-2i)\varepsilon,\,
1-(1-\delta)^k(1-\delta_i)\right).
\]

At \(i=0\), the sum defining \(\delta_i\) is empty. Thus \(\delta_0=0\).

Substitution of \(k=T\), \(\varepsilon=\epsilon_0\) and \(\delta=\Lambda\) gives exactly the stated composition bound.

The paper permits adaptive selection of neighboring database pairs and mechanisms, with independent mechanism randomness. Its adversary observes its own randomness as well as the outputs.

The Lean class specifies deterministic choices indexed by token history. The finite-sum theorem also treats a single directional inequality and permits real \(\epsilon_0\). The paper's ordinary DP statement assumes both directions and nonnegative \(\epsilon_0\).

`DPLean/Core/ApproxTight.lean:132–139` proves the two-stage law

\[
\delta=1-(1-\delta_1)(1-\delta_2).
\]

Lines 264–269 give the corresponding pipeline product. The repeated homogeneous formula follows immediately.

[PMixED v3, Section 5.1](https://arxiv.org/html/2403.15638v3) explicitly leaves its extension to truncated and greedy decoding for future work.

The reference verdict **FOLLOWS EASILY** is appropriate. The current novelty wording is suitably modest. The exact scope of the composition attribution can be improved.

**Replacement sentences**

> For nonnegative ε₀ and two-sided one-step DP guarantees, the upper bound is the i = 0 case of Kairouz, Oh and Viswanath, Theorem 3.3, arXiv 1311.0776v4. The same composition law is formalized for measures and kernels in `ApproxTight`. Our finite-alphabet proof also gives a directional inequality and a strict version. The decoder applications follow easily from this composition law and the existing one-token sharpness results. PMixED leaves its extension to truncated decoding open. We did not find these exact nucleus and min-p transcript statements in the literature surveyed.

## 4. K5. `DPLean/Selection/GumbelTopKRelease.lean`

### 4.1. Gumbel model

Reference: `reviews/codex_scan8_infer_check.md:2933–3261`.

The wording at lines 15–19 correctly discloses the formalization boundary.

I checked [Kool, van Hoof and Welling, arXiv 1903.06059v2, Theorem 1, equation (4)](https://arxiv.org/html/1903.06059v2). The publication record identifies ICML 2019.

The theorem gives the ordered sampling law

\[
\prod_{\ell=1}^{k}
\frac{e^{s_{j_\ell}}}
{\sum_{i\notin\{j_1,\ldots,j_{\ell-1}\}}e^{s_i}}.
\]

This is the law defined at lines 75–86.

The implementation also handles repeated entries correctly.

| Declaration | Lines | Finding |
|---|---:|---|
| `gumbelTopK_eq_zero` | 160–170 | Repeated items have probability zero. |
| `gumbelTopK_eq_prod` | 173–180 | Correct product on injective tuples. |
| `sum_gumbelTopK` | 182–184 | Total mass one for `k ≤ V`. |
| `sum_releaseU` | 187–196 | Total mass one for `1 ≤ k ≤ V`. |
| `sum_releaseS` | 198–204 | Total mass one for `1 ≤ k ≤ V`. |

Rule U uses the factor \(1/k\) on the selected set. Rule S uses the original private exponential weights restricted to the selected set.

Summing over the latent ordered tuples implements the release of one item with the selected set hidden.

The equivalence to independent Gumbel perturbations is external. The module says this plainly. No independent noise construction is claimed in Lean.

The total-mass sentence could make the domain explicit.

**Replacement sentence for lines 15–19**

> For 1 ≤ k ≤ V, the ordered law and both release laws have total mass one. The product formula applies to tuples of distinct items, and repeated items have probability zero. The equivalence with independent standard Gumbel perturbations is the external Gumbel top-k identity.

### 4.2. Rule S. Universal quantifiers and sharpness

**Lines 23–28 and 661–765.**

`releaseS_universal_iff` fixes \(k\ge1\), \(b\ge0\) and \(\epsilon\). It then quantifies over:

1. Every natural vocabulary size \(V\ge k\).
2. Every real box width \(a\ge b\).
3. Every pair of score vectors in `Fin V → ℝ`.
4. Every adjacent pair under `BoxAdj`.
5. Every released item.

The resulting equivalence is exactly

\[
\left[\forall V,a,s,s',i,\quad
P_i\le e^\epsilon Q_i\right]
\iff 2kb\le\epsilon,
\]

with the stated domain restrictions.

`releaseSRatios`, lines 739–741, has the correct existential quantifiers for the set of all logarithmic item ratios.

The set is nonempty. For example, use \(V=k\), \(a=b\), identical zero scores and any item.

`releaseS_pos`, lines 356–358, ensures positive probabilities on the valid domain. This removes any concern about Lean's totalized division and logarithm.

`releaseS_isLUB` and `releaseS_not_attained` establish:

* The universal supremum is \(2kb\).
* For \(b>0\), every finite instance has strictly smaller item ratios.
* For \(b=0\), the supremum is zero and is attained.

The sharpness proof at lines 667–727 uses \(N^k\) light items, \(k\) heavy items and \(M=N^{k+1}\).

In the notation of Section 12.6, its exponent is \(\gamma=k/(k+1)\), which satisfies the required asymptotic inequalities for \(k\ge2\).

The mixed contribution is bounded by \(2k^2N^{-k-2}\). The leading contribution has order \(N^{-k}\). Their relative error tends to zero.

The proof genuinely establishes the universal lower bound. It assumes no extremal configuration.

The unboxed upper bound `releaseS_le`, lines 341–344, also permits \(k=0\) and \(k>V\). Both sides then vanish. The declaration comment explicitly states this. All sharpness and probability-law results use the proper domain.

### 4.3. Rule S. Exact counterexample

**Lines 29–32 and 439–475.**

The mechanism and parameters agree with Section 12.4.

| Group | Count | Weight under \(P\) | Weight under \(Q\) |
|---|---:|---:|---:|
| Light | 50 | 2 | 1 |
| Heavy | 4 | 72 | 144 |

Here \(V=54\), \(k=3\), \(b=\log2\), \(a=\log144\).

All coordinates change by exactly \(b\). Every score lies in the required box.

I independently enumerated all \(54\cdot53\cdot52=148824\) ordered triples of distinct items. Exact rational arithmetic gives

\[
P(L)=\frac{1290032624525}{39290909211482},
\]

\[
Q(L)=\frac{433943400661}{248777168406325},
\]

and

\[
\frac{P(L)}{Q(L)}
=
\frac{4396310458645333580275625}
{233562065182097385035474}
=18.822878857565\ldots
\]

The proposed bound is \(e^{4b}=16\). The sharp universal bound for this \(k\) is \(e^{6b}=64\).

The failure holds for the light-group event. It also holds for an individual light item. `releaseS_four_mul_fails` proves the latter by summation.

The definition `twoLevelS`, lines 461–462, agrees with the research note's formula

\[
f_S(x)=
\left(1-\prod_{j=1}^k
\frac{V-j}{V-j+x}\right)\frac{x}{x+k-1}.
\]

Its ratio for these parameters is

\[
\frac{f_S(1/36)}{f_S(1/144)}
=
\frac{339687015694830565}{21468016346943661}
=15.822934462372\ldots<16.
\]

The corresponding logarithmic parameter is approximately \(2.761460435807\), below \(4b\approx2.772588722240\).

The actual counterexample gives approximately \(2.935073090448\).

The decimals above are independent numerical evaluations. The strict comparisons with 16 are Lean theorems.

The module correctly identifies the source as its own research note. The note, `scan8_decoding_tokens.md:182–190`, explicitly marks global extremality as conjectural. Its \(4b\) calculation concerns the proposed equal-competitor configuration.

That configuration remains a valid attainable value. Its proposed global optimality fails.

**More precise replacement for lines 29–32**

> Our research note conjectured that the equal-competitor configuration gives the exact parameter for rule S. Its proposed expression is at most 4b. For V = 54, k = 3, b = log 2 and a = log 144, the inequality as printed fails for these parameters when interpreted as a universal bound. The equal-competitor expression remains valid for that configuration. The conjecture originated in our own research note.

There is no published-paper failure claim here.

### 4.4. Rule U. Exact finite formula

**Lines 34–41 and 1050–1247.**

The definition agrees with Section 12.1:

\[
f_U(x)=\frac1k
\left(1-\prod_{j=1}^{k}\frac{V-j}{V-j+x}\right).
\]

The implementation uses `range k` and the index `j + 1`. This is correct.

`releaseU_box_iff`, lines 1179–1193, fixes the finite vocabulary, \(a,b,k\) and candidate \(\epsilon\). It requires \(0\le b\le a\) and \(1\le k\le V\).

The equivalence is

\[
\left[\forall s,s',i,\quad
P_i\le e^\epsilon Q_i\right]
\iff
\log\frac{f_U(e^{2b-a})}{f_U(e^{-a})}\le\epsilon.
\]

`releaseU_attains`, lines 1169–1176, gives a genuine witness for any distinguished item.

Its scores are \(b\) and \(0\) on that item, and \(a-b\) and \(a\) on all competitors.

The result is a finite maximum.

The endpoint and monotonicity statements are correct:

* \(k=1\) gives `boxEps`.
* \(k=V\) gives zero.
* Strict decrease is proved when \(1\le k\), \(k+1<V\) and \(b>0\).
* Every \(1<k<V\) has strictly smaller cost than ordinary softmax when \(b>0\).

For the 54-item counterexample parameters, independent evaluation of rule U gives a ratio of approximately \(3.996796594302\), with logarithm \(1.385493188842\).

The proof using `missP_mono` and `compare_missP` is mathematically consistent with the exponential-clock argument in Section 12.2.

### 4.5. Problem. Scope of the joint release

**Lines 57–58.**

The claim that the results do not apply when the chosen set is released is too broad.

The intermediate `term_le` theorem at lines 243–248 already bounds the joint probability of the ordered tuple and the released item under rule S by the factor \(e^{2kb}\).

Summation also gives that upper bound for the unordered set together with the item.

The exact marginal formula for U does require the chosen set to remain hidden.

**Replacement sentences**

> The exact results concern the marginal law of one released item. The proof of the 2kb upper bound for rule S also bounds the joint law of the ordered tuple and the released item. The exact formula for rule U concerns release of the item alone. The general finite-box optimum for rule S remains open.

### 4.6. Problem. Prior-art precision

**Lines 60–62.**

I checked [Durfee and Rogers, arXiv 1905.04273v2, Section 4](https://arxiv.org/html/1905.04273v2).

Lemma 4.1 gives the ordinary exponential-mechanism cost. Lemma 4.2 gives the equivalence between the peeling exponential mechanism and Gumbel top-k selection.

Corollary 4.1 includes the \(2k\varepsilon\) pure-cost term for the general ranked selection mechanism. Its monotonicity qualification gives a further improvement for appropriate scores.

The paper's histogram model uses addition or deletion of one user's data. Its general quality-score results provide the relevant precedent.

Rule S has an additional release step using private scores again. Ordinary postprocessing of the selected tuple does not justify the same bound for that operation.

The relevant contribution is the cancellation in the joint probability ratio, followed by the matching universal lower bound for releasing only one item.

The reference report classifies this as **PARTLY KNOWN**. That verdict is correct.

The research note and reference report document a search through 24 December 2026. I could not independently establish the additional assertion that this particular search occurred on both 23 and 24 December.

**Replacement sentences**

> Kool, van Hoof and Welling established the ordered Gumbel top-k sampling identity. The 2kb upper bound is partly known from private ranked top-k selection, including Durfee and Rogers, Lemma 4.2 and Corollary 4.1. Rule S uses the private scores again after selection. We prove that the same upper bound applies to this additional release and that it is universally sharp even when only one item is released. In the literature surveyed through 24 December 2026, we did not find this sharpness result, the counterexample to our conjecture, or the exact finite-box parameter for rule U.

## 5. K6. `DPLean/Selection/MinPProfile.lean`

### 5.1. Mechanism and closed form

Reference: `reviews/codex_scan8_infer_check.md:3263–3660`.

I checked [arXiv 2407.01082v8, Section 3, equations (1)–(3)](https://arxiv.org/html/2407.01082v8).

The paper uses \(p_{\rm base}\in(0,1]\), retains tokens at or above \(p_{\rm base}p_{\max}\), and renormalizes their probabilities.

`MinP.lean:313–328` implements this definition and proves its equivalence with the score threshold \(m=\log(1/p_{\min})\).

The inclusive inequality is important for the nonattainment result. It is implemented correctly.

The closed form at lines 76–111 agrees term by term with Section 13.1.

Writing \(R=e^{2b}\), \(w=e^{2b-m}\), \(d=(V-2)w\), and \(c=e^\epsilon\), the terms are

\[
L=\frac{(V-1)w}{1+(V-1)w},
\]

\[
P_t=\frac{t+d}{1+t+d},
\qquad
Q_t=\frac{t}{R+t},
\]

\[
F(t)=P_t-cQ_t,
\qquad
G(t)=1-Q_t-c(1-P_t).
\]

The profile is

\[
\max\left\{L,\max_{w\le t\le e^b}F(t),
\max_{w\le t\le e^b}G(t)\right\}.
\]

The formula has no dependence on \(a\) within the exact regime.

### 5.2. Main statements and extremal sets

| Declaration | Lines | Finding |
|---|---:|---|
| `minPFwd_le_max`, `minPRev_le_max` | 190–225 | Correct scalar upper bounds. |
| `exists_minPFwd_eq_max`, `exists_minPRev_eq_max` | 228–251 | Each scalar maximum is achieved inside the interval. |
| `minPProfile_le_iff` | 254–262 | Correct characterization of the maximum of the three terms. |
| `minPProfile_antitone` | 277–287 | Correct monotonicity. |
| `abs_minPProfile_sub_le` | 290–307 | Correct continuity estimate in \(e^\epsilon\). |
| `continuous_minPProfile` | 310–317 | Correct continuity result. |
| `truncValues_minP_cases` | 628–692 | Correct decomposition, with strictness for at least three items. |
| `truncValues_minP_le` | 696–702 | All adjacent pairs and events. |
| `truncValues_minP_lt` | 705–711 | Strict upper bound for \(V\ge3\). |
| `exists_minP_two_common` | 718–778 | Actual score vectors satisfying the box and threshold conditions. |
| `minP_profile_isLUB` | 807–838 | Exact least upper bound over the intended fixed vocabulary. |
| `minP_profile_isGreatest_iff` | 842–883 | Exact attainment criterion. |
| `minPProfile_eq_minPDelta` | 889–895 | Correct agreement with the earlier theorem. |

`truncValues` fixes the deterministic min-p rule and ranges over every adjacent pair and every event.

The set is nonempty. Equal zero score vectors and the empty event already give zero.

The actual sharpness proof is stronger than that elementary nonemptiness check. It uses genuine lost-mass witnesses and the two-common-token construction.

The extra conditions \(0<\eta\le a-m\) and \(\eta\le b\) at lines 718–719 are satisfiable throughout \(0<b\le m<a\). They permit \(\eta\downarrow0\).

There is no hidden assumption that the desired extremizer already exists.

### 5.3. Attainment criterion

**Lines 31–33 and 842–883.**

The equivalence is exactly

\[
\operatorname{IsGreatest}(\mathcal V,\delta)
\iff
V=2\ \land\
L\le\max\{\max F,\max G\}.
\]

This matches Section 13.5, lines 3621–3637.

The non-strict comparison is essential. Equality allows a common-token construction to attain the value of the limiting loss term.

For \(V\ge3\), the proof at lines 498–514 covers all three possibilities:

1. Lost items exist.
2. Gained items exist.
3. Every retained item is common.

In the third case, replacing the actual lost and gained count by \(V-2\) produces strict slack.

For \(V=2\), the factor \(V-2\) vanishes. The witness gives exact common-token probabilities for positive \(\eta\).

I checked both sides of the criterion in Lean.

**Attained example**

\[
V=2,\quad b=\log2,\quad m=\log8,\quad
a=\log16,\quad\epsilon=0.
\]

Here \(w=1/2\), \(L=1/3\), and the common-token objective at \(t=2\) equals \(1/3\).

Lean accepted the corresponding `IsGreatest` statement.

**Unattained example**

\[
V=2,\quad b=m=\log2,\quad
a=\log4,\quad\epsilon=0.
\]

Here \(w=2\), \(L=2/3\), and both common-token maxima equal \(1/3\).

Lean accepted the negation of the corresponding `IsGreatest` statement.

These checks also confirm that the right-hand side of the equivalence is genuinely discriminating.

### 5.4. Problem. Parameter ranges in the introduction

**Lines 8–15.**

The main theorem correctly states \(V\ge2\) and \(0<b\le m<a\).

The introductory description of the other regimes omits \(V\ge2\) and \(m\ge0\).

`MinP.lean:437–438` explicitly requires both for complete failure.

For \(V=1\), complete failure is impossible. For \(m<0\), the min-p retained set is empty, so the stated probability model breaks down.

The earlier result `MinP.lean:601–603` also has the intermediate-regime hypotheses.

**Replacement sentences**

> Assume V ≥ 2 and 0 < p_min ≤ 1, so m = log(1/p_min) ≥ 0. In the regime 0 < b ≤ m < a, `MinP` gives the exact profile for ε ≥ boxEps V a b. This file extends that result to every ε ≥ 0. For 0 ≤ m < min(a,b), the profile is one for every real ε. For m ≥ a, every token is retained and ordinary softmax applies.

The relationship at lines 34–36 is correct under these hypotheses.

### 5.5. Problem. Stationary-point wording

**Lines 24–27 and 55.**

The two objectives use the stationary equation

\[
R+t=K(1+d+t),
\]

with

\[
K=e^{b+\epsilon/2}
\quad\text{or}\quad
K=e^{b-\epsilon/2}.
\]

For \(K\ne1\), the candidate is

\[
t_*=\frac{R-K(1+d)}{K-1}.
\]

The Lean implementation clamps this candidate to the interval.

There need not be an interior stationary point. When \(K=1\), the objective can be monotone or constant. In particular, the reverse objective has \(K=1\) at \(\epsilon=2b\).

Lines 154–157 correctly handle the degenerate case. Lines 92–96 document Lean's quotient convention.

The phrase “needs three evaluations only” is understandable, but “one stationary point” asserts more than is guaranteed.

**Replacement sentence**

> Each scalar maximum requires at most three evaluations. Evaluate the two endpoints and the stationary candidate when it lies in the interval. If K = 1, the endpoints suffice.

### 5.6. Relation to `MinP.lean`

The earlier file proves:

* Complete failure under \(0\le m<\min(a,b)\).
* Ordinary softmax when \(m\ge a\).
* The intermediate-regime lost-mass supremum for \(\epsilon\ge\texttt{boxEps}\).
* Strictness of that lost-mass bound for actual pairs.

The new file uses the earlier lost-mass construction at lines 811–814, adds the two scalar objectives and establishes sharpness below the earlier sufficient threshold.

`minPProfile_eq_minPDelta` uses uniqueness of least upper bounds to identify the two formulas in their common regime.

This reuse is correct and noncircular.

The absence of \(a\) from the new formula does not remove the requirement \(m<a\) for exactness.

### 5.7. Numerical verification

**Lines 38–40.**

I evaluated the formula independently using decimal arithmetic with 42 digits of precision. I used the exact expression \(w=e^{2b-m}\), with no threshold perturbation.

| \(V\) | \(m\) | \(b\) | \(\epsilon\) | Computed profile | Docstring |
|---:|---:|---:|---:|---:|---:|
| 3 | 4 | 1 | 0 | 0.472117724636 | 0.4721 |
| 3 | 4 | 1 | 0.5 | 0.342977628013 | 0.3430 |
| 3 | 4 | 1 | 1 | 0.220109593187 | 0.2201 |
| 3 | 1.5 | 1 | 0 | 0.767303462381 | 0.7673 |
| 3 | 1.5 | 1 | 0.5 | 0.767303462381 | 0.7673 |
| 3 | 1.5 | 1 | 1 | 0.767303462381 | 0.7673 |

For the first parameter choice,

\[
L=0.213013957838\ldots,
\]

which rounds to 0.2130.

For the second choice,

\[
L=0.767303462381\ldots.
\]

All displayed numbers are correct.

The cited script `scratch/night8/k6_minp/check_tol.py` uses \(e^{2b-m-10^{-12}}\). This changes the evaluated formula slightly. It does not affect any quoted digit.

The displayed numerical evaluations are outside Lean. The words “script” and “rounded” already indicate their computational status. A public document can make the distinction explicit.

**Replacement sentence**

> Independent numerical evaluations of the closed form, rounded to four decimal places, give 0.4721, 0.3430 and 0.2201 for V = 3, m = 4, b = 1 and ε = 0, 1/2 and 1 respectively. The lost-mass value is 0.2130. For V = 3, m = 3/2 and b = 1, the profile equals the lost-mass value 0.7673 at all three levels.

### 5.8. Prior art

**Lines 64–66.**

The citations support the stated precedents.

* [Min-p sampling v8, Section 3](https://arxiv.org/html/2407.01082v8) supplies the decoding rule.
* [Durfee and Rogers v2, Lemmas 5.6 and 5.7](https://arxiv.org/html/1905.04273v2) separate common-domain outcomes from exceptional outcomes in their limited-domain selection analysis.
* [Bounded-range composition v2, Definition 2.2 and Theorem 1](https://arxiv.org/html/1909.13830v2) supplies the bounded-range framework and its application to exponential mechanisms.

These precedents do not state the complete min-p profile derived here.

The earlier `MinP.lean` remains the closest direct mathematical precedent.

The wording “We did not find a source with this profile” agrees with Section 13.6 and the reference report's **NOT FOUND** verdict. It makes an appropriately limited search claim.

## 6. Published statements and modelling choices

None of these four modules contains a Lean definition purporting to reproduce a failed published inequality.

The only explicit refutation is `releaseS_four_mul_fails`. Its target is the internal K5 conjecture.

Consequently, the published-inequality modelling-choice tables requested for paper counterexamples are inapplicable here. The relevant modelling distinctions are as follows.

| Item | Published or earlier model | Audited Lean model |
|---|---|---|
| K1 support loss | InvisibleInk uses a private union of candidate sets and reference-level adjacency. | Arbitrary coordinatewise adjacent score vectors and exact top-k retained sets. |
| K1 bounded range | Theorem 3.1 gives the unrestricted bounded-range envelope. | The bounded-range expression is one term of the truncated profile. |
| K2 composition | Theorem 3.3 treats adaptive composition of two-sided DP mechanisms. | Finite conditional laws, with separate directional and symmetric theorems. |
| K5 Gumbel identity | Independent standard Gumbel perturbations yield ordered sampling without replacement. | The sequential finite law is the definition. |
| K5 private selection | Published ranked-selection results account for the selected tuple. | The selected tuple is hidden and a second item-selection rule operates on it. |
| K5 counterexample | The internal note conjectures equal-competitor extremality. | A two-group neighboring pair exceeds the conjectured universal bound. |
| K6 min-p | Probability threshold \(p_{\rm base}p_{\max}\), including equality. | Equivalent scaled-score threshold with \(m=\log(1/p_{\min})\). |

No verdict in these four modules depends on choosing between competing readings of a published inequality.

## 7. Numerical and verification status

| File | Numerical statements in the module docstring | Status |
|---|---|---|
| `TopKProfile.lean:47–49` | 0.529412 and 0.533333 | Correct. Explicitly numerical. |
| `AdaptiveTruncation.lean:43–45` | \(1/19\), the 100-token and 13-token inequalities, and 0.9955 for 50,257 candidates | Correct. Proved in Lean. |
| `AdaptiveTruncation.lean:640–645` | The 12-token inequality | Correct. Proved in Lean. |
| `GumbelTopKRelease.lean:29–32` | \(V=54\), \(k=3\), \(b=\log2\), \(a=\log144\), ratio above 16 | Correct. Proved in Lean. |
| `MinPProfile.lean:38–40` | 0.4721, 0.3430, 0.2201, 0.2130 and 0.7673 | Correct. Described as rounded script evaluations. |

I found no incorrect displayed decimal. I found no unlabelled computational estimate presented as a Lean theorem.

The verification created only `Audit.lean`, `Examples.lean` and `recompute.py` under `scratch/night8/codex_l8_b2/`. I made no project source edits and ran no `lake build`.