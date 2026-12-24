# codex review (lean audit b3: truncated decoding and private prediction), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the document and of the Lean files at the time of the review; they differ from the line numbers in this repository.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Finding |
|---|---|---|
| H11 definitions and upper bound | OK | The formulas and the event inequality agree with T1. |
| H11 sharpness | OK | Lean proves the supremum and convergence. The construction works for every tie rule. |
| `nucleusProfile` and `sSup` | OK | Nonemptiness and boundedness hold wherever the proofs need them. |
| Section 2.1 | PROBLEM | The failure threshold needs qualifications. Truncation can also preserve pure DP. |
| Section 2.2 numerical table | OK | All sixteen calculated entries round correctly. |
| Section 2.2 floor and ties | PROBLEM | The prose confuses independent tie choices, uniform sharpness and exact attainment. Some fixed vocabularies attain the limiting floor. |
| The 50,257-candidate example | OK | The exact witness value is \(2512/47745>0.0526\). |
| H12 definitions and three regimes | OK | The inclusive cutoff, strict failure threshold and unattained supremum are correct. |
| Lost-mass theorem | PROBLEM | The prose calls a supremum a maximum. The Lean theorem makes the distinction correctly. |
| Section 2.3 numerical table | OK | All nine entries round correctly. The table needs its parameter assumptions. |
| Section 2.3 interpretation | PROBLEM | The claim about the number of discarded candidates is false. The discontinuity needs qualifications. |
| Section 2.4 practical conclusion | PROBLEM | The recommendation has mathematical and published support. The general statement needs a support-change condition. |
| P1 formal model | OK | Equations (5) and (6), the deletion comparison and the printed moment bound are faithful. |
| P1 certificate and repair | OK | All rational values are correct. The two higher orders suffice in both directions. |
| Section 3.2 interpretation | PROBLEM | Unboundedness is directional. The separate Poisson result has a narrower scope than the prose indicates. |
| P2 formal model and negations | OK | Both negations target the correct universal implications under the stated deletion interpretation. |
| P2 general parameter domain | PROBLEM | Deletion requires at least two groups. At one group the deleted law has zero mass. |
| P2 numerical certificates | OK | Both violations hold. The conditional example satisfies Definition 4 on every edge of the specified document domain. |
| P2 repairs | OK | Both formulas are correct under the hypotheses encoded in Lean. |
| Sections 3.3 and 3.4 | PROBLEM | The fixed-position conclusion needs invariant views. The research-code statement needs a narrower description. |
| Novelty | OK | The principal novelty claims agree with the referee reports. The lost-mass argument is correctly attributed. |
| Module docstrings | PROBLEM | Several sentences omit hypotheses or claim more than the corresponding statements establish. |
| Lean verification | OK | All four individual checks passed. The 24 inspected principal results use only the three standard Lean axioms. |

## 1. H11. Nucleus sampling

### 1.1 Definitions and upper bound

**`DPLean/Selection/NucleusProfile.lean`, lines 71–84, 134–220, 359–391.**

The definitions are correct. Write \(E=e^b\) and \(D=\pi+E^2(1-\pi)\).

* `nucleusTilt` is \(D\).
* `nucleusCut` is \(2\log(E/D)\).
* `nucleusPlateau` is \(E^2(1-\pi)/(\pi D)\).
* `nucleusDelta` uses the correct first branch, including the transition point.

For \(b>0\) and \(\theta(b)<\pi<1\), one has \(1<D<E\). Consequently \(0<\varepsilon_0<2b\).

The square identity at lines 135–143 proves agreement of the two branches. The continuity, monotonicity, strict upper bound of one and strict floor inequality have appropriate hypotheses.

`trunc_profile_le_nucleusDelta` is genuinely stronger than the nucleus-specific upper bound. It permits any two retained sets with sufficient original softmax mass.

The proof uses the same event \(S\cap N\) under both original laws. Lines 319 and 334–335 establish this explicitly.

The theorem also handles \(b=0\). Lean defines division by zero to return zero. Lines 287–291 and 380–387 handle that boundary separately. The ordinary mathematical expression in Section 2.2 needs \(b>0\).

These results agree with `reviews/codex_scan6_decode_check.md`, lines 52–151.

### 1.2 Sharpness, ties and the supremum

**`NucleusProfile.lean`, lines 409–421, 442–451, 593–597, 781–924.**

`nucleusValues` quantifies independently over \(N\) and \(N'\). It imposes `IsNucleus` on each input. It does not require a shared deterministic tie-breaking function.

This distinction has mathematical consequences.

For example, take three identical scores on both inputs, \(b=0\), and \(\pi=2/3\). The sets \(\{0,1\}\) and \(\{0,2\}\) are both admissible nuclei. The event \(\{1\}\) has value \(1/2\) for every \(\varepsilon\).

A deterministic tie rule applied to the identical inputs gives value zero.

I verified the independent-choice example in Lean in `scratch/night7/codex_b3/Checks.lean`, lines 107–120.

The sharpness result avoids dependence on adversarial tie breaking. Its quantifiers are particularly good.

`eventually_lt_nucleus_value`, lines 785–789, proves that for every \(x<\Delta(\varepsilon)\), every sufficiently large vocabulary admits one neighboring pair and one event whose value exceeds \(x\) for **every** admissible pair of nuclei.

The event is chosen before the nuclei. The construction covers \(a=2b\).

`eventually_exists_nucleusValues`, lines 849–857, explicitly constructs the nuclei. This discharges the possible vacuity of the universal quantifier.

`isLUB_nucleusValues`, lines 861–868, proves the exact supremum over finite vocabularies.

`tendsto_nucleusProfile`, lines 885–891, independently proves convergence as the vocabulary size increases. The `IsLUB` statement alone would have been insufficient for this assertion.

The finite plateau witness at lines 446–451 has weaker quantifiers. It chooses particular nuclei. It establishes exact attainment in a sufficiently wide box for a suitable finite vocabulary.

### 1.3 `nucleusProfile` is well founded on its intended domain

**`NucleusProfile.lean`, lines 870–912, 944–961.**

The definition uses `sSup` over real event values.

For \(n\ge1\), \(a,b\ge0\), and \(0<\pi\le1\), `zero_mem_nucleusValues` supplies a witness. It uses identical zero score vectors, existing nuclei and the empty event.

`nucleusDelta_mem_upperBounds` supplies a finite upper bound above the threshold.

The convergence proof uses `le_csSup` with a boundedness witness. Its upper-bound argument eventually restricts to \(n>0\).

The indexed supremum at lines 894–901 uses \(n+1\). It excludes the empty vocabulary explicitly.

The fixed-vocabulary limit at lines 948–961 obtains its own upper bound using the full-support case \(\pi=1\).

There is no dependence on the arbitrary real-valued convention for an empty or unbounded supremum in these results.

### 1.4 Numerical recomputation

**`docs/审计的精确值、截断解码、固定阶的混合与两级抽样.md`, lines 265–283.**

I used

\[
\Delta(0)=\frac{\tanh(b/2)+1-\pi}{\pi}.
\]

| \(\pi\) | \(b\) | \(\varepsilon_0\) | \(\Delta(0)\) | Plateau | Limiting floor |
|---:|---:|---:|---:|---:|---:|
| 0.90 | 0.05 | 0.079076 | 0.138883 | 0.121519 | 0.111111 |
| 0.90 | 0.50 | 0.682870 | 0.383243 | 0.257744 | 0.111111 |
| 0.95 | 0.05 | 0.089510 | 0.078942 | 0.057863 | 0.052632 |
| 0.95 | 0.50 | 0.835156 | 0.310441 | 0.131748 | 0.052632 |

Every displayed entry in Section 2.2 is correct at its stated precision.

### 1.5 The floor and fixed vocabularies

**`NucleusProfile.lean`, lines 219–267, 905–965, 1013–1088.**

For fixed \(a>0\), \(1/2<\pi<1\), and \(\varepsilon\ge0\), Lean proves

\[
\lim_{b\downarrow0}\sup_{V\ge1}\delta_{V,a,b}(\varepsilon)
=\frac{1-\pi}{\pi}.
\]

The conclusion also follows along any sequence with positive \(b\to0\) and \(V\to\infty\). The upper bound converges to the floor. The fixed-cardinality lower bound converges to the same number.

The three-candidate counterexample is correct. At \(a=1/2\), every atom is at least

\[
\frac1{1+2e^{1/2}}>0.23.
\]

For \(\pi=0.95\), every nucleus therefore contains all three candidates. The limiting profile is zero.

However, vocabulary growth is **not necessary** for attaining the limiting floor.

Take \(V=20\), \(\pi=0.95\), and \(k=19\). The cardinality witness gives

\[
\delta_{20,a,b}(\varepsilon)\ge\frac{20-19}{19}=\frac1{19}
\]

for every \(a,b>0\). The uniform upper bound converges to \(1/19\).

I verified this exact fixed-vocabulary limit in Lean in `Checks.lean`, lines 33–50.

The referee report gives the more general fixed-vocabulary characterization at lines 351–407.

**The 50,257-candidate sentence is correct.** Here

\[
k=\lceil0.95\cdot50257\rceil=47745,
\qquad
\frac{50257-k}{k}
=\frac{2512}{47745}
=0.0526128390407\ldots.
\]

`exists_nucleus_value_50257`, lines 1061–1070, chooses the scores and the event before quantifying over the nuclei and \(\varepsilon\). The ordering of the quantifiers matches the sentence exactly.

This fraction is the value of the witness. Its equality to the complete fixed-vocabulary supremum is not claimed by the theorem.

### 1.6 Required prose replacements

The following line numbers refer to the requested Markdown document.

**Lines 252–254.** The exact `boxEps` characterization assumes \(0\le b\le a\). See `BoxSoftmax.lean`, lines 222–224. The assertion that decoders almost always truncate is also stronger than the cited evidence.

> Assume \(V\ge1\) and \(0\le b\le a\). Full-vocabulary softmax has the exact pure privacy parameter `boxEps V a b`. Common decoding methods also include truncation followed by renormalization.

**Line 256.** The nucleus definition omits minimality.

> Nucleus sampling retains the shortest prefix of candidates ordered by decreasing probability whose total probability reaches \(\pi\). Equal probabilities may be ordered arbitrarily.

**Line 259.** Pure DP can survive truncation.

> Pure DP fails whenever neighboring inputs assign positive probability and zero probability, respectively, to the same candidate.

**Line 261.** The even and odd vocabulary thresholds differ. See `Nucleus.lean`, lines 377–383, and `NucleusOdd.lean`, lines 518–528. For three candidates and \(a=b=\log2\), the exact threshold is \(1/2\), while \(\theta(b)=2/3\).

> For \(0<b\le a\), the uniform failure threshold is \(\theta(b)=e^b/(1+e^b)\). It is exact for even vocabulary sizes. Theorem H8 gives the potentially smaller threshold for odd vocabulary sizes.

**Lines 267–274.** The first formula requires \(b>0\). The strict plateau inequality requires \(\pi<1\). At \(\pi=1\), both the plateau and the floor equal zero.

> Assume \(b>0\), \(\theta(b)<\pi<1\), and \(\varepsilon\ge0\). The following function bounds every vocabulary size and every score-box width. For \(a\ge2b\), it is the exact supremum over finite vocabularies.

The theorem list at line 267 should include `tendsto_nucleusProfile` and `tendsto_iSup_nucleusProfile` for the two convergence claims.

**Lines 285–289.** The restriction to large vocabularies is excessive.

> For fixed \(a>0\), \(1/2<\pi<1\), and \(\varepsilon\ge0\), the supremum over vocabulary sizes tends to \((1-\pi)/\pi\) as \(b\downarrow0\). A fixed vocabulary can have a smaller limit or attain this same limit.

**Line 291.** Exact ties are unnecessary. The statement also suggests that a worst-case vector always exists.

> The definition of `nucleusValues` permits independent choices within ties. For every value strictly below the uniform supremum, sufficiently large vocabularies admit scores and an event exceeding that value for every tie rule.

**Line 292.** The phrase “a small \(\delta\)” has no precise mathematical meaning. The floor itself becomes arbitrarily small as \(\pi\uparrow1\).

> For fixed \(1/2<\pi<1\), no bound uniform over vocabulary sizes and admissible scores can make \(\delta\) tend to zero solely by reducing positive \(b\).

### 1.7 Additional module documentation problems

**`NucleusProfile.lean`, lines 9–10.**

> For even positive vocabulary sizes and \(0<b\le a\), disjoint nuclei are possible exactly when \(0<\pi\le\theta(b)\).

**Lines 12–20 and 30–32.**

> Assume \(b>0\) and \(\theta(b)<\pi<1\) for the strict transition-point and floor statements.

**Lines 26–27.** The theorem guarantees arbitrary approximation.

> For every \(x<\texttt{nucleusDelta}\), all sufficiently large vocabularies admit one neighboring pair and one event whose value exceeds \(x\) for every admissible choice of nuclei.

**Lines 33–39.** The order-of-limits statement is misleading. Added noise lies outside the formal mechanism.

> At a fixed vocabulary size the limiting profile can depend on the score box and the vocabulary size. Reducing positive score sensitivity can leave a positive worst-case floor, including when temperature increases.

**Lines 43–44.** Exact ties can affect the selected tokens. The bound on the chosen event survives every choice.

> The sharpness bounds hold for the chosen event under every admissible resolution of the ties. The finite plateau witness specifies particular nuclei.

**Lines 46–48.**

> Put \(U=S\cap N\), \(u=p(U)\), and \(v=q(U)\), where \(p,q\) are the original softmax laws. Then the odds inequality gives \(v\ge u/(u+E^2(1-u))\).

**Lines 59–60 and 198–199.** The untruncated term is the tight uniform bounded-range envelope on the relevant interval. Beyond \(2b\), the bounded-range profile is zero. [Theorem 3.1 of arXiv 2610.17249](https://arxiv.org/html/2610.17249v1) states the complete piecewise formula.

> For \(0\le\varepsilon\le2b\), the untruncated term is the tight privacy envelope over mechanisms with bounded range \(2b\).

**Lines 942–943.** The necessity claim is false.

> Some fixed vocabularies have a limiting profile strictly below \((1-\pi)/\pi\).

## 2. H12. Min-p sampling

### 2.1 Definitions and theorem statements

**`DPLean/Selection/MinP.lean`, lines 85–115, 166–176, 233–272.**

`lostMass` correctly measures the probability of \(N\setminus N'\) under the first **renormalized** law.

`truncValues` ranges over neighboring score vectors and events. `lostValues` ranges over ordered neighboring pairs. Both orientations occur because `BoxAdj` is symmetric.

`trunc_pair_isGreatest` correctly takes the maximum over both directions and all events. Its hypotheses use the conditional probability comparison on the common support.

The cross-multiplied hypotheses are empty when the common support is empty. This is intentional. The two lost masses then equal one.

`truncValues_isLUB_iff` requires a deterministic rule returning a nonempty retained set for every score vector. It proves equality of least upper bounds.

`truncValues_isGreatest_iff` separately proves the equivalence of attainment.

The distinction matters. In the intermediate min-p regime the supremum is never attained. I verified the resulting nonexistence of a largest lost mass in `Checks.lean`, lines 78–86.

The referee report also gives a sharper pairwise threshold using the common-support cardinality, at lines 839–897. The Lean global result uses the full vocabulary cardinality. This agrees with Section 2.3.

**`MinP.lean`, lines 305–363, 391–432, 449–479, 485–614.**

`minPSet` uses the inclusive inequality

\[
s_i\ge \max_j s_j-m.
\]

`mem_minPSet_iff_prob` establishes the probability formulation. This agrees with [the min-p definition in Section 3 of arXiv 2407.01082](https://arxiv.org/pdf/2407.01082).

The threshold for retaining every token is \(a\le m\). The threshold for disjoint supports is \(m<\min(a,b)\). Equality gives overlap.

The intermediate regime includes \(b=m\).

`minPOdds` and `minPDelta` correctly encode

\[
X=(V-1)e^{2b-m}=(V-1)p_{\min}e^{2b},
\qquad
\Delta=\frac X{1+X}.
\]

`minP_lt` proves strict inequality for every individual event. `minP_isLUB` supplies the matching limiting construction.

The witness uses

\[
s=(a-b,a-m+b-\eta,\ldots),\qquad
s'=(a,a-m-\eta,\ldots),
\]

where \(0<\eta<\min(a-m,2b)\).

Its lost odds equal \(Xe^{-\eta}\). The construction is valid at \(b=m\).

There is no vacuity in the three intended regimes.

### 2.2 Numerical recomputation

**Markdown, lines 307–313.**

For \(b=0.05\), I obtained the following values.

| \(V\) | \(p_{\min}=0.1\) | \(p_{\min}=0.01\) | \(p_{\min}=10^{-5}\) |
|---:|---:|---:|---:|
| 2 | 0.099518587 | 0.010930904 | 0.000011052 |
| 100 | 0.916256267 | 0.522472266 | 0.001092923 |
| 50000 | 0.999819062 | 0.998193558 | 0.355908486 |

All entries in the document round correctly.

The score-box width matters. The three columns require respectively

\[
a>\log10,\qquad a>\log100,\qquad a>\log100000.
\]

The last condition means \(a>11.512925\ldots\).

At or below the relevant cutoff, min-p retains every candidate. The large-\(\varepsilon\) profile is then zero.

### 2.3 Required prose replacements

**Markdown, lines 296–298.** The parameter domain is incomplete.

> Assume \(V\ge2\), \(a,b\ge0\), and \(0<p_{\min}\le1\). Put \(m=\log(1/p_{\min})\).

**Line 305 and `MinP.lean`, lines 21–27.** The claim of a largest lost mass contradicts the subsequent nonattainment theorem.

> For every deterministic truncation rule with nonempty retained sets, and every \(\varepsilon\ge\texttt{boxEps}\), the privacy profile equals the supremum over ordered neighboring pairs of the mass that the first truncated law assigns to tokens discarded by the second input.

**Markdown, line 307.**

> The table gives the intermediate-regime supremum for \(b=0.05\), \(a>\log(1/p_{\min})\), and \(\varepsilon\ge\texttt{boxEps}(V,a,b)\).

**Line 315 and `MinP.lean`, lines 40–47.** The exact requirement for \(0<t<1\) is

\[
p_{\min}\le
\frac{t e^{-2b}}{(V-1)(1-t)}.
\]

The order \(1/V\) alone does not ensure a small value. For example, \(p_{\min}=1/V\) and \(b=0.05\) give a limiting value of approximately \(0.525\) in the active regime.

The assertion about retaining almost every candidate is false. Whenever \(a>m\), the vector \((a,0,\ldots,0)\) discards \(V-1\) candidates. This remains possible at arbitrarily small positive thresholds if the box is sufficiently wide.

> In the intermediate regime, achieving \(\delta\le t<1\) requires \(p_{\min}\le t e^{-2b}/((V-1)(1-t))\). Even at such thresholds, an admissible score vector can discard all but one candidate.

**Line 315 and `MinP.lean`, lines 46–47.** The distinguished token need not have the largest first-input score. When \(2b>m+\eta\), the remaining tokens have larger first-input scores.

> The sharpness construction keeps all candidates on one input and only one candidate on the neighboring input. The discarded candidates approach the cutoff from below on the second input.

**Markdown, line 317 and `MinP.lean`, lines 66–67.** The discontinuity statement needs an active cutoff.

> For fixed \(V\ge2\), \(0<m<a\), and fixed \(\varepsilon>0\), the profile tends to \((V-1)p_{\min}/(1+(V-1)p_{\min})\) as \(b\downarrow0\). At \(b=0\) it equals zero. When \(m\ge a\), truncation is inactive.

**`MinP.lean`, lines 42–43.** The numerical examples omit the conditions present in the actual theorems at lines 645–666.

> For \(p_{\min}=0.1\), \(b=0.05\), \(a>\log10\), and \(\varepsilon\ge\texttt{boxEps}\), the worst-case supremum lies between \(0.9998\) and \(0.99982\) for \(V=50000\), and between \(0.0995\) and \(0.0996\) for \(V=2\).

**`MinP.lean`, lines 449–453.**

> In the intermediate regime, `minPOdds` is the supremum of the lost odds, and `minPDelta` is the corresponding supremum of the lost mass.

## 3. Section 2.4. Practical interpretation

**Markdown, lines 319–323.**

The central concern is justified.

For nucleus sampling, H11 supplies the positive uniform floor and explicit finite-vocabulary witnesses.

For min-p, H12 supplies the positive limiting supremum when the cutoff remains active.

There is also a broader elementary argument in `reviews/codex_scan6_decode_check.md`, lines 604–646.

Suppose a deterministic, nonempty retained-set function is nonconstant on a fixed score box. For every \(b>0\), a sufficiently fine subdivision of a line segment connects two inputs with different supports. Some neighboring pair along that segment changes support.

A retained token has probability at least

\[
\frac1{1+(V-1)e^a}.
\]

Consequently, every finite \(\varepsilon\) has a worst-case additive loss at least this large.

This argument requires a fixed box and a nonconstant deterministic support rule. It does not establish the same conclusion for arbitrary randomized support selection, privately selected supports, or a restricted set of reachable score vectors.

Public candidate restriction is consistent with established practice. [InvisibleInk, Section 4](https://arxiv.org/pdf/2507.02974) discusses the infinite privacy loss caused by changing a private top-k support and constructs an expanded public candidate set. [AdaPMixED](https://arxiv.org/pdf/2410.02016) also screens candidates using public model probabilities.

The exponential mechanism and appropriately calibrated permute-and-flip sampling are consistent alternatives on a fixed candidate set.

**Replacement for line 321.**

> Nucleus and min-p sampling can retain a positive worst-case \(\delta\) even when positive score sensitivity tends to zero. This occurs when the private scores can change the retained support. A candidate set determined by public information avoids this source of privacy loss. Full-support mechanisms such as the exponential mechanism and permute-and-flip also avoid private support truncation.

## 4. P1. Fixed-order mixing

### 4.1 Faithfulness to the published mechanism

**`DPLean/Prediction/FixedOrderMixing.lean`, lines 78–115, 135–171.**

The mathematical model agrees with `reviews/codex_scan6_pred_check.md`, lines 17–75, and with the [NAACL proceedings paper](https://aclanthology.org/2024.naacl-long.247.pdf) and [arXiv version](https://arxiv.org/pdf/2403.15638).

`finRenyiMoment` computes

\[
M_\alpha(P,Q)=\sum_xP(x)^\alpha Q(x)^{1-\alpha}.
\]

`finRenyiDiv` computes its logarithm divided by \(\alpha-1\).

The raw real-valued formulas require care at zero probabilities. `FinRenyiLE` explicitly checks absolute continuity. `RenyiBall` imposes both directional constraints. The measure-theoretic equivalence at lines 169–221 is valuable here.

The counterexamples use strictly positive probability laws. They cannot exploit Lean's convention for negative powers of zero.

`IsFixedOrderProjection` faithfully models Equation (5). It requires the greatest feasible weight in \([0,1]\). Membership of a private law in the ball makes weight one feasible and maximal.

`ensembleMean` correctly divides by the cardinality of its argument. The neighboring ensemble uses `univ.erase j`. Its divisor is \(N-1\).

The public law and the surviving projected laws remain unchanged across this comparison. That is the deletion comparison used in the proof of Theorem 5.1.

For \(N>1\), `pmixedMaxBeta` correctly represents Equation (6), with \(\varepsilon=\varepsilon_G/T\).

\[
\beta_{\max}=
\frac{\log(Ne^{(\alpha-1)\varepsilon}+1-N)}
{4(\alpha-1)\alpha}.
\]

`pmixedMomentBound` correctly represents

\[
\frac{N-1+e^{4(\alpha-1)\alpha\beta}}N.
\]

The \(N=1\) case is explicitly excluded by the module documentation. The paper uses the public model after removal of the only model.

### 4.2 Exact certificate

**`FixedOrderMixing.lean`, lines 249–356. Markdown, line 345.**

For binary probabilities, I independently used

\[
F(x,y)=1+\frac{(x-y)^2}{y(1-y)}.
\]

Set \(R=1/100\), \(U=1/10\), and \(G=1/10000\).

| Quantity | Exact result | Verdict |
|---|---:|---|
| \(F(U,R)\) | \(20/11\) | OK |
| \(F(R,U)\) | \(109/100\) | OK |
| \(F(G,R)\) | \(10099/10000\) | OK |
| \(F(R,G)\) | \(200/101\) | OK |
| Printed moment bound | \(17/2\) | OK |
| \(F((U+G)/2,G)\) | \(115333/4444\) | OK |
| \(F(U,G)\) | \(112000/1111\) | OK |

All four projection moments are strictly below two.

The full ensemble has probability \(1001/20000\). The deleted ensemble has probability \(1/10000\).

Equation (6) holds with equality because

\[
2\cdot\frac{17}{2}-1=16.
\]

The actual output moment is \(25.9525202520\ldots\). It exceeds \(8.5\).

The separate triangle-step certificate also exceeds its asserted bound of sixteen.

`pmixed_printed_bound_fails` includes the law conditions, the exact parameter equation, maximal projection, the output moment and the negation of `FinRenyiLE`.

It is a genuine counterexample.

### 4.3 General unboundedness and its direction

**`FixedOrderMixing.lean`, lines 361–480, 482–495.**

The construction in `exists_gap` matches the referee report, lines 279–362. It uses positive binary laws. The principal lower bound grows as a positive constant times \(1/\eta\).

`pmixed_unbounded` quantifies over every finite \(\alpha>1\), every positive radius, every finite ensemble with at least two models, every designated model and every real target \(B\).

It proves simultaneous unboundedness of the **forward** moment and divergence. It also establishes the replacement example.

The direction matters. Write

\[
P=\frac{N-1}{N}Q+\frac1N U.
\]

Then

\[
Q(x)\le\frac{N}{N-1}P(x),
\qquad
D_\alpha(Q\|P)\le\log\frac{N}{N-1}.
\]

I verified the pointwise inequality in `Checks.lean`, lines 88–101.

The reverse divergence therefore has a uniform finite bound. The symmetric divergence remains unbounded because the forward divergence is unbounded.

The public law varies with \(B\). Section 3.2, line 356, correctly records this qualification.

### 4.4 The two-order repair

**`FixedOrderMixing.lean`, lines 553–559, 651–679, 739–764.**

The Hölder argument has the correct exponents. It gives

\[
D_\alpha(P\|Q)
\le
\frac{\alpha}{2\alpha-1}D_{2\alpha-1}(P\|R)
+D_{2\alpha}(R\|Q).
\]

The proposed two conditions imply \(D_\alpha(P\|Q)\le4\alpha\beta\).

The proof extends the relevant conditions to the surviving mean. It then obtains the correct moment inequality in both directions.

`pmixed_two_order_rdp` also proves the required support conditions and uses Equation (6) correctly.

The published mathematical basis is [Proposition 11 of arXiv 1702.07476](https://arxiv.org/pdf/1702.07476) and [Lemma 33, item 7 of arXiv 2210.00597](https://arxiv.org/pdf/2210.00597).

The all-orders hypothesis belongs to the concentrated-privacy consequence of the latter lemma. Its general inequality permits a two-order application.

### 4.5 Required prose replacements

**Markdown, line 341.** The paper states an RDP guarantee under Equation (6). The moment bound is its equivalent formulation at the corresponding budget.

> For \(N>1\) and no model subsampling, Theorem 5.1 claims a per-token RDP guarantee under Equation (6). Its proof asserts the moment bound \((N-1+e^{4(\alpha-1)\alpha\beta})/N\) for the full ensemble and the mean of the remaining models.

**Markdown, lines 345–346 and `FixedOrderMixing.lean`, lines 24–30.**

> The forward moment of the full ensemble against the ensemble without model zero is \(115333/4444\). More generally, the forward moment and divergence are unbounded uniformly over public laws for every finite order above one, positive radius and ensemble size at least two.

**Markdown, line 349 and `FixedOrderMixing.lean`, lines 36–38.**

> Equation (8) uses a triangle-type implication that fails at one fixed order. The concentrated-privacy consequence of Lemma 33, item 7 assumes bounds at every order above one. Its general inequality yields the repair using orders \(2\alpha-1\) and \(2\alpha\).

The counterexample also refutes the fixed-order implication of Lemma 4.1. The distinction concerning Appendix C.5 in the referee report, lines 275–277, is sound.

**Markdown, line 354 and `FixedOrderMixing.lean`, lines 46–48.**

The statement that the default Poisson configuration is not refuted is correct.

The separate proof is restricted to the mathematical token mechanism specified in the report, lines 432–448 and 703–707. It establishes the stated \((8,10^{-5})\) budget for 1,024 tokens.

> The counterexample concerns \(q=1\). The referee report separately verifies the ideal Table 1 mechanism for 80 versus 79 models, order three, fresh Poisson sampling with probability 0.03, size-dependent radii, exact projection and token-only release. The general subsampling result remains unresolved. This separate proof is outside Lean.

**`FixedOrderMixing.lean`, lines 50–51.** The phrase validating the published argument is too broad.

> The convexity step is valid. Symmetric concentrated-privacy bounds at every order above one also justify the disputed triangle step for the unsampled mechanism.

## 5. P2. DP-Fusion

### 5.1 Algorithm and neighboring relation

**`DPLean/Prediction/FusionBound.lean`, lines 96–180.**

The model agrees with the intended interpretation in `reviews/codex_scan6_pred_check.md`, lines 746–797. I also checked [Algorithm 1 and Definitions 3–5 in the arXiv paper](https://arxiv.org/pdf/2507.04531) and [Theorem 4 in the ICLR proceedings](https://proceedings.iclr.cc/paper_files/paper/2026/file/f5198bc255e1d5f959edd6d1d1a86fab-Paper-Conference.pdf).

`renyiMoment` uses `finDiv`. The latter is defined in `DPLean/Selection/GaussianVote.lean`, line 332, as the sum of \(Q(x)f(P(x)/Q(x))\).

`SymRenyiLE` checks equal supports and both moment inequalities. This correctly handles zero probabilities.

`IsMaxWeight` requires the greatest feasible coefficient in \([0,1]\). The paper's surrounding prose explicitly supplies this interval. The projection radius is \(\alpha\beta\).

`Views` encodes probability laws at every history. It permits adaptive dependence on previously generated tokens.

The same public and individual private views are reused on both documents. This is a substantive invariant-template assumption.

`Views.IsWeight` quantifies over every group and every history.

`Views.fuse` averages the groups present in its argument. `Views.fuseKeep` retains the original number of positions and substitutes the public law at the missing position.

`run` correctly constructs the autoregressive transcript law. Its recursion uses the prefix and the final token.

`eventValue` is the correct hockey-stick expression. `Close` quantifies over every event and both orientations. The transcript space is finite, so finite sets represent every event.

`printedEps` exactly matches the equal-budget specialization of Theorem 4:

\[
\varepsilon_*=
\frac{T}{\alpha-1}
\log\left(\frac{m-1+e^{4(\alpha-1)\beta}}m\right)
+\frac{\log(1/\delta)}{\alpha-1}.
\]

The factor in the exponent is correct. The corresponding PMixED expression contains the additional factor \(\alpha\).

Algorithm 1 uses order two. Theorem 4 permits general \(\alpha>1\). The formal examples use the stated algorithmic order.

### 5.2 Quantifiers and vacuity

**`FusionBound.lean`, lines 164–180, 747–760, 785–798, 826–834.**

`AlgorithmGuarantee` universally quantifies over views, weights satisfying Algorithm 1, the deleted group, and every transcript event through `Close`.

`ConditionalGuarantee` adds the premise `Views.OutputRenyi`.

The two negations are logically correct.

`not_algorithmGuarantee` gives a valid weight function and an event violating the forward inequality. It covers both the formula-derived epsilon and the rounded value.

`not_conditionalGuarantee` supplies the additional `condViews_outputRenyi` proof before deriving the contradiction.

The conditional premise covers the full document and its eight single-group deletions. Each of the seven-group documents differs from every other seven-group document by more than one group. Thus the checked edges exhaust adjacency on this nine-document domain.

The proof covers every history because the example uses constant conditional distributions.

This is exactly the domain specified in the referee report, lines 975–992. It does not establish the premise on an unrestricted universe of documents or all further deletions.

There is a genuine boundary issue in the reusable definitions.

* At \(m=0\), the universal group quantifier is empty.
* At \(m=1\), removing the only group produces an empty average. Lean assigns zero to each output coordinate.
* At \(m=1\), `Views.OutputRenyi` is impossible because the full law has total mass one and the deleted function has total mass zero. The conditional guarantee is therefore vacuous.

I verified these facts in `Checks.lean`, lines 52–76.

All the counterexamples use \(m=8\). `output_moment_unbounded` requires \(m\ge2\). Those results are unaffected.

**Replacement for `FusionBound.lean`, lines 17–20 and the documentation at lines 137–140, 165–178.**

> The deletion model assumes \(m\ge2\). The document domain consists of the full document and its single-group deletions. Each retained group set is nonempty. The public law and every surviving group view remain unchanged at a common history.

### 5.3 First numerical certificate

**`FusionBound.lean`, lines 617–678, 682–760. Markdown, lines 368–370.**

The precise rare-token probabilities are

\[
R=10^{-6},\qquad U=0.00014313,\qquad G=4.95\cdot10^{-11}.
\]

The full and deleted output probabilities are

\[
P=0.0000178912933125,\qquad Q=0.0000000000495.
\]

I recomputed the four projection moments.

| Moment | Value |
|---|---:|
| \(F(U,R)\) | 1.020200957101 |
| \(F(R,U)\) | 1.000141157190 |
| \(F(G,R)\) | 1.000000999902 |
| \(F(R,G)\) | 1.020200020253 |

All four are below \(e^{0.02}=1.020201340027\ldots\). Weight one is maximal.

The first inequality is close to the boundary. The Lean lower bound \(1.020201\) still suffices.

The output moment is \(7.466598084327\ldots\). Thus this example violates Definition 4.

For \(T=900\) and \(\delta=0.001\),

\[
\varepsilon_*=11.487296368193\ldots.
\]

The event is at least one occurrence. Its probability under a constant rare-token probability \(x\) is \(1-(1-x)^{900}\).

| Quantity | Recomputed value |
|---|---:|
| Full event probability | 0.0159733589192 |
| Deleted event probability | \(4.45499990088\cdot10^{-8}\) |
| Event value at \(\varepsilon_*\) | 0.0116310859271 |
| Event value at \(11.49\) | 0.0116193301352 |
| Lean's elementary lower bound | 0.0116067681831 |

The stated strict inequality \(>0.0116\) is correct.

Using seven groups in the epsilon formula gives \(12.1396184239\ldots\). The event value remains \(0.00763622087\ldots>0.001\).

### 5.4 Conditional numerical certificate

**`FusionBound.lean`, lines 764–834. Markdown, line 371.**

The second example uses

\[
R=10^{-6},\qquad U=0.00014,\qquad G=1.6\cdot10^{-8}.
\]

The full output has probability \(P=0.000017514\). Deleting group zero gives \(Q=0.000000016\).

The four projection moments are

| Moment | Value |
|---|---:|
| \(F(U,R)\) | 1.019321019321 |
| \(F(R,U)\) | 1.000138026467 |
| \(F(G,R)\) | 1.000000968257 |
| \(F(R,G)\) | 1.000060516001 |

Deleting another group gives \(P'=(U+6G)/7\).

| Output moment | Value |
|---|---:|
| \(F(P,Q)\) | 1.019136250556 |
| \(F(Q,P)\) | 1.000017482321 |
| \(F(P,P')\) | 1.000000312221 |
| \(F(P',P)\) | 1.000000356782 |

Every moment is below \(e^{0.02}\). This confirms the Definition 4 premise on all eight edges.

For \(\delta=3\cdot10^{-7}\),

\[
\varepsilon_*=19.599024451501\ldots.
\]

The event probability is

\[
B(x)=\binom{900}{3}x^3(1-x)^{897}.
\]

| Quantity | Recomputed value |
|---|---:|
| \(B(P)\) | \(6.40413491146\cdot10^{-7}\) |
| \(B(Q)\) | \(4.95999230168\cdot10^{-16}\) |
| Event value at \(\varepsilon_*\) | \(4.79263913207\cdot10^{-7}\) |
| Lean's elementary lower bound | \(4.78304977114\cdot10^{-7}\) |
| Event value using seven groups | \(3.31007270046\cdot10^{-7}\) |

Both group-count conventions give a violation.

I also checked both 900-token certificate inequalities independently by integer arithmetic using the conservative exponential multipliers from the Lean proofs.

### 5.5 Unboundedness and repairs

**`FusionBound.lean`, lines 209–212, 282–287, 302–305, 353–419, 838–940.**

`output_moment_unbounded` proves unbounded forward output moments for every \(m\ge2\) and \(\beta>0\).

Its proof constructs `unitWeight`, although the final existential statement exposes the weight function through `Views.IsWeight` without asserting equality to `unitWeight`.

The existential conclusion is sufficient for refuting a uniform bound. The same directional qualification as P1 applies.

`close_of_outputRenyi` correctly obtains

\[
\varepsilon=T\alpha\beta+
\frac{\log(1/\delta)}{\alpha-1}.
\]

The adaptive composition and conversion are genuine. `close_run` supplies the general mathematical argument. The specialized theorem also assumes `Views.IsWeight`.

`close_fuseKeep` correctly obtains

\[
\varepsilon_{\rm keep}=
\frac{T}{\alpha-1}
\log\left(
\frac{m-1+e^{(\alpha-1)\alpha\beta}}m
\right)
+\frac{\log(1/\delta)}{\alpha-1}.
\]

At \(\alpha=2\), this is strictly smaller than the printed formula for \(T,\beta>0\).

For the first numerical example, the two repaired epsilons are approximately \(24.90775528\) and \(9.17754144\), respectively.

The fixed-position comparison requires the public law and the other mixtures to remain unchanged. The proof uses this at lines 376–391.

The fixed-position argument does not validate the paper's printed formula at every order above one. The referee report gives an order-eight counterexample at lines 1133–1140.

### 5.6 Required prose replacements

**Markdown, lines 331–335.** The background generalizes model-level choices into universal properties of private prediction. Each group can have its own coefficient.

> The mechanisms considered here protect private data during token generation. Each private view supplies a next-token law \(p_i\). A public model supplies \(R\). Each view uses its own maximal feasible coefficient \(\lambda_i\), subject to a symmetric Rényi constraint. The mechanism samples from the mean of the resulting mixtures.

**Markdown, line 361 and `FusionBound.lean`, lines 11–15.**

> Algorithm 1 uses order two and permits a separate positive budget \(\beta_i\) for each group. Theorem 4 permits every order \(\alpha>1\). The formalization studies the equal-budget case \(\beta_i=\beta\).

**Markdown, lines 363–366 and `FusionBound.lean`, lines 22–30.** Algorithm 1 specifies the mechanism. The unconditional guarantee is the privacy claim attributed to that mechanism.

> The paper claims that Algorithm 1 enforces the required neighboring-output Rényi bound. Theorem 4 separately assumes that bound through Definition 4 and gives a transcript privacy formula. The formalization tests both implications.

**Markdown, lines 368–371 and `FusionBound.lean`, lines 42–44.**

> Under deletion with renormalization, the second example satisfies Algorithm 1 and Definition 4 on the domain containing the eight-group document and all eight single-group deletions, at every generated history. At \(\delta=3\cdot10^{-7}\), its event value exceeds \(4.78\cdot10^{-7}\).

**Markdown, line 372 and `FusionBound.lean`, lines 45–46.**

> For every \(m\ge2\), \(\beta>0\), and real \(B\), the order-two projection constraint permits a forward output moment greater than \(B\), uniformly over the choice of public and private laws.

**Markdown, line 373 and `FusionBound.lean`, lines 50–52.**

> Definition 4 yields the standard composition bound \(T\alpha\beta+\log(1/\delta)/(\alpha-1)\). With a fixed number of positions, an unchanged public law and unchanged surviving mixtures at every common history, replacing the missing group by the public law gives the bound `close_fuseKeep`. At order two and positive \(T,\beta\), this bound is strictly smaller than the printed epsilon.

**Markdown, line 377 and `FusionBound.lean`, lines 17–20.**

The referee report, lines 793–797 and 1163, supports the deletion interpretation. It records that the research code constructs views for entity types present and divides by the number of supplied private versions.

The code also clamps probabilities below \(10^{-10}\) during divergence evaluation. The first certificate uses \(G=4.95\cdot10^{-11}\), below this cutoff. The report does not establish equality between the implementation's parameter convention and the mathematical \(\beta_i\).

> The reviewed research implementation constructs private views for entity types present in the document and averages the supplied views. This supports the deletion-and-renormalization interpretation. Its numerical divergence calculation uses probability clamping, so the certificates concern the mathematical mechanism.

> Under the fixed-position interpretation, the advertised order-two budget holds when the public and surviving views remain invariant across neighboring documents.

**Markdown, line 378.**

> Under deletion with renormalization, the first example violates the advertised 900-token budget. A separate example satisfies Definition 4 on the specified document domain and violates the formula in Theorem 4.

**`FusionBound.lean`, lines 69–70.** The description of the additional length-dependent example is inaccurate. The referee report, lines 1051–1055, keeps the public probability equal to \(1/2\). The private views depend on document length.

> The report also gives an example with length-dependent private views and a constant public law, and a separate example at order eight. Neither example is formalized here.

**`FusionBound.lean`, lines 79–80.** The reading record at `reviews/codex_scan6_pred_check.md`, lines 2336–2347, distinguishes selected passages from complete papers.

> The report examined relevant passages of arXiv 2609.05676, 2612.33609 and 2512.03238, together with the public issue lists. Its incomplete citation search found no earlier report of these counterexamples.

**Markdown, line 384.** The paragraph identifies three remedies. Their scopes differ.

> A fixed-order projection against a public law gives no uniform forward Rényi bound under deletion with renormalization. Two higher-order constraints recover the PMixED bound. Direct neighboring-output constraints give standard composition. Retaining the public distribution in the missing position gives a stronger bound under invariant common views.

## 6. Novelty and attribution

| Result | Referee report | Audit verdict |
|---|---|---|
| T1. Exact uniform nucleus profile | NOT FOUND | OK |
| T1. Transition, plateau and positive floor | NOT FOUND | OK |
| T2. Min-p thresholds and exact large-\(\varepsilon\) supremum | NOT FOUND | OK |
| T6. Separation by lost mass | FOLLOWS EASILY | OK |
| PMixED fixed-order counterexample | NOT FOUND | OK |
| PMixED general unboundedness | NOT FOUND | OK |
| DP-Fusion algorithm counterexample | NOT FOUND | OK |
| DP-Fusion conditional counterexample | NOT FOUND | OK |

`NucleusProfile.lean`, lines 58–62, and `MinP.lean`, lines 69–74, correctly distinguish the earlier literature from the specific results found in the review.

`MinP.lean` and Markdown line 317 correctly attribute the lost-mass method to the conditioning argument in [Durfee and Rogers, Lemmas 5.6 and 5.7](https://arxiv.org/pdf/1905.04273). The lower-bound event and the pure-DP specialization give the stated tool with a short derivation.

The earlier stability paper discusses top-k and top-p instability. Its numerical top-p example has the defect recorded in `reviews/codex_scan6_decode_check.md`, line 445. The audited module describes the discussion without relying on that numerical example. That attribution is acceptable.

`FixedOrderMixing.lean`, lines 57–64, correctly cites the existing higher-order inequality. `FusionBound.lean`, lines 74–81, correctly treats conversion, composition and joint convexity as standard results.

The phrase “we did not find” is justified. An assertion of priority or absence of any earlier result would exceed the search evidence.

The prediction report records incomplete forward citation coverage at lines 1193–1197. The same qualification applies to both prediction counterexamples.

**Replacement for `FixedOrderMixing.lean`, lines 63–64.**

> The referee report found no earlier public report of this counterexample or correction of the fixed-order argument in the sources examined. Its citation search was incomplete.

## 7. Verification record

I checked the four source files individually with `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false`. All four exited successfully without diagnostics.

I also checked `scratch/night7/codex_b3/Checks.lean`. It imported all four modules and passed without diagnostics.

The 24 inspected principal results depended only on `propext`, `Classical.choice`, and `Quot.sound`.

The scratch checks additionally established the fixed 20-candidate floor, the independent-tie example at zero sensitivity, nonattainment of the min-p lost-mass supremum, the reverse mixture likelihood bound, and the degenerate deletion cases.

I used the two specified referee reports as the mathematical and prior-art references. I independently checked the relevant published formulas and numerical calculations. The research-code assessment relies on the recorded source inspection in the prediction report. I did not repeat the complete citation search or independently certify the Poisson proof.

I changed no project source or documentation. My only authored file was `scratch/night7/codex_b3/Checks.lean`. I did not run `lake build` or save downloaded files.