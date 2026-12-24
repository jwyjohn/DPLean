# codex review (lean audit b4: integer noise), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review; they differ from the line numbers in this repository. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Finding |
|---|---|---|
| All four files, axioms | OK | All 64 public theorems and the earlier `dgWorst_isLeast_two` use only the three standard Lean axioms. |
| I1, printed formulas | OK | Both versions and both interpretations of \(c_{1/2}\) are represented correctly. |
| I1, statement of Theorem 1 | PROBLEM | The docstring needs to distinguish the privacy clause, the direction of adjacency and the chosen range of \(\delta\). |
| I1, scalar and asymmetric counterexamples | OK | The witnesses satisfy the numerical and sensitivity hypotheses. The event probabilities establish genuine failures. |
| I1, interpretation of \(b_p\) | PROBLEM | Both appendices assume \(p\leq 1/2\) during the proof. The theorem permits larger \(p\). This distinction needs explicit treatment. |
| I1, exact characterization | PROBLEM | The prose omits two hypotheses for attainment of the maximum. |
| I1, analytic repair | PROBLEM | The description of the consecutive probability ratios needs a precise indexing condition. |
| I1, downstream claims and experiments | OK | The claims agree with Sections 3.10 and 3.11. The official supplement limitation is disclosed. |
| I1, prior art | PROBLEM | The identification of the exact replacement with earlier results is too broad. |
| I6, source and printed parameter | OK | The title, authors, v4 date, formulas and relevant scale conditions agree with the paper. |
| I6, mechanism and counterexample | OK | The dimension-one specialization is faithful. The parity argument survives modular reduction and averaging over the sign. |
| I6, interpretation and version table | PROBLEM | The observer, deletion direction, practical significance and version coverage need clarification. |
| I3, strict axis optimality | OK | The statements establish the claimed result for every positive scale in dimensions one through three. |
| I3, higher dimensions | PROBLEM | `IsWorstShiftTwo` omits feasibility. The theorem gives a comparison of valid parameters without an explicit attainment theorem for the four-coordinate direction. |
| I3, numerical results | OK | The grid and change of direction are reproducible. Uniqueness remains numerical. |
| I4, convolution and strict separation | OK | Both exact parameters exist. The `IsLeast` hypotheses can be discharged in Lean. |
| I4, proof description | PROBLEM | The Fourier coefficient in the docstring is missing a normalization factor. |
| I4, Condition C and prior art | PROBLEM | The mathematical claim about Condition C is correct. Its attribution needs a precise reference or argument. |
| I5, central cell | OK | The threshold, strict inequalities for every other cell and exact GDP characterization agree with the formal statements. |
| I5, prior art | PROBLEM | The earlier computer-assisted result for two and three summands merits explicit acknowledgment. |

## 1. Verification record

I imported the four built modules together in `scratch/night8/codex_l8_b4/Audit.lean`. I ran Lean with `-DautoImplicit=false -DrelaxedAutoImplicit=false`. The final invocation succeeded.

I did not run `lake build`. All audit files were confined to the authorized scratch directory. I read the external HTML sources in memory.

### Axioms

| File | Public theorems checked | Result |
|---|---:|---|
| `BinomialPrintedBound.lean` | 18 | Standard axioms only |
| `DistributedPrinted.lean` | 16 | Standard axioms only |
| `WorstDirectionTwo.lean` | 8 | Standard axioms only |
| `SumOfNoise.lean` | 22 | Standard axioms only |
| `WorstDirection.lean`, `dgWorst_isLeast_two` | 1 | Standard axioms only |

All 65 executions of `#print axioms` returned exactly `propext`, `Classical.choice` and `Quot.sound`.

There was no `sorryAx` or additional mathematical axiom.

I also successfully checked four independent Lean examples.

* Both minima required by `gdp_dgSum_strict_separation` exist, and their values satisfy the strict comparison.
* A shift of magnitude three in dimension one satisfies `IsWorstShiftTwo`.
* The minimum nonnegative delta for empty adjacency is zero.
* `ddgNormSq 1 1 1 0 = 5 / 4`.

The last three checks identify important limits of the prose.

The audited files contain four main `IsLeast` conclusions, including the existential conclusions containing `IsLeast`. There are two additional `IsLeast` hypotheses in the strict separation theorem. I found no `IsGreatest` or `IsLUB` statement in these files.

## 2. I1. `DPLean/Noise/BinomialPrintedBound.lean`

### 2.1. The published formulas

**Lines 6 to 19 and 212 to 278.**

I checked the [arXiv v1 HTML](https://arxiv.org/html/1805.10559v1), the [NeurIPS publication record](https://proceedings.neurips.cc/paper/2018/hash/21ce689121e39821d07d04faab328370-Abstract.html) and the [HTML copy of the published paper and appendix](https://www.academia.edu/96144399/cpSGD_Communication_efficient_and_differentially_private_distributed_SGD).

The title, author surnames and arXiv submission date agree with the sources.

Write

\[
V=Np(1-p),\quad A=\log(1.25/\delta),\quad
B=\log(10/\delta),\quad L=\log(20d/\delta).
\]

The common expression implemented by `cpEps` is

\[
\frac{\Delta_2\sqrt{2A}}{s\sqrt V}
+
\frac{\Delta_2 c\sqrt B+\Delta_1 b_p}{sV(1-\delta/10)}
+
\frac{\kappa\Delta_\infty A+\Delta_\infty d_pLB}{sV}.
\]

This transcription is correct.

| Lean definition | Lines | Source and finding |
|---|---:|---|
| `binNoise`, `binOutput`, `binomialMech` | 212 to 224 | Correct product law and centered release. ArXiv Equation (6), NeurIPS Equation (5). |
| `cpB` | 227 | Correct signed coefficient. ArXiv Equation (17), accessible NeurIPS appendix Equation (16). |
| `cpC` | 230 | Correct polynomial multiplied by \(\sqrt2\). ArXiv Equation (12), accessible NeurIPS appendix Equation (11). |
| `cpD` | 233 | Correct. ArXiv Equation (16), accessible NeurIPS appendix Equation (15). |
| `cpC'` | 236 | Correctly substitutes \(5/2\) at \(p=1/2\). |
| `cpEps` | 240 to 244 | All three terms, denominators and logarithms agree. |
| `arxivEps`, `arxivEps'` | 250 to 253 | Correct \(\kappa=2/3\) from Equation (7). |
| `neuripsEps`, `neuripsEps'` | 256 to 259 | Correct \(\kappa=d_p\) from Equation (6). |
| `SensitivityBounds` | 262 to 264 | Correct bounds on the three norms of every adjacent difference. |

At \(p=1/2\),

\[
b_p=\frac13,\qquad
c_p=\frac{7\sqrt2}{4}=2.47487373415\ldots,\qquad
d_p=\frac23.
\]

The separate value \(5/2\) in Theorem 1 is correctly represented. `cpC_half_eq`, line 452, proves the value from the appendix.

The four Lean formulas cover the relevant readings. At \(p=1/2\) they give two distinct numerical values. At \(p=99/100\) the primed and unprimed formulas agree within each publication version.

### 2.2. What `CpSGDTheoremOne` states

**Lines 18 to 19, 85 to 86 and 266 to 278.**

`CpSGDClaim` includes the following hypotheses.

* An integer-valued deterministic query.
* Positive dimension and positive integer \(j\).
* \(0<p<1\).
* \(0<\delta<1\).
* \(s=1/j\).
* All three sensitivity bounds.
* \(V\geq23\log(10d/\delta)\).
* \(V\geq2\Delta_\infty/s\).
* The additional predicate `R` on the computed epsilon.

`CpSGDTheoremOne` chooses `R` to be true. There is no upper limit on epsilon.

There are three qualifications.

First, the published theorem also gives an MSE identity. The Lean predicate contains the privacy clause.

Second, Theorem 1 says “for any \(\delta\)”. The explicit open interval is a natural restriction adopted in the formalization. The examples are strictly inside that interval.

Third, the paper's Equation (4) defines sensitivities through maxima. The Lean definition allows upper bounds. The examples use the exact sensitivities. This matters because a negative \(b_p\) makes the printed expression decrease with increasing \(\Delta_1\).

**Replacement for lines 18 to 19**

> `CpSGDTheoremOne E` formalizes the privacy clause of Theorem 1 for positive dimension, \(0<\delta<1\), and the three stated sensitivity bounds. Theorem 1 imposes no upper bound on \(\varepsilon\). Its separate mean squared error identity is outside this predicate.

### 2.3. Adjacency and direction

**Lines 63 to 86, 465 to 478, 674 to 691 and 812 to 858.**

The paper's Equation (3) bounds the first distribution by the second distribution in an ordered neighboring pair.

`DPLean/Core/Indist.lean`, lines 104 to 110 and 170 to 177, uses the convention

\[
\operatorname{Indist}(c,P,Q)
\quad\Longleftrightarrow\quad
\forall A,\ Q(A)\leq c(P(A)).
\]

Thus `Adj a b` bounds the release at `b` by the release at `a`.

The formal counterexamples use the single directed Boolean edge from `false` to `true`. The positive query value occurs at `true`.

The corresponding ordered pair in the paper has the opposite order. Reversing the relation reconciles the conventions. Both directions can also be included. The witness still violates one required inequality.

The universal assertion over arbitrary adjacency relations is consequently an adequate target for the counterexample.

The modeling table reproduces the scalar choices in Section 3.3. It does not fully describe the asymmetric example or the orientation convention.

**Replacement for lines 85 to 86**

> For `Adj a b`, the library bounds the output probability at `b` by the output probability at `a`. The ordered pair in Equation (3) of the paper is therefore \((b,a)\). The examples use one directed Boolean edge. Adding its reverse leaves the sensitivity bounds and the violating event unchanged.

**Additional modeling-table entry**

> In the asymmetric example the neighboring query values are the zero vector and the all-ones vector. Their exact sensitivities are \(\Delta_1=65025\), \(\Delta_2=255\) and \(\Delta_\infty=1\).

### 2.4. Scalar counterexample

**Lines 23 to 30, 42 to 43, 340 to 393 and 414 to 558.**

The statements match the mathematics of Section 3 of the reference report.

The numerical conditions are

\[
V=2000,\qquad
23\log100=105.9189142777\ldots,\qquad
2\Delta_\infty/s=2000.
\]

The second condition holds with equality.

The two printed epsilons are numerically

\[
62.0824259882938,\qquad 62.1096583685339.
\]

The Lean theorem proves the common upper bound \(77\).

For the event \(x\geq750\), the two uncentered thresholds are 3750 and 4750. My numerical recomputation gives

\[
P(A)=0.999999989473942\ldots,\qquad
Q(A)=1.0516546901\cdot10^{-63}.
\]

The certificate used in the file is simpler.

\[
1-\frac{2000}{250^2}=0.968,\qquad
\frac{2(750)^2}{8000}=140.625.
\]

At \(\varepsilon=100\), the subtracted upper bound is \(e^{-40.625}<0.001\).

`binomial_gap` therefore proves the stated strict discrepancy for every \(\varepsilon\leq100\). `binomial_gap_printed` specializes it to the four formulas. `not_cpSGDTheoremOne` proves all four negations.

There is no vacuity.

`exists_gap_of_delta`, lines 520 to 558, has the quantifier order

\[
\forall c,\kappa,\delta,\quad
0<\delta<1\ \Longrightarrow\ \exists N,\Delta,A.
\]

The witness may depend on all three real parameters. The proof chooses \(N=16m^2\) and \(\Delta=2m^2\). It establishes a measurable event and both variance conditions. The coefficient `cpD` in the product of logarithms remains fixed.

The statement is correct.

### 2.5. Asymmetric example and the interpretation of \(b_p\)

**Lines 31 to 34, 59, 81, 100 to 102 and 592 to 697.**

The signed coefficient is

\[
b_{0.99}=-\frac{2449}{7500}
=-0.326533333333\ldots.
\]

The variance is 990. The logarithmic lower bound is approximately 360.817037355. The other lower bound is 2.

The recomputed epsilons are

| Formula | Numerical epsilon |
|---|---:|
| ArXiv v1 | 0.498801053109 |
| NeurIPS 2018 | 0.500434527715 |

`asymmetric_eps` proves positivity and the strict upper bound one for every \(\kappa\) between \(2/3\) and \(4/3\).

The event has the certified lower bound

\[
1-(1+e)\frac{3960}{65025}
=0.77355792324955\ldots>0.75.
\]

`not_cpSGDClaim_small` establishes failure of the general theorem under the additional restriction \(\varepsilon\leq1\). It supplies one asymmetric value of \(p\). It makes no universal claim about every \(p\ne1/2\).

There is an important source qualification. Both versions explicitly allow \(p\in(0,1)\) in the mechanism. Both accessible appendices assume \(p\leq1/2\) during the proof, invoking symmetry.

The displayed signed coefficient is not symmetric under \(p\mapsto1-p\). The asymmetric example depends on evaluating the formula at the supplied \(p\).

This interpretation deserves prominence before the counterexample.

**Replacement for lines 31 to 34**

> Theorem 1 permits \(0<p<1\). Its appendix assumes \(p\leq1/2\) during the proof by an appeal to symmetry. We evaluate the signed coefficient \(b_p\) at the supplied value \(p=99/100\), as printed in arXiv Equation (17) and Equation (16) of the accessible NeurIPS appendix. Under this reading, the inequality as printed fails for these parameters even with \(0<\varepsilon<1\).

**Replacement for line 81**

> The restriction \(\varepsilon\leq1\) is an additional hypothesis used in the asymmetric counterexample to the restricted claim.

The existing wording about the symmetric case is substantively correct. The earlier finite search concerned scalar symmetric queries.

**Replacement for lines 100 to 102**

> Numerically, the two scalar epsilons are approximately 62.08 and 62.11. The case \(p=1/2\) and \(\varepsilon\leq1\) remains open in this work. The earlier finite search found no failure for the scalar symmetric cases tested. The asymmetric witness gives no conclusion for that range.

### 2.6. Exact characterization and attainment

**Lines 35 to 37, 44, 702 to 709 and 855 to 894.**

`shiftDelta` computes

\[
\sum_{v\in\{0,\ldots,N\}^d}
\left(B(v)-e^\varepsilon B(v-h)\right)_+.
\]

`binPmf` is zero outside the support. For \(k>N\), this follows from the zero binomial coefficient.

`binomialMech_dp_iff` uses the correct oriented displacement

\[
h=j(f(a)-f(b)).
\]

The theorem requires \(j>0\) and \(\delta\geq0\). Its probability parameter belongs to the closed unit interval. It consequently covers some additional cases beyond the paper's \(0<p<1\).

`binomialMech_isLeast_delta` has two substantive hypotheses.

1. Query differences are uniformly bounded in each coordinate.
2. At least one adjacent pair exists.

The proof constructs a finite nonempty set of realized query differences. It obtains an adjacent pair maximizing `shiftDelta`.

The minimized set is exactly

\[
\{\delta\in\mathbb R:\delta\geq0
\ \land\ \text{the mechanism satisfies the stated DP inequality}\}.
\]

This is the intended set. The conclusion supplies its least member.

The bound on differences justifies the finite maximization argument. Nonempty adjacency is essential to the conclusion that some pair attains the maximum.

For empty adjacency, my Lean example established that the least nonnegative delta is zero. There is no witnessing adjacent pair.

**Replacement for lines 35 to 37**

> For \(j>0\) and \(\delta\geq0\), the mechanism satisfies the privacy inequality exactly when `shiftDelta` is at most \(\delta\) for every realized oriented displacement \(h=j(f(a)-f(b))\) with `Adj a b`. If an adjacent pair exists and the coordinate differences are uniformly bounded, one adjacent pair attains the maximum. This maximum is the least valid nonnegative \(\delta\).

Line 44 can also be more precise. Zero summands allow several maximizing events.

**Replacement for line 44**

> One maximizing event consists of precisely the support points with a positive summand.

### 2.7. Analytic repair

**Lines 38 to 40, 898 to 901 and 1001 to 1007.**

The theorem requires positive dimension, positive \(j\), \(0<p<1\), \(0<\delta\leq1\), the sensitivity bounds and the two strict support conditions.

The actual window constrains the lower index \(k\) of the consecutive pair. The current prose could be read as constraining both endpoints.

The theorem is nonvacuous. For the scalar \(N=8000\) example, numerical evaluation gives \(a=109.4665661\ldots\), \(H=1000\) and \(a+H<4000\).

**Replacement for lines 38 to 40**

> For \(0<\delta\leq1\), let \(a=\sqrt{(N/2)\log(2d/\delta)}\) and \(H=\Delta_\infty/s\). Assume \(a+H<\min(Np,N(1-p))\). Let \(L\) be the maximum of \(\left|\log((N-k)p/((k+1)(1-p)))\right|\) over integers \(0\leq k<N\) satisfying \(|k-Np|\leq a+H\). The mechanism is \(((\Delta_1/s)L,\delta)\)-DP.

### 2.8. Proof discrepancy, downstream claims and experiments

**Lines 48 to 61 and 88 to 98.**

The likelihood-ratio discrepancy is confirmed in the arXiv appendix and in the accessible published appendix.

The desired bound concerns

\[
\frac{\Pr[T=v]}{\Pr[T=v-\Delta]}.
\]

The calculation bounds its reciprocal on a set selected under \(T\).

The disclosure at line 61 is correct. The official NeurIPS supplemental ZIP was not read in the reference review or this audit. The published appendix comparison uses the accessible HTML copy.

The statements at lines 92 to 98 agree with Sections 3.10 and 3.11.

* The mechanism's MSE is \(ds^2Np(1-p)\).
* The quantizer is unbiased on inputs within its range.
* The general conversion from a valid high-probability sensitivity guarantee remains applicable.
* The prose introducing Corollaries 2 and 3 expressly restricts the communication comparison to \(\varepsilon\leq1\).
* The reference review establishes separate failures of the unrestricted privacy clauses of Theorems 3 and 4.
* Figure 2 gives the experimental labels \(\varepsilon=2,4\) and \(\delta=10^{-9}\).

I independently evaluated the reference report's two mean-estimation examples. Using \(c_{1/2}=5/2\) gives approximately \(215.938106\) and \(80.077566\). The report's upper bounds of 216 and 81 hold. The respective input norms are approximately 0.8840 and 0.9421. In each example the discrepancy exceeds 0.93.

Those examples concern the privacy clauses. The communication counts and elementary variance calculations remain separate claims.

**Replacement for lines 94 to 98**

> The paper introduces Corollaries 2 and 3 under the restriction \(\varepsilon\leq1\). The review established no failure of those corollaries. It gives separate examples in which the unrestricted privacy inequalities of Theorems 3 and 4 as printed fail for the selected parameters. These examples are outside this Lean file. They do not reproduce the training experiments. The reported accuracy measurements remain empirical observations, and Theorem 1 alone cannot certify the experimental privacy labels.

### 2.9. Numerical table

**Lines 48 to 59.**

I independently recomputed the privacy discrepancy by locating the maximizing integer threshold through binomial mass ratios and evaluating the two tails with high-precision arithmetic.

All six examples satisfy the two variance conditions. The following values are numerical.

| \(N\) | \(\Delta\) | Target \(\delta\) | Epsilon from appendix | Actual discrepancy | Epsilon from \(5/2\) | Actual discrepancy |
|---:|---:|---:|---:|---:|---:|---:|
| 480 | 60 | 0.5 | 13.833682 | 0.5221786761 | 13.856571 | 0.5206026994 |
| 8000 | 1000 | 0.1 | 62.082426 | \(1-2.8901\cdot10^{-17}\) | 62.109658 | \(1-2.9200\cdot10^{-17}\) |
| 16000 | 2000 | \(10^{-6}\) | 267.698788 | \(1-8.6064\cdot10^{-14}\) | 267.749226 | \(1-8.7243\cdot10^{-14}\) |
| 4000000 | 3000 | 0.1 | 6.813589 | 0.1463624944 | 6.813752 | 0.1463504279 |
| 400000000 | 25000 | 0.001 | 9.459551 | 0.0025569651 | 9.459570 | 0.0025569063 |
| 400000000 | 20000 | \(10^{-5}\) | 9.719808 | 0.000018173613 | 9.719826 | 0.000018172893 |

The maximizing uncentered thresholds are 298, 4624, 9532, 2003772, 200050339 and 200058600.

The docstring distinguishes the five additional numerical cases from the formalized scalar witness. The approximations 62.08 and 62.11 should explicitly say “numerically”, as in the replacement above.

### 2.10. Prior art

**Lines 105 to 109.**

The verdict “partly known” agrees with the reference review.

[Balle and Wang, Theorem 4](https://arxiv.org/html/1805.06530) and [Zhao et al., Theorem 1](https://arxiv.org/html/1911.12060) establish relevant limitations of classical Gaussian calibration at large epsilon.

[Jin et al., Theorem 1](https://arxiv.org/html/2302.09624) concerns the scalar additive binomial mechanism on a bounded input range. [Koskela et al., Lemma 4 and Section 6.2](https://arxiv.org/html/2006.07134) give relevant finite privacy-loss methods.

The general oriented-vector statement with attainment should be described as an application of these ideas. Section 3.9 of the reference report makes the narrower comparison.

**Replacement for lines 105 to 109**

> This result is partly known. Balle and Wang and Zhao et al. analyze the limitations of classical Gaussian calibration at large epsilon. Jin et al. give a closely related scalar binomial tradeoff calculation. Koskela et al. give the finite privacy-loss calculation and discuss binomial noise. Our exact characterization applies these ideas to the realized oriented integer shifts. We did not find an earlier explicit account of the failure of the printed cpSGD inequality for these parameters.

## 3. I6. `DPLean/DiscreteGaussian/DistributedPrinted.lean`

### 3.1. Source, version and interpretation

**Lines 5 to 20.**

The [arXiv submission record](https://arxiv.org/abs/2102.06387) confirms the following information.

* Peter Kairouz, Ziyu Liu and Thomas Steinke.
* *The Distributed Discrete Gaussian Mechanism for Federated Learning with Secure Aggregation*.
* Version 4, 8 September 2022.

The source attribution is correct.

I checked Algorithm 1 and Theorem 1 in [v1](https://arxiv.org/html/2102.06387v1), [v2](https://arxiv.org/html/2102.06387v2), [v3](https://arxiv.org/html/2102.06387v3) and [v4](https://arxiv.org/html/2102.06387v4).

Versions 2 and 3 were accessible during this audit. This extends the evidence available to the earlier referee.

The ICML main paper uses Theorem 5. I checked the [HTML transcription of the ICML text](https://www.scribd.com/document/1106322357). Its mathematical typesetting is degraded. The older coefficient agrees with the reference report and the clean arXiv versions. The ICML supplement's separate Theorem 1 remains supported by Section 8.1 of the reference report. I did not obtain an independent readable HTML transcription of that supplement.

The scale interpretation is disclosed at the start of the module. Algorithm 1 requires positive \(\sigma\). The introductory theorem contains no explicit lower bound on \(\sigma/\gamma\).

Propositions 13 and 14 impose a lower bound of \(1/2\) on the scale of the integer noise. After normalization this becomes \(\sigma/\gamma\geq1/2\).

**Replacement for lines 7 to 10**

> We consider the introductory privacy guarantee of Theorem 1 in arXiv 2102.06387v4, read with the parameter conditions of Algorithm 1. These permit every positive normalized noise scale. Under this reading, the inequality as printed fails for the parameters below. The later Propositions 13 and 14 require normalized scale at least \(1/2\) and exclude this example.

### 3.2. Parameters and formula

**Lines 14 to 20 and 127 to 181.**

The definition `ddgNormSq` correctly transcribes the squared sensitivity bound. `ddgTau` uses `Finset.Ico 1 n`, giving exactly \(j=1,\ldots,n-1\).

I printed the elaborated definition. The division \(j/(j+1)\) is real division.

With \(D^2=\texttt{ddgNormSq}\), the paper sets

\[
\varepsilon=\min\left\{
\sqrt{\frac{D^2}{n\sigma^2}+\kappa\tau d},
\frac{D}{\sqrt n\,\sigma}+\tau\sqrt d
\right\}.
\]

The guarantee is \(\rho=\varepsilon^2/2\). Both branches are nonnegative on the permitted domain. `ddgRho` correctly moves the square inside the minimum.

| Version | First branch coefficient \(\kappa\) | Lean definition |
|---|---:|---|
| ArXiv v1 | \(1/2\) | `ddgRhoOld` |
| ArXiv v2 | \(1/2\) | `ddgRhoOld` |
| ArXiv v3 | \(1/2\) | `ddgRhoOld` |
| ArXiv v4 | \(2\) | `ddgRhoV4` |
| ICML 2021 | \(1/2\) | `ddgRhoOld` |

`ZCDPLE` uses every real order \(\alpha>1\). `DPLean/Renyi/Basic.lean`, lines 18 to 25, defines the appropriate absolute continuity and Rényi moment conditions.

The two directions in `DDGPrivacyStatement` are correct.

**Replacement for line 20 and table row 63**

> ArXiv versions 1, 2 and 3 and the ICML 2021 publication use \(\tau d/2\) in the first squared branch. Version 4 uses \(2\tau d\). The fixed-roster example violates both printed bounds.

### 3.3. Mechanism and modeling choices

**Lines 22 to 29 and 73 to 94.**

The implementation is faithful on the domain used for the counterexample.

| Component | Finding |
|---|---|
| `ddgClip`, line 127 | Correct scalar clipping, including zero input. |
| `ddgRound`, lines 134 to 135 | Correct floor and ceiling probabilities. |
| `ddgAccept`, line 138 | Correct scaled norm test. |
| `ddgEncode`, line 142 | Correct conditional law for repeated rounding. |
| `ddgOut`, lines 146 to 148 | Correct independent rounding and noise laws, followed by modular summation. |
| `ddgMech`, lines 152 to 153 | Correct marginalization over the common random sign. |
| `DDGPrivacyStatement`, lines 177 to 181 | Correct dimension-one necessary consequence for positive \(n,m,c,\gamma,\sigma\), \(0<\beta<1\) and fixed-roster zeroing. |

The library's `dgMeasure a` assigns masses proportional to \(e^{-a^2k^2/2}\). Hence `dgMeasure (γ / σ)` uses precisely the required noise scale.

Averaging over the public sign gives an observer with less information. The phrase “weakest observer” is too broad. A constant observation would reveal still less.

The paper explicitly permits zeroing the protected vector while retaining a fixed client count. This appears in footnote 3 of v4 and footnote 4 of v1.

**Replacement for lines 25 to 29**

> `ddgMech` gives the modular sum after discarding the public sign. This is a postprocessing of the public sign and modular sum, so failure for this marginal observation suffices. `DDGPrivacyStatement` is the dimension-one consequence for positive \(n,m\), \(0<\beta<1\), and fixed-roster zero-out neighbors. The public theorem permits dimension one.

There are two further qualifications for the modeling table.

At \(c=\gamma=1\), \(d=1\) and \(\beta=0.01\), the paper gives \(D^2=4\). The unconditional rounding limit as \(\beta\downarrow0\) also gives 4.

Direct substitution of zero into the Lean definition gives \(5/4\), because real division and logarithms are totalized in Lean. I proved this in the scratch file. The counterexample avoids that boundary.

The table also omits the KL observation from Section 8.3.

**Replacement for line 81**

> The example uses \(\beta=0.01\), giving \(D^2=4\). This agrees with the paper's unconditional rounding limit as \(\beta\downarrow0\). The Lean privacy statement restricts \(\beta\) to the open interval \((0,1)\).

**Additional modeling-table entries**

> Discarding the public sign is postprocessing. The parity test is unchanged by sign reversal.

> KL divergence is a necessary test for the stated zCDP guarantee by taking Rényi order down to one. The Lean proof uses the fixed order \(101/100\).

### 3.4. Counterexample and numerical reconstruction

**Lines 31 to 56 and 376 to 623.**

The numerical calculations agree with the formal definitions.

For \(\beta=0.01\), \(c=\gamma=1\), and \(\sigma=1/25\),

| Quantity | Numerical value |
|---|---:|
| \(D^2\) | 4 |
| \(\tau\), ten clients | 87.794918645839 |
| v4 \(\rho\), ten clients | 212.794918645839 |
| Older \(\rho\), ten clients | 146.948729661460 |
| Second branch for \(\rho\), ten clients | 5367.13341956493 |
| v4 \(\rho\), nine clients | 216.964050397105 |
| Older \(\rho\), nine clients | 158.407679265943 |

These values satisfy the Lean bounds 215, 148 and 220.

For the nonzero input against zero, my independent modular convolution gives the following numerical values.

| Modulus | Sign observation | KL divergence | \(D_{1.01}/1.01\) |
|---|---|---:|---:|
| 2 | Averaged | 309.504267726446 | 306.439869036085 |
| 2 | Known | 309.504267726446 | 306.439869036085 |
| 4 | Averaged | 309.504267726446 | 306.439869036085 |
| 4 | Known | 310.197414907006 | 307.126153373273 |

The direction of KL matters. At modulus four, reversing the two sign-averaged distributions gives approximately 310.197414907006.

The docstring's truncated decimals are correct.

**Replacement for lines 46 to 48**

> Numerical modular convolution gives \(\rho\approx212.794919\) for v4 and \(\rho\approx146.948730\) for the older formula. The KL divergence from the nonzero input to zero is approximately 309.504268 at modulus two. At modulus four it is approximately 309.504268 after averaging over the sign and 310.197415 with the sign known. These are numerical evaluations without interval certification.

The elementary proof is sound.

\[
30e^{-625/2}
=5.7556670068\cdot10^{-135}
<
e^{-308}
=1.7270287756\cdot10^{-134}.
\]

An even modulus preserves the parity test. The order \(101/100\) witnesses failure in both directions for every \(\rho\leq300\).

For approximate DP, the same event gives a discrepancy at least

\[
1-e^{-308}-e^{-8}>0.99966
\]

at \(\varepsilon=300\). This exceeds \(99/100\).

`not_renyiLE_ddgMech` and `not_indist_approx_ddgMech` support the stated claims. The proof of `not_statement` instantiates positive parameters, a legitimate adjacency and modulus two. Its negation is substantive.

### 3.5. Literal deletion and the later propositions

**Lines 40 to 44, 66 to 71, 96 to 106 and 572 to 623.**

`not_renyiLE_ddgMech_deletion` proves one direction, from ten contributors to nine.

`not_zcdpLE_ddgMech_deletion` uses the maximum of the two v4 parameters. This suffices to disprove either proposed bound for the pair.

**Replacement for lines 40 to 41**

> For literal deletion of the protected client and its noise, the direction from ten contributors to nine violates even the larger of the two printed v4 parameters. The nine-client parameter is at most 220.

The displayed scale condition in Proposition 26 and Theorem 36 of v4 is indeed \(\sigma^2\geq\gamma/2>0\).

Scaling the input, clipping radius, grid size and noise scale by 400 gives

\[
c=\gamma=400,\qquad \sigma=16,\qquad
256\geq200,\qquad \sigma/\gamma=0.04.
\]

The normalized experiment remains unchanged.

The Lean theorem concerns `DDGPrivacyStatement` with that additional condition. Section 8.6 of the reference review separately treats the actual later mechanisms. This distinction is important.

**Replacement for lines 42 to 44 and table row 71**

> Scaling the input and \(c,\gamma,\sigma\) by 400 preserves the normalized experiment and satisfies the displayed condition \(\sigma^2\geq\gamma/2\). Lean proves failure of the dimension-one privacy predicate with that condition. The separate paper argument in Section 8.6 tests Proposition 26 in lattice units and Theorem 36 with a random sign and modular period \(4\gamma\).

The repair described in Section 8.8 is correctly identified as external mathematics. It applies to the v4 coefficients with fixed noise count and normalized scale at least \(1/2\).

The statement about literal deletion needs the direction and the varying modulus.

**Replacement for lines 98 to 103**

> Section 8.8 proves the v4 guarantee on paper for a fixed number of noise contributors, zero-out neighbors and \(\sigma/\gamma\geq1/2\). The displayed Lean predicate is its dimension-one specialization. The review did not establish the older first-branch coefficient throughout this range. Under literal deletion, the order-\(\alpha\) divergence from \(n\) noises to \(n-1\) noises is unbounded as the modulus grows when \(n\geq2\) and \(\alpha>n\).

### 3.6. Practical significance and prior art

**Lines 108 to 116.**

Footnote 13 of v4 explicitly reports rounding the normalized noise scale upward to an integer in all experiments. Consequently the experimental mechanism excludes the small scale in this example.

The current limits paragraph omits the requested practical qualification.

**Replacement for lines 112 to 113**

> The normalized scale \(1/25\) is very small. The printed v4 zCDP parameter is numerically about 213. These parameters are far from practical privacy settings. The example establishes no failure for normalized scales at least \(1/2\) or for the reported experiments.

The novelty statement should concern the specific failure. Section 8.10 does not establish the absence of every discussion of small noise.

**Replacement for lines 114 to 116**

> To our knowledge, the specific small-scale counterexample has not previously been reported in the sources examined. The earlier review checked the accessible paper versions, public distributed-DP documentation and accessible repository issues. The first-branch coefficient changed between arXiv v3 and v4. We did not find an explicit discussion identifying this counterexample.

## 4. I3. `DPLean/DiscreteGaussian/WorstDirectionTwo.lean`

### 4.1. Model and strict axis theorem

**Lines 8 to 29 and 1313 to 1437.**

The vector law is correct. `DPLean/DiscreteGaussian/Vector.lean`, lines 70 to 76, defines the independent product measure and translation by an integer vector.

The applicable shifts have integer squared norm at most four. The five nonzero types listed in the docstring exhaust the possibilities up to signs and permutations.

The main statements agree with Section 10.

| Theorem | Lines | Finding |
|---|---:|---|
| `exists_lt_dgMuShift_two_of_sq_le_three` | 1313 to 1348 | Gives a valid nonnegative parameter strictly below the axis value for every shift of squared norm at most three. |
| `dgWorst_two_exists_lt` | 1356 to 1377 | Excludes every feasible shift outside the two candidate classes. |
| `dgWorst_two_forall_iff` | 1386 to 1417 | Correct equivalence for positive dimension and nonnegative \(\mu\). |
| `dgWorst_isLeast_two_of_dim_le_three` | 1420 to 1428 | Correct least parameter for the entire ball in dimensions one through three. |
| `dgWorst_two_exists_lt_of_dim_le_three` | 1431 to 1437 | Strictly excludes every feasible shift other than the signed axes in those dimensions. |

The `IsLeast` set is

\[
\left\{\mu\geq0:
\forall D\in\mathbb Z^d,\ 
\sum_iD_i^2\leq4\Longrightarrow
\operatorname{SymIndist}(G_\mu,X,X+D)
\right\}.
\]

This is the intended universal guarantee over the whole sensitivity ball. It does not require an actual query to realize every shift.

The nonnegative restriction is appropriate. The positive dimension hypothesis ensures an axis exists.

The exact parameter of a signed axis follows from `symIndist_gdp_dgVecShift_single_iff`, `Vector.lean`, line 198. The strict exclusion theorem produces a genuine valid parameter below that exact value.

The four-entry condition in `dgWorst_two_forall_iff` is empty in dimensions below four. That is the intended mathematical reduction. The axis condition remains.

### 4.2. The predicate `IsWorstShiftTwo`

**Lines 1481 to 1485 and 1511 to 1537.**

This predicate states

\[
\forall\mu\geq0,\quad
\operatorname{Valid}(u,\mu)
\Longrightarrow
\forall D\text{ in the ball},\ \operatorname{Valid}(D,\mu).
\]

It omits the condition \(\sum_i u_i^2\leq4\).

I proved in scratch Lean that, for every \(\sigma>0\),

\[
\exists u:\operatorname{Fin}(1)\to\mathbb Z,\quad
\sum_i u_i^2>4\ \land\ \texttt{IsWorstShiftTwo}\ \sigma\ u.
\]

The witness is \(u=(3)\). The proof uses strict monotonicity of `dgMuShift`, `Shift.lean`, line 119, and the axis theorem for dimension one.

Thus the standalone predicate also recognizes shifts outside the feasible set.

There is no vacuity in the displayed theorem witnesses. Both have squared norm four. Every integer shift admits a finite valid parameter by `Vector.lean`, lines 111 to 124.

For a feasible candidate, the predicate is equivalent to equality between its set of valid nonnegative parameters and the set for the entire ball.

`dgWorst_two_axis_or_four` proves a disjunction. It allows a tie. It does not construct the exact GDP minimum or a finite maximizing threshold for the four-coordinate direction. Section 10.5 gives an additional paper argument for such attainment.

**Replacement for lines 23 to 25 and 1481 to 1482**

> For \(d\geq1\) and \(\mu\geq0\), validity on the entire ball is equivalent to \(\mu\geq\mu(2)\) and validity for every shift having exactly four nonzero entries, each of magnitude one. For a candidate \(u\) in the ball, `IsWorstShiftTwo` means that every nonnegative parameter valid for \(u\) is valid throughout the ball. When \(d\geq4\), one or both displayed candidates have this property.

### 4.3. Relation to the earlier file

**Lines 28 to 29.**

`DPLean/DiscreteGaussian/WorstDirection.lean`, lines 1579 to 1582, proves `dgWorst_isLeast_two` under \(1\leq\sigma\) and \(0<d\).

The earlier theorem gives the exact axis value for every positive dimension in that range.

The present file gives the unrestricted scale result in dimensions one through three. The new mathematical contribution identified by the reference review concerns dimensions two and three.

**Replacement for lines 28 to 29**

> The earlier `dgWorst_isLeast_two` proves axis optimality for every positive dimension when \(\sigma\geq1\). The present file proves it for every positive scale in dimensions one through three, including strict exclusion of all other feasible shifts.

### 4.4. Proof constants

**Lines 31 to 47.**

I checked the constants against the actual Lean argument.

| Claim | Finding |
|---|---|
| \(a\leq2.25\) | Equivalent to \(\sigma\geq4/9\). |
| \(g_0<0.683a\) | Proved at lines 434 to 458. |
| \((2\sqrt3-2)0.683<1\) | Numerically 0.999981403139086. |
| Split at \(a=2\) | Correct. The proof uses Poisson summation and a normal CDF bound below this endpoint. |
| \(g_0\leq1.2a\) for small noise | Used at lines 686 to 705. The resulting factor is approximately 0.9941125497. |
| Axis lower bound \(2.33a\) | Proved at lines 624 to 633. |
| Four ranges for the central triple test | Correct. The endpoints are 2.25, 2.8, 4.2 and 5.5, followed by the unbounded range. |
| Triple tests \(m\geq4\) | The bound \(2.31a\) is supported by lines 1156 to 1178 and 1246 to 1261. |

`VectorStrict.lean`, lines 766 to 771, supports the strict nonattainment of the composition bound for shifts with multiple changed coordinates.

The proof description agrees with the file. The numerical split in the earlier report was 2.3. The file proves its own estimates at 2.25. The change is legitimate.

### 4.5. Numerical grid and transition

**Lines 32 to 34 and 49 to 52.**

I recomputed the reported grid at 72 decimal digits of working precision. I evaluated normal quantiles through the upper-tail function to avoid cancellation at small scales.

The grid contains 271 points. The scalar inequality fails at precisely the 61 points from 0.05 through 0.35. It holds at every subsequent grid point.

For example,

\[
\begin{aligned}
\sigma=0.350:\quad&\mu(2)-\sqrt3\mu(1)
\approx-0.01991100948,\\
\sigma=0.355:\quad&\mu(2)-\sqrt3\mu(1)
\approx0.00573319737.
\end{aligned}
\]

My independent four-fold convolution and quantile-window calculations give the following numerical values.

| \(\sigma\) | Axis parameter | Four-coordinate parameter | Larger value |
|---:|---:|---:|---|
| 0.265 | 10.305319449856 | 10.346388177007 | Four coordinates |
| 0.27446220 | 9.892385264342 | 9.892385276089 | Four coordinates |
| 0.27446221 | 9.892384842485 | 9.892384811588 | Axis |
| 0.28 | 9.663241100996 | 9.639873759559 | Axis |

The numerical equality of the central expressions occurs at approximately

\[
\sigma=0.274462202754607.
\]

There is a minor numerical discrepancy in `reviews/codex_scan8_train_check.md`, line 2970. The axis value at 0.28 should round to **9.66324110**. I verified this independently with a 110-digit Jacobi theta calculation.

The result about the winning direction is unchanged.

The earlier `reviews/codex_scan6_decode_check.md`, lines 2373 to 2406, reports an interval certificate for a change of direction. It leaves uniqueness unproved.

The distinction between existence of a change and uniqueness is important. The present Lean file establishes neither crossing statement.

**Replacement for lines 49 to 52 and 1512**

> For \(d\geq4\), this file gives no general comparison of the two remaining candidates at small scales. Numerical calculations favor four unit entries at \(\sigma=0.265\) and the axis at \(\sigma=0.28\). An earlier interval calculation places a change of direction between 0.27446220 and 0.27446221. This crossing is outside the present formalization. Uniqueness has numerical support only.

### 4.6. Prior art

**Lines 54 to 57.**

[Canonne, Kamath and Steinke, Theorem 15](https://arxiv.org/html/2004.00010) give the exact multivariate privacy-loss representation. This supports the reduction to the scalar product.

[Chen, Pandey and Awan, Section 4](https://arxiv.org/html/2611.01218) identify direct GDP analysis of the discrete Gaussian mechanism as an open direction in their discussion.

The statement about the absence of an earlier all-scale axis result agrees with the reference report.

The higher-dimensional reduction is classified separately as following easily once the shorter shifts have been excluded.

**Replacement for lines 54 to 57**

> Canonne, Kamath and Steinke give the multivariate discrete Gaussian privacy-loss representation in Theorem 15. Chen, Pandey and Awan discuss direct GDP analysis of this mechanism in Section 4. We did not find an earlier statement of strict axis optimality at sensitivity two in dimensions two and three for every positive scale. After excluding the shorter shifts, the higher-dimensional reduction follows by enumerating the feasible integer vectors and applying signed permutation symmetry.

## 5. I4 and I5. `DPLean/DiscreteGaussian/SumOfNoise.lean`

### 5.1. The law of the sum

**Lines 7 to 12 and 60 to 225.**

`dgSumMass` is the intended convolution.

The initial distribution is the unit mass at zero. The recursion is

\[
p_{n+1}(k)=\sum_{j\in\mathbb Z}p_n(j)p_1(k-j).
\]

The following results establish the required probability properties.

| Theorem | Lines | Finding |
|---|---:|---|
| `dgSumMass_nonneg` | 82 to 85 | Nonnegative masses. |
| `hasSum_dgSumMass` | 153 to 157 | Total mass exactly one. |
| `isSymmLatticeLaw_dgSumMass` | 173 onward | Positive symmetric integer law for \(n\geq1\). |
| `map_sum_pi_dgMeasure` | 195 onward | Equality with the pushforward of the independent product law under summation. |
| `latCurv_dgSumMass_nonpos` | 291 onward | Log-concavity of the convolution. |

In particular, `map_sum_pi_dgMeasure` proves equality of measures for every natural \(n\), including zero.

The hypothesis \(a>0\) is present.

At lines 1691 to 1700, the second mapped function adds one after the sum. The equality to `latShift` is verified by `Measure.map_map` and definitional equality.

The mechanism therefore represents the stated independent sum and its unit shift.

One phrase needs clarification. The comparison distribution has variance **parameter** \(n\sigma^2\). Its actual variance need not equal the variance of the sum.

**Replacement for lines 10 to 12 and 25 to 26**

> We compare \(S\) with one centered discrete Gaussian \(Y\) of scale \(\sqrt n\,\sigma\), corresponding to the same nominal variance parameter \(n\sigma^2\). The exact unit-shift GDP parameter of \(Y\) is strictly too small for \(S\).

### 5.2. Strict separation and exact minima

**Lines 21 to 26, 696 to 715 and 975 to 1122.**

`dgMass_zero_lt_dgSumMass_zero` proves

\[
\Pr[Y=0]<\Pr[S=0]
\]

for every \(a>0\) and \(n\geq2\).

`exists_isLeast_gdp_dgSum` proves the existence of a natural number \(j_0\) satisfying

\[
\forall j\in\mathbb Z,\quad
\operatorname{latStep}(p,j)
\leq\operatorname{latStep}(p,j_0).
\]

It also proves that this value is the least real \(\mu\) giving symmetric GDP for the sum and its unit shift.

The use of a natural maximizing index is justified by reflection symmetry. The comparison quantifies over all integers.

The proof establishes that sufficiently distant cells are shorter than the central cell. It then maximizes over a finite nonempty initial segment. This is genuine attainment.

`gdp_dgSum_strict_separation` assumes the following two minima.

\[
\begin{aligned}
\mu_n&=\min\{\mu:\operatorname{SymIndist}(G_\mu,S,S+1)\},\\
\mu_Y&=\min\{\mu:\operatorname{SymIndist}(G_\mu,Y,Y+1)\}.
\end{aligned}
\]

It proves

\[
\mu_n\geq2\Phi^{-1}\left(\frac{1+\Pr[S=0]}2\right)>\mu_Y.
\]

The first hypothesis is discharged by `exists_isLeast_gdp_dgSum`.

The second follows from `DPLean/DiscreteGaussian/Centre.lean`, lines 220 to 224, through `symIndist_gdp_dgShift_one_iff`.

My scratch proof, `Audit.lean`, lines 68 to 81, combines these results into an unconditional existential theorem with both minima and their strict comparison.

The absence of explicit \(0\leq\mu\) in these sets creates no problem. The cell characterization at lines 975 to 990 implies a strictly positive lower bound.

`dgSum_not_gdp_of_envelope`, lines 1116 to 1122, additionally supplies the direct separation without either minimum hypothesis.

**Verdict.** The strict comparison is fully supported. The hypotheses introduce no hidden mathematical assumption.

### 5.3. Condition C

**Lines 14 to 17.**

The claim is mathematically correct.

`DPLean/Lattice/Criterion.lean`, lines 75 to 79, defines Condition C as monotonicity of the second logarithmic differences away from the center.

The precise earlier source is `reviews/codex_scan5_lattice_check.md`, Section 1.8, lines 289 to 310. Section 11.3 of the requested reference report also supplies the periodic modulation used in the argument.

For equal-scale summands, write

\[
p(k)=e^{-a^2k^2/(2n)}r(k).
\]

Shifting every summand by one proves \(r(k+n)=r(k)\).

`dgSumMass_one_lt`, lines 632 to 633, establishes \(r(1)<r(0)\) for \(n\geq2\).

Consequently,

\[
\Delta^2\log p(k)
=-\frac{a^2}{n}+\Delta^2\log r(k)
\]

is periodic and nonconstant. A periodic nondecreasing sequence must be constant. Thus Condition C fails.

The same argument establishes that the convolution is outside the entire family of discrete Gaussian laws, whose logarithmic curvature is constant.

The vague attribution to “an external review” is unsuitable for a public mathematical document. The claim can remain with the short argument.

**Replacement for lines 14 to 17**

> For \(n\geq2\), the multiplier \(r(k)=\Pr[S=k]e^{a^2k^2/(2n)}\) is periodic with period \(n\), by translating every summand by one. The strict inequality \(r(1)<r(0)\) makes the logarithmic curvature periodic and nonconstant. This excludes Condition C and shows that \(S\) is outside the discrete Gaussian family. The periodicity argument is informal. The Lean proof establishes log-concavity directly and uses the general threshold criterion for log-concave laws.

### 5.4. Fourier coefficient normalization

**Lines 33 to 36, 511 to 513 and 598 to 618.**

This is the clearest mathematical error in the four module docstrings.

Let \(M\) denote the bilateral Laplace transform of one summand. `dgSumMass_eq_integral` proves

\[
\int_0^1 M(s+2\pi it)^n e^{-2\pi ikt}\,dt
=\Pr[S=k]e^{sk}.
\]

For \(s=a^2k/n\), this equals

\[
r(k)e^{a^2k^2/(2n)}.
\]

The unnormalized Fourier coefficient is therefore different from \(r(k)\).

The Lean argument includes the required exponential factors. The problem is confined to the prose.

**Replacement for lines 33 to 36**

> Write \(\Pr[S=k]=r(k)e^{-a^2k^2/(2n)}\), and let \(M\) be the bilateral Laplace transform of one summand. For \(s=a^2k/n\), the \(k\)th Fourier coefficient of \(e^{-ns^2/(2a^2)}M(s+2\pi it)^n\) equals \(r(k)\). Poisson summation bounds the modulus of this normalized transform by \(M(2\pi it)^n\). Integration gives \(r(k)\leq r(0)\), with strict inequality at \(k=1\) for \(n\geq2\).

### 5.5. Attainment and the modulation estimate

**Lines 36 to 40, 791 to 794, 934 to 939 and 1012 to 1097.**

The claim about comparability of the two laws is correct when “up to a constant factor” means uniform two-sided bounds on the ratio.

The proof obtains

\[
K^{-1}\leq\frac{\Pr[S=k]}{\Pr[Y=k]}\leq K
\]

for a finite \(K\) independent of \(k\).

For the large-scale argument, the stronger bound is

\[
\left|\log\frac{\Pr[S=k]}{\Pr[Y=k]}\right|
\leq5(n-1)e^{-\pi^2\sigma^2}.
\]

The change in a positive-index cell is controlled by the logarithm of the ratio bound divided by \(\phi(0)\). This factor is important in the comparison with the scalar gap.

**Replacement for lines 36 to 40**

> The ratio of the two mass functions is uniformly bounded above and below by positive constants. Their corresponding normal quantile levels approach each other in the tails. This makes all sufficiently distant cells of \(S\) shorter than its central cell. For \(\sigma\geq\sqrt{1+\log n}\), the absolute log mass ratio is at most \(5(n-1)e^{-\pi^2\sigma^2}\). The resulting increase of a positive-index cell is at most \(5(n-1)e^{-\pi^2\sigma^2}/\phi(0)\), which is strictly below \(h^7/2000\) for \(h=1/(\sqrt n\,\sigma)\).

### 5.6. I5. Exact central cell

**Lines 27 to 31, 1416 to 1417 and 1556 to 1701.**

The statements match Section 12.

`dgStep_gap` proves the scalar strict gap for \(h>0\) and \(h^2\leq3/10\).

`modulation_lt_gap` proves that the proposed noise threshold implies the scalar scale condition and the required perturbation bound.

`latStep_dgSum_lt` quantifies over every integer \(j\ne0\). The proof covers negative indices by reflection.

`symIndist_gdp_dgSum_one_iff` proves both privacy directions with the exact threshold.

`isLeast_gdp_dgSum_one` minimizes the intended set of all real parameters giving symmetric GDP for the unit shift. Its witness is explicit. The set is nonempty.

`symIndist_gdp_sum_pi_iff` transfers the result to the actual sum of the independent product coordinates.

I independently evaluated the boundary \(\sigma=\sqrt{1+\log n}\).

| \(n\) | Numerical \(\sigma\) | Numerical \(h^2\) | Central gap against the largest of the next fifteen cells |
|---:|---:|---:|---:|
| 2 | 1.3012098910 | 0.2953080546 | \(1.6802889281\cdot10^{-5}\) |
| 3 | 1.4486587896 | 0.1588351193 | \(1.7878400326\cdot10^{-6}\) |
| 4 | 1.5447635292 | 0.1047649460 | \(4.0651244020\cdot10^{-7}\) |
| 8 | 1.7548337647 | 0.0405917756 | \(1.4296071896\cdot10^{-8}\) |

At the most restrictive endpoint \(n=2\), the numerical scalar gap certificate is approximately \(6.99735\cdot10^{-6}\). The perturbation bound is approximately \(6.92944\cdot10^{-7}\).

There is another minor rounding discrepancy in `reviews/codex_scan8_train_check.md`, line 3477. For \(n=4\), the gap rounds to \(4.065124402\cdot10^{-7}\). I independently confirmed it by integrating the fourth power of the normalized theta function.

The module docstring contains no corresponding inaccurate decimal.

### 5.7. Prior art and limits

**Lines 42 to 50.**

Theorem 11 and Corollary 12 of [arXiv 2102.06387v4](https://arxiv.org/html/2102.06387v4) establish convolution comparisons and uniform log mass-ratio bounds. Their hypotheses include discrete Gaussian scales at least \(1/2\).

[Canonne, Kamath and Steinke, Lemma 6](https://arxiv.org/html/2004.00010) give the translated Gaussian lattice-sum inequality.

The central mass comparison follows from classical lattice theta identities. The exact GDP separation uses an additional scalar GDP theorem. This supports the reference report's “partly known” verdict for I4.

The wording “The strict separation is partly known” could suggest that these papers establish part of the strict GDP inequality itself. Their direct results concern the probability laws.

For I5, `reviews/codex_scan5_lattice_check.md`, Section 3.3, lines 732 to 736 and 985 to 995, reports a computer-assisted proof for two and three equal-scale summands at every positive scale. The present result covers all \(n\geq2\) above a uniform sufficient threshold.

**Replacement for lines 42 to 44**

> These results concern a unit shift in one coordinate, with the same number of independent noise contributions on both inputs and no modular reduction. The condition \(\sigma\geq\sqrt{1+\log n}\) is sufficient. Its necessity is open in this work. At smaller scales the general results still establish the strict central lower bound and attainment at some finite threshold.

**Replacement for lines 46 to 50**

> The distributional comparison is partly known. Kairouz, Liu and Steinke bound the log mass ratio for discrete Gaussian convolutions at scales at least \(1/2\) in Theorem 11 and Corollary 12. Canonne, Kamath and Steinke give related translated theta-sum estimates. Classical lattice theta identities yield the strict central mass comparison. We did not find an earlier public statement of the full strict comparison of exact unit-shift GDP parameters. An earlier computer-assisted analysis established central-cell optimality for two and three equal-scale summands. To our knowledge, the uniform result for every \(n\geq2\) and \(\sigma\geq\sqrt{1+\log n}\) has no earlier published statement in the sources examined.

## 6. Numerical and publication-status inventory

The following distinctions apply to the four module docstrings.

| Location | Status |
|---|---|
| `BinomialPrintedBound.lean` 23 to 34 | The stated inequalities and witnesses are Lean results. |
| `BinomialPrintedBound.lean` 42 to 43 | The intermediate constants 0.968 and 140.625 follow from the formal tail calculation. |
| `BinomialPrintedBound.lean` 53, 55 to 58 | External numerical examples. Already identified as computations in the report. |
| `BinomialPrintedBound.lean` 96 | Published experimental labels. Correctly attributed. |
| `BinomialPrintedBound.lean` 100 | 62.08 and 62.11 are numerical approximations. Add an explicit numerical label. |
| `DistributedPrinted.lean` 31 to 44 | Formal counterexample parameters and certified inequalities. The application to the two later published statements is an external argument. |
| `DistributedPrinted.lean` 46 to 48 | Numerical decimal estimates. Already labeled. Specify the KL direction. |
| `DistributedPrinted.lean` 50 to 56 | Formal probability and Rényi bounds. |
| `DistributedPrinted.lean` 81 | Equality with the \(\beta=0\) norm bound requires the paper's limiting interpretation. |
| `WorstDirectionTwo.lean` 32 to 34 | Numerical grid. Already labeled. Reproduced independently. |
| `WorstDirectionTwo.lean` 36 to 47 | Formal proof constants and exact arithmetic consequences. |
| `WorstDirectionTwo.lean` 50 to 52 | Numerical comparisons and approximate crossing location. The earlier interval certificate deserves separate attribution. |
| `SumOfNoise.lean` 21 to 31, 38 to 44 | Formal inequalities and sufficient constants. |
| `SumOfNoise.lean` 15 | Condition C failure is external mathematics. The earlier proof is identifiable and the short argument is available. |

The two numerical corrections to the reference report are confined to its displayed approximations at lines 2970 and 3477. Neither changes a theorem statement, a strict comparison or a counterexample verdict.