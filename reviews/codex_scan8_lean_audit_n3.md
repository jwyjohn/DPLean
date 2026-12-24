# codex review (lean audit n3: the necessary noise scale of the Gaussian mechanism), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review; they differ from the line numbers in this repository. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Finding |
|---|---|---|
| A1. Printed Theorem 4 | OK | I read both arXiv HTML versions. The theorem number, parameter range and conclusion agree. |
| A1. `PrintedNecessaryScale` | OK | A faithful restriction of the printed proposition. Its negation establishes a genuine counterexample. |
| A1. Exact range and counterexamples | OK | The quantifiers, strict inequalities and equality cases are correct. |
| A1. Mills bound and large budgets | OK | Both mathematical results are correct. |
| A1. Crossing and counterexample set | OK | The uniqueness argument and certified bounds are correct. |
| A2. Lean axioms | OK | All 37 public N3 theorems depend only on the three standard axioms. |
| A3. Numerical values | OK | All eight approximations are correctly rounded and labelled. |
| A4. Appendix diagnosis | OK | Both versions contain the disputed exponential factor. The proposed cancellation is correct. |
| A5. Results that remain valid | OK | Theorem 1, Theorem 8 and the threshold in Algorithm 1 are correctly identified. |
| A6. Zhao et al. | OK | Remark 4 and Appendix D give the relevant condition. Appendix D also covers equality explicitly. |
| A6. Vinterbo | PROBLEM | Remark 3 establishes a stronger bound under a separate sufficient condition. Its scope needs qualification. |
| A6. Lemma B.3 | OK | The cited proof performs the exponential cancellation correctly. |
| A6. Prior art | OK | **PARTLY KNOWN.** We did not find an earlier explicit report of counterexamples to the printed range. |
| A7. Module prose | PROBLEM | Several sentences omit hypotheses or conflate a sensitivity bound with the actual sensitivity. |
| B. Count normalization | OK | Both four-token instances satisfy the paper's normalization and scoring equations. |
| B. Replacement adjacency | OK | The specified replacement preserves all four contextual scores. |
| B. Three-token impossibility | OK | The theorem correctly excludes the supplied frequencies for an entire vocabulary with a nonempty task. |
| B. Lean axioms | OK | All five requested declarations depend only on the three standard axioms. |
| B. New prose | PROBLEM | Some sentences conflate contextual and fused scores. One sentence confuses the budget function with the budget at the changed position. |
| C. Mathematical statements | OK | All six main conclusions have the correct inequality directions and numerical bounds. |
| C. Numerical table | OK | All 12 numerical cells are correctly rounded. |
| C. Explanations and prior art | PROBLEM | The explanation of existence, the Vinterbo citation and several statements about scope need correction. |
| C. Claims about practice | PROBLEM | The universal claim about practical values of δ exceeds the evidence. |

## A. `DPLean/Noise/GaussianNecessaryScale.lean`

### A1. The source and the formal model

**Lines 6 to 29 and 752 to 768.**

I read the abstract pages and HTML texts of both versions.

* [arXiv 1805.06530v1, abstract](https://arxiv.org/abs/1805.06530v1), submitted 16 May 2018.
* [arXiv 1805.06530v2, abstract](https://arxiv.org/abs/1805.06530v2), submitted 7 June 2018.
* [Version 1, full HTML](https://arxiv.org/html/1805.06530v1).
* [Version 2, full HTML](https://arxiv.org/html/1805.06530v2).

Both versions contain the same Theorem 4 in Section 2.3.

The printed hypotheses are

\[
\varepsilon>0,\qquad
0<\delta<
\frac12-\frac{e^{-3\varepsilon}}{\sqrt{4\pi\varepsilon}}.
\]

The conclusion for an \((\varepsilon,\delta)\)-DP Gaussian mechanism is

\[
\sigma\geq\frac{\Delta}{\sqrt{2\varepsilon}}.
\]

The source comparison is independent of the earlier audit.

| Feature | Paper | Lean | Assessment |
|---|---|---|---|
| Query | \(f:X\to\mathbb R^d\) | `EuclideanSpace ℝ (Fin d)` | Exact match |
| Adjacency | Symmetric neighbour relation | Symmetric in `PrintedNecessaryScale` | Exact match |
| Sensitivity | Supremum over neighbouring pairs | Positive attained supremum in `PrintedNecessaryScale` | Valid special case |
| Privacy | Event inequality for every neighbouring pair | `DP` with `Curve.approx` | Exact match under symmetry |
| ε | Strictly positive | Strictly positive | Exact match |
| δ | Strictly positive and strictly below the printed endpoint | Same | Exact match |
| σ | No explicit strict positivity condition in Theorem 4 | Strictly positive | Valid special case |
| Δ | Global sensitivity, with no explicit positivity restriction | Strictly positive | Valid special case |

The paper defines global sensitivity as

\[
\Delta=\sup_{x\simeq x'}\|f(x)-f(x')\|_2.
\]

It does not require attainment. It explicitly requires symmetric adjacency in its definition of DP. Both definitions appear in Section 2 of [v1](https://arxiv.org/html/1805.06530v1) and [v2](https://arxiv.org/html/1805.06530v2).

Theorem 4 explicitly excludes \(\delta=0\). It does not separately discuss \(\sigma=0\). Under the degenerate Gaussian interpretation, zero noise cannot satisfy its premises for positive sensitivity and \(\delta<1\).

I also checked the underlying library definitions.

* `DPLean/Core/Indist.lean`, lines 77 to 79, 106 to 107 and 162 to 173.
* `DPLean/Core/Noise.lean`, lines 49 to 51.
* `DPLean/Core/GaussianMulti.lean`, line 26.
* `DPLean/Core/Sensitivity.lean`, lines 31 onward.

`Indist c P Q` bounds the event probability under \(Q\) by the curve applied to the probability under \(P\). Symmetry supplies both ordered directions. The direction convention therefore creates no discrepancy.

`PrintedNecessaryScale` restricts the universal claim to a class of instances covered by the paper. Each counterexample to this restricted claim is a counterexample to the printed claim.

The proof at lines 762 to 768 uses dimension one, the identity query, symmetric distance-one adjacency and an explicitly attained sensitivity of one. It satisfies all the relevant hypotheses.

**Verdict OK.**

### A2. Main statements and vacuity

Write

\[
P(\varepsilon)=
\frac12-\frac{e^{-3\varepsilon}}{\sqrt{4\pi\varepsilon}},
\qquad
T(\varepsilon)=
\frac12-e^\varepsilon\Phi(-\sqrt{2\varepsilon}).
\]

| Declaration | Lines | Finding |
|---|---|---|
| `calibProfile_strictAntiOn` | 123 to 148 | Strict decrease in positive \(z\) for fixed positive ε. This gives strict decrease in positive σ at fixed positive Δ. |
| `calibProfile_sqrt` | 158 to 168 | Correct evaluation at \(z=\sqrt{\varepsilon/2}\). |
| `necThreshold_pos` | 171 to 173 | Correct for every positive ε. |
| `necThreshold_lt_half` | 176 to 178 | Correct. The Lean statement is stronger than the positive-budget claim. |
| `gaussScaleMech_dp` | 198 to 203 | A sensitivity upper bound suffices for the DP guarantee. |
| `gaussScaleMech_dp_iff` | 207 to 211 | Exact profile under attained positive sensitivity. |
| `exists_small_scale_dp` | 228 to 239 | Constructs a positive scale strictly below the proposed bound whenever \(T(\varepsilon)<\delta\). |
| `necessary_scale_iff` | 244 to 259 | Correct quantified equivalence, including equality. |
| `necessary_scale_iff_of_isLUB` | 263 to 283 | Correct extension to a supremum without attainment. |
| `mills_lt_necThreshold` | 327 to 337 | Strict comparison of the Mills endpoint with \(T\). |
| `necThreshold_strictMonoOn` | 340 to 363 | Correct strict increase on positive budgets. |
| `existsUnique_printed_eq_nec` | 465 to 478 | Exactly one positive crossing. |
| `necCrossing_bounds` | 515 to 518 | Correct certified enclosure. |
| `necThreshold_crossing_bounds` | 521 to 525 | Correct certified enclosure of the common value. |
| `necessary_scale_of_mills` | 595 to 598 | Correct sufficient range, including both endpoints. |
| `necessary_scale_of_large` | 602 to 608 | Correct explicit budget threshold. |
| `necessary_scale_eventually` | 612 to 616 | Correct uniform eventual statement. |
| `printed_range_iff` | 620 to 631 | Correct equivalence for the entire printed interval at fixed ε. |
| `printed_of_small_delta` | 634 to 637 | Correct with the additional printed-range hypothesis. |
| `printed_counterexample_delta_iff` | 642 to 654 | Correct existential characterization with both endpoints excluded. |
| `necThreshold_one_lt` | 680 to 696 | Correct strict comparison with \(2/5\). |
| `calibProfile_two_thirds` | 699 to 724 | Correct exact expression and strict upper bound. |
| `printed_fails_instance` | 734 to 741 | Correct guarantee for every query with sensitivity bounded by one. |
| `printed_fails_real` | 745 to 750 | Complete concrete counterexample on \(\mathbb R\). |
| `not_printedNecessaryScale` | 762 to 768 | Complete negation of the restricted universal proposition. |

The important quantifier in lines 246 to 247 is

\[
\left[
\forall \sigma>0,\quad
\operatorname{DP}(\sigma)\Longrightarrow
\sigma\geq\frac{\Delta}{\sqrt{2\varepsilon}}
\right]
\iff \delta\leq T(\varepsilon).
\]

For \(\delta>T(\varepsilon)\), some smaller private scale exists. Larger private scales may also exist.

The proof of the supremum version is particularly useful. Lines 274 to 283 apply the attained result separately to each neighbouring pair with positive distance. They then use the least-upper-bound property. This handles genuinely unattained sensitivities.

I checked three boundary cases independently in Lean.

1. For the identity query with distance-one adjacency, no finite positive scale gives \((\varepsilon,0)\)-DP when \(\varepsilon>0\).
2. At \(\delta=T(\varepsilon)\), the scale \(1/\sqrt{2\varepsilon}\) gives DP for that query.
3. For the identity query with adjacency \(\operatorname{dist}(a,b)<1\), the sensitivity supremum is one and is unattained. `necessary_scale_iff_of_isLUB` applies successfully.

The scratch proofs are in `scratch/night8/codex_l8_n3/Boundaries.lean`, lines 6 to 37.

There are legitimate vacuous boundary cases.

* At \(\delta=0\), the universal implication in the exact-range theorem holds vacuously for positive sensitivity.
* When \(P(\varepsilon)\leq0\), the printed interval contains no positive δ. The universal statement in `printed_range_iff` then holds vacuously.
* For \(0<\varepsilon<1/\pi\), the Mills endpoint is negative. The hypotheses of `necessary_scale_of_mills` cannot hold.
* At \(\varepsilon=1/\pi\), the Mills range permits only \(\delta=0\).

These cases do not undermine the equivalences. Neither concrete counterexample relies on vacuity.

For \(\delta\geq1/2\), the docstring correctly states that both sides of the exact equivalence are false.

### A3. Axiom checks

Both source files passed individual Lean checks with `-DautoImplicit=false -DrelaxedAutoImplicit=false`.

I ran `#print axioms` on all **37 public theorems** in `GaussianNecessaryScale.lean`. This includes every theorem named in its module docstring.

Every result was exactly

```text
[propext, Classical.choice, Quot.sound]
```

I also checked `gaussScaleMech`, `calibProfile`, `necThreshold`, `printedEndpoint`, `necCrossing` and `PrintedNecessaryScale`. They returned the same list.

There was no `sorryAx` or additional axiom.

The commands are recorded in `scratch/night8/codex_l8_n3/Audit.lean`.

### A4. Independent numerical verification

**Lines 50 to 57 and 64.**

I recomputed the values using the complementary error function. I independently solved the crossing equation in both ε and \(t=\sqrt{2\varepsilon}\).

| Quantity | Recomputed approximation | Docstring | Verdict |
|---|---:|---:|---|
| \(P(1)\) | 0.485955327315736 | 0.485955 | OK |
| \(T(1)\) | 0.286208211922096 | 0.286208 | OK |
| Mills endpoint at 1 | 0.217905208226122 | 0.217905 | OK |
| Profile at \(\sigma=2/3\) | 0.320391914210385 | 0.320392 | OK |
| \(1/\sqrt 2\) | 0.707106781186548 | 0.707107 | OK |
| \(\varepsilon_*\) | 0.216282108700068 | 0.216282109 | OK |
| \(T(\varepsilon_*)\) | 0.182974357515389 | 0.182974358 | OK |
| Zero of \(P\) | 0.138587386349556 | 0.138587 | OK |

The exact instance profile is

\[
\Phi(1/12)-e\Phi(-17/12).
\]

The arithmetic gives

\[
0.320391914210385
<
0.4
<
0.485955327315736.
\]

The scale comparison is

\[
\frac23<\frac1{\sqrt2}.
\]

The printed interval becomes nonempty precisely above the positive solution of

\[
\pi\varepsilon e^{6\varepsilon}=1.
\]

It is empty at the solution itself.

I also recomputed the auxiliary crossing values.

| Quantity | Numerical value |
|---|---:|
| \(\sqrt{2\varepsilon_*}\) | 0.657696143671327 |
| \(X(0.6576)\) | 0.999721913536745 |
| \(X(0.6577)\) | 1.000011155858573 |

The comparisons \(X(0.6576)<1<X(0.6577)\) are certified by the private lemmas at lines 406 to 430.

The following enclosures are Lean theorems.

\[
0.2162<\varepsilon_*<0.2163,
\]

\[
0.18295<T(\varepsilon_*)<0.18298.
\]

The eight longer approximations are numerical calculations. Lines 55 to 57 label them correctly.

**Unlabelled numerical claims requiring correction: none.**

### A5. The origin of the printed factor

**Lines 66 to 69 and 327 to 337. Verdict OK.**

I checked the proof of Theorem 4 in Appendix A.1 of [v1](https://arxiv.org/html/1805.06530v1) and [v2](https://arxiv.org/html/1805.06530v2).

Both versions define the Mills ratio using

\[
r(t)=\sqrt{2\pi}e^{t^2/2}\Phi^c(t).
\]

Consequently,

\[
e^\varepsilon\Phi(-\sqrt{2\varepsilon})
=
\frac{e^\varepsilon e^{-\varepsilon}}{\sqrt{2\pi}}
r(\sqrt{2\varepsilon})
=
\frac{r(\sqrt{2\varepsilon})}{\sqrt{2\pi}}.
\]

The standard bound \(r(t)<1/t\) yields

\[
e^\varepsilon\Phi(-\sqrt{2\varepsilon})
<
\frac1{\sqrt{4\pi\varepsilon}}.
\]

Both appendix proofs introduce \(e^{-3\varepsilon}\) in the equality expressing the tail through the Mills ratio.

The diagnosis is correct. The docstring identifies it as a reading of the appendix. The reason the authors introduced that factor remains unknown.

### A6. What stays valid

**Lines 71 to 79.**

| Item | Verdict | Verification |
|---|---|---|
| Theorem 1 | OK | The classical calibration for \(0<\varepsilon,\delta<1\). |
| Theorem 8 | OK | The exact Gaussian criterion, stated for \(\varepsilon\geq0\) and \(\delta\in[0,1]\). |
| Algorithm 1 | OK | Its branch threshold is precisely \(T(\varepsilon)\). |
| Large-budget conclusion | OK | For fixed positive sensitivity and fixed \(0\leq\delta<1/2\), a scale proportional to \(1/\varepsilon\) eventually fails. |
| Small δ | OK | The conclusion holds for every admitted positive \(\delta\leq0.18295\). |
| Small ε | OK | The conclusion holds throughout the printed interval for \(0<\varepsilon\leq0.2162\). |

Theorem 8 follows from Theorem 5, Lemma 7 and the Gaussian tail formulas in equations (4) and (5). Its derivation does not invoke Theorem 4. The classical guarantee likewise survives the correction. See [v1, Sections 2 and 3](https://arxiv.org/html/1805.06530v1) and [v2, Sections 2 and 3](https://arxiv.org/html/1805.06530v2).

Algorithm 1 uses

\[
\delta_0=\Phi(0)-e^\varepsilon\Phi(-\sqrt{2\varepsilon}).
\]

Its first branch uses \(\delta\geq\delta_0\).

There is a relevant boundary detail in the appendix proof of Theorem 9. Both versions say that this branch can achieve \(\alpha<1\) at every \(\delta\geq\delta_0\). At equality, the minimum is exactly \(\alpha=1\). The pseudocode handles equality correctly.

Theorem 9 also has different stated δ domains across the versions. Version 1 uses \([0,1]\). Version 2 uses \((0,1)\). The current docstring's specific claim about Algorithm 1 is sound.

### A7. Earlier work and novelty

**Lines 88 to 97. Verdict PARTLY KNOWN.**

#### Zhao et al., arXiv 1911.12060

**Lines 93 to 94. Attribution and reference numbers OK.**

The [abstract page](https://arxiv.org/abs/1911.12060) lists Jun Zhao as the first author.

I checked Theorem 2, Remark 4 and Appendix D in the [HTML text](https://arxiv.org/html/1911.12060).

Remark 4 gives

\[
a>0
\iff
2\delta<1-e^\varepsilon\operatorname{erfc}(\sqrt\varepsilon).
\]

Appendix D explicitly distinguishes \(a>0\), \(a=0\) and \(a<0\).

Since

\[
\operatorname{erfc}(\sqrt\varepsilon)
=2\Phi(-\sqrt{2\varepsilon}),
\]

their three cases correspond respectively to

\[
\delta<T(\varepsilon),\qquad
\delta=T(\varepsilon),\qquad
\delta>T(\varepsilon).
\]

Theorem 2(i) gives the optimal scale as

\[
\sigma_{\mathrm{opt}}
=
\frac{\Delta}{\varepsilon\sqrt2}
\left(a+\sqrt{a^2+\varepsilon}\right).
\]

This expression is strictly increasing in \(a\). At \(a=0\), it equals \(\Delta/\sqrt{2\varepsilon}\).

Their results therefore already imply the exact closed threshold for ordinary positive privacy parameters. Their \(\varepsilon_*\) in Appendix D depends on δ. It denotes a different crossing from `necCrossing`.

This is the closest independent source.

#### Vinterbo, arXiv 2012.10523

**Line 95. Verdict PROBLEM.**

The [abstract page](https://arxiv.org/abs/2012.10523) confirms the attribution to Staal A. Vinterbo.

[Remark 3](https://arxiv.org/html/2012.10523) studies the two-sided sufficient condition

\[
\Pr\left(
|Z|>
\frac{\sigma\varepsilon}{\Delta}
-\frac{\Delta}{2\sigma}
\right)\leq\delta.
\]

This is equation (7).

For scales satisfying that condition, the remark derives

\[
\sigma\geq
\frac{\Delta}{2\varepsilon}
\left[
\Phi^{-1}(1-\delta/2)
+
\sqrt{\Phi^{-1}(1-\delta/2)^2+2\varepsilon}
\right]
>
\frac{\Delta}{\sqrt{2\varepsilon}}.
\]

The author describes this as a sharpening of Theorem 4. The derivation concerns scales satisfying equation (7). General Gaussian DP does not imply that condition.

The current docstring omits this restriction.

**Replacement for line 95**

> Vinterbo, arXiv 2012.10523, Remark 3, derives a stronger lower bound for scales satisfying the two-sided sufficient condition in equation (7). The remark describes this as a sharpening of Theorem 4 and does not restate its printed δ range.

#### Liu, Selvi and Wiesemann, arXiv 2605.28078

**Line 96. Verdict OK.**

The [abstract page](https://arxiv.org/abs/2605.28078) confirms the paper and its authors.

I checked [Lemma B.3 and its proof](https://arxiv.org/html/2605.28078v1).

The lemma gives an asymptotic expansion for fixed \(0<\delta<1/2\). Its proof bounds

\[
e^\varepsilon\Phi(-\sqrt{a^2+2\varepsilon})
\leq
\frac{e^{-a^2/2}}{\sqrt{2\pi}\sqrt{a^2+2\varepsilon}}
\leq
\frac1{2\sqrt{\pi\varepsilon}}.
\]

The exponential cancellation is explicit. At \(a=0\), this gives the relevant Mills endpoint.

The citation is accurate.

#### Search for an earlier explicit correction

I searched for errata, corrections, counterexamples, the printed exponential factor, the numerical crossing, later versions, citing papers and public issue discussions.

The [current arXiv submission history](https://arxiv.org/abs/1805.06530) lists only versions 1 and 2.

I also examined the relevant passages of nine additional citing papers in HTML. One explicitly invokes Theorem 4 in its discussion of larger privacy budgets. It gives no correction of the printed parameter range. See [arXiv 2408.00920](https://arxiv.org/html/2408.00920).

The public issue search was incomplete. Direct GitHub issue-search pages were inaccessible. Indexed public searches did not reveal an explicit correction.

I did not open the proceedings PDF or supplement.

**Verdict PARTLY KNOWN.** The exact threshold appears in Algorithm 1 of the original paper. Zhao et al. give the closest independent characterization. The correct Mills cancellation also appears in later work.

We did not find a source explicitly reporting that the printed range of Theorem 4 admits counterexamples. We did not find the same unique-crossing enclosure or the same exact characterization of counterexample δ values.

This search does not establish priority.

### A8. Exact prose replacements

#### Lines 14 to 16

The current wording has the correct tone. The version restriction is supplied separately at lines 6 to 7. The following wording combines the relevant qualifications.

> In arXiv 1805.06530, versions 1 and 2, the inequality as printed in Theorem 4 fails for these parameters. Take Δ = 1, ε = 1, δ = 2/5 and σ = 2/3. This is a small correction of the parameter range. The classical guarantee in Theorem 1, the exact criterion in Theorem 8 and the threshold used by Algorithm 1 remain valid.

#### Line 24

The paper explicitly requires symmetry.

> The paper assumes a symmetric neighbour relation. The general Lean results permit arbitrary relations. `PrintedNecessaryScale` requires symmetry.

#### Lines 28 to 29

Several modelling choices exactly match the paper. The restrictions concerning attainment and positivity make the universal proposition easier to satisfy.

> `PrintedNecessaryScale` restricts the printed claim to positive attained sensitivities and positive noise scales. A counterexample within this class also refutes the printed universal claim. The correspondence between the definitions and the paper is a mathematical interpretation.

#### Lines 31 to 32 and 107

An arbitrary sensitivity upper bound does not identify the exact profile. A constant query satisfies a sensitivity bound of one and has profile zero.

> For positive ε and σ and actual global sensitivity Δ > 0, the exact Gaussian profile is `calibProfile (ε * σ / Δ) ε`. With a sensitivity upper bound alone, the same expression gives an upper bound on the profile. `gaussScaleMech_dp_iff` proves exactness when the sensitivity is attained.

#### Lines 42 to 44 and 227

The DP guarantee in `printed_fails_instance` applies to every query with sensitivity bounded by one. A violation using \(\Delta=1\) requires actual sensitivity one.

> `printed_fails_instance` proves the DP guarantee for every query with sensitivity bounded by one. For queries whose actual sensitivity is one, these parameters violate the printed lower bound. `printed_fails_real` supplies an explicit attained example. `not_printedNecessaryScale` proves the negation of the quantified proposition.

Replacement for line 227:

> For every δ above the threshold computed from a positive sensitivity bound Δ, there exists a private scale below Δ/√(2ε). When Δ is the actual global sensitivity, this violates the proposed lower bound.

#### Lines 45 to 46 and 594

Replacing the exponential factor changes the endpoint. The Lean theorem also changes the strict interval into a closed interval.

> Replacing \(e^{-3\varepsilon}\) by 1 in the printed endpoint gives the Mills endpoint. For positive attained sensitivity, `necessary_scale_of_mills` proves the lower bound whenever \(0\leq\delta\leq1/2-1/\sqrt{4\pi\varepsilon}\). The upper endpoint lies strictly below the exact threshold.

#### Lines 47 to 48

The asymptotic conclusion requires fixed positive sensitivity. The named mechanism theorem assumes attainment.

> For fixed attained sensitivity Δ > 0 and fixed 0 ≤ δ < 1/2, `necessary_scale_of_large` proves the lower bound whenever ε ≥ 1/(4π(1/2 − δ)²). Consequently, for each fixed C > 0, the scale C/ε eventually fails to provide the required privacy guarantee.

#### Lines 51 to 53

The final sentence omits the printed-range hypothesis.

> `printed_of_small_delta` proves the lower bound for every positive δ satisfying both δ ≤ 0.18295 and δ < `printedEndpoint ε`, under the attained-sensitivity hypotheses.

For example, \(\varepsilon=0.2,\delta=0.18\) satisfies the numerical small-δ condition alone. It lies above both \(P(0.2)\) and \(T(0.2)\).

#### Lines 61 to 64

Continuity supplies the existence of a smaller private scale above the threshold.

> The profile is continuous and strictly decreasing in positive σ. At σ = Δ/√(2ε), it equals `necThreshold ε`. If δ exceeds this value, continuity gives a strictly smaller positive scale whose profile is still below δ. Strict decrease proves necessity at and below the threshold.

#### Lines 73 and 75 to 79

The distinction between source verification and Lean verification needs greater precision.

> The identification of the paper's theorem numbers, proof dependencies and algorithmic branch comes from reading the paper. The Lean declarations cited below prove the corresponding mathematical bounds.

> For positive attained sensitivity, the printed conclusion holds for every admitted δ ≤ 0.18295. It also holds throughout the printed interval whenever 0 < ε ≤ 0.2162.

#### Line 83

The numerical lower bound is certified. The unrestricted claim about practical parameters is empirical.

> Every counterexample in the characterized set has δ > 0.18295. This exceeds the small δ values discussed in Appendix D of arXiv 1911.12060.

#### Lines 93 to 94

The existing citation is correct. The equality case deserves explicit attribution.

> Zhao et al., arXiv 1911.12060, Theorem 2(i), Remark 4 and Appendix D, characterize the optimal scale through a parameter \(a\). Appendix D gives all three cases \(a>0\), \(a=0\) and \(a<0\). Together these imply the exact threshold \(\delta\leq1/2-e^\varepsilon\Phi(-\sqrt{2\varepsilon})\). This is the closest independent source.

Line 95 requires the replacement given in A7.

## B. `DPLean/Noise/TokenDependentNoise.lean`

### B1. Paper correspondence

I checked the relevant equations, implementation parameters and privacy definitions in [arXiv 2509.12958v1](https://arxiv.org/html/2509.12958v1) and [arXiv 2509.12958v2](https://arxiv.org/html/2509.12958v2).

| Quantity | Paper | Lean | Verdict |
|---|---|---|---|
| Normalized frequency | Task count divided by the largest count in that task | `peclTaskFreq`, lines 873 to 875 | OK |
| Support | Number of tasks with normalized frequency at least τ | `peclContext`, lines 615 to 616 | OK |
| Contextual score | Mean normalized frequency multiplied by \(\log(N/(1+d))\) | `peclContext` | OK |
| Predictive surprise | \(-\log p(t\mid\text{prefix})\) | `peclTokenScore`, lines 626 to 627 | OK |
| Experimental weight | \(\alpha=0.5\) | Weight \(1/2\) | OK |
| Budget endpoints | 1 and 10 | `peclTokenBudget`, lines 630 to 631 | OK |
| Support threshold | \(0.2\) is an allowed example | \(1/5\) | OK |
| Noise calibration δ | \(10^{-6}\) | Both count instances | OK |

Version 1 gives the normalization in its contextual sensitivity appendix. Version 2 gives it in equations (4) and (5). Both use equation (3) for the contextual score.

The threshold \(0.2\) is permitted. The experimental weight \(0.5\) is explicitly specified.

### B2. `peclTaskFreq` and `peclExampleFreq_not_realizable`

**Lines 867 to 895. Verdict OK.**

The definition computes

\[
q_n(t)=\frac{c_n(t)}{\max_u c_n(u)}.
\]

For a nonempty task, at least one count is positive. The finite maximum is attained. The corresponding normalized frequency equals one.

`exists_peclTaskFreq_eq_one`, lines 878 to 885, proves precisely this fact.

`peclExampleFreq_not_realizable` assumes that some task contains a positive count. It excludes the possibility that every token has frequency vector

\[
(0.3,0.3,0.3,0.3,0.3,0).
\]

The conclusion is correct for an entire finite vocabulary.

Additional vocabulary tokens could provide the missing maxima. Consequently, three distinguished tokens within a larger vocabulary could share the supplied vector.

For an empty task, Lean's division convention produces zero. The paper's normalization requires a positive denominator. Every task in the two count instances has maximum count 100, so this domain issue does not affect them.

### B3. `peclContext_count` and adjacency

**Lines 897 to 950. Verdict OK.**

The counts are

| Task | Original | After replacement |
|---|---|---|
| 1 | (30, 30, 100, 0) | (29, 31, 100, 0) |
| 2 through 5 | (30, 30, 100, 0) | (30, 30, 100, 0) |
| 6 | (0, 0, 0, 100) | (0, 0, 0, 100) |

The maximum remains 100 in every task. The support threshold corresponds to a count of 20.

| Token | Original support | New support | Both contextual scores |
|---|---:|---:|---:|
| 0 | 5 | 5 | 0 |
| 1 | 5 | 5 | 0 |
| 2 | 5 | 5 | 0 |
| 3 | 1 | 1 | \(\log(3)/6\) |

For the first three tokens,

\[
\log\frac6{1+5}=0.
\]

For the last token, the sum of normalized frequencies is one. Hence

\[
S_2(3)=\frac{\log3}{6}
\approx0.183102048111352.
\]

The altered normalized frequencies of tokens 0 and 1 do not change their contextual scores.

This is the correct contextual invariance fact for the stated substitution.

The adjacency is realizable at a common prefix. Take a first-task prefix containing 29 occurrences of token 0, 30 occurrences of token 1 and 100 occurrences of token 2. Append token 0 in one sequence and token 1 in the other. The sequences have length 160 and differ at exactly one position.

Version 1 explicitly considers a replacement in equation (6). Version 2 uses one-entry adjacency in Definition 1 and compares two token embeddings in Lemma 1.

I independently proved in Lean that the count tables differ by exactly the specified unit substitution. I also proved that `peclContext_count` implies equality of the whole budget function for every fixed predictive distribution.

These checks are in `Boundaries.lean`, lines 39 to 46.

The file correctly discloses at lines 204 to 205 that it does not construct token sequences or establish the predictions of a trained model.

### B4. The two count instances

**Lines 952 to 1028. Verdict OK.**

With experimental weight \(1/2\), the budget simplifies to

\[
\varepsilon(t)=1+9p(t)e^{-S_2(t)}.
\]

The probabilities in both examples are positive and sum to one.

| Instance | Predictive distribution | Budgets of tokens 0 and 1 |
|---|---|---|
| `pecl_count_example` | \((1/9,1/3,1/3,2/9)\) | 2 and 4 |
| `pecl_4096_count_example` | \((4/9,1/3,1/9,1/9)\) | 5 and 4 |

Both theorems establish that all four fused scores are strictly between zero and one.

`pecl_count_example` establishes failure of both budget interpretations at \(\delta=10^{-6}\), for every positive clipping bound and every embedding map into a nontrivial finite-dimensional real inner product space.

`pecl_4096_count_example` establishes failure of both interpretations in dimension 4096 for every claimed \(\delta'\leq4999/5000\). The calibration value remains \(10^{-6}\).

Both theorems cover the two printed noise formulas.

The construction resolves the normalization issue identified in the earlier review.

### B5. Axiom checks

| Declaration | Lines | Axioms |
|---|---|---|
| `peclTaskFreq` | 873 to 875 | Standard three |
| `pecl_count_example` | 972 to 996 | Standard three |
| `pecl_4096_count_example` | 1001 to 1028 | Standard three |
| `peclContext_count` | 914 to 950 | Standard three |
| `peclExampleFreq_not_realizable` | 889 to 895 | Standard three |

Every requested declaration returned

```text
[propext, Classical.choice, Quot.sound]
```

I also checked `exists_peclTaskFreq_eq_one`. It returned the same list.

### B6. Exact prose replacements

#### Lines 57 to 60

Three contextual scores equal zero. The strict positivity statement applies to the fused scores.

> The four-token instance uses six tasks and predictive probabilities 1/9, 1/3, 1/3 and 2/9. Each task frequency is normalized by that task's largest count. Replacing one occurrence of token 0 with token 1 in the first task preserves all four contextual scores. All four fused scores lie strictly between zero and one.

#### Lines 66 to 69

The stated probabilities alone do not determine budgets 5 and 4. The contextual scores must also be specified.

> `pecl_4096` considers two tokens with predictive probabilities 4/9 and 1/3 at a common prefix and contextual scores zero. Their budgets are 5 and 4. For either printed noise scale calibrated at δ = 10⁻⁶ and every C > 0, their noisy embeddings in dimension 4096 have hockey-stick divergence above 4999/5000 at level 5 in both directions. `pecl_4096_count_example` realizes the contextual scores using explicit counts.

#### Lines 811 to 814 and 839 to 841

The phrase “no corpus with these three tokens” could include a corpus containing additional vocabulary tokens.

> In a corpus with at least one nonempty task whose entire vocabulary consists of these three tokens, the three tokens cannot all have the normalized frequencies `peclExampleFreq`. In the supplied example, all three fused scores lie strictly between zero and one.

The remaining quantitative claims in the two docstrings can stay unchanged.

#### Lines 968 to 971

The budget function is unchanged. The budgets selected at the changed position are different.

> Replacing one occurrence of token 0 with token 1 in the first task gives the counts `peclCount'` and preserves all four contextual scores. At the common prefix, the predictive distribution and the budget function are unchanged. The tokens at the changed position have budgets 2 and 4 respectively. The predictive probabilities are positive and sum to one. All four fused scores lie strictly between zero and one. For every C > 0 and every embedding map into a nontrivial finite-dimensional real inner product space, both readings of the per-token guarantee fail at δ = 10⁻⁶ for either printed noise scale.

Lines 165 to 169, 887 to 888, 912 to 913 and 998 to 1000 accurately describe their associated results.

## C. `scratch/night8/doc/section_n3.md`

### C1. Sentence and statement audit

| Lines | Verdict | Finding |
|---|---|---|
| 1 to 3 | PROBLEM | The setting should identify actual global \(L_2\) sensitivity and positive σ. |
| 5 to 9 | OK | Both versions agree. The strict inequalities are correct. |
| 11 to 15 | OK | The endpoints and attainment definition are correct. |
| 19 to 21 | OK | Correct exact equivalence and supremum extension. |
| 22 | OK | Correct counterexample parameters and theorem references. |
| 23 | PROBLEM | Replacing the factor describes the endpoint only. Lean also includes equality. |
| 24 | OK | Correct large-budget bound. |
| 25 | OK | Correct direction and crossing enclosure. |
| 26 | OK | Both endpoints of the counterexample interval are correctly excluded. |
| 28 | PROBLEM | Continuity is needed for the stated existence argument. |
| 30 | PROBLEM | The disputed printed expression is described as an established upper bound. |
| 32 to 38 | OK | The concrete query, adjacency, inequalities and theorem references are correct. |
| 40 to 49 | OK | Correct numerical labels, values and rounding explanation. |
| 51 | PROBLEM | The wording about independence from interpretations is unnecessarily broad. |
| 53 | OK | Correct restriction to the two arXiv versions. |
| 55 | PROBLEM | The statement that the first two items have no Lean proofs is too broad. |
| 57 to 58 | OK | Correct theorem numbers and algorithmic threshold. |
| 59 | PROBLEM | The asymptotic conclusion should specify fixed positive sensitivity and nonnegative δ. |
| 60 | PROBLEM | The mathematical condition is correct. The universal statement about practical δ values is unsupported. |
| 61 | OK | Correct within the positive-budget setting. |
| 63 to 66 | OK | Correct novelty category and Zhao attribution. |
| 67 | PROBLEM | The Vinterbo claim omits its separate sufficient condition. |
| 68 to 69 | OK | Correct Mills citation and appropriately limited search statement. |
| 73 | OK | Appropriate description of the correction. |
| 74 | PROBLEM | The comparison with all practical δ values is too broad. |
| 75 to 76 | OK | Correct distinction between formal definitions and source correspondence. |
| 77 | PROBLEM | The file gives an implicit defining equation and certified bounds. |
| 78 | OK | Positive σ is required throughout the mechanism results. |
| 82 | PROBLEM | The standalone table row omits important hypotheses and compares intervals with different lower endpoints. |
| 86 | PROBLEM | The strict Zhao condition needs its equality case. The Vinterbo statement needs qualification. |
| 90 | OK | The listed open questions correctly describe the scope of this file. |
| 94 | OK | The file has 770 lines. Every listed declaration exists. |

### C2. Numerical table

**Lines 40 to 49.**

The independently recomputed values are

| ε | Printed endpoint | Exact threshold | Mills endpoint |
|---:|---:|---:|---:|
| 0.2 | 0.153818878127 | 0.178105863934 | −0.130783130505 |
| 0.5 | 0.410983945084 | 0.238421708135 | 0.101057719599 |
| 1 | 0.485955327316 | 0.286208211922 | 0.217905208226 |
| 4 | 0.499999133375 | 0.372302161845 | 0.358952604113 |

Rounded to the four decimal places used in the document, these become

| ε | Printed endpoint | Exact threshold | Mills endpoint |
|---:|---:|---:|---:|
| 0.2 | 0.1538 | 0.1781 | −0.1308 |
| 0.5 | 0.4110 | 0.2384 | 0.1011 |
| 1 | 0.4860 | 0.2862 | 0.2179 |
| 4 | 0.5000 | 0.3723 | 0.3590 |

**Wrong digits: none.**

The displayed value `0.5000` at ε = 4 is correctly rounded. Line 49 correctly explains that the true endpoint is strictly below \(1/2\).

The instance profile `0.3204` and the scale `0.7071` are also correctly rounded.

### C3. Exact Chinese replacements

#### Lines 1 to 3

> ### 8.5 定理 N3：高斯机制的必要噪声下界与原文中的参数范围
>
> **设置。** 高斯机制发布 `f(x) + N(0, σ² I)`，其中 `σ > 0`。查询 `f` 的全局 `L₂` 敏感度 `Δ > 0` 是所有邻近输入对应的查询值之间的距离的上确界。定理 N1 研究教科书中的噪声校准公式在什么范围内足以保证隐私。这里研究满足 `(ε, δ)`-DP 的高斯机制需要多大的噪声。

#### Line 23

> 3. **一个简单的充分条件。** 将原文上端点中的 `e^{−3ε}` 换成 `1`，得到 `1/2 − 1/√(4πε)`。当 `0 ≤ δ ≤ 1/2 − 1/√(4πε)` 时，下界成立，两个端点都允许取等号。（`necessary_scale_of_mills`）

#### Line 28

> **原因。** 固定查询和 `ε > 0` 后，机制能够满足的最小的 `δ` 随正标准差 `σ` 连续且严格递减。在 `σ = Δ/√(2ε)` 处，这个最小值恰好等于 `δ₀(ε)`。因此，当 `δ > δ₀(ε)` 时，由连续性可知，存在一个略小于 `Δ/√(2ε)` 的正标准差，仍然能够保证 `(ε, δ)`-DP。

#### Line 30

> 我们对附录证明的理解如下。原文试图估计 `e^ε · Φ(−√(2ε))` 的上界。根据 Mills 不等式，`e^ε` 与 `e^{−ε}` 互相抵消，得到 `e^ε · Φ(−√(2ε)) < 1/√(4πε)`。原文的计算保留了一个因子 `e^{−3ε}`。这段解释来自对附录证明的阅读。Lean 证明了上述尾概率不等式。

#### Line 51

> **准确的说法。** arXiv 1805.06530 第 1 版和第 2 版的定理 4 中，按原文印出的不等式在这组参数下不成立。取 `Δ = 1`、`ε = 1`、`δ = 2/5`、`σ = 2/3`。查询是实数上的恒等函数，邻近关系为两个输入的距离恰好等于 `1`。这个关系是对称的，查询的全局敏感度恰好为 `1`。更一般地，`printed_fails_instance` 证明，同一个标准差 `σ = 2/3` 对每个敏感度不超过 `1` 的查询都能够保证 `(1, 2/5)`-DP。

#### Line 55

`DPLean/Noise/ClassicalGaussianRange.lean`, lines 1204 to 1210, already proves a classical guarantee covering Theorem 1's range. `GaussianNecessaryScale.lean`, lines 205 to 211, proves the exact criterion under its stated hypotheses.

> **仍然成立的部分。** 前两条中关于论文原文、证明之间的关系和算法分支的说法来自文献核查。后面三条涉及的参数范围已经由 Lean 证明。

#### Line 59

> 固定 `Δ > 0` 和 `0 ≤ δ < 1/2` 后，第 4 条表明，对每个固定的常数 `C > 0`，当 `ε` 足够大时，采用 `σ = C/ε` 的高斯机制无法满足 `(ε, δ)`-DP。

#### Line 60

> 当 `0 < δ < 1/2 − e^{−3ε}/√(4πε)` 且 `δ ≤ 0.18295` 时，下界成立。（`printed_of_small_delta`）这个结论覆盖了 arXiv 1911.12060 附录 D 讨论的 `δ ≤ 0.05` 中满足原文条件的参数。

#### Line 67

> Vinterbo（arXiv 2012.10523）的注 3 对满足该文公式（7）中的双侧尾概率充分条件的噪声标准差，给出了更强的下界。作者将其称为对定理 4 的加强。该注没有重新陈述定理 4 中的 `δ` 的范围。

#### Line 74

> 每个反例都满足 `δ > 0.18295`。这个下界高于 arXiv 1911.12060 附录 D 讨论的 `δ ≤ 0.05`。

#### Line 77

> 文件用原文的上端点与精确阈值相等的方程唯一确定 `ε*`，并证明了 `ε*` 和 `δ₀(ε*)` 的上下界。文件没有给出这两个数的闭式表达式。

#### Line 82

The standalone table row needs the positive-domain assumptions. It should compare upper endpoints directly. The exact Lean interval includes zero. The printed interval excludes zero.

**Replacement for the mathematical content cell**

> 设查询的全局 `L₂` 敏感度为 `Δ > 0`，并设 `ε > 0`、`δ ≥ 0`。对所有满足 `(ε, δ)`-DP 的正标准差 `σ`，下界 `σ ≥ Δ/√(2ε)` 成立，当且仅当 `δ ≤ 1/2 − e^ε·Φ(−√(2ε))`。当 `ε > ε*` 时，arXiv 1805.06530 第 1 版和第 2 版的定理 4 印出的上端点超过精确阈值，其中 `0.2162 < ε* < 0.2163`。按原文印出的不等式在 `Δ = 1`、`ε = 1`、`δ = 2/5`、`σ = 2/3` 时不成立。敏感度能够达到时，对原文范围内的每个 `δ ≤ 0.18295`，下界仍然成立。

**Replacement for the status cell**

> Lean 检查通过。部分已知。这是对一个参数范围的小幅更正。文献核查限于两个 arXiv 版本。

#### Line 86

> **N3。** 部分已知。我们检验了 arXiv 1805.06530 第 1 版和第 2 版的定理 4。该文的算法 1 已经使用精确阈值。Zhao 等人（arXiv 1911.12060）的定理 2 第（i）项、注 4 和附录 D 给出了最优标准差的表达式，并区分了 `2δ` 小于、等于和大于 `1 − e^ε · erfc(√ε)` 的三种情况。由此可以得到精确条件 `δ ≤ δ₀(ε)`。这是最接近的独立来源。Vinterbo（arXiv 2012.10523）的注 3 对满足该文公式（7）中的双侧尾概率充分条件的标准差给出了更强的下界。arXiv 2605.28078 的引理 B.3 的证明使用 Mills 不等式，并正确抵消了指数中的 `ε` 项。我们没有找到明确指出定理 4 原文中的参数范围存在反例的来源。

## D. Verification record

| Check | Result |
|---|---|
| Individual Lean check of `GaussianNecessaryScale.lean` | Passed |
| Individual Lean check of `TokenDependentNoise.lean` | Passed |
| Combined scratch import and axiom checks | Passed |
| Zero-δ boundary proof | Passed |
| Exact-threshold equality proof | Passed |
| Unattained-sensitivity example | Passed |
| Unit count replacement proof | Passed |
| Equality of the two PeCL budget functions | Passed |
| Independent numerical calculations | Passed |

I created only `Audit.lean`, `Boundaries.lean` and `numerics.py` under `scratch/night8/codex_l8_n3/`.

I made no changes to either audited Lean file or the Chinese document. I did not run `lake build`. I did not open any PDF or save downloaded material to disk.