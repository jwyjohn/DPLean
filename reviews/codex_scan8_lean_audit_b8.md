# codex review (lean audit b8: Gaussian calibration, token-dependent noise, norm release), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review; they differ from the line numbers in this repository. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Finding |
|---|---|---|
| F1. Main Lean statements | OK | The order threshold, quantifiers, exceptional direction and existential counterexamples are correct. |
| F1. Interpretation of the paper | OK | The file answers one precise reading of Section 7. The published theorems survive. |
| F1. Scope and proof wording | PROBLEM | The density requires a positive mean norm. Several sentences need mathematical qualifications. |
| F1. Numerical example | OK | The bound is \(9/5\). The divergence is approximately \(1.82558398858445\). |
| F1. Prior art | OK | The novelty language agrees with Section 1 of the referee report. |
| F2. Main Lean statements | OK | The interval, extremum, uniqueness, calibration and mechanism statements have the intended content. |
| F2. Supremum definitions | OK | Both maximization arguments establish nonemptiness and attainment under their stated hypotheses. |
| F2. Scope and parameter ranges | PROBLEM | The prose omits several positivity and attainment conditions. The threshold results require \(c>1\). |
| F2. Textbook guarantee | OK | The file correctly distinguishes the textbook range from extrapolation beyond it. |
| F2. Balle and Wang, Theorem 4 | PROBLEM | The inequality as printed fails for admissible parameters. I verified a counterexample in Lean. |
| F2. Other prior art | OK | The principal precedents and the limited novelty claims agree with the report. |
| F2. Numerical results | OK | All enclosures, comparisons and labelled numerical approximations check out. |
| F3. Scoring and noise formulas | OK | The Lean definitions agree with the two arXiv versions on their intended domains. |
| F3. Complete three-token examples | PROBLEM | The assigned normalized task frequencies cannot describe the entire three-token vocabulary under the paper's normalization. |
| F3. Pairwise counterexamples | OK | Both counterexamples survive the frequency issue. I verified a realizable four-token construction in Lean. |
| F3. Orientation of `Indist` | OK | The file has the correct orientation. Section 4.1 of the referee report reverses it. |
| F3. Modelling choices and version table | PROBLEM | The tables need qualifications concerning normalization, stopword filtering, endpoint budgets and the scoring coefficient. |
| F3. Common-scale guarantee | OK | The theorem proves both readings for a strictly positive common lower budget at most one. |
| F3. Numerical and experimental claims | OK | The numerical values check out. The file makes no unsupported empirical claim about trained models. |
| F3. Prior-art citation | PROBLEM | The HTML of arXiv 2309.01243v4 labels the relevant result Theorem 4.1. |
| Axiom audit | OK | All 80 checked declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. |

## 1. Verification procedure

I inspected the three source files, their imported definitions and Sections 1 through 3 of `reviews/codex_scan8_fresh_check.md`. I also checked the proposed Lean statements in Section 4.

I ran `#print axioms` on the following declarations.

| File | Checked declarations | Result |
|---|---:|---|
| `DPLean/Renyi/NormRelease.lean` | 17 | Standard axioms only |
| `DPLean/Noise/ClassicalGaussianRange.lean` | 42 | Standard axioms only |
| `DPLean/Noise/TokenDependentNoise.lean` | 21 | Standard axioms only |

These checks include every public theorem in the three files and their probability-measure instances.

The imported library modules were newer than their respective source files. The combined import succeeded with both implicit-variable options disabled.

I independently evaluated the numerical expressions with 70 decimal digits of working precision. I checked additional propositions in scratch Lean files.

I read the HTML of the relevant arXiv versions. The [EMNLP proceedings record](https://aclanthology.org/2026.emnlp-main.39/) confirms the publication, date and pages. Its HTML contains the abstract and bibliographic information. I could not independently inspect the proceedings manuscript under the HTML-only restriction. The proceedings-specific equation, appendix and Table 3 comparisons below therefore use the supplied referee report.

I did not run `lake build`. All files I created are under `scratch/night8/codex_l8_b8/`.

## 2. F1. `DPLean/Renyi/NormRelease.lean`

### 2.1. Comparison with the published question

**Lines 8 to 31. Verdict OK, with precision improvements.**

I checked [arXiv 2602.04895v2](https://arxiv.org/html/2602.04895v2), including Definition 2.1, Propositions 3.1, 3.2, 4.2 and 4.3, Theorems 5.1 through 5.3, Section 7 and the relevant appendix arguments.

The [version record](https://arxiv.org/abs/2602.04895v2) confirms 27 November 2026 and the NeurIPS 2026 comment.

The following distinctions matter.

| Published result | Actual content |
|---|---|
| Theorem 5.1 | An upper bound on directional Fisher information containing \(2\|\theta\|_F^2/(2\|\theta\|_F^2+d-1)\). |
| Theorem 5.2 | A local upper bound on the amplification factor, with an additive \(o(1)\) term. |
| Theorem 5.3 | A global divergence bound involving the square root of the multiplier. |
| Proposition 3.2 | A general comparison principle involving Fisher information and a higher-order Rényi divergence envelope. |

Theorem 5.2 applies to \(d\ge2\), matrix parameters \(v,w\in\mathbb R^{d\times k}\), and fixed Rényi order \(\alpha>1\). Its conclusion is

\[
\eta\le
\frac{2R(v,w)^2}{2R(v,w)^2+d-1}+o(1),
\qquad
\Delta=\|v-w\|_F\longrightarrow0.
\]

The other parameters remain fixed. Here \(R(v,w)\) is the maximum Frobenius norm of the two parameters.

Theorem 5.2 does not assert the same inequality with the remainder removed for arbitrary finite separations.

Section 7 asks whether the comparison criterion

> can be improved to recover the local rates globally.

The discussion following Theorem 5.3 identifies the potential \(O(d^{-1})\) rate. Appendix C.4 discusses the dependence on Fisher information.

The file studies the exact multiplier, with remainder zero, for one column. That is a legitimate and narrower mathematical question. Lines 28 to 31 correctly preserve this distinction.

The paper uses fixed-size datasets differing in one record. Their deterministic parameter matrices satisfy a sensitivity bound. The Lean file quantifies directly over the resulting vectors. Its statements are independent of the algorithm that produced those vectors.

### 2.2. Release and divergence definitions

**Lines 18 to 22, 90 to 95, 223 to 225. Verdict OK.**

`isoGaussian E 1` is the standard Gaussian law, by `DPLean/Core/GaussianMulti.lean:26`.

The definition

```lean
noncomputable def normLaw (w : E) : Measure ℝ :=
  (isoGaussian E 1).map fun z => ‖w + z‖
```

is faithful.

The paper releases \(ZV\), with independent Gaussian latent inputs. Proposition 4.2 establishes the limiting divergence reduction to \(V^\top V\).

For one column,

\[
V^\top V=\|w+N\|^2.
\]

The norm and squared norm determine each other measurably on \([0,\infty)\). Data processing in both directions establishes equality of the Rényi divergences. Lines 19 and 20 correctly identify this as an external mathematical observation.

`RenyiLE`, at `DPLean/Renyi/Basic.lean:18-21`, requires absolute continuity and the appropriate density-ratio moment bound. The proof establishes absolute continuity for the relevant laws at lines 1621 to 1630.

Consequently, failure of `RenyiLE` has the intended divergence interpretation. The counterexamples do not exploit singular measures.

### 2.3. Main theorem statements

| Lines | Declaration | Finding |
|---|---|---|
| 339 to 396 | `normLaw_three`, `normLaw3_isProbabilityMeasure`, `integral_normDensity` | Correct for \(a>0\). |
| 437 to 467 | `momentLower_lt` | Strict moment lower bound for every \(\alpha>1\) and \(a>b>0\). |
| 470 to 507 | `moment_three_two`, `exp_lt_moment_bound`, `not_renyiLE_normLaw3`, `not_renyiLE_normLaw_three_two` | Correct explicit counterexample. |
| 653 | `normLaw_eq_of_norm_eq` | Rotational invariance gives equality of laws at equal mean norms. |
| 733 to 750 | `not_renyiLE_normLaw3_of_two_lt` | Correct explicit family for every \(\alpha>2\). |
| 1648 to 1663 | `renyiLE_normLaw_of_imp` | Correct directional hypothesis. |
| 1668 to 1671 | `renyiLE_normLaw` | All vectors, \(d\ge1\), \(1<\alpha\le2\). |
| 1674 to 1678 | `renyiLE_normLaw_of_norm_le` | All orders above one when \(\|v\|\le\|w\|\). |
| 1683 to 1693 | `exists_not_renyiLE_normLaw` | Every specified dimension, order and unit direction. The two positive radii are existential. |
| 1697 to 1709 | `renyiLE_normLaw_iff` | Exactly the intended global characterization. |

The quantifier placement in `renyiLE_normLaw_iff` is correct:

\[
\forall d\ge2,\ \forall\alpha>1,\qquad
\left(\forall v,w,\ D_\alpha(P_v\Vert P_w)\le B(v,w)\right)
\iff\alpha\le2.
\]

In particular, the negative direction requires the existence of a violating pair for each order above two. It makes no assertion that every unequal pair violates the bound.

The implication hypothesis in `renyiLE_normLaw_of_imp` is

```lean
‖w‖ < ‖v‖ → α ≤ 2
```

It carries the correct case distinction. The unconditional positive result and the norm-ordered result discharge it independently.

The higher-order existence theorem requires a unit vector. Such vectors exist in every dimension in its stated range. The final theorem constructs one explicitly at lines 1703 and 1704.

The general proof supplies finite radii through a limiting argument. The three-dimensional theorem supplies explicit radii through

\[
b\ge\frac{2\alpha^3}{(\alpha-1)(\alpha-2)},\qquad a=b+1.
\]

For \(\alpha=4\), this sufficient condition becomes \(b\ge64/3\). The smaller example \(b=2\) has a separate proof.

I found no vacuous main theorem.

### 2.4. Explicit numerical example

**Lines 39 to 45, 160 to 161, 470 to 507. Verdict OK.**

For \(d=3,\alpha=4,a=3,b=2\),

\[
R=3,\qquad \Delta=1,\qquad
\frac{2R^2}{2R^2+d-1}=\frac9{10}.
\]

The resulting divergence bound is

\[
\frac{4}{2}\frac9{10}=\frac95.
\]

The moment permitted by that bound is \(e^{27/5}\).

For \(m=\alpha a-(\alpha-1)b=6\), the closed-form moment lower bound is

\[
e^6\frac{6\cdot2^3}{3^4}
=e^6\frac{16}{27}.
\]

My independent integration used the three-dimensional density and the integral of \(p_3^4/p_2^3\).

| Quantity | Recomputed value |
|---|---:|
| \(e^{27/5}\) | 221.406416204187087 |
| \(e^6\,16/27\) | 239.068914662361554 |
| Fourth density-ratio moment | 239.068940844686243 |
| \(D_4(P_3\Vert P_2)\) | 1.825583988584448 |

The first two expressions and the strict comparisons are certified in Lean. The divergence decimal at line 42 is correctly labelled numerical.

The expansion at line 55 also checks out. Its quadratic coefficient cancels, and its cubic coefficient is

\[
\frac{\alpha(\alpha-1)(\alpha-2)}3.
\]

The Lean proof uses explicit logarithm inequalities at lines 665 to 729 and a limit argument at lines 897 to 976. The displayed asymptotic expansion is a valid explanatory calculation.

### 2.5. Prose corrections

**Lines 6, 35 to 38. Domain of the headline.**

The classification requires \(d\ge2\). The positive theorem also covers dimension one.

Replacement:

> For every dimension \(d\ge2\), the local Rényi multiplier for the Gaussian norm release holds for all pairs exactly at orders \(1<\alpha\le2\).

**Lines 13 to 15. Infinite release and weak inequality.**

The phrase “can only have less” can suggest strict inequality. The formal positive statement is non-strict. The latent Gaussian assumption also matters.

Replacement:

> The paper releases \(ZV\), where \(Z\) has independent standard Gaussian entries and is independent of \(V\). Proposition 4.2 identifies the limiting Rényi divergence with that of the Gram release \(V^\top V\). This divergence is at most \(\alpha\|v-w\|_F^2/2\).

**Lines 24 to 26. Local remainder.**

The local nature of the result is already indicated. The exact remainder belongs in the publication wording.

Replacement:

> For \(d\ge2\) and fixed \(\alpha>1\), Theorem 5.2 bounds the amplification factor by \(2R^2/(2R^2+d-1)+o(1)\) as \(\|v-w\|_F\) tends to zero. Theorem 5.3 gives a global bound involving the square root of this multiplier.

**Lines 28 to 31. Scope of the answer.**

The existing meaning is correct. A precise publication sentence is:

> We answer one reading of the open question in Section 7. For one-column parameters, we determine exactly when the local multiplier itself holds globally. Theorems 5.1, 5.2 and 5.3 remain valid. The broader question about improving the general comparison criterion is outside the Lean result.

**Lines 43 to 44. Density at zero mean norm.**

The formula contains division by \(a\). The theorem assumes \(a>0\). At \(a=0\), Lean's definition of `normDensity` returns zero and `normLaw3 0` does not represent the central chi distribution.

Replacement:

> For \(d=3\) and mean norm \(a>0\), the released norm has density \((r/a)(\varphi(r-a)-\varphi(r+a))\) on \(r>0\), where \(\varphi\) is the standard normal density.

**Lines 49 to 50. Concavity domain.**

Replacement:

> For each \(r>0\), the function \(x\mapsto\log(1-e^{-2rx})\) is strictly concave on \(x>0\). This gives the strict pointwise density-ratio bound for \(r>0\).

**Lines 57 to 60. Test functions.**

The proof requires measurability at lines 1298, 1338, 1407 and 1499.

Replacement:

> Let \(L\) be a bounded measurable function of the released norm. The interpolation argument gives the required inequality for every such \(L\), and duality gives the moment bound.

**Lines 67 to 70. Dimension dependence and large orders.**

Section 1.7 of the report fixes \(R,\Delta,\alpha\) for the dimension asymptotic. Section 1.9 treats two different directions at fixed radii.

Replacement:

> The referee report gives separate mathematical proofs for arbitrary Gram matrices, including a global \(O(d^{-1})\) bound at fixed \(R,\Delta,\alpha\). It also studies the general comparison criterion and the large-order limits for fixed radial parameters. These results are outside this Lean module.

**Lines 1665 to 1667. Dimension-one corner case.**

The statement that the multiplier equals one in dimension one requires \(R>0\). At \(R=0\), the Lean expression is \(0/0=0\).

Replacement:

> In dimension one the multiplier equals one whenever \(R>0\). When both means vanish, the divergence and the stated bound are zero.

There is no assertion of strictness of the positive bound in the principal result list. The strict inequality at line 45 concerns the moment lower bound.

### 2.6. Prior art

**Lines 72 to 76. Verdict OK.**

The local bound and the global square-root bound are correctly attributed.

The [citing work, arXiv 2612.18601v1](https://arxiv.org/html/2612.18601v1), is dated 9 December 2026. Its bibliography cites the source paper. Its subject is disclosure power and synthetic release size.

The wording “we did not find” agrees with the report at lines 980 to 1005. It avoids an unsupported priority assertion.

## 3. F2. `DPLean/Noise/ClassicalGaussianRange.lean`

### 3.1. Definitions and mechanism

**Lines 10 to 21, 171 to 176, 656 to 665, 712 to 738.**

The profile is correct:

\[
F_z(\varepsilon)=
\Phi\left(\frac{\varepsilon}{2z}-z\right)
-e^\varepsilon\Phi\left(-\frac{\varepsilon}{2z}-z\right).
\]

For positive \(z,\varepsilon\), substitution of \(\mu=\varepsilon/z\) into `deltaGauss` gives exactly this expression.

`classicalMech` uses the actual isotropic Gaussian shift mechanism. The scale is

\[
\sigma=\frac{\Delta\sqrt{2\log(c/\delta)}}{\varepsilon}.
\]

The relevant library definitions are `DPLean/Core/GaussianProfile.lean:26-30,229-233` and `DPLean/Core/GaussianTight.lean:279-304`.

The global sensitivity hypothesis is an upper bound on every adjacent output distance. The necessary direction also requires an adjacent pair achieving that bound.

This is mathematically substantive. For example, a constant query can satisfy a loose positive sensitivity bound while enjoying perfect privacy.

### 3.2. Main theorem statements and extrema

| Lines | Declaration | Finding |
|---|---|---|
| 202 to 237 | `calibProfile_strictMonoOn` and limits | Correct for \(z>0\). |
| 256 to 267 | `calibProfile_interval` | Unique strictly positive endpoint. Includes the endpoint. |
| 461 to 496 | `classicalConst_spec` | Unique positive maximizing argument. |
| 527 to 645 | Monotonicity, bounds, continuity and existence | Establish the properties needed for the uniform threshold. |
| 683 to 698 | `classical_forall_delta_iff` | Correct universal quantification over \(0<\delta<1\). |
| 702 to 704 | `classical_interval` | Correct for every \(c\ge1\). |
| 733 to 763 | Mechanism equivalences and interval | Correct under attained positive sensitivity. |
| 771 to 789 | Threshold definition and uniform equivalence | Correct for \(c>1\). |
| 793 to 805 | `classicalThreshold_equations` | Unique positive pair solving both equations. |
| 809 to 824 | `classicalThreshold_worst_delta` | Unique interior equality point. Strict inequality elsewhere. |
| 1033 to 1058 | Certified threshold and constants | Correct strict enclosures and conclusions. |
| 1130 to 1173 | Fixed-target numerical theorems | Correct strict inequalities. |
| 1181 to 1215 | Mechanism consequences | Correct hypotheses and directions. |

There are two relevant `IsGreatest` arguments.

**Line 486.** The set is

\[
\{h(\varepsilon,z):z>0\}.
\]

The proof constructs a positive \(z_1\), establishes membership and bounds every other element. The supremum is attained uniquely for positive \(\varepsilon\).

The use of every positive \(z\) deserves attention. For fixed \(c>1\), only \(z>\sqrt{2\log c}\) corresponds to a target below one. Lines 686 to 695 prove that any violating maximizer satisfies

\[
c e^{-z^2/2}<F_z(\varepsilon)<1.
\]

Consequently, it produces an admissible target. The larger optimization domain introduces no spurious obstruction.

**Line 775.** The set is

\[
\{\varepsilon>0:c_*(\varepsilon)\le c\}.
\]

For \(c>1\), `existsUnique_classicalConst_eq` supplies an element attaining equality. Strict monotonicity proves maximality.

For \(c=1\), the set is empty. `classicalConst_bounds` establishes \(c_*(\varepsilon)>1\) at every positive budget. I verified the empty-set statement in `Probes.lean:7-10`.

Neither maximization argument assumes its desired conclusion.

I found no separate `IsLUB` or `IsLeast` assertion in the three audited files.

### 3.3. Differential privacy and nonvacuity

**Lines 62 to 64. Verdict OK.**

The docstring explicitly states the attainment requirement. The following declarations include it:

* `classicalMech_dp_iff`, lines 733 to 736.
* `classicalMech_interval`, lines 743 to 746.
* `classicalMech_forall_delta_iff`, lines 757 to 760.
* `classicalMech_fails_ten`, lines 1188 to 1191.
* `classicalMech_uniform_iff`, lines 1206 to 1208.

`classicalMech_fails_ten` proves failure for every claimed \(0\le\delta'\le2\cdot10^{-5}\). The mechanism itself remains calibrated with target \(10^{-5}\).

`classical_const_101_fails` proves an existential failure of the exact profile at \(\varepsilon=1\). It contains no query or adjacency relation.

I instantiated it with the identity query on \(\mathbb R\), adjacency defined by distance at most one, and sensitivity one. Lean verified the associated mechanism failure in `Probes.lean:12-22`.

The failure result therefore has an actual attained-sensitivity instance.

The report's additional treatment of unattained suprema is correctly excluded from the formalization.

### 3.4. Numerical verification

**Lines 31 to 32, 39 to 47, 56 to 58 and 65 to 66. Verdict OK.**

I independently solved the extremum equations and evaluated the Gaussian profile.

| Quantity | Recomputed numerical value |
|---|---:|
| \(E_*(5/4)\) | 3.78686019316080852437 |
| \(z_*\) | 0.81571746340953174941 |
| \(\delta_*\) | 0.89623382133398932690 |
| \(c_*(1)\) | 1.01001292256643861656 |
| Maximizing \(z\) at budget one | 0.15582080175995575743 |
| \(\sqrt{2\log125000}\) | 4.84480526260538942126 |
| \(E(10^{-5})\) | 8.41977130153634073782 |
| \(F_z(8)\) | \(7.970595518086818\cdot10^{-6}\) |
| \(F_z(10)\) | \(2.265374364793423\cdot10^{-5}\) |
| \(F_z(8)/10^{-5}\) | 0.79705955180868179139 |
| \(F_z(10)/10^{-5}\) | 2.26537436479342309081 |

The two certified threshold endpoints have the correct signs.

\[
c_*(3.78686019316)-1.25
\approx-1.35111209\cdot10^{-13},
\]

\[
c_*(3.78686019317)-1.25
\approx1.53597273\cdot10^{-12}.
\]

The profile at budget one gives the strict enclosure

\[
1.01<c_*(1)<1.0101.
\]

For the insufficient constant \(1.01\), one independently computed target is \(\delta\approx0.997812665433\). The profile exceeds that target by approximately \(1.2766634\cdot10^{-5}\).

The proof description also checks out:

* The derivative in \(\varepsilon\) is correct at lines 191 to 215.
* The derivative of \(h\) is \(z(h-B)\).
* The derivative of \(K\) has the sign of \(12z^2-\varepsilon^2\), at lines 324 to 325.
* The local Lipschitz estimate is proved inside `continuousOn_classicalConst`, lines 603 to 626.
* The series use 40 and 41 terms at lines 854 to 861.
* `Real.pi_lt_d20` and `Real.pi_gt_d20` supply the stated precision at lines 845 and 850.

The four approximations at line 66 are explicitly labelled numerical. The named enclosures and fixed-target comparisons are Lean theorems.

### 3.5. Balle and Wang, Theorem 4

**Lines 74 to 75. Verdict PROBLEM.**

This finding changes the assessment in Section 2.7 of the referee report.

I checked the HTML of [arXiv 1805.06530v2](https://arxiv.org/html/1805.06530v2), including Theorems 1, 4 and 8 and the appendix proof of Theorem 4.

Theorem 1 gives the classical calibration for \(\varepsilon,\delta\in(0,1)\). Theorem 8 gives the exact Gaussian profile.

Theorem 4 prints the hypothesis

\[
0<\delta<
\frac12-\frac{e^{-3\varepsilon}}{\sqrt{4\pi\varepsilon}}
\]

and concludes that privacy requires

\[
\sigma\ge\frac{\Delta}{\sqrt{2\varepsilon}}.
\]

**The inequality as printed fails for these parameters:**

\[
\Delta=1,\qquad
\varepsilon=1,\qquad
\delta=\frac25,\qquad
\sigma=\frac23.
\]

Take the identity query on \(\mathbb R\). Declare two inputs adjacent exactly when their distance is one. This relation is symmetric. Sensitivity one is attained.

The printed upper endpoint for \(\delta\) is approximately \(0.485955327316\). Hence \(2/5\) satisfies the hypothesis.

The exact Gaussian profile is

\[
\Phi(1/12)-e\Phi(-17/12)
\approx0.320391914210385<\frac25.
\]

However,

\[
\frac23<\frac1{\sqrt2}.
\]

I proved all the necessary strict comparisons, the sensitivity assertion and the DP guarantee in Lean in `LowerBound.lean:6-45`.

`#print axioms DPLean.lowerBoundTest` returned only the three standard axioms.

The source of the discrepancy is visible in the appendix's Mills-ratio calculation. With \(r(t)=\Phi(-t)/\varphi(t)\),

\[
e^\varepsilon\Phi(-\sqrt{2\varepsilon})
=\frac{r(\sqrt{2\varepsilon})}{\sqrt{2\pi}}.
\]

The exponential factors cancel. The printed calculation retains an additional \(e^{-3\varepsilon}\).

The Mills inequality gives the valid sufficient restriction

\[
0<\delta<
\frac12-\frac1{\sqrt{4\pi\varepsilon}}
\]

for obtaining that necessary scale bound. This restriction still establishes eventual failure of \(1/\varepsilon\) scaling for each fixed \(\delta<1/2\).

The textbook guarantee remains valid. The exact Gaussian criterion remains valid. The eventual failure conclusion also remains valid.

The discussion following Theorem 4 concerns the asymptotic order of the noise. It cannot establish that the exact classical formula fails immediately above budget one. The audited Lean threshold establishes its continued validity throughout a larger interval.

Replacement for lines 74 to 75:

> Balle and Wang, Theorems 1 and 8, give the classical guarantee for \(\varepsilon,\delta\in(0,1)\) and the exact Gaussian privacy criterion. Section 2.3 identifies the large-budget limitation of the classical scaling. The stated parameter range in Theorem 4 requires qualification. Its inequality as printed fails at \(\Delta=1,\varepsilon=1,\delta=2/5,\sigma=2/3\). The eventual failure of the classical scaling follows independently from the exact criterion.

### 3.6. Other prior art

**Lines 75 to 81. Verdict OK, with a wording improvement.**

[Zhao et al., arXiv 1911.12060v2](https://arxiv.org/html/1911.12060v2), Theorem 1, covers arbitrary positive functions \(F(\delta)\) in a scale of the form \(F(\delta)\Delta/\varepsilon\). It establishes eventual failure for every fixed \(0<\delta<1\).

Remark 2 gives the following four values for the \(1.25\) formula.

| Target \(\delta\) | Printed upper threshold | Independently computed crossing |
|---|---:|---:|
| \(10^{-3}\) | 7.47 | 7.463474370115506 |
| \(10^{-4}\) | 8.00 | 7.990992606092426 |
| \(10^{-5}\) | 8.43 | 8.419771301536341 |
| \(10^{-6}\) | 8.79 | 8.782091752218987 |

All four printed values exceed the corresponding exact crossing. The eventual-failure statements are consistent with those values.

[Vinterbo, arXiv 2012.10523v2](https://arxiv.org/html/2012.10523v2), Section 4, substitutes the classical scale into the exact criterion and plots the failure region in Figure 1(b). Theorem 5 gives another sufficient calibration.

The interval property follows readily from the exact profile and Mills inequality. The examples at budgets eight and ten also have close precedents.

The exact uniform extremum and its uniqueness remain distinct contributions within the searched literature.

Replacement for lines 76 to 81:

> The large-budget limitation of the classical calibration is partly known. Zhao et al., Theorem 1 and Remark 2, establish eventual failure at each fixed target and give four numerical upper thresholds. Vinterbo, Section 4, studies the failure region using the exact Gaussian criterion. The fixed-target interval property follows readily from that criterion and the Mills inequality. We did not find the exact uniform threshold, uniqueness of the worst target, or the optimal constant \(c_*(1)\) in the sources searched. We also did not find the sufficient constant \(1.0101\) for \(0<\varepsilon\le1\).

### 3.7. Other prose corrections

**Lines 10 to 16. Sensitivity and budget domain.**

“Many programs” is an unsupported prevalence claim. The exact least-\(\delta\) formula needs the sensitivity qualification.

Replacement:

> Let \(\Delta>0\), \(\varepsilon>0\) and \(0<\delta<1\). The classical calibration uses \(\sigma=\Delta\sqrt{2\log(1.25/\delta)}/\varepsilon\). The textbook guarantee for \(0<\varepsilon<1\) remains valid. We characterize the range obtained by using the same formula at arbitrary positive budgets. For a sensitivity bound \(\Delta\), the function \(F_z(\varepsilon)\) gives a sufficient failure parameter. It is the least failure parameter when an adjacent pair attains distance \(\Delta\).

**Lines 20 to 21 and 34 to 42. Threshold domain.**

The positive threshold and uniqueness statements require \(c>1\).

Replacement:

> For every \(c\ge1\) and \(\varepsilon>0\), uniform validity is equivalent to \(c_*(\varepsilon)\le c\). For every \(c>1\), there is a unique positive threshold \(E_*(c)\). At \(c=1\), no positive budget is uniformly valid.

**Lines 29 to 32. Fixed-target interpretation.**

Replacement:

> For each \(c\ge1\) and \(0<\delta<1\), the positive budgets satisfying the exact profile criterion form an interval \((0,E_c(\delta)]\). This is also the exact validity interval for every query with attained positive sensitivity.

**Line 42. Decimal endpoint.**

`classicalMech_valid` proves sufficiency through the certified lower decimal endpoint. `classicalMech_uniform_iff` supplies the exact equivalence.

Replacement:

> For \(c=5/4\), Lean proves \(3.78686019316<E_*<3.78686019317\). The theorem `classicalMech_valid` establishes sufficiency through the lower decimal endpoint.

**Lines 44 to 47. Constant \(1.01\).**

Replacement:

> The constant \(1.0101\) suffices for every \(0<\varepsilon\le1\) and \(0<\delta<1\). At \(\varepsilon=1\), the constant \(1.01\) fails the exact profile criterion for some \(\delta\in(0,1)\). This gives a mechanism failure whenever the positive sensitivity is attained.

**Lines 51 to 54. Derivative and threshold existence.**

The strict inequality \(t>z\) uses positive \(\varepsilon\). Strict increase and local Lipschitz continuity alone do not establish existence of every threshold. Lines 629 to 645 also establish the required range.

Replacement:

> For \(z>0\) and \(\varepsilon>0\), put \(t=z+\varepsilon/(2z)>z\). The Mills inequality makes the derivative of \(F_z\) positive. The function \(c_*\) is continuous and strictly increasing on positive budgets. Its limit at zero is one, and it is unbounded above. Hence each \(c>1\) has exactly one positive threshold.

**Line 68. Practical superiority.**

The file proves a mathematical comparison. It contains no practical evaluation.

Replacement:

> Exact Gaussian calibration selects the least positive scale satisfying the Gaussian privacy criterion for the specified sensitivity and privacy parameters. It applies throughout the positive-budget range.

## 4. F3. `DPLean/Noise/TokenDependentNoise.lean`

### 4.1. Paper versions and printed equations

**Lines 10 to 40, 84 to 110, 583 to 625.**

I checked [arXiv 2509.12958v1](https://arxiv.org/html/2509.12958v1) and [arXiv 2509.12958v2](https://arxiv.org/html/2509.12958v2).

The version dates are correct. The published date and pages are confirmed by the [ACL Anthology record](https://aclanthology.org/2026.emnlp-main.39/).

| Feature | v1 | v2 | Published version according to the report |
|---|---|---|---|
| Privacy statement | Theorem 1 | Appendix H, Proposition 1 | Appendix G, Proposition 1 |
| Fused score | Equation (1) | Equation (1) | Same |
| Predictive surprise | Equation (2) | Equation (2) | Same |
| Contextual score | Equation (3) | Equation (3) | Same |
| Frequency normalization | Contextual sensitivity appendix | Equation (4) | Equation (4) |
| Support count | Contextual sensitivity appendix | Equation (5) | Equation (5) |
| Budget | Equation (4) | Equation (6) | Equation (6) |
| Noise | Equation (5) | Equation (7) | Equation (7) |
| Noise numerator | \(C\) | \(2C\) | \(2C\) |
| Explicit event inequality | Equation (6) | Definition 1 and Proposition 1 | Definition 1 and Proposition 1 |

The two printed standard deviations are correctly implemented:

\[
\sigma_{\mathrm{v1}}=
\frac{C\sqrt{2\log(1.25/\delta)}}{\varepsilon_t},
\qquad
\sigma_{\mathrm{v2}}=
\frac{2C\sqrt{2\log(1.25/\delta)}}{\varepsilon_t}.
\]

Version 1's appendix repeats the first expression in its mechanism definition. Its proof invokes a scale with numerator \(2C\).

Version 2's proof invokes the second expression. Its internal reference to Equation (5) and Section 3.1 does not locate the actual noise formula. The Lean docstring correctly identifies Equation (7) of Section 3.2.

The experimental values are \(\gamma=0.5\), budget bounds 1 and 10, \(\delta=10^{-6}\), and unlearning threshold \(0.6\). The referenced [model configuration, Table 2](https://arxiv.org/html/2406.18972v1), confirms hidden width 4096.

### 4.2. Scoring definitions

**Lines 583 to 607, 628 to 653. Verdict OK on the intended domain.**

Write \(f_n(t)\) for the raw frequency and

\[
q_n(t)=\frac{f_n(t)}{\max_u f_n(u)}.
\]

With support threshold \(\tau\), the paper defines

\[
d(t)=\#\{n:q_n(t)\ge\tau\},
\]

\[
S_2(t)=
\frac1N\sum_{n=1}^N q_n(t)
\log\frac{N}{1+d(t)}.
\]

`peclContext` receives \(q_n(t)\) directly. It implements precisely this expression, including the non-strict threshold comparison.

`peclScore`, `peclBudget`, `peclTokenScore` and `peclTokenBudget` correctly implement

\[
S_1(t)=-\log p(t),
\]

\[
S(t)=1-\exp[-\gamma S_1(t)-(1-\gamma)S_2(t)],
\]

\[
\varepsilon(t)=1+9(1-S(t))^2.
\]

The specialized definitions use \(\gamma=1/2\). For \(p(t)>0\), this gives

\[
\varepsilon(t)=1+9p(t)e^{-S_2(t)}.
\]

Line 628 proves exactly this identity.

The Lean functions accept arbitrary real-valued arguments. They do not impose corpus realizability, positive predictive probabilities, normalization of the predictive distribution, or a positive number of tasks through their types. The examples must establish the relevant conditions separately.

The paper permits \(\tau\in(0,1)\) and gives \(0.2\) as an example. It does not prescribe \(0.2\) as a universal threshold.

**Replacement for lines 583 to 584:**

> `peclContext` takes the normalized task frequencies of one token as input. The paper uses a support threshold \(\tau\in(0,1)\) and gives \(0.2\) as an example. The constructions here use \(\tau=1/5\).

### 4.3. The three-token normalization problem

**Lines 49 to 53, 57 to 59, 139 to 145, 762 to 832. Verdict PROBLEM.**

This is the principal modelling issue in F3.

The example defines

```lean
peclExampleFreq = ![3/10, 3/10, 3/10, 3/10, 3/10, 0]
```

and assigns the same contextual-score construction to all three tokens.

For each nonempty task, the paper's normalization requires

\[
\max_t q_n(t)=1.
\]

Across the three supplied tokens, the maximum is \(0.3\) in each of the first five tasks. It is zero in the sixth task.

Consequently, these curves cannot simultaneously be the normalized frequencies of the entire three-token vocabulary in six nonempty tasks.

The Lean statements themselves are true. They prove positivity and normalization of the predictive probabilities, positivity of the scores, and the two privacy failures for the supplied contextual-score function.

They do not prove that the assigned frequency curves arise jointly from a corpus under Equation (4).

The report at lines 1613 to 1634 describes two distinguished tokens. It allows other vocabulary entries. Its construction avoids this problem.

#### Independent realization

I verified the following four-token construction in `Probes.lean:29-91`.

Use tokens \(A,B,C,D\). Take \(A,B\) to be non-stopwords.

| Task | Count of A | Count of B | Count of C | Count of D |
|---|---:|---:|---:|---:|
| First five tasks, before replacement | 30 | 30 | 100 | 0 |
| First task, after replacing one A by B | 29 | 31 | 100 | 0 |
| Sixth task | 0 | 0 | 0 | 100 |

Every task has maximum frequency 100. The normalized frequencies of \(A,B\) exceed \(0.2\) in exactly five tasks, before and after replacement.

Therefore

\[
S_2(A)=S_2(B)=0.
\]

The contextual-score function is unchanged by this replacement. I verified that equality for all four tokens.

Two positive predictive distributions are

\[
(1/9,1/3,5/18,5/18)
\]

and

\[
(4/9,1/3,1/9,1/9).
\]

Both sum to one. The pairwise Lean theorems apply directly. I checked instantiations for the two scale formulas and the two examples.

The paper-specific counterexamples therefore survive. The phrase “complete instance” overstates what the original three-token frequency construction establishes.

**Replacement for lines 49 to 53:**

> With scoring weight \(1/2\), two non-stopword tokens having predictive probabilities \(1/9\) and \(1/3\) and contextual scores zero receive budgets 2 and 4. The theorem `pecl_example` verifies the failure for an explicit three-point predictive distribution and supplied contextual scores. Corpus normalization is a separate modelling condition.

**Replacement for lines 57 to 59:**

> With scoring weight \(1/2\), predictive probabilities \(4/9\) and \(1/3\), and contextual scores zero, the budgets are 5 and 4. The theorem `pecl_4096_example` instantiates the result with an explicit predictive distribution.

**Replacement for lines 143 to 145:**

> The examples use six tasks and support threshold \(1/5\). Give each of the two distinguished tokens count 30 in the first five tasks and count zero in the sixth. Other vocabulary entries can attain maximum count 100 in each task. Replacing one distinguished token by the other in a first-five task preserves both support counts at five. Hence both contextual scores remain zero.

**Replacement for lines 762, 779 to 782 and 806 to 808:**

> The frequency vector specifies the normalized task frequencies of a distinguished token. The finite examples verify the predictive distribution, supplied contextual scores and privacy inequalities. They do not formalize the construction of a corpus realizing all frequency vectors jointly.

### 4.4. Adjacency, event orientation and the two readings

**Lines 38 to 40, 491 to 501, 609 to 619, 677 to 714. Verdict OK.**

Version 1 explicitly compares sequences differing at one token position. Version 2's Definition 1 permits inputs differing in one entry. Lemma 1 compares clipped embeddings associated with replacement tokens.

Fixing the preceding context and changing the current token is admissible. The counterexample uses the perturbed embedding at that position.

The library definition at `DPLean/Core/Indist.lean:106-107` is

```lean
∀ ⦃S⦄, MeasurableSet S → Q S ≤ c (P S)
```

for `Indist c P Q`.

Also, `DPLean/OneDirection/RandomShift.lean:21-29` gives

\[
H_\varepsilon(P,Q)\le\delta
\iff
\operatorname{Indist}(\operatorname{approx}(\varepsilon,\delta),Q,P).
\]

The two formal readings are correct.

| Definition | Mathematical statement |
|---|---|
| `PerTokenDPOwn` | \(M_t(S)\le e^{\varepsilon_t}M_{t'}(S)+\delta\) |
| `PerTokenDPOther` | \(M_t(S)\le e^{\varepsilon_{t'}}M_{t'}(S)+\delta\) |

They agree with Section 3.7 of the referee report.

Let

\[
P=N(m_1,4s^2I),\qquad Q=N(m_2,s^2I).
\]

The desired failure is

\[
P(S)>e^4Q(S)+10^{-6}.
\]

Its correct Lean statement is

```lean
¬ Indist (Curve.approx 4 (ENNReal.ofReal (1 / 10 ^ 6)))
    (noisyEmbedding s m₂)
    (noisyEmbedding (2 * s) m₁)
```

This is exactly lines 491 to 493.

Section 4.1 of the report, lines 2415 to 2418, reverses the measures. Its proposed target is false in dimension one with equal means.

Indeed, in that instance the density ratio of the narrow law to the wide law is

\[
\frac{q(y)}{p(y)}
=2\exp\left(-\frac{3(y-m)^2}{8s^2}\right)
\le2<e^4.
\]

The file proves the reverse inequality with \(\delta=0\) at lines 500 to 501. I independently instantiated it with the report's positive failure parameter in `Probes.lean:24-27`.

The file's orientation is correct.

### 4.5. Half-space counterexample

**Lines 44 to 53, 69 to 71, 298 to 344. Verdict OK.**

The chosen unit direction satisfies

\[
\langle u,m_1-m_2\rangle\le0.
\]

The event is

\[
S=\{y:\langle u,y-m_1\rangle\le-8s\}.
\]

It gives \(P(S)=\Phi(-4)\) and \(Q(S)\le\Phi(-8)\).

The report uses the opposite unit direction and the opposite half-space inequality. These describe equivalent constructions.

My numerical checks give

\[
\Phi(-4)\approx3.1671241833\cdot10^{-5},
\]

\[
e^4\Phi(-8)\approx3.3965293878\cdot10^{-14}.
\]

The elementary lower bound used in Lean is

\[
\frac1{30\cdot3^9}-2^{-28}
\approx1.6897834905\cdot10^{-6}>10^{-6}.
\]

The theorem quantifies over all means and all positive scales in every nontrivial finite-dimensional real inner-product space.

No separation of the two means is required.

At lines 677 to 685, the theorem proves failure for every budget up to the larger budget. It proves the necessary ordered failure. It does not assert both ordered failures in arbitrary dimension.

**Replacement for lines 49 to 51:**

> For every positive clipping radius and every embedding map, the ordered event inequality from the budget-2 token to the budget-4 token fails at every privacy level up to 4. This single ordered failure disproves both readings of the per-token guarantee.

### 4.6. Dimension 4096

**Lines 54 to 59, 73 to 75, 416 to 473, 548 to 579, 720 to 760. Verdict OK.**

The variance ratio is \(25/16\). The standard-deviation ratio is \(5/4\).

For the narrow distribution, the squared-radius threshold is 5000 in standardized coordinates. For the wide distribution, it is

\[
5000(4/5)^2=3200.
\]

The exponential-moment bounds give log probabilities bounded above by

\[
-500+2048\log(5/4)
\approx-43.0020069085<-37
\]

and

\[
320-2048\log(6/5)
\approx-53.3945483140<-52.
\]

The mean displacement in the second bound can only decrease the relevant negative exponential moment.

The two elementary discrepancy bounds at privacy level five are therefore

\[
1-e^{-37}-e^{-47}
\approx0.999999999999999915
\]

and

\[
1-e^{-52}-e^{-32}
\approx0.999999999999987336.
\]

Both exceed

\[
\frac{4999}{5000}=0.9998.
\]

The theorem `noisyEmbedding_4096_hockeyStick` proves both orders. `pecl_4096_not_indist` transfers the strict result to each claimed \(\varepsilon\le5\) and \(\delta'\le4999/5000\).

The scale continues to use \(10^{-6}\) as its calibration parameter. This distinction between calibration and claimed privacy parameters is correctly implemented.

### 4.7. Budget arithmetic and the pair 10 and 9

**Lines 60 to 61, 628 to 653. Verdict OK under the specialized scoring rule.**

When \(\gamma=1/2\) and \(S_2=0\),

\[
S=1-\sqrt p,\qquad \varepsilon=1+9p.
\]

The complete arithmetic is:

| Probability | Score | Budget |
|---|---:|---:|
| \(1/9\) | \(2/3\) | 2 |
| \(1/3\) | 0.422649730810374 | 4 |
| \(5/9\) | 0.254644007500070 | 6 |
| \(4/9\) | \(1/3\) | 5 |
| \(2/9\) | 0.528595479208968 | 3 |

These values agree with the Lean definitions.

For two distinct tokens at a common prefix, positive probabilities satisfy \(p_a+p_b\le1\). If both contextual scores are nonnegative,

\[
\varepsilon_a+\varepsilon_b
=2+9p_a e^{-S_2(a)}+9p_b e^{-S_2(b)}
\le11.
\]

The Lean theorem assumes precisely the necessary probability inequality. It does not need a separate distinctness hypothesis once that inequality is supplied.

The sum of 10 and 9 is 19. The pair is impossible under these hypotheses.

Section 3.4 of the report also observes that the normalized six-task model gives

\[
S_2\ge-\log(7/6).
\]

Even allowing negative contextual scores, the sum is at most \(2+9(7/6)=12.5\) under this scoring formula. This additional bound is outside the audited Lean module.

The stopword override is a separate operation. It can invalidate the algebraic identification of the final score with the unfiltered fused score.

**Replacement for lines 60 to 61:**

> With scoring weight \(1/2\), budget bounds 1 and 10, and the unfiltered scoring formula, two distinct tokens of positive probability at a common prefix have budgets summing to at most 11 whenever both contextual scores are nonnegative. Hence these assumptions exclude the pair 10 and 9.

**Replacement for line 132:**

> For the unfiltered experimental scoring rule with nonnegative contextual scores, the pair 10 and 9 is impossible at one prefix. The actual experimental scores and any filtering overrides were not independently examined.

### 4.8. Version verdicts and modelling choices

**Lines 84 to 145.**

The modelling table reproduces all twenty choices listed in Section 3.3 of the report. Its coverage of adjacency, observation, noise covariance, budget allocation, clipping, model width and unlearning is correct.

Four qualifications are needed.

**First, the positive-score examples require tokens unaffected by stopword filtering.**

Version 1 explicitly describes a filtering operation assigning stopwords score zero. The unfiltered Lean score theorem alone cannot establish that a token survives this operation.

Replacement for lines 12 to 14 and 139 to 140:

> The counterexamples use two non-stopword tokens whose positive fused scores are preserved by any filtering step. The noise rule therefore applies to both tokens. The counterexamples are independent of the treatment of zero-score tokens.

**Second, the contextual inputs require joint normalization.**

Replacement addition to the modelling table:

> Normalized task frequencies are supplied directly to `peclContext`. A corpus realization must have a positive maximum count in each task and must attain normalized frequency one there. The two distinguished tokens can share the stated frequency vectors when other vocabulary entries supply those maxima.

**Third, example A is a Gaussian illustration with additional feasibility issues.**

The present version rows concentrate on the zero-score noise instruction. The scoring obstruction also matters.

Replacement for lines 89, 96, 100 and 104:

> Example A compares Gaussian laws calibrated with budgets 10 and 9 and numerator \(2C\). Version 1 uses numerator \(C\). In the later versions, applying the Gaussian rule at score zero depends on the interpretation of the text. The unfiltered experimental scoring equations also exclude this budget pair under the assumptions of `peclTokenBudget_add_le`. We have no evidence that the pair occurred in an experiment.

**Fourth, example D requires an explicit scoring coefficient.**

Equal budgets nine cannot arise from the experimental coefficient and two nonnegative contextual scores. Their sum would be 18.

The report at lines 2196 to 2212 uses an admissible alternative coefficient.

Take

\[
p_a=p_b=1/3,\quad S_2(a)=S_2(b)=0,\quad
\gamma=\frac{\log(9/8)}{2\log3}
\approx0.053605369642814.
\]

Then

\[
\varepsilon_a=\varepsilon_b
=1+9(1/3)^{2\gamma}=9.
\]

Both fused scores are positive.

Replacement for lines 92, 99, 103 and 107:

> Example D uses two non-stopword tokens with predictive probabilities \(1/3\), contextual scores zero, and scoring coefficient \(\log(9/8)/(2\log3)\). This permitted coefficient gives two positive scores and equal budgets 9. The clipped embeddings are antipodal with norm \(C\), and \(\delta=10^{-6}\). The example uses the general scoring-coefficient range.

**Example C.**

The deterministic-versus-continuous argument is valid whenever the adjacency comparison includes both tokens and the zero-score output receives no noise.

Version 1 contains the explicit replacement inequality and the stopword instruction. The positive-score token can occupy the left side, providing a defined finite budget. The continuous distribution assigns probability one to the complement of the deterministic output.

For the later versions, the treatment of undefined endpoint budgets remains interpretation-dependent. The published Table 3 qualification comes from the supplied report at lines 1509 to 1521.

Replacement for lines 98, 102 and 106:

> Under the instruction that a zero-score token receives no noise, replacing it by a positive-score token gives a deterministic law and a continuous law. The event inequality fails for any finite budget and \(\delta<1\) whenever the guarantee covers that comparison. The later versions require separate treatment of the zero-score endpoint.

### 4.9. The common-scale theorem

**Lines 62 to 65, 77 to 78, 839 to 929. Verdict OK, with two prose corrections.**

The common-scale theorem requires

\[
C>0,\qquad 0<\delta<1,\qquad
0<\varepsilon_0\le1,\qquad
\forall t,\ \varepsilon_0\le\varepsilon(t).
\]

The mechanism uses

\[
\sigma=\frac{2C\sqrt{2\log(1.25/\delta)}}{\varepsilon_0}.
\]

Clipping gives pairwise mean distance at most \(2C\). The Gaussian guarantee at the common lower budget transfers to each token's budget by monotonicity.

The specialized theorem uses \(\varepsilon_0=1\). The algebraic square in `peclBudget` guarantees the lower bound one, even for unrestricted real inputs to the score function.

The theorem does not certify the accuracy of this alternative or its optimality.

**Lines 62 to 65.** The lower budget must be positive. “Must get the same noise” could also suggest identical random draws or a mathematical necessity result. The theorem proves sufficiency of a common scale.

Replacement:

> Let \(0<\varepsilon_0\le1\) be a lower bound on all token budgets. Adding Gaussian noise with common standard deviation \(2C\sqrt{2\log(1.25/\delta)}/\varepsilon_0\) to every clipped token embedding, including zero-score tokens, gives both per-token guarantees for \(C>0\) and \(0<\delta<1\).

**Lines 77 to 78.** `gaussian_mechanism_approx` supplies an upper guarantee at the sensitivity bound. Exactness for a particular pair requires its actual distance.

Replacement:

> The library theorem `gaussian_mechanism_approx` gives the Gaussian profile bound at sensitivity \(2C\). The proof bounds this profile by \(\Phi(-(z-\varepsilon/(2z)))\), which is at most \(\delta\) for \(0<\varepsilon\le1\) and \(z=\sqrt{2\log(1.25/\delta)}\).

### 4.10. Equal-scale numerical statements

**Lines 157 to 161. Verdict OK, with a labelling improvement.**

For antipodal clipped embeddings, the distance is \(2C\). Put

\[
z=\sqrt{2\log(1250000)}
\approx5.298802526850474.
\]

The normalized distance is \(\varepsilon/z\) under the later scale and \(2\varepsilon/z\) under the v1 scale.

| Version | Budget | Recomputed numerical failure parameter |
|---|---:|---:|
| v2 and published | 1 | \(3.199912819141075\cdot10^{-9}\) |
| v2 and published | 9 | \(1.124376406494347\cdot10^{-6}\) |
| v1 | 1 | \(7.659748259688922\cdot10^{-4}\) |
| v1 | 9 | \(0.115138701807685\) |

All three decimals printed in the module are correct to their displayed precision.

The budget-one calculation is a fixed-budget calibration comparison. A finite unfiltered score strictly below one gives a budget strictly greater than one. The numerical calculation does not establish that budget one occurs under those scoring equations.

The phrase “the true value is” should explicitly indicate approximation.

Replacement:

> For antipodal clipped embeddings of norm \(C\) and calibration target \(10^{-6}\), numerical evaluation of the exact Gaussian profile gives approximately \(3.1999\cdot10^{-9}\) at fixed budget 1 and \(1.12437640649\cdot10^{-6}\) at fixed budget 9 under the later scale. Under the v1 scale, the corresponding value at fixed budget 1 is approximately \(7.6597\cdot10^{-4}\). These numerical evaluations are outside the Lean theorems.

### 4.11. What remains valid and what the experiments establish

**Lines 21 to 22, 147 to 155, 163 to 180. Verdict OK.**

The following claims agree with the paper and Section 3.13 of the report.

* Lemma 1's sensitivity bound follows from clipping and the triangle inequality.
* Lemma 2's conditional score bound holds for finite nonnegative constituent scores and a coefficient in \([0,1]\).
* Equation (3) alone does not ensure nonnegative contextual scores. Support in all \(N\) tasks produces the negative logarithm \(\log(N/(N+1))\).
* Corollary 1's budget range follows from its score hypothesis.
* The sequence-level composition argument remains uncertified.
* A failure for a released coordinate also defeats the corresponding full-release guarantee by projection.

The file makes no claim that an actual token was recovered, that a trained model was attacked, or that the illustrated predictive probabilities occurred during training.

Its statements about accuracy, backward transfer, unlearning and extraction success agree with the report.

The introduction also explicitly acknowledges its reliance on the referee report. That disclosure is accurate for the original formalization.

**Replacement for lines 165 to 173, incorporating the modelling qualifications:**

> Proposition 1 of the EMNLP 2026 version states a per-token approximate local differential privacy guarantee for the perturbed embedding. The inequality as printed fails for these parameters. Take dimension 4096, \(\delta=10^{-6}\), scoring coefficient \(1/2\), and two non-stopword tokens with predictive probabilities \(4/9\) and \(1/3\) at a common prefix. Both tokens can have contextual score zero in a six-task corpus. Their budgets are 5 and 4. Their Gaussian standard deviations have ratio \(5/4\). At privacy level 5, the hockey-stick divergence exceeds \(0.9998\) in both directions. The printed proof invokes a Gaussian calibration for common covariance. The token-dependent covariances require a separate privacy analysis. This counterexample concerns the stated embedding release. It establishes no conclusion about the reported empirical results or the privacy profile of a particular trained model.

### 4.12. Prior art

**Lines 182 to 197. Verdict PROBLEM for the theorem number.**

I checked [arXiv 2309.01243v4](https://arxiv.org/html/2309.01243v4).

The HTML labels the general expectation representation **Lemma 1**. It labels the representation using two generalized chi-square distribution functions **Theorem 4.1**.

The result assumes positive-definite covariance matrices. All the positive-scale Gaussian examples here satisfy that condition.

The supplied report calls this Theorem 1. The HTML numbering differs. A section-qualified citation avoids ambiguity between renderings.

Replacement for lines 186 to 189:

> Wei, Lu, Magdon-Ismail and Zikas, arXiv 2309.01243v4, give an exact privacy-spectrum representation for Gaussian distributions with positive-definite covariance matrices. Section 4.1, Theorem 4.1 in the HTML version, expresses the spectrum through two generalized chi-square distribution functions. The unequal-scale isotropic case follows by specialization.

The other precedents are correctly identified.

* [Generalized PTR](https://arxiv.org/html/2301.00301v1) studies data-dependent privacy analysis and compares Gaussian distributions with differing covariance matrices.
* [The Relative Gaussian Mechanism](https://arxiv.org/html/2308.15250v2), Appendix A.2, Lemma 2, gives the unequal-isotropic-variance Rényi formula under its finiteness condition.
* [Average-Case Averages](https://arxiv.org/html/1906.02830v1) supplies relevant smooth-sensitivity background.

The dates in lines 187 to 195 agree with the arXiv submission histories.

The general Gaussian phenomenon is known. The common-scale alternative is also established Gaussian mechanism theory. The paper-specific counterexample is the finding for which the report located no precedent.

Replacement for lines 184 and 197:

> The privacy analysis of Gaussian mechanisms with input-dependent covariance is established prior work. A common noise scale calibrated to a public sensitivity bound is also a known sufficient construction. We did not find a previous report of the failure of this particular printed per-token inequality in the sources searched.

## 5. Numerical labelling audit

| File and lines | Quantity | Status |
|---|---|---|
| F1:35 to 41 | Orders 2 and 4, dimension 3, radii 3 and 2, multiplier bound \(9/5\), moment bounds | Lean theorems |
| F1:39 | Explicit radius threshold | Lean theorem |
| F1:42 | \(1.825583988\ldots\) | Correctly labelled numerical |
| F1:55 | Cubic expansion | Correct explanatory algebra. Lean proves the needed inequalities directly. |
| F1:67 to 70 | General Gram and dimension asymptotics | Explicitly identified as external mathematical results |
| F2:31 to 32 | Budgets 8 and 10 and the two comparisons at \(10^{-5}\) | Lean theorems |
| F2:42 | \(3.78686019316<E_*<3.78686019317\) | Lean theorem |
| F2:46 to 47 | \(1.01<c_*(1)<1.0101\) | Lean theorem |
| F2:57 | 40 and 41 series terms, 20 digits of \(\pi\) | Verified proof parameters |
| F2:66 | \(8.41977,\ 0.79706,\ 2.26537,\ 0.89623\) | Correctly labelled numerical |
| F3:44 to 75 | Scale ratios, budgets, probability comparisons and \(4999/5000\) | Lean theorems or intermediate certified bounds |
| F3:86 to 107 | Examples A, C and D | External report findings. Line 110 explicitly excludes them from the Lean results. |
| F3:126 to 135 | Experimental parameters and dimension | Source facts and modelling choices |
| F3:159 to 161 | Three Gaussian profile decimals | Correctly identified as script evaluations. Explicit approximation signs would improve precision. |
| F3:169 | \(0.9998\) | Exact decimal representation of the Lean lower bound \(4999/5000\) |

I found no unlabelled numerical estimate presented as a certified Lean decimal result. The three-token corpus realizability claim and the citation to Balle and Wang's Theorem 4 require independent corrections despite the accuracy of the numerical calculations.