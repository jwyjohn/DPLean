# codex review (lean audit b3: users across silos, patients with many records), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review; they differ from the line numbers in this repository. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Finding |
|---|---|---|
| U1. Printed privacy formula | OK | `sunPrintedEps` matches Theorem 3 in the v3 HTML, including both logarithmic terms. |
| U1. Counterexample | OK | The concrete example is admissible. The general theorem covers every positive number of rounds. |
| U1. Adjacency | PROBLEM | The prose needs to distinguish arbitrary replacement, zero-valued records and removal with a fixed roster. |
| U1. Sensitivity extrema | OK | Both maxima are attained by explicit neighbouring datasets. |
| U1. Empty silo | PROBLEM | The necessity of another user holds for `sunGD`. An unrestricted measurable training rule need not satisfy it. |
| U1. Exact GDP parameter | PROBLEM | The upper bound is general. The two `IsLeast` statements fix a particular training rule. The prose needs those quantifiers. |
| U1. Repair | OK | The corrected leading term is \(2T\alpha/\sigma^2\). The proof establishes the approximate DP inequality directly. |
| U1. Version and modelling tables | PROBLEM | The choices from the report are covered. Some protocol assumptions and the v2 HTML numbering need clarification. |
| U1. Remaining published guarantees | PROBLEM | The description of the existing ULDP-AVG formalization is too broad. |
| U1. Numerical examples | OK | All four rows reproduce at the displayed precision. |
| U1. Prior art | OK | The partly known verdict agrees with Section 2.9. |
| U2. Distributional model | PROBLEM | The aligned example and the scope of the worst-case claim need clearer separation. Positive parameter assumptions are missing. |
| U2. Convergence bounds | OK | Both directions have the correct error bounds. |
| U2. Exact Rényi divergence | OK | The minimum is attained. Every fixed real order greater than one diverges. |
| U2. Uniform epsilon and conversion | OK | The conversion diverges uniformly over orders and valid bounds. One finite true epsilon works for every admissible record count. |
| U2. Interpretation of the separation | PROBLEM | The prose claims more about privacy accountants and convergence of privacy costs than the formal statements establish. |
| U2. KL bound and monotonicity | OK | The entropy integrand is integrable. Lean proves nondecreasing Rényi divergence. |
| U2. Numerical examples | PROBLEM | The removal gap is approximately \(0.0001864782\). The displayed \(0.00018\) comes from grid integration. |
| U2. Prior art | OK | The verdict agrees with Section 4.7. |
| U3. Strict TV comparison | OK | The proof covers \(0<m\le K\), including \(m=K\). |
| U3. Unique removal crossing | OK | Both crossing statements have the intended quantifiers and strict inequalities. |
| U3. Addition and two-sided curves | OK | The equality region and the strict comparison are correct. |
| U3. Proof description | PROBLEM | The threshold coordinates, interpolation endpoints and domain of the weight quotient need clarification. |
| U3. Numerical examples | OK | Both crossing levels and both corresponding delta values reproduce. |
| U3. Prior art | OK | The qualified novelty claim agrees with Section 5.6. |
| U3. Private declarations | PROBLEM | Sixteen private declarations create a maintenance dependency. |
| Lean verification | OK | All three files checked separately. All 76 public theorems use only the three standard Lean axioms. |

## 1. `DPLean/Sampling/SiloUserNaive.lean`

### 1.1. Published statement and formula

**Lines 10 to 26, 577 to 580.**

I checked the [arXiv v3 HTML](https://arxiv.org/html/2308.12210v3), including Sections 2.1, 2.2, 3.1, 3.2 and 3.3, Algorithm 1, and Appendix D.1. The [version history](https://arxiv.org/abs/2308.12210) identifies v3 as the revision of 16 June 2024.

Theorem 3 gives

\[
\epsilon_{\mathrm{print}}
=
\frac{T\alpha}{2\sigma^2}
+\log\frac{\alpha-1}{\alpha}
-\frac{\log\delta+\log\alpha}{\alpha-1}.
\]

`sunPrintedEps` reproduces this expression exactly.

The conversion in Section 2.2 takes an RDP bound \(\rho\) to

\[
\rho+\log\frac{\alpha-1}{\alpha}
-\frac{\log\delta+\log\alpha}{\alpha-1}.
\]

Appendix D.1 uses \(\rho=T\alpha/(2\sigma^2)\). Both parts of the printed calculation are represented correctly.

There is a separate notation issue in the paper's HTML definition of Rényi divergence. The accompanying text places the expectation under the first distribution while displaying the likelihood ratio to power \(\alpha\). The conventional moment is taken under the second distribution. This issue has no bearing on the direct counterexample to the approximate DP inequality.

The v3 HTML algorithm confirms the following details.

| Quantity | Printed algorithm | Lean |
|---|---|---|
| Server update | Addition of the scaled average | Lines 170 to 171 |
| Local gradient | Unbiased for the silo objective | Lines 161 to 166 use its exact empirical mean |
| Local update | \(x_t-x_s\) | Line 166 |
| Clipping | Whole update, radius \(C\) | Line 181 |
| Per-silo noise covariance | \(\sigma^2 C^2\lvert S\rvert I\) | Line 180 |
| Released aggregate | Sum of noisy updates | Line 182 |

The HTML algorithm numbers the local update, clipping and noise as lines 13, 14 and 15. The report gives the typeset numbering as 12, 13 and 14.

### 1.2. Admissibility of the counterexample

**Lines 38 to 42, 494 to 565, 918 to 968.**

The concrete theorem satisfies the applicable assumptions.

* There are two silos.
* Both users have records in both silos.
* The protected user's identity and record count are preserved under replacement.
* The dimension is one.
* The exact empirical gradient satisfies the unbiasedness requirement.
* The theorem permits one local epoch.
* The privacy theorem places no applicable upper bound on the learning rates.
* The theorem permits \(\alpha=2\) and \(\delta=1/4\).

The convergence assumptions elsewhere in the paper concern ULDP-AVG. They do not exclude the linear loss from Theorem 3.

`sun_printed_fails` quantifies over \(T\ge1\), \(Q\ge1\), \(C>0\), \(\eta_g>0\), arbitrary initial models and nonempty finite silo types.

For every positive integer \(T\),

\[
\sigma=\frac{\sqrt T}{2}>0,\qquad
\epsilon_{\mathrm{print}}=4.
\]

The paper requires at least two silos. The Lean theorem additionally permits one silo. Restricting it to at least two gives a counterexample within the paper's range for every \(T\ge1\).

The paper mentions numerical optimization over \(\alpha\). Its displayed guarantee quantifies over every \(\alpha>1\). The witness at \(\alpha=2\) is sufficient. Minimizing the printed epsilon can only make the claimed inequality stronger.

**Replacement for lines 38 to 42**

> With two silos, one local step, initial model zero, global learning rate one, \(T=C=1\), \(\sigma=1/2\), \(\alpha=2\) and \(\delta=1/4\), the inequality as printed fails for these parameters under replacement. More generally, the same failure holds for every \(T,Q\ge1\), \(C>0\), positive global learning rate and \(\sigma=\sqrt T/2\), with the local learning rate \(2C\). This includes every silo count permitted by the paper.

### 1.3. Adjacency and the public roster

**Lines 12 to 15, 86 to 107, 151 to 157, 481 to 503, 732 to 746.**

The [v3 ULDP definition in Section 3.2](https://arxiv.org/html/2308.12210v3) permits a difference in the records of at most one user across the complete database.

`SunReplace` expresses that relation on a fixed roster with at least one registered user. It permits arbitrary new lists for the selected user. Those lists can have different lengths. They can also be unchanged.

`SunRemove` is a directed special case. All lists for the selected user become empty. The user remains registered.

`SunZeroOut` is another directed special case. Each existing protected record becomes the record value zero. The record slots remain present.

The replacement and zero-valued witnesses satisfy the stated one-user difference. Neither witness requires a decision about the registration of absent users.

The removal witness depends on that decision. The paper assumes that participants know the user count. It does not fully specify the treatment of a registered user without records.

The docstring already discloses the fixed-roster condition. Its sentence about independence from any reading is too categorical.

`SunZeroOut` also deserves a distinction from the contribution removal used in the ULDP-AVG argument. A zero-valued record still participates in the empirical mean.

**Replacement for lines 12 to 15**

> The inequality as printed fails for these parameters under replacement of one user's records and under replacement by zero-valued records. Both examples preserve the user identities and record counts. The removal example assumes that a user with no remaining records stays on the public roster. The paper leaves this convention unspecified.

**Replacement for the documentation at lines 481 to 483**

> `SunReplace` permits arbitrary changes to the record lists of at most one registered user across all silos. The concrete replacement example preserves every list length.

**Replacement for the corresponding table entries at lines 96 to 99**

> The replacement and zero-valued examples satisfy the paper's stated one-user difference. Removal assumes a fixed registered roster. Disclosure of a changed user count is outside the formal model and can itself distinguish the inputs.

### 1.4. Sensitivity and the empty-silo statement

**Lines 30 to 32, 292 to 296, 749 to 792.**

Both `IsGreatest` statements use appropriate sets.

| Theorem | Set being maximized | Finding |
|---|---|---|
| `sun_silo_sens_isGreatest` | Norm differences of one clipped update over adjacent datasets | Correct |
| `sun_sum_sens_isGreatest` | Norm differences of summed clipped updates over adjacent datasets | Correct |

Each set fixes the scalar linear training rule, the learning rate \(2C\), the number of local steps, the current model and the selected adjacency relation.

The proof supplies actual neighbouring datasets through `sun_ex_neighbour`. The same protected user changes in all silos. This matters for attaining the sum bound.

The sum theorem also permits an empty silo type. Its maximum is then zero. The privacy theorems require nonempty silos.

`sun_only_user_removed` proves a narrower claim. It assumes that every record list in the resulting silo is empty. It evaluates `sunGD`, whose empty empirical gradient is zero.

I checked the unrestricted interpretation separately in Lean. `scratch/night8/codex_l8_b3/Scope.lean`, lines 10 to 21, constructs a measurable `SunRule` returning \(C\) on a nonempty input and \(-C\) on an empty input. It attains displacement \(2C\) with one user.

**Replacement for lines 30 to 32**

> Each clipped silo update can change by at most \(2C\), and their sum can change by at most \(2C\lvert S\rvert\). The two-user linear example attains both bounds for each of the three relations. For the full-gradient rule `sunGD`, removal leaving a silo empty changes its clipped update by at most \(C\).

### 1.5. Exact GDP parameter

**Lines 33 to 37, 153 to 197, 299 to 348, 795 to 861.**

`sun_transcript_gdp` and `sun_final_gdp` establish the general upper bound.

Their hypotheses include positive \(C,\sigma\), a nonempty finite silo type, finite-dimensional real model space, a probability law for the randomness and `SunMeas L`.

`SunMeas` requires measurability in the random seed and current model. It contains no privacy hypothesis.

`SunRule` receives the entire database. Its type does not enforce silo locality. The upper bound therefore covers an even broader collection of measurable rules. The attaining `sunGD` example uses only records from its own silo.

The common random seed can encode all local randomness. Its law is fixed across datasets. The Gaussian noises are generated independently through the round kernels.

The two `IsLeast` sets are

\[
\{\mu:\ \forall D,D',\
  \operatorname{Adj}(D,D')\Rightarrow
  \operatorname{Indist}(\operatorname{gdp}(\mu),M(D),M(D'))\}.
\]

Each set fixes `sunGD sunLin (2 * C) Q`, two registered users, scalar records and a deterministic local seed.

Both sets contain the claimed parameter by the general upper bound. The explicit Gaussian witnesses exclude every smaller parameter. The minimum is therefore genuine.

The transcript lower bound follows by mapping the transcript to the final model. A smaller transcript parameter would contradict `sun_final_isLeast`.

The universal sharpness claim follows by combining these results. Each individual `IsLeast` theorem concerns the fixed example.

**Replacement for lines 33 to 37**

> For \(C,\sigma>0\), every measurable training rule with a common randomness law satisfies the aggregate-transcript and final-model GDP bound \(2\sqrt T/\sigma\). The scalar two-user linear example attains this bound for every \(T,Q\ge1\) and every nonzero global learning rate. Consequently this is the smallest universal GDP parameter for the stated class of mechanisms.

**Replacement for lines 155 to 157**

> `SunRule` receives the database, silo index, round, random seed and current model. The upper bound allows any measurable dependence on these inputs. The example uses only the records of the selected silo.

### 1.6. Concrete event and repair

**Lines 43 to 58, 583 to 687, 866 to 907, 973 to 994.**

The example's final laws are

\[
N(x_0+\eta_gTC,T(\eta_g\sigma C)^2),
\qquad
N(x_0-\eta_gTC,T(\eta_g\sigma C)^2).
\]

Their standardized separation is \(2\sqrt T/\sigma\).

The argument order in the failure theorem is correct. `DPLean/Core/Indist.lean`, lines 104 to 107, defines `Indist c P Q` by bounding \(Q(A)\) in terms of \(P(A)\). Consequently `¬ Indist ... P' P` expresses the intended violation.

`sun_repair` proves the approximate DP guarantee for the aggregate transcript for any two datasets. The final-model guarantee follows by postprocessing.

The coefficient calculation in `sun_coeff` establishes equality for the moment upper bound. The actual optimal Gaussian delta can be strictly smaller.

`sun_repair` allows every \(\delta>0\). Its event inequality also permits negative epsilon. Under the convention that published DP parameters must be nonnegative, the reported epsilon can be replaced by its maximum with zero.

**Replacement for lines 43 to 44**

> For \(C,\sigma>0\), \(\alpha>1\) and \(0<\delta<1\), evaluating the printed expression at \(\sigma/2\) gives a valid event inequality for the aggregate transcript and its final-model postprocessing. The leading term becomes \(2T\alpha/\sigma^2\).

**Replacement for lines 57 to 58**

> For the Gaussian pair with separation \(2\sqrt T/\sigma\), the likelihood-ratio moment is explicit. The repaired epsilon makes the resulting moment upper bound equal to \(\delta\).

### 1.7. Version-specific claims and modelling choices

**Lines 60 to 107.**

The modelling table covers every choice listed in Section 2.3 of `reviews/codex_scan8_train_check.md`, lines 118 to 143.

The protocol assumptions from Section 2.2 deserve explicit inclusion.

| Source | Verification |
|---|---|
| arXiv v1 | Theorem 1 and Algorithm 3 according to the report |
| arXiv v2 typeset | Theorem 1 and Algorithm 1 according to the report |
| arXiv v2 HTML | Theorem 3 and Algorithm 1, independently checked |
| arXiv v3 typeset | Theorem 1 and Algorithm 1 according to the report |
| arXiv v3 HTML | Theorem 3 and Algorithm 1, independently checked |
| PVLDB 2024 | Theorem 1 and Algorithm 1 according to the report |

The [v2 HTML](https://arxiv.org/html/2308.12210v2) also contains the same epsilon formula, adjacency definition, clipping rule and noise variance. Appendix C.1 uses the same sensitivity argument.

I verified the [v1 publication record](https://arxiv.org/abs/2308.12210v1) and the [journal publication record](https://pubmed.ncbi.nlm.nih.gov/39949551/). Their full HTML texts were unavailable through the accessible readers. A separate journal HTML request was blocked by the sandbox, and its approval request failed. I used the supplied report for those version-specific mathematical verdicts. I did not open a PDF.

**Replacement for the introduction to the version table**

> The version-specific findings below follow Section 2.1 of the referee report. The baseline privacy statement is Theorem 3 in both the v2 and v3 HTML renderings and Theorem 1 in their typeset versions. The baseline appears as Algorithm 3 in v1 and Algorithm 1 in v2 and v3. For the stated replacement and zero-valued examples, the inequality as printed fails for these parameters.

**Additional sentence for lines 86 to 105**

> The paper assumes completed record linkage, shared user identifiers, known user and silo counts, protocol-following participants and no collusion. We model the exact aggregate and the final model. The theorem requires at least two silos, and the Lean upper bounds also cover one silo.

### 1.8. What stays valid

**Lines 109 to 130.**

The [v3 HTML, Section 3.4 and Appendix D.3](https://arxiv.org/html/2308.12210v3), supports the distinction between whole-silo clipping and weighted per-user clipping.

The conditional ULDP-AVG argument in Section 2.8 of the report is sound.

For nonnegative user weights summing to one, the removed contribution has norm at most

\[
\sum_s w_{s,u}C=C.
\]

The summed noise covariance is \(\sigma^2C^2I\).

`DPLean/Literature/PrivacyUnits.lean`, lines 600 to 625, establishes a one-round central Gaussian result for weighted clipped vectors. Its noise parameter denotes the standard deviation directly. The corresponding value in the paper's notation is \(\sigma C\).

That theorem does not formalize the complete distributed training procedure or its multi-round RDP accounting.

The qualifications concerning the group-privacy baseline, cryptographic claims and trained-model leakage agree with the report.

**Replacement for lines 111 to 117**

> Section 2.8 of the report establishes the ULDP-AVG accounting argument under a fixed roster and normalization, nonnegative weights summing to one for each user, and removal of the protected user's clipped contributions with all other contributions unchanged. The resulting user sensitivity is at most \(C\). The same calculation applies to the per-user SGD variant under the corresponding assumptions. `uldp_user_and_silo` formalizes the one-round central Gaussian guarantee for weighted clipped vectors. Under replacement, opposite contributions can differ by \(2C\).

### 1.9. Numerical audit

**Lines 38 to 55 and 76 to 84.**

The exact gradient calculations are correct.

| Records in one silo | Mean gradient | Clipped update |
|---|---:|---:|
| \(3,-1\) | \(1\) | \(C\) |
| \(-1\) | \(-1\) | \(-C\) |
| \(-1,-1\) | \(-1\) | \(-C\) |
| \(0,-1\) | \(-1/2\) | \(-C\) |

For the concrete instance, the printed epsilon is exactly \(4\). The final variances are exactly \(1/4\).

My independent numerical calculation gives

\[
\begin{aligned}
Q([1,\infty))&\approx0.00003167124183,\\
P(A)-e^4Q(A)&\approx0.4982708088,\\
1/2-e^{-4}&\approx0.4816843611.
\end{aligned}
\]

The exact inequalities concerning these quantities are certified in Lean.

I recomputed the four numerical rows with 70-digit working precision. The optimization equation was

\[
\frac{T}{2\sigma^2}(\alpha-1)^2+\log(\alpha\delta)=0.
\]

The repaired expression was minimized separately.

| \(T\) | \(\sigma\) | Optimal printed \(\alpha\) | Printed \(\epsilon\) | Actual \(\delta\) | Repaired \(\epsilon\) |
|---:|---:|---:|---:|---:|---:|
| 1 | 5 | 21.545969 | 0.7943148 | 0.00516626 | 1.6927338 |
| 10 | 5 | 7.873647 | 2.8136322 | 0.02003565 | 6.2080537 |
| 100 | 5 | 3.272379 | 10.7248241 | 0.18303109 | 25.9193517 |
| 100 | 10 | 5.431850 | 4.7283870 | 0.04283623 | 10.7248241 |

All rows use \(\delta=10^{-5}\). Every displayed decimal in the docstring rounds correctly.

The table is adequately identified as an uncertified numerical calculation. The phrase “at the best \(\alpha\)” could be more precise.

**Replacement for lines 76 to 79**

> The following numerical calculations use \(\delta=10^{-5}\). We minimize the printed and repaired expressions separately over real \(\alpha>1\). The middle column evaluates the exact Gaussian privacy profile numerically at the minimizing printed epsilon. These four examples are outside the Lean counterexample theorem.

The experimental values \(\sigma=5\) and \(\delta=10^{-5}\) at line 121 are confirmed by Section 5.2 of the paper. They are reported experimental settings.

### 1.10. Prior art

**Lines 132 to 137.**

The partly known classification is correct.

[How to DP-fy ML, Section 5.6](https://arxiv.org/html/2303.00654) describes reversal of a clipped microbatch average and the associated \(2C\) sensitivity under add-or-remove adjacency. Its [first submission](https://arxiv.org/abs/2303.00654) was in March 2023.

[DP-BREM, Lemma 2](https://arxiv.org/html/2306.12608v4) contains a sensitivity expression involving \(2C\).

The report's search supports a qualified statement about the specific ULDP-NAIVE counterexample. It does not establish priority for the sensitivity observation.

**Publication wording for lines 134 to 137**

> This observation is partly known. How to DP-fy ML, Section 5.6, describes the \(2C\) sensitivity of a clipped microbatch average under add-or-remove adjacency. DP-BREM, Lemma 2, also gives a sensitivity bound involving \(2C\). We did not find a published correction of the specific ULDP-NAIVE privacy inequality.

## 2. `DPLean/Sampling/RecordCountLimit.lean`

### 2.1. Model and worst-case scope

**Lines 7 to 16, 75 to 96, 215 to 246, 682 to 736, 1052 to 1062.**

`recordStep` is faithful to the aligned scalar model.

`DPLean/Core/Sampling.lean`, lines 59 to 63, defines the inclusion bits as a product measure. `DPLean/OneDirection/Mixtures.lean`, lines 127 to 130, adds the selected contributions and Gaussian noise.

Consequently

\[
P_K=\mathcal L(CJ_K+\sigma Z),
\qquad J_K\sim\operatorname{Bin}(K,m/K),
\]

with independent standard normal \(Z\).

`poissonStep` replaces the count distribution with \(\operatorname{Pois}(m)\). `recordStep_apply` establishes the finite mixture identity.

The one-step worst-case claim has supporting theorems in `DPLean/OneDirection/GroupStep.lean`, lines 209 to 240.

* `dominates_groupStep_remove` proves domination in the removal direction.
* `dominates_groupStep_add` proves domination in the addition direction.
* `groupStep_reaches` realizes the pair by projection along a unit vector.

These are hockey-stick domination statements. The main Rényi results in this file concern the specified scalar pair. They do not quantify over every vector-gradient mechanism.

`groupStep_curve_le` concerns one vector-valued step in the removal direction. It assumes at most \(K\) protected records and a norm bound on their contributions.

The module also needs explicit positivity conditions. With \(m=0\) or \(C=0\), the distributions coincide and the divergence claim fails. With \(K<m\), the expression \(m/K\) is outside the probability range. With \(\sigma=0\), the standardized Gaussian formulas lose their intended interpretation.

**Replacement for lines 7 to 16**

> Fix \(m,C,\sigma>0\), an integer \(T\ge1\), and an integer \(K\ge m\). Sample each of the user's \(K\) records independently with probability \(m/K\). We study the aligned scalar pair \(P_K=\mathcal L(CJ_K+\sigma Z)\) and \(Q=N(0,\sigma^2)\), where \(Z\) is independent of \(J_K\sim\operatorname{Bin}(K,m/K)\). This pair attains the worst one-step directed hockey-stick profiles for groups of at most \(K\) records with contributions of norm at most \(C\). The limit replaces \(J_K\) by a Poisson count of mean \(m\). The multi-step results below concern independent products of these laws.

### 2.2. Convergence and error bounds

**Lines 25 to 27, 249 to 275, 305 to 366.**

The two convergence theorems have the intended orientations.

Writing \(P_\infty\) for the Poisson mixture, the removal theorem establishes

\[
\left|
H_{e^\epsilon}(P_K^{\otimes T},Q^{\otimes T})
-H_{e^\epsilon}(P_\infty^{\otimes T},Q^{\otimes T})
\right|
\le \frac{Tm^2}{K}.
\]

The addition theorem establishes

\[
\left|
H_{e^\epsilon}(Q^{\otimes T},P_K^{\otimes T})
-H_{e^\epsilon}(Q^{\otimes T},P_\infty^{\otimes T})
\right|
\le e^\epsilon\frac{Tm^2}{K}.
\]

Each theorem supplies both inequalities needed for an absolute difference bound. The underlying quantities are finite probabilities.

The proof correctly uses the one-bit bound

\[
p(1-e^{-p})\le p^2
\]

and the product bound \(Kp^2=m^2/K\).

`tendsto_hockeyStick_recordStep` proves convergence in both directions at each fixed real epsilon. The proof eventually restricts to the valid sampling range. The initial invalid values of \(K\) do not affect the limit.

The two-sided error also has the smaller bound \(Tm^2/K\) for \(\epsilon\ge0\). Removal dominates addition for the finite products. I checked the corresponding limiting inequality in Lean in `Scope.lean`, lines 23 to 37.

The sentence at line 56 needs to specify which profile it describes.

**Replacement for line 27**

> `groupStep_curve_le` gives the one-step removal bound for vector contributions from a protected group of at most \(K\) records.

**Replacement for line 56**

> The Poisson profile need not upper-bound every finite-\(K\) profile. The removal error is at most \(Tm^2/K\). The addition error is at most \(e^\epsilon Tm^2/K\). For \(\epsilon\ge0\), removal determines the two-sided profile.

### 2.3. Exact Rényi divergence and nonvacuity

**Lines 20 to 24, 539 to 550, 626 to 654, 659 to 669, 753 to 842.**

`isLeast_recordRenyi` uses the intended set.

\[
\{\rho\in\mathbb R:
\operatorname{RenyiLE}(\alpha,\rho,P_K,Q)\}.
\]

`DPLean/Renyi/Basic.lean`, lines 18 to 21, defines `RenyiLE` by absolute continuity and a bound on the likelihood-ratio moment under \(Q\).

The set contains `recordRenyi m C σ α K`. Its membership follows from the exact mixture moment identity and positivity of that moment. Every other member bounds it from above.

The minimum establishes finiteness for each admissible finite \(K\), positive \(\sigma\) and real \(\alpha>1\).

The lower bound is correct:

\[
D_\alpha(P_K\Vert Q)\ge
\frac{\alpha K^2 C^2}{2\sigma^2}
-\frac{\alpha K}{\alpha-1}\log(K/m).
\]

`tendsto_recordRenyi_atTop` establishes divergence of the real-valued exact divergence.

`tendsto_recordStep_moment` separately establishes divergence of the actual Radon–Nikodym moments. This rules out an artifact of the real logarithm or an undefined integral.

`not_renyiLE_poissonStep` excludes every finite real bound for every positive integer \(T\). Its proof uses the Gaussian tail event associated with an arbitrarily large Poisson count.

The event-based lower bound for \(T\) steps is weaker than the exact one-step bound multiplied by \(T\), as the docstring acknowledges.

One important qualification concerns lines 780 to 781. `recordRenyi_lower` permits \(\sigma=0\) as an algebraic statement about `recordRenyi`. The identification with actual divergence requires `hσ : σ ≠ 0` at lines 753 and 767. The explicit setting proposed in Section 2.1 resolves this issue.

### 2.4. The conversion theorem

**Lines 29 to 30, 569 to 624.**

`renyi_conversion_diverges` proves a stronger statement than divergence at each fixed order.

For fixed \(m,C,\sigma>0\), \(T\ge1\) and \(0<\delta<1\), it proves

\[
\begin{aligned}
\forall B\in\mathbb R,\quad
&\exists K_0,\quad \forall K\ge K_0,\quad
\forall\alpha>1,\quad\forall\rho\in\mathbb R,\\
&D_\alpha(P_K^{\otimes T}\Vert Q^{\otimes T})\le\rho\\
&\qquad\Longrightarrow
\rho+\frac{\log(1/\delta)}{\alpha-1}\ge B.
\end{aligned}
\]

The threshold \(K_0\) is independent of both \(\alpha\) and \(\rho\). The result therefore covers orders selected separately for each \(K\).

The proof does not assume monotonicity of Rényi divergence in its order. It separates orders near one from orders bounded away from one.

The implication concerning valid bounds is nonvacuous. I proved the following in `Nonvacuity.lean`, lines 12 to 30:

\[
\operatorname{RenyiLE}
\left(
\alpha,\,
T\,\operatorname{recordRenyi}(m,C,\sigma,\alpha,K),\,
P_K^{\otimes T},Q^{\otimes T}
\right).
\]

This uses the existing composition theorem `RenyiLE.adaptiveRun`. Every admissible finite \(K\) and every real \(\alpha>1\) therefore have a finite witness.

The phrase “for the best order” can suggest that a minimizing order is exhibited. The theorem establishes uniform divergence without requiring attainment of the infimum.

**Replacement for lines 29 to 30**

> For fixed \(0<\delta<1\), the usual conversion \(\rho+\log(1/\delta)/(\alpha-1)\) eventually exceeds every prescribed bound, uniformly over all real orders \(\alpha>1\) and all valid removal-direction Rényi bounds \(\rho\) for the \(T\)-step product. The infimum over orders therefore diverges.

**Replacement for the theorem documentation at lines 569 to 571**

> The usual Rényi conversion diverges uniformly over all orders greater than one and all valid removal-direction Rényi bounds.

### 2.5. Uniform epsilon and the separation theorem

**Lines 28 to 30, 422 to 457, 1064 to 1079.**

`exists_eps_all_recordCounts` has the correct quantifier order.

\[
\exists\epsilon\ge0,\quad
\forall K>0,\quad m\le K\Longrightarrow
\begin{cases}
H_{e^\epsilon}(P_K^{\otimes T},Q^{\otimes T})\le\delta,\\
H_{e^\epsilon}(Q^{\otimes T},P_K^{\otimes T})\le\delta.
\end{cases}
\]

The same finite real epsilon works in both directions and for every admissible \(K\).

The proof obtains a limiting epsilon by absolute continuity. It handles sufficiently large \(K\) by the removal error bound. It handles the remaining finite set by combining their individual bounds. The addition guarantee follows from `remove_dominates_add_patient`.

`recordCount_separation` correctly combines the uniform epsilon statement with the conversion theorem. Its assumption \(m>0\) makes the omitted explicit condition \(K>0\) redundant under \(m\le K\).

The main summary is mathematically fair when confined to the indicated product experiment and conversion.

The prose at lines 36 to 41 goes further. Convergence of delta at fixed epsilon and boundedness of epsilon at fixed delta are established. Convergence of the optimal epsilon at fixed delta is a separate inverse-profile statement.

The claim about every accountant using Rényi divergences also exceeds the theorem. The report's Section 4.6 additionally discusses the tighter conversion used in U1. That additional result is outside this file.

**Replacement for lines 36 to 41**

> At fixed expected sample count, both directed privacy profiles converge at every fixed epsilon. For every fixed positive delta, one finite epsilon suffices for all admissible record counts. Meanwhile, the usual Rényi conversion diverges even after optimization over orders. This establishes an accounting separation for the aligned Gaussian-mixture experiment.

### 2.6. The all-records event

**Lines 38 to 40 and 48 to 52.**

The event that every record is sampled has probability \((m/K)^K\).

The lower bound on its contribution to the likelihood-ratio moment is

\[
\left(\frac mK\right)^{\alpha K}
\exp\left(\frac{\alpha(\alpha-1)K^2C^2}{2\sigma^2}\right).
\]

The probability is raised to power \(\alpha\). Lines 794 to 806 establish this explicitly.

The phrase “a sum of positive terms” also needs qualification. At \(m=K\), the binomial probabilities vanish except at \(j=K\).

**Replacement for lines 38 to 40**

> The event that all \(K\) records are sampled has probability \((m/K)^K\). Keeping this component alone gives the moment lower bound \((m/K)^{\alpha K}\exp(\alpha(\alpha-1)K^2C^2/(2\sigma^2))\). For each fixed \(\alpha>1\), its logarithm tends to infinity because the positive quadratic term dominates the negative term of order \(K\log K\).

**Replacement for line 48**

> The likelihood ratio is a sum of nonnegative terms. The component with \(j=K\) has positive weight for every admissible \(K\) when \(m>0\).

### 2.7. KL divergence and monotonicity

**Lines 31 to 32, 59, 868 to 912, 1020 to 1048.**

`recordEntropy_le` establishes a bound on `mixEntropy` in standardized Gaussian coordinates.

The bound follows from

\[
\mathbb E[J_K^2]=m(1-m/K)+m^2\le m+m^2.
\]

Thus

\[
D_{\rm KL}(P_K\Vert Q)
\le \frac{(m+m^2)C^2}{2\sigma^2}.
\]

There is a technical point at lines 896 to 912. The proof contains a branch using `integral_undef`. In Lean, a nonintegrable real-valued function has integral zero under this convention. This could conceal a problem if the entropy integrand were nonintegrable.

I checked integrability separately in `Nonvacuity.lean`, lines 35 to 40. The proof uses the Gaussian growth lemmas from `DPLean/Sampling/ConvexOrder.lean`. The nonintegrable branch is unreachable for the stated mixture.

`convexLE_record_succ` proves convex ordering of the standardized shifts. `recordRenyi_le_succ` proves

\[
D_\alpha(P_K\Vert Q)\le D_\alpha(P_{K+1}\Vert Q).
\]

The wording “does not decrease” is correct. No main result claims strict monotonicity in Lean.

The report proves strict monotonicity for positive nondegenerate parameters in Section 4.5. The distinction at line 59 is appropriate.

**Replacement for line 59**

> Lean proves nondecreasing Rényi divergence in \(K\). Section 4.5 of the referee report gives a strict comparison for positive \(m,C,\sigma\) and real orders \(\alpha>1\).

### 2.8. Numerical audit

**Lines 42 to 44.**

I recomputed the order-two divergence using

\[
D_2(P_K\Vert Q)
=\log\sum_{j=0}^K
w_j\left(1-p+p e^j\right)^K,
\quad p=\frac{0.5}{K},
\]

for \(C=\sigma=1\), where \(w_j\) are the binomial probabilities.

| \(K\) | Docstring | Recomputed |
|---:|---:|---:|
| 1 | 0.357 | 0.3573740195 |
| 5 | 2.90 | 2.9019984142 |
| 10 | 40.1 | 40.1027284386 |
| 50 | 2039 | 2039.4829814012 |

All four divergence values round correctly.

At \(K=20\) and \(\epsilon=0.5\), solving the likelihood-ratio threshold equations and evaluating Gaussian tails gives

| Quantity | Recomputed |
|---|---:|
| Finite-count removal delta | 0.0897142864515 |
| Poisson removal delta | 0.0899007646059 |
| Absolute removal gap | 0.0001864781544 |
| Removal error bound | 0.0125 |

The cited script at `scratch/night8/u2_limit/check.py`, lines 47 to 61, uses a grid with spacing \(0.02\). I reproduced its gap of \(0.0001798336\).

The value \(0.00018\) describes that grid calculation. The more accurate value rounds to \(0.00019\) at five decimal places.

**Unlabelled numerical values.** The example parameters \(m=0.5\), \(C=\sigma=1\), \(T=1\), \(\alpha=2\), the four divergences and the delta gap occur in an example attributed to a script. The module does not explicitly label them as numerical and uncertified. None of those evaluated decimal results is a Lean theorem.

**Replacement for lines 42 to 44**

> Numerical example, outside the Lean proofs. For \(m=0.5\), \(C=\sigma=1\), one step and order two, the removal-direction Rényi divergences are approximately \(0.357374\), \(2.901998\), \(40.102728\) and \(2039.482981\) at \(K=1,5,10,50\), respectively. At \(\epsilon=0.5\), the removal delta for \(K=20\) differs from its Poisson limit by approximately \(0.000186478\).

### 2.9. Prior art

**Lines 62 to 67.**

The attribution agrees with Section 4.7.

* [Ganesh, Theorem 3.1 and Section 3.3](https://arxiv.org/html/2401.10294), establishes the Gaussian-mixture dominating pair and tightness under observation of the iterates.
* [Charles et al., Section 3](https://arxiv.org/html/2407.07737), studies the fixed-compute setting. Its example-level sampling rate is \(B/(G_{\rm ELS}N)\). Setting \(G_{\rm ELS}=K\) and \(m=B/N\) gives the rate in U2.
* [Le Cam's Poisson approximation](https://cir.nii.ac.jp/crid/1363670319696088320) dates to 1960.
* Hoeffding's comparison of independent Bernoulli trials appears in the [September 1956 issue of the Annals of Mathematical Statistics](https://www.jstor.org/stable/i312787).

The qualified novelty claim is appropriate. The individual ingredients are established precedents.

**Publication wording for lines 64 to 67**

> The separation follows from known ingredients. Ganesh established the tight binomial Gaussian-mixture pair. Charles et al. studied the fixed-compute sampling regime. Le Cam's approximation gives the distributional limit, and Hoeffding's comparison gives the relevant convex ordering. We did not find an earlier source explicitly combining convergence of these privacy profiles with divergence of every fixed Rényi order above one and the resulting accounting separation.

## 3. `DPLean/Sampling/RecordCountCrossing.lean`

### 3.1. Definitions, domination and attainment

**Lines 10 to 20, 524 to 576.**

`recordBudgetStep K m σ` is the aligned unit-contribution experiment.

I checked the identity with U2 in `Scope.lean`, lines 39 to 41:

\[
\operatorname{recordBudgetStep}(K,m,\sigma)
=
\operatorname{recordStep}(m,1,\sigma,K)
\]

for \(m\ge0\), with the appropriate nonnegative-real coercion.

`recordBudgetStep_eq` proves the binomial mixture identity.

`recordBudgetStep_dominates` has the correct two directions. Its hypotheses require a set of at most \(K\) protected records, a common contribution function on the two datasets, and norm at most one for the protected records.

`recordBudgetStep_attained` realizes the scalar pair by projecting the output onto the common unit direction. The record set must have exactly \(K\) elements.

These hypotheses are readily inhabited. Take the record type `Fin K`, the complete record set, model space \(\mathbb R\), and unit vector \(1\).

The docstring's worst-case claim is justified. Its description of attainment can be made more exact.

**Replacement for lines 16 to 17**

> This pair dominates the one-step hockey-stick profiles in both directions for every protected group of at most \(K\) records with contributions of norm at most one. A group of exactly \(K\) aligned unit contributions attains the pair after projection onto their common direction.

### 3.2. Strict total variation decrease

**Lines 24 to 27, 182 to 317, 320 to 328, 657 to 661.**

The report assumes \(0<m<K\). The Lean proof extends this to \(0<m\le K\).

`recordCount_tv_lt` proves the strict comparison for the standardized Gaussian mixtures. `recordCount_zero_eps_lt` gives the corresponding hockey-stick comparison for the actual output laws.

`recordCount_tv_lt_of_lt` extends the strict TV inequality to every larger admissible record count.

The endpoint \(m=K\) is genuinely covered. In `rcc_gain_lt`, the derivative argument is restricted to the interior of the interpolation interval. There, the sampling rate \(p=(m-r)/K\) is strictly below one, even when the initial endpoint has \(p=1\).

The proof uses continuity at the endpoints. It does not require the strict interior hypotheses at \(r=0\).

### 3.3. Removal crossing

**Lines 28 to 30, 583 to 610, 627 to 672.**

Put

\[
q_0=(1-m/K)^K.
\]

`recordCount_unique_crossing` establishes the existence of a positive \(\epsilon_*\) with the following properties.

| Range | Comparison of removal profiles |
|---|---|
| \(e^\epsilon\le q_0\) | Equal |
| \(q_0<e^\epsilon\) and \(\epsilon<\epsilon_*\) | \(K+1\) strictly smaller |
| \(\epsilon=\epsilon_*\) | Equal |
| \(\epsilon>\epsilon_*\) | \(K+1\) strictly larger |

Since \(q_0<1\), the first range does not intersect \(\epsilon\ge0\).

`recordCount_existsUnique_crossing` proves precisely

\[
\exists!\epsilon\in\mathbb R,\quad
0\le\epsilon\ \land\
H_{e^\epsilon}(P_{K+1},Q)=H_{e^\epsilon}(P_K,Q).
\]

The positivity of that unique solution follows from `recordCount_unique_crossing` and the strict comparison at zero.

The additional equality region at negative epsilon does not contradict the stated uniqueness on the nonnegative domain.

The proof obtains its general crossing result from `DPLean/Sampling/TwoLevelHospital.lean`, lines 360 to 369. It establishes the required sign conditions in `rcc_sign_form`, lines 469 to 521.

The lower-level theorem supplies a crossing above \(q_0\). The newly proved strict TV comparison places that crossing above likelihood threshold one. This is the mathematical contribution identified in Section 5.6 of the report.

No crossing hypothesis is assumed by the public theorem.

### 3.4. Addition direction and two-sided curves

**Lines 31 to 34, 674 to 722.**

For every \(\epsilon\ge0\), `recordCount_add_direction` proves

\[
\begin{aligned}
e^{-\epsilon}\le q_0
&\Longrightarrow
H_{e^\epsilon}(Q,P_{K+1})=H_{e^\epsilon}(Q,P_K),\\
e^{-\epsilon}>q_0
&\Longrightarrow
H_{e^\epsilon}(Q,P_{K+1})<H_{e^\epsilon}(Q,P_K).
\end{aligned}
\]

The two implications exhaust the domain. The docstring's “exactly if” is justified.

For \(m<K\), the equality region begins at

\[
\epsilon=-K\log(1-m/K).
\]

For \(m=K\), \(q_0=0\). The strict inequality holds at every finite nonnegative epsilon. I verified that specialization in `Nonvacuity.lean`, lines 42 to 48.

`recordCount_curve_unique_crossing` explicitly takes the maximum of the two directed profiles. It uses `hospitalOutput_add_le_remove` to identify this maximum with the removal profile for nonnegative epsilon.

Its strict inequalities on either side imply uniqueness. The result agrees with the module text.

### 3.5. Proof description

**Lines 42 to 57.**

Three details need clarification.

First, `rcc_threshold_le` uses standardized Gaussian coordinates. The threshold in Section 5.2 of the report uses record-count coordinates.

For \(J\sim\operatorname{Bin}(K+1,m/(K+1))\),

\[
2\tau\sigma\le
\frac{\mathbb E[J^2]}{\mathbb E[J]}
=1+\frac{Km}{K+1}.
\]

This matches Lean after setting \(d=1/\sigma\).

Second, the relevant second difference is averaged under \(\operatorname{Bin}(K-1,p)\). The required masses are nondecreasing until \(\lfloor m-r\rfloor\). Adjacent masses may be equal.

Third, the weight quotient is defined on the common support \(0\le j\le K\) when \(m<K\).

With \(p=m/K\) and \(r=m/(K+1)\), direct cancellation gives

\[
\frac{w_{K+1,j}}{w_{K,j}}
=
\frac{c\theta^j}{K+1-j},
\]

where

\[
c=(K+1)\frac{(1-r)^{K+1}}{(1-p)^K},
\qquad
\theta=\frac{K-m}{K+1-m}.
\]

The endpoint \(j=K+1\) is treated separately. The case \(m=K\) also has a separate proof at lines 432 to 444.

**Replacement for lines 42 to 48**

> Let \(\tau\) be the optimal threshold in standard normal coordinates for \(K+1\) records. For \(J\sim\operatorname{Bin}(K+1,m/(K+1))\), the likelihood-ratio equation gives \(2\tau\sigma\le\mathbb E[J^2]/\mathbb E[J]\). Keep this threshold fixed along the interpolation. At every interior point, put \(p=(m-r)/K\). The derivative is \(p-r\) times the expected second difference of the Gaussian distribution function under \(\operatorname{Bin}(K-1,p)\). The masses are nondecreasing through \(\lfloor m-r\rfloor\). The threshold bound and telescoping argument make the expected second difference strictly negative. Continuity gives the strict endpoint comparison.

**Replacement for lines 53 to 57**

> For \(m<K\) and \(0\le j\le K\), the ratio of the \(K+1\) and \(K\) binomial masses has the form \(c\theta^j/(K+1-j)\), with \(c,\theta>0\). Convexity gives an interval of counts where the difference is nonpositive. The difference is strictly positive at zero and at \(K+1\). When \(m=K\), the original count is deterministic and the sign condition follows directly. The existing Gaussian-mixture crossing theorem then gives a unique crossing above the lower likelihood threshold. Strict TV decrease places it at positive epsilon.

The observation at lines 50 to 51 about using a fixed optimal threshold is accurate. It describes a genuine difference from the report's proof.

### 3.6. Numerical audit

**Lines 36 to 38.**

I solved the Gaussian-mixture likelihood-ratio equation for each distribution. I then solved for equality of the two removal profiles.

| \(m\) | \(K\) | TV at \(K\) | TV at \(K+1\) | Crossing \(\epsilon_*\) | Crossing \(\delta\) |
|---:|---:|---:|---:|---:|---:|
| 0.1 | 1 | 0.0382924923 | 0.0379440082 | 0.0613280733 | 0.0241018471 |
| 0.5 | 4 | 0.1790993902 | 0.1782789853 | 0.3556770665 | 0.1078960824 |

Both rows use \(\sigma=1\).

The docstring's values \(0.0613\), \(0.024\), \(0.356\) and \(0.108\) are correctly rounded. They are explicitly identified as numerical and unproved.

As an independent endpoint check, \(m=K=1\) and \(\sigma=1\) give approximately

\[
\epsilon_*=0.3948316731,\qquad
\delta_*=0.2666631743.
\]

This is a numerical check of the additional endpoint case.

### 3.7. Prior art

**Lines 67 to 76.**

The report establishes the removal crossing for \(0<m<K\). Its Section 5.6 identifies no earlier statement of that consecutive-count result.

The listed additions are accurately attributed to the Lean development relative to that report.

The [Charles et al. paper](https://arxiv.org/html/2407.07737), submitted in July 2024, studies the fixed-compute setting. Figure 2(a) numerically varies the example-level group size under a fixed compute budget. Its comparison concerns noise variance.

The [Ganesh paper](https://arxiv.org/html/2401.10294) establishes the relevant dominating pair.

The existing local Gaussian-mixture crossing theorem is an important mathematical precedent. The current proof section acknowledges it.

**Publication wording for lines 69 to 76**

> Charles et al. studied fixed-compute sampling and numerically compared example-level group sizes. Ganesh established the dominating Gaussian-mixture pair. The present proof uses an existing Gaussian-mixture crossing theorem and establishes strict TV decrease, which places the crossing at positive epsilon. We did not find an earlier source stating this strict consecutive-count comparison or the resulting unique positive crossing. Relative to Section 5 of the referee report, the formalization also covers \(m=K\), the addition direction and the two-sided profile.

### 3.8. `open private` risk

**Lines 1 to 3 and 84 to 88.**

The file accesses sixteen private declarations.

| Module | Private declarations used |
|---|---:|
| `UserSamplingAllRates` | 1 |
| `BinomialTVRatio` | 10 |
| `TwoLevelHospital` | 5 |

The first two modules are available through transitive imports.

Renaming a private declaration, changing its statement or reorganizing these imports can break elaboration of `RecordCountCrossing.lean`.

The public crossing statements expose ordinary public definitions. The private dependencies occur in the proofs.

This is a maintenance issue. It creates no additional mathematical assumption or logical axiom.

## 4. Verification record

I checked each target file separately with both automatic implicit-variable options disabled. All three checks completed successfully without diagnostics.

I imported all three modules together in `scratch/night8/codex_l8_b3/Audit.lean` and ran `#print axioms` on every public theorem.

| File | Public theorems checked | Axiom result |
|---|---:|---|
| `SiloUserNaive.lean` | 44 | Standard three |
| `RecordCountLimit.lean` | 21 | Standard three |
| `RecordCountCrossing.lean` | 11 | Standard three |

Every result was exactly

```lean
[propext, Classical.choice, Quot.sound]
```

There were no `sorryAx` dependencies.

The audited files contain two `IsGreatest` statements and three `IsLeast` statements. All five sets have explicit membership witnesses. There are no `IsLUB` statements in these files.

The additional scratch proofs checked the following claims.

| Scratch declaration | Verified property |
|---|---|
| `auditProduct` | Finite Rényi bounds exist for every admissible finite product and real order above one. |
| `auditEntropy` | The entropy integrand is integrable. |
| `auditEndpoint` | Addition is strictly better at every finite nonnegative epsilon when \(m=K\). |
| `auditEmpty` | An unrestricted measurable rule can attain \(2C\) displacement after removal empties a silo. |
| `auditPoissonDirection` | Removal dominates addition for the limiting Poisson product at nonnegative epsilon. |
| `auditUnitScale` | The U3 distribution agrees with U2 at unit contribution scale. |

All six scratch proofs passed with the same three standard axioms.

The independent numerical calculations used 70-digit working precision, exact rational arithmetic for the example gradients, Gaussian tail formulas for the directed profiles, and separate optimization of the printed and repaired expressions.

All audit files were confined to `scratch/night8/codex_l8_b3/`. I made no changes to the three reviewed modules. I did not run `lake build`.