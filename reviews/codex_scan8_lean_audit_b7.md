# codex review (lean audit b7: multi-step two-level sampling), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review; they differ from the line numbers in this repository. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Finding |
|---|---|---|
| All four files, axioms | OK | All 69 audited declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. |
| M1, mechanism and independence | OK | The common schedule law and the conditional kernels implement the intended independence assumptions. |
| M1, admissible sets and suprema | OK | The sets have the intended quantifiers. Both have explicit Lean witnesses. |
| M1, directional bounds | PROBLEM | The docstring incorrectly uses the removal curve for both directions at every real ε. |
| M1, attainment | PROBLEM | The file proves a restricted nonattainment theorem. The full classification in the referee report is absent. |
| M1, noise-dependent schedule | OK | The counterexample establishes the claimed strict inequality. |
| M1, private lemmas | OK | The private dependencies introduce no additional assumptions. They create a maintenance dependency. |
| M1, prior art | PROBLEM | The Rényi precedent needs a fresh-participation qualification. The closest earlier convergence discussion deserves explicit attribution. |
| M2, transcription of equation (8) | OK | The four definitions reproduce the printed integer-order calculation. |
| M2, Poisson counterexample | OK | The inequality as printed fails for these parameters. The proof establishes an explicit event violation. |
| M2, corrected formula | PROBLEM | The Lean theorems are correct. The prose describes adaptive moment upper bounds as equalities. |
| M2, fixed participation count | OK | The linear formula follows under the stated local guarantee and an almost surely fixed count. |
| M2, modelling choices | PROBLEM | All rows of the earlier report are represented. The construction needs an explicit retained record. Some interpretation choices need clearer labels. |
| M2, public code and experiments | OK | The code claim is attributed to the research note. No experimental effect has been established. |
| M2, Figure 5 | PROBLEM | Both numerical verdicts are correct. The docstring omits the uncertainty about the accountant and order list. |
| M2, references and numerical labels | PROBLEM | The current HTML has inconsistent lemma numbering. Two public-note decimals lack explicit numerical labels. |
| M2, global instance | OK | No conflicting generic sum instance was found. There is harmless overlap on countable types. |
| M5, reversal theorem | OK | Both strict comparisons and both certified numerical bounds are correct. |
| M5, worst-case interpretation | PROBLEM | The docstring needs an explicit statement that worst-case optimality over gradients is outside this file. |
| M6, three crossings | OK | Four strict signs and three disjoint intervals are proved. The theorem establishes at least three crossings. |
| M6, numerical search | OK | The stated noise range and absence of a second observed crossing are correct. I reproduced the search. |
| M6, Conjecture 1 | PROBLEM | The docstring explicitly disclaims a refutation. The same example actually implies a counterexample to Conjecture 1 after rescaling. I verified this implication in Lean. |
| M5 and M6, novelty | OK | The narrow novelty claims agree with the referee report. |

## 1. Verification of the Lean files

I imported the full library and all four audited modules together. I ran `#print axioms` on 69 declarations from the audited modules. I also checked three additional theorems developed during this audit.

The axiom output was identical throughout.

```lean
[propext, Classical.choice, Quot.sound]
```

There was no `sorryAx`, additional mathematical axiom or native evaluation axiom.

The checks used the requested Lean options. I did not run `lake build`. All files created during the audit are under `scratch/night8/codex_l8_b7/`. The four audited files remain untouched.

The principal declarations checked include the following.

| File | Declarations |
|---|---|
| `TwoLevelMultiStep.lean` | Both public-coin theorems, both directional bounds, fresh participation domination, all seven `isLUB` theorems, both `isGreatest` theorems, approximation, attainment, both strictness theorems and the noise counterexample |
| `RandomRoundsBound.lean` | Local Gaussian guarantee, both order-49 bounds, event certificate, both failure theorems, exact tagged Rényi characterization, strict linear failure, adaptive composition, corrected bounds, fixed-count bound and the sum instance |
| `TwoLevelReversal.lean` | General TV bounds, second-moment identity, both numerical certificates, one-step comparison, reversal and adaptive flat bound |
| `TwoLevelThreeCrossings.lean` | Mixture representation, exponential moments, both mixture bounds, directional comparison, continuity, approximation, four signs, three crossings and refutation of the internal conjecture |

The only `IsLUB`, `IsGreatest` and `IsLeast` statements in the four files are the `IsLUB` and `IsGreatest` statements in M1. I checked the infima in M2 separately.

## 2. M1. `DPLean/Sampling/TwoLevelMultiStep.lean`

### 2.1. Mechanism and independence

**Verdict: OK.**

Lines 472 to 487 define the mechanism.

The relevant chain of definitions is as follows.

| Definition | Location | Meaning |
|---|---|---|
| `bernoulliMask` | `Core/Sampling.lean`, 61 | Product of independent Bernoulli laws |
| `sampledStep` | `OneDirection/SampledStep.lean`, 24 to 26 | Draw the mask and add independent isotropic Gaussian noise |
| `sgdKernel` | `OneDirection/DPSGD.lean`, 124 to 127 | Evaluate the gradient rule at the preceding transcript |
| `adaptiveRun` | `OneDirection/Dominate.lean`, 187 to 189 | Sequential composition through conditional kernels |
| `scheduledKernel` | M1, 472 to 474 | Select the active kernel or the common Gaussian kernel |
| `hospitalRun` | M1, 485 to 487 | Integrate the conditional transcript law against the schedule law |

The expression

```lean
π.bind (scheduledRun u σ g hg D)
```

correctly implements the required output distribution.

Two facts matter.

First, the same `π` occurs on both sides of the privacy comparison. The schedule distribution cannot change between the adjacent datasets.

Second, conditional on each schedule, the active steps use the original Bernoulli masks and Gaussian distributions. The inactive steps use the original Gaussian distribution. These conditional laws implement fresh randomness.

A bind alone would allow arbitrary schedule-dependent conditional distributions. The definitions of `scheduledKernel`, `sgdKernel` and `sampledStep` supply the additional content here.

The construction specifies the observable distribution. It does not introduce separate random variables and prove a probabilistic independence predicate about them. This is sufficient for the claim.

There is another important hypothesis. At any fixed history, the same `g` applies to common patients in both datasets. A change to the protected patient cannot directly alter another patient's gradient rule.

This agrees with the referee report, lines 741 to 767.

**Replacement for lines 8 to 17**

> Let \(0\le u\le1\) and \(\sigma>0\). Each patient's gradient is a Borel measurable function of the preceding noisy outputs and has norm at most one. At a fixed history, every common patient uses the same gradient rule on both inputs. The schedule has a common data-independent law. Conditional on the schedule, the patient sampling coins and Gaussian noise retain their original independent laws. Dependence between the schedule and the noise can invalidate the bound.

The last sentence is important. The example proves that noise dependence *can* invalidate the bound. It does not establish failure for every possible dependence.

### 2.2. Public coins and directional bounds

**Verdict: PROBLEM in the prose.**

Lines 120, 169 to 182 and 194 to 213 establish the public-coin results.

The hypotheses are appropriate.

* The coin space is countable and has measurable singletons.
* The coin law is common to both inputs.
* The conditional transcript kernels are Markov kernels.
* Domination holds for every coin value, every step and every preceding history.
* `Dominates` quantifies over every real ε.

The conditional domination premise carries the one-step privacy analysis. The public-coin theorem supplies the composition argument.

Lines 522 to 536 discharge the relevant premise for the hospital mechanism. Only the target gradient needs the norm bound in the upper-bound argument.

The problem is at lines 19 to 20 and 30 to 35.

The docstring defines \(d_n\) as the removal curve. It then uses that notation for both directions, including every real ε.

The actual theorems give

\[
H_\varepsilon(P\Vert Q)
\le \mathbb E_\pi d^-_{|S|}(\varepsilon)
\]

and

\[
H_\varepsilon(Q\Vert P)
\le \mathbb E_\pi d^+_{|S|}(\varepsilon).
\]

See lines 541 to 562.

The comparison \(d_n^+\le d_n^-\) at lines 417 to 419 requires \(\varepsilon\ge0\).

I independently evaluated a one-step example with \(u=0.2,\sigma=1\) and certain participation.

| ε | Removal | Addition |
|---:|---:|---:|
| 0.1 | 0.051816130561 | 0.023379341534 |
| −0.1 | 0.116317084993 | 0.142047755753 |

At negative ε the claimed common removal upper bound fails for the one-patient attaining example.

The binomial identities at lines 437 to 450 also use distinct directional curves.

**Replacement for lines 19 to 21**

> Write \(d_n^-(\varepsilon)\) for `sgdCurve u σ n ε` and \(d_n^+(\varepsilon)\) for `sgdAddCurve u σ n ε`. These are the removal and addition curves of the scalar product pair for \(n\) ordinary DP-SGD steps.

**Replacement for lines 30 to 35**

> For every real \(\varepsilon\), the removal and addition divergences are bounded by the respective averages of \(d_n^-(\varepsilon)\) and \(d_n^+(\varepsilon)\). Both bounds hold for hidden and released schedules. With fresh participation coins, the released-indicator product has the exact binomial average of the corresponding directional curve. For \(\varepsilon\ge0\), the removal average bounds both directions.

### 2.3. The sets and the exact supremum

**Verdict: OK.**

Lines 937 to 951 define `removeValues` and `addValues`.

The quantifiers agree with Section 2.1 of the referee report.

| Requirement | Lean implementation |
|---|---|
| Every finite hospital size | `∃ K : ℕ` |
| A target belonging to the hospital | `i₀ : Fin K` |
| Every adaptive gradient family | `g : ∀ t, (Fin t → E) → Fin K → E` |
| Measurability for every patient and time | `hg : ∀ t i, Measurable ...` |
| Unit norm bound for every history | `∀ t y i, ‖g t y i‖ ≤ 1` |
| Removal adjacency | `Finset.univ` and `Finset.univ.erase i₀` |
| Common schedule and gradient rules | Identical `π`, `g` and `hg` on both inputs |
| All positive finite dimensions | Fixed arbitrary finite-dimensional real inner product space with `[Nontrivial E]` |

Allowing \(K=0\) in the outer existential causes no problem. There is no element of `Fin 0` to serve as the target.

I proved nonemptiness of both sets in scratch Lean. The witness uses \(K=1\), target zero and constant zero gradients. See `Witness.lean`, lines 10 to 15.

The norm and measurability requirements extend to times after the horizon. This does not restrict the intended mechanisms. Any finite family of gradient rules can be extended by zero.

The individual extrema are correct.

| Lines | Theorem | Finding |
|---|---|---|
| 980 to 990 | `isLUB_removeValues` | Exact removal supremum |
| 993 to 1003 | `isLUB_addValues` | Exact addition supremum |
| 1006 to 1010 | `isLUB_patientValues` | Supremum of the union of both directional sets |
| 1015 to 1025 | `isLUB_patientValues_fresh` | Both the binomial expression and the released-indicator product |
| 1028 to 1034 | `isLUB_addValues_fresh` | Exact addition average |
| 1037 to 1050 | `isLUB_patientValues_two` | Correct expansion over the four schedules |
| 1054 to 1059 | `isLUB_patientValues_count` | Exact value under an almost surely fixed count |
| 1115 to 1123 | `isGreatest_patientValues_deterministic` | Membership and upper bound for a deterministic schedule |
| 1126 to 1134 | `isGreatest_addValues_deterministic` | Corresponding addition maximum |

Using the union of the two directional sets gives the correct two-sided supremum. Taking the supremum of the maximum for each mechanism yields the same value.

The lower bound is substantive. It follows from the approximation sequence. The proof does not assume the desired supremum.

The zero-rate case is handled separately at lines 955 to 963, 986 to 987 and 999 to 1000. Its supremum is zero for nonnegative ε.

### 2.4. Approximation and attainment

**Verdict: PROBLEM in the description of scope.**

Lines 891 to 929 prove convergence for \(u>0\), \(\sigma>0\) and each fixed real ε. The same sequence works for both directions.

The sequence uses one unit target gradient and \(n\) common gradients of size \(n^{-3/4}\).

The common contribution has mean

\[
m=un^{1/4}
\]

and variance

\[
u(1-u)n^{-1/2}.
\]

These quantities have the required limits when \(u>0\).

The decoder at line 670 produces `(false, 0)` on an inferred inactive step. Its comparison law is `taggedPi`, defined at lines 301 to 304. The inactive Gaussian is discarded in this comparison.

Lines 839 to 849 prove the total variation estimate. Lines 809 to 816 include the additional \(1+e^\varepsilon\) factor for the divergence estimate.

The convergence theorem is pointwise in ε.

**Replacement for line 40**

> For \(u>0\), one sequence of finite hospitals approaches both directional suprema at every fixed real \(\varepsilon\). The case \(u=0\) has zero privacy loss for \(\varepsilon\ge0\).

**Replacement for lines 59 to 62**

> The decoder reports a null symbol on inferred inactive steps. On inferred active steps it subtracts \(m=un^{1/4}\). The decoded transcript approaches the corresponding tagged scalar experiment in total variation. Its total variation error is at most \(T\) times the one-step error.

The deterministic attainment result is correct. Lines 1065 to 1111 exhibit one patient with a constant unit gradient. This patient attains both directional values for every deterministic schedule and for the released-schedule experiment.

The statement that a deterministic schedule gives “exactly ordinary DP-SGD” is slightly too broad. The complete transcript still contains inactive Gaussian outputs. Adaptive gradients may depend on them.

**Replacement for lines 42 to 44**

> A deterministic schedule with \(j\) participations has the same optimal directional privacy values as \(j\) ordinary DP-SGD steps at rate \(u\). One patient with a constant unit gradient attains both values. One patient also attains the average directional curves when the schedule is released.

### 2.5. Strict nonattainment

**Verdict: PROBLEM in the relationship to the referee report.**

Lines 1252 to 1281 prove strict nonattainment of the combined optimum under

\[
u>0,\quad \sigma>0,\quad \varepsilon>0,\quad
0<\pi(\varnothing)<1.
\]

The proof uses a positive contribution from a nonempty schedule. It also uses absolute continuity with respect to the all-inactive Gaussian transcript.

The hypotheses have real content. In particular, removing the positive mass of the empty schedule would invalidate this proof.

Lines 1285 to 1295 correctly specialize the result to fresh participation with \(0<h<1\) and \(T\ge1\).

The theorem covers a smaller class of schedules than the classification in the referee report, lines 1077 to 1172.

For instance, consider \(T=2\) and a schedule law assigning probability \(1/2\) to each of the schedules \(\{1\}\) and \(\{2\}\). The fixed-count theorem gives the exact supremum. Neither strictness theorem applies.

The referee report establishes strict nonattainment for this example.

The complete distinction is as follows, assuming positive noise and positive record sampling probability.

| Situation | Referee report | Audited file |
|---|---|---|
| Deterministic schedule | Attained | Proved |
| Released schedule | Attained | Proved |
| Hidden random schedule with positive empty-schedule probability, ε positive | Unattained | Proved |
| Hidden random schedule supported on distinct nonempty schedules, ε positive | Unattained | Outside the file |
| At least two distinct nonempty schedules, ε zero | Unattained | Outside the file |
| Empty schedule and one nonempty schedule, ε zero | Attained | Outside the file |

The unrestricted statement “attained iff the schedule is deterministic or revealed” cannot be attributed to this file. It also needs qualifications at ε zero and at zero sampling rate.

The strictness theorem compares each directional value with the combined supremum. It does not prove strict nonattainment of the addition supremum separately. That supremum can vanish.

**Replacement for lines 73 to 75**

> For hidden schedules, this file proves strict nonattainment of the two-sided supremum when \(u>0\), \(\varepsilon>0\) and the empty schedule has probability strictly between zero and one. The referee report gives a broader finite-attainment classification. Its remaining cases and its Rényi supremum are outside this file.

### 2.6. Noise-dependent schedule and numerical checks

**Verdict: OK.**

Lines 1305 to 1342 implement the exact counterexample in Section 2.6 of the referee report.

The target-present output is \(Z+\mathbf1_{\{Z\ge0\}}\). The target-absent output is \(Z\). The participation probability is \(1/2\).

The event \([1,\infty)\) gives discrepancy

\[
\frac12-\Phi(-1)=0.341344746069.
\]

The independent-schedule formula gives

\[
\Phi(1/2)-\frac12=0.191462461274.
\]

The Lean theorem proves the strict inequality and the participation probability. The decimal values are numerical evaluations.

I also recomputed the example at lines 50 to 52. I used conditional integration for the limiting curves and a separate numerical integration of the finite Gaussian mixtures.

| Quantity | Docstring | Recomputed |
|---|---:|---:|
| Removal supremum | 0.04741 | 0.047410883343 |
| Addition supremum | 0.02758 | 0.027576995973 |
| Removal with 100 common patients | 0.04088 | 0.040880144417 |
| Removal with \(10^6\) common patients | 0.04740 | 0.047396886515 |

All four rounded values are correct. The finite calculations were stable under repeated grid refinement.

The phrases “By numbers” at lines 48 and 50 adequately distinguish these calculations from the Lean results.

### 2.7. Private lemmas

**Verdict: OK.**

Lines 665 to 666 open five private lemmas from `TwoLevelPatient.lean`.

| Lemma | Source line | Use in M1 |
|---|---:|---|
| `tlp_isoGaussian_real` | 294 | Used through the projection result. No direct reference after the opening declaration. |
| `tlp_sampledStep_map_inner` | 300 | Line 798 |
| `tlp_abs_avg_sub_le` | 491 | Line 741 |
| `tlp_cfg_moments` | 544 | Line 743 |
| `tlp_tendsto_Iic` | 593 | Line 886 |

These are ordinary proved lemmas. Their private visibility has no effect on the mathematical guarantee.

The dependency is sensitive to changes in the internal names of `TwoLevelPatient.lean`.

### 2.8. Prior art

**Verdict: PROBLEM in the precision of the attribution.**

Lines 79 to 82 agree with the referee report's **PARTLY KNOWN** verdict.

[arXiv 2205.01556v1, Sections 5.1.2 and 5.2](https://arxiv.org/html/2205.01556v1) contains the disclosed-client one-step guarantee in Theorem 5.2. It also discusses convergence toward that guarantee as local datasets grow.

[arXiv 2106.08567, Theorem 10](https://arxiv.org/html/2106.08567) gives adaptive composition of dominating pairs. Theorem 27 restates it. The uniformity over earlier outputs is present in the paper.

[arXiv 2401.16251v3, Section 5](https://arxiv.org/html/2401.16251v3) gives the logarithmic Rényi expression for fresh participation under its Type II analysis. An arbitrary schedule law is a broader setting.

**Replacement for lines 79 to 82**

> The result is partly known. Theorem 5.2 of arXiv 2205.01556 gives the disclosed-client one-step guarantee. Section 5.2 discusses convergence toward that guarantee as the local dataset grows. Theorem 10 of arXiv 2106.08567, restated as Theorem 27, gives adaptive composition of dominating pairs. The Type II analysis of arXiv 2401.16251 gives the corresponding Rényi upper bound for fresh participation. We did not find the exact directional hockey-stick suprema for arbitrary independent hidden schedules, with approximation in every positive finite dimension.

## 3. M2. `DPLean/Sampling/RandomRoundsBound.lean`

### 3.1. Versions and printed formulas

**Verdict: OK for the mathematical transcription.**

I read the HTML of all three arXiv versions.

| Version | Date | Relevant location |
|---|---|---|
| [v1](https://arxiv.org/html/2401.16251v1) | 29 January 2024 | Section 5.1, Theorem 3 in HTML, equation (8), note (2) |
| [v2](https://arxiv.org/html/2401.16251v2) | 30 January 2024 | Same |
| [v3](https://arxiv.org/html/2401.16251v3) | 29 June 2024 | Same |

All three contain the linear Type I expression and the logarithmic Type II expression.

The earlier referee report identifies Theorem 1 in the typeset versions. I retain that attribution to the report. This audit used HTML exclusively.

For the local expression, the paper combines its first two binomial terms into

\[
(1-q)^{\alpha-1}(1+(\alpha-1)q).
\]

The Lean definition includes those terms separately. The identity is

\[
(1-q)^\alpha+\alpha q(1-q)^{\alpha-1}
=(1-q)^{\alpha-1}(1+(\alpha-1)q).
\]

The remaining terms agree exactly when the sensitivity is one.

| Definition | Lines | Comparison |
|---|---|---|
| `printedMoment` | 405 to 406 | Correct binomial sum from zero through α |
| `printedLocalRho` | 409 | Correct factor \(\tau/(\alpha-1)\) and logarithm |
| `printedServerRho` | 412 | Correct multiplication by \(\lambda T\) |
| `printedServerEps` | 416 to 417 | Correct integer-order infimum |
| `printedServerEpsReal` | 420 to 421 | Correct real-order extension at \(q=1\) |

The paper presents the local expression as an upper bound. The file uses its displayed upper endpoint as the accountant value. At \(q=1\), the Gaussian example attains that local value.

The source distinguishes integer orders for the finite Poisson-sampled Gaussian sum and real orders for the ordinary Gaussian mechanism. Section 3.2 also discusses finite candidate lists. Equation (8) leaves the order set implicit. [Section 3.2 and Section 5.1](https://arxiv.org/html/2401.16251v3).

Lines 450 to 476 prove boundedness below before selecting order 49. Both order sets are nonempty.

There is no reliance on a default value of an empty or unbounded infimum.

**Replacement for lines 26 to 31**

> For integer orders \(\alpha\ge2\), let \(r_\alpha\) be the displayed local Rényi upper bound. The server calculation uses \(\lambda T r_\alpha\). The Type II calculation uses \(T\log(1-\lambda+\lambda e^{(\alpha-1)r_\alpha})/(\alpha-1)\). Equation (8) minimizes the converted bound over orders. We formalize the infimum over integer orders and, at \(q=1\), the infimum over real orders \(\alpha>1\).

### 3.2. Participation, adjacency and parameter ranges

**Verdict: OK.**

The applicable sources are [Section 4.1, equation (6), and Section 5.1](https://arxiv.org/html/2401.16251v3).

The paper uses record presence or absence. Equation (6) includes precisely the direction used by `printedServerEps_fails_event`.

The paper also explicitly focuses on the first record of the first client. This choice avoids the minor indexing ambiguity in the general notation for the adjacent federated dataset.

The participation procedure selects clients through uniform Poisson sampling. The server selects them and receives their individual uploads.

The one-round counterexample consequently has the required observable participation indicator. It needs no assumption about dependence across different rounds.

| Parameter | Example | Relevant source restriction |
|---|---:|---|
| \(\lambda\) | 0.01 | Permitted by Section 4.1 and Section 5.1 |
| \(q\) | 1 | Explicitly permitted |
| \(T\) | 1 | No larger minimum found |
| \(\tau\) | 1 | No larger minimum found |
| \(\sigma\) | 1 | Positive Gaussian noise |
| \(L\) | 1 | Unit sensitivity in v3 |
| \(\delta\) | \(10^{-5}\) | Strictly between zero and one |
| \(\alpha\) | 49 | Permitted integer order |
| \(\eta\) | 1 | Permitted learning rate |

I found no requirement that \(\lambda T\) be an integer.

The earlier versions use slightly different sensitivity notation in Section 5.1. The unit-sensitivity example remains admissible.

### 3.3. Modelling choices and Algorithm 3

**Verdict: PROBLEM in the explanatory text.**

Lines 86 to 100 represent every modelling choice from Section 1.3 of the referee report. Several related rows have been combined.

The table needs greater precision on three points.

**The selected-client distribution.** Lines 37 to 38 give the output laws but leave the retained records unspecified. Line 100 asserts that no empty local batch occurs.

One scalar target with gradient one and one retained record with gradient one suffice. At \(q=1\), both local batches are nonempty. The fixed-scale noisy sums have means two and one. Subtracting the common constant one gives the laws in `serverView`.

A common sign change can account for the convention used for the uploaded update.

**Replacement for lines 37 to 38**

> Take two records with constant unit gradients and remove the first record in the adjacent dataset. Set \(q=1\). Both batches are nonempty. For a fixed-scale Gaussian sum, subtracting the common unit contribution gives the selected-client laws \(N(1,1)\) and \(N(0,1)\). The server observes a separate null symbol on nonparticipation.

**The real-order interpretation.** Section 3.2 permits real Gaussian orders at \(q=1\). The choice of all real orders is a mathematically valid interpretation. The actual experiment may use a finite list.

**Replacement for line 97**

> At \(q=1\), the ordinary Gaussian formula is valid for all real orders \(\alpha>1\). The paper discusses real orders and finite candidate lists. Equation (8) leaves the candidate set implicit.

**The normalization.** Lines 16 to 17 and 92 to 94 correctly distinguish the Gaussian query from Algorithm 3.

[Algorithm 3, lines 14 and 15](https://arxiv.org/html/2401.16251v3) scales the noisy sum by the realized batch size. Under removal adjacency, the two datasets can have different Gaussian standard deviations after this operation.

This distinction matters for the interpretation of the Lean theorem.

The formal counterexample directly applies to the Section 5 fixed-sensitivity Gaussian model. Its local guarantee is valid. The error in the linear server composition can therefore be isolated.

The literal Algorithm 3 construction requires a separate argument.

I independently checked the two-record example in the referee report, lines 337 to 396. With two unit gradients and \(\eta=1\), the selected-client distributions after a common sign convention are

\[
P_2=N(1,1/4),\qquad Q_2=N(1,1).
\]

For the event of participation and \(|X-1|\le1/2\), the discrepancy at the order-49 value is numerically

\[
0.000608440608272.
\]

The referee report gives an analytical lower bound of \(1/18000\), which exceeds \(10^{-5}\).

This separate example supports the verdict in line 76. Its proof is outside the audited file.

**Replacement for lines 16 to 17 and 75 to 76**

> For the fixed-scale Gaussian query of Section 5 with Poisson client participation, the inequality as printed fails for these parameters. The Lean proof covers this query. Algorithm 3, line 14, uses the realized batch size as a divisor. A separate two-record calculation in Section 1.6 of the referee report establishes failure for that interpretation as well.

### 3.4. Counterexample and numerical certificate

**Verdict: OK.**

Lines 402 to 424 correctly encode the tagged Gaussian pair and its local parameter.

At \(q=1\), the moment reduces to

\[
A_\alpha(1,\sigma)
=\exp\left(\frac{\alpha(\alpha-1)}{2\sigma^2}\right).
\]

Thus

\[
r_\alpha=\frac{\tau\alpha}{2\sigma^2}.
\]

Lines 534 to 552 establish the local guarantee in both directions.

For the chosen parameters, order 49 gives

\[
e_{49}=\frac{49}{200}+\frac{\log 100000}{48}.
\]

My independent computations are as follows.

| Quantity | Recomputed value |
|---|---:|
| Order-49 local parameter | 24.5 |
| Order-49 printed server Rényi parameter | 0.245 |
| Order-49 converted ε | 0.4848526138535464 |
| Optimal integer order | 49 |
| Optimal real order | 48.985259121881 |
| Real-order minimum ε | 0.4848525912188081 |
| Removal divergence at \(e_{49}\) | 0.002423996140138 |
| Ratio to δ | 242.399614014 |
| Removal divergence at ε = 0.484853 | 0.002423995122090 |
| Test-event discrepancy at \(e_{49}\) | 0.000783364394845 |
| Test-event discrepancy at ε = 0.5 | 0.000772444574808 |
| \(1/3600\) | 0.000277777777778 |
| Ratio of \(1/3600\) to δ | 27.777777778 |

The exact Gaussian expression used in the numerical check is

\[
H_\varepsilon(P\Vert Q)
=\frac1{100}\left[
\Phi(1/2-\varepsilon)
-e^\varepsilon\Phi(-1/2-\varepsilon)
\right].
\]

The event certificate at lines 589 to 649 is correct.

* The likelihood ratio is at least \(e\) on \([3/2,2]\).
* The minimum selected-client density there is approximately \(0.241970724519\), above \(1/5\).
* The first 17 terms of the series for \(e^{12}\) sum to approximately \(146269.194631\).
* Consequently \(\log 100000<12\).
* The strict bound \(1/3600>27\delta\) is proved in Lean.

`printedServerEps_fails` at lines 667 to 674 covers both infima. `printedServerEps_fails_event` at lines 678 to 681 states the explicit integer-order event violation. The general event theorem covers the real-order value as well.

The statement about any finite list containing order 49 follows directly.

The local Gaussian guarantee, the order-49 upper estimate and the event certificate establish a genuine counterexample without numerical integration.

### 3.5. Corrected formula and fixed counts

**Verdict: PROBLEM in the prose. The Lean theorems are correct.**

Lines 293 to 345 correctly calculate the moment of the tagged mixture under absolute continuity.

Lines 556 to 574 prove the exact one-round Rényi characterization in the removal direction.

For every \(\alpha>1\) and \(0<\lambda<1\),

\[
D_\alpha(P\Vert Q)
=\frac{\log(1-\lambda+\lambda e^{(\alpha-1)\alpha/2})}{\alpha-1}
>\lambda\frac{\alpha}{2}.
\]

This proves failure of the linear Rényi inequality throughout that range. It does not imply failure of every converted \((\varepsilon,\delta)\) bound.

Lines 751 to 787 establish the general adaptive server bound under meaningful hypotheses.

* The selected-client kernels satisfy a common local Rényi bound for every preceding history.
* The absent-client kernel is common to the two inputs.
* The additional observation kernel is common conditional on the history and the tagged output.
* The observation spaces are countably generated.
* Participation rates are fixed for each round.

`renyiLE_serverRun_rates` permits rates depending on the round index. It does not quantify over arbitrary history-dependent participation probabilities.

`RenyiLE` is a directional predicate. A two-sided guarantee follows by applying the theorem in both directions under the corresponding local premises.

Lines 798 to 822 correctly handle an arbitrary nonempty set of real orders above one. They establish a lower bound for the objective and use closedness to pass to its infimum. An optimizer is unnecessary.

The problem is at lines 66 to 69. Adaptive composition generally multiplies conditional moment upper bounds. Actual moments can be strictly smaller.

The strict Jensen comparison also needs \(a\ne0\). In the intended setting this means \(r>0\).

**Replacement for lines 52 to 59**

> Let \(\alpha>1\). Assume that the selected-client release has a directional Rényi bound \(r\) at every preceding history. With independent participation at probability \(\lambda\), the server transcript has directional Rényi divergence at most \(T\log(1-\lambda+\lambda e^{(\alpha-1)r})/(\alpha-1)\). Applying the result in both directions gives the corresponding two-sided guarantee. The participation probability may vary with the round index. With an independent schedule containing exactly \(m\) participations almost surely, the bound is \(mr\).

**Replacement for lines 66 to 69**

> A tagged round has moment \(1-\lambda+\lambda M\), where \(M\) is the selected-client moment. Adaptive composition multiplies uniform conditional moment bounds. Writing \(a=(\alpha-1)r\) and \(N\) for the participation count, the resulting moment bound is \(\mathbb E e^{aN}\). For \(r>0\) and nonconstant \(N\), strict convexity gives \(\mathbb E e^{aN}>e^{a\mathbb EN}\).

The fixed-count theorem at lines 835 to 861 is sound. The schedule law is common, the schedule is released, and the filter cardinality equals \(m\) almost surely.

The printed formula follows when \(m=\lambda T\). This equality requires an integer count. It is impossible for the one-round example with \(\lambda=1/100\).

### 3.6. Figure 5

**Verdict: PROBLEM in the publication wording.**

The [v3 Figure 5 caption](https://arxiv.org/html/2401.16251v3#S6.F5) gives

\[
T=20,\quad \tau=5,\quad \lambda=0.5,\quad
\sigma=1,\quad \delta=10^{-3}.
\]

The [v1](https://arxiv.org/html/2401.16251v1) and [v2](https://arxiv.org/html/2401.16251v2) versions supply the same participation probability in footnote 5 near the figure. Their captions omit that parameter.

I evaluated the \(q=1\) endpoint using the exact conditional Gaussian privacy formula averaged over \(N\sim\operatorname{Bin}(20,1/2)\).

| Order interpretation | Printed ε | Numerical divergence | Comparison with \(10^{-3}\) |
|---|---:|---:|---|
| Integer minimum, α = 2 | 56.907755279 | 0.000529120187 | Below |
| Real minimum, α ≈ 1.525652177 | 51.282608849 | 0.002895550573 | Above |
| Real candidate, α = 1.5 | 51.315510558 | 0.002868681596 | Above |

These reproduce Section 1.8 of the referee report.

The integer result concerns this Gaussian endpoint example. It does not establish universal validity of the integer-order server formula for these general training parameters.

The nearby text discusses a finite collection of candidate orders. The caption does not identify the accountant or the particular candidate collection used for the figure.

Lines 78 to 79 omit this limitation.

**Replacement for lines 78 to 79**

> At the Figure 5 parameters and \(q=1\), numerical evaluation of the Gaussian server example gives a divergence of approximately \(0.00052912\) at the integer-order minimum and \(0.00289555\) at the real-order minimum. The latter exceeds \(\delta=0.001\). The caption does not identify the accountant or order list used to produce the figure. These calculations concern the analytic formula.

The referee report also supplies analytical certificates for these comparisons. Neither Figure 5 calculation is a theorem in this Lean file.

### 3.7. Public code, experiments and surviving statements

**Verdict: OK, subject to the stated evidentiary limits.**

Lines 14 to 15 correctly attribute the code observation to the research note.

I checked the local note, `scan8_two_level_multistep.md`, line 107. It reports the logarithmic expression in the public accountant.

I did not inspect the public implementation. The referee report also explicitly records this limitation at lines 717 to 729.

The phrase “correct logarithmic formula” could be read as certifying the entire implementation. The evidence concerns only the reported expression.

**Replacement for lines 14 to 15**

> Our research note reports that the public accountant uses the logarithmic participation formula. The referee did not independently inspect the implementation. We found no evidence establishing that the reported experiments used the incompatible linear server expression.

Lines 104 to 113 correctly preserve the following results, with their respective hypotheses.

* The Rényi conversion to approximate DP.
* Adaptive Rényi composition.
* Post-processing of an already protected joint release.
* The local sampled Gaussian bound for fixed sensitivity and noise scale.
* Conditional record sampling when the other sampling probabilities remain unchanged.
* The two-stage amplification bound under a valid local guarantee.
* The Type II composition bound under that premise.
* The Type I formula with an exactly fixed participation count.
* The Type I formula for full participation.

The realized divisor needs an independent local analysis. The accuracy of the fitted inverse function remains unverified.

There is a reference issue at line 108. The current HTML heading renders the enhanced amplification result as “Lemma 0”. Its internal cross-reference identifies it as Lemma 2. The earlier referee report records typeset Lemma 6.

**Replacement for lines 108 to 109**

> The enhanced two-stage amplification lemma in Section 5.1 and the Type II composition bound remain valid under an actual conditional local Rényi guarantee.

This identifies the result unambiguously across renderings.

### 3.8. Public-note wording and novelty

**Verdict: PROBLEM in the numerical labels.**

Lines 119 to 124 give \(0.484853\) and \(0.00242\) as public numerical bounds. They are correct. The sentence does not explicitly identify them as numerical evaluations.

Line 124 clarifies the smaller Lean certificate, but the two decimals still need a numerical label.

**Replacement for lines 117 to 124**

> In arXiv 2401.16251v3, Section 5.1, equation (8), note (2), the server calculation uses \(\lambda T\rho^\tau\). Under the Poisson client selection of Section 4.1 and the fixed-scale Gaussian query of Section 5, the inequality as printed fails for these parameters. Take \(\lambda=0.01\), \(T=\tau=q=\sigma=L=1\) and \(\delta=10^{-5}\). The server observes participation and the selected client's update. Order 49 gives \(\widehat\varepsilon<1/2\). Lean proves a removal divergence greater than \(1/3600\). Numerical evaluation at the order-49 value gives \(\varepsilon\approx0.484852614\) and divergence approximately \(0.002423996\). A valid conditional local Rényi guarantee yields the logarithmic server bound. An exactly fixed participation count permits linear composition. This calculation establishes no effect on the reported experiments. The ACM publication was not compared.

The novelty statement at lines 139 to 142 agrees with Section 8.2 of the referee report. The logarithmic repair follows readily from the existing amplification formula and adaptive composition.

**Replacement for lines 139 to 142**

> The logarithmic one-round expression already appears in the two-stage amplification analysis of arXiv 2401.16251. Its extension to the tagged server transcript follows from the mixture moment calculation and adaptive Rényi composition. We did not find an earlier report of the Type I discrepancy demonstrated by this example.

### 3.9. Global instance `countablyGenerated_sum`

**Verdict: OK.**

Lines 688 to 733 prove countable generation for the measurable disjoint union.

I searched the imported library and mathlib for an existing generic instance with the same conclusion. I found none.

I also tested instance synthesis with all four modules and the full library imported.

| Type | With the new instance | With the new instance locally disabled |
|---|---|---|
| `Bool ⊕ Bool` | `countablyGenerated_sum` | Existing countable-type instance |
| `Unit ⊕ ℝ` | `countablyGenerated_sum` | Synthesis fails |
| Arbitrary countably generated `X ⊕ Y` | `countablyGenerated_sum` | No existing generic sum instance found |

The existing countable-type instance is in mathlib's `MeasureTheory/MeasurableSpace/CountablyGenerated.lean`, line 121. It has priority 100.

`MeasurableSpace.CountablyGenerated` is a proposition, defined at line 57 of that file. Overlapping proofs do not produce incompatible mathematical structures.

The global declaration changes instance search for some already-supported types. It introduces no observed conflict in the current library. A future generic mathlib instance could create redundant search paths.

## 4. M5. `DPLean/Sampling/TwoLevelReversal.lean`

### 4.1. Products and theorem statement

**Verdict: OK.**

Lines 242 to 250 define `hospitalProdRun`, `noiseRun` and `hospitalTV` exactly as described.

The two-level count law is defined in `TwoLevelHospital.lean`, lines 559 to 560. The hospital output is defined there at lines 985 to 986.

The product construction corresponds to independent repetitions with constant aligned unit gradients.

I also checked in Lean that the product definitions used by M5 and M6 are definitionally equal.

```lean
hospitalProdRun w σ T = hospitalSteps T w σ
noiseRun σ T = noisePi (fun _ : Fin T => σ)
```

Both proofs are `rfl`.

Lines 449 to 455 establish all four conclusions of `hospital_tv_reversal`.

1. Two-level TV is strictly smaller after one step.
2. Flat TV is strictly below \(0.2909\) after 100 steps.
3. Two-level TV is strictly above \(0.5944\) after 100 steps.
4. Flat TV is strictly smaller after 100 steps.

The result has no unproved hypothesis about gradients or domination.

### 4.2. Independent recomputation

**Verdict: OK.**

For \(K=10,h=1/100,u=1,\sigma=2\), the two-level distribution is

\[
P_W=0.99N(0,4)+0.01N(10,4).
\]

The flat distribution is the Gaussian mixture with weights \(\operatorname{Bin}(10,0.01)\).

The reference is \(Q=N(0,4)\).

#### One step

The two-level value is

\[
0.01\bigl(2\Phi(2.5)-1\bigr)
=0.009875806693484.
\]

The flat likelihood ratio crosses one at approximately \(x=0.539758224322\).

Integrating the two distributions above this threshold gives

\[
\operatorname{TV}(P_F,Q)
=0.019639017894713.
\]

The strict ordering agrees with Section 4.2 of the referee report and with `hospitalTV_one_lt`.

#### One hundred steps

The event used at lines 373 to 386 is that at least one output exceeds seven.

The independently computed values are

\[
a=\Phi(7/2)=0.9997673709209645,
\]

\[
b=\Phi(-3/2)=0.0668072012688581.
\]

The event discrepancy is

\[
a^{100}-(0.99a+0.01b)^{100}
=0.594425525260402.
\]

Using the rational endpoints of the Lean proof gives \(0.594415050070645\). This remains strictly above \(0.5944\).

For the flat distribution, I independently summed the second moment.

\[
M=\sum_{i,j=0}^{10}w_iw_j e^{ij/4}
=1.0029189233450056.
\]

Consequently,

\[
\frac12\sqrt{M^{100}-1}
=0.29085635402155.
\]

The rounded upper endpoint \(M\le1.002919\) gives \(0.29086075031856\). This remains strictly below \(0.2909\).

| Docstring constant | Independent check | Lean status |
|---|---:|---|
| \(\Phi(7/2)>0.9997672\) | 0.999767370921 | Proved, lines 345 to 349 |
| \(\Phi(-3/2)<0.066808\) | 0.066807201269 | Proved, lines 351 to 357 |
| 30-term lower calculation | 0.999767270170 | Proved |
| 10-term complementary calculation | 0.066807311882 | Proved |
| \(e^{1/4}\le1.284026\) | 1.284025416688 | Proved, lines 388 to 390 |
| \(M\le1.002919\) | 1.002918923345 | Proved, lines 393 to 418 |
| Two-level lower bound | 0.5944 | Proved |
| Flat upper bound | 0.2909 | Proved |

I verified the rational endpoint calculations using exact fractions.

The probability of at least one participation in 100 steps is \(1-0.99^{100}\approx0.633967659\). This supports the intuition at lines 59 to 60.

The certified bounds are correctly distinguished from the actual product TV values.

### 4.3. Scope of the general bounds

**Verdict: PROBLEM in the prose.**

The one-step strict inequality requires

\[
K\ge2,\quad 0<h<1,\quad 0<u\le1,\quad \sigma>0.
\]

Line 42 states these conditions correctly. Line 18 presents the strict comparison without them.

For example, \(K=1\) gives identical count laws. The strict comparison then fails.

Lines 293 and 304 require positive noise and normalized nonnegative weights. Line 43 describes their scope as all parameters.

**Replacement for lines 18 to 19**

> For \(K\ge2\), \(0<h<1\), \(0<u\le1\) and \(\sigma>0\), two-level sampling has strictly smaller one-step total variation distance. For one explicit parameter choice, the order reverses after 100 steps.

**Replacement for lines 43 to 44**

> For every probability mass function on the counts, every positive noise scale and every finite number of steps, `le_hospitalTV` and `hospitalTV_le` give an event lower bound and a second-moment upper bound.

### 4.4. Worst-case gradients

**Verdict: PROBLEM.**

The referee report establishes the worst-case interpretation at lines 2181 to 2201.

The argument uses a Gaussian half-space test. All count-conditioned shifts attain their respective extremal event probabilities when the protected gradients are aligned. Adaptive composition then yields the product bound.

The audited Lean file does not formalize that argument.

Lines 459 to 466 prove `flat_adaptive_hundred_lt` with a premise of the form

```lean
∀ t hist, Dominates flatPair noisePair (κ t hist) (κ' t hist)
```

The premise is substantive. It already requires the appropriate one-step domination at every history. Its time quantifier extends over all natural numbers.

`dominates_groupStep_remove` in `OneDirection/GroupStep.lean`, lines 210 to 219, supplies a related one-step theorem using the library's `patientStep` representation. The audited file does not establish the identification with its `hospitalOutput` representation.

The final sentence at lines 34 to 35 is consequently stronger than the formal result.

The limitation at lines 71 to 72 is useful. It still needs an explicit statement about worst-case optimality.

**Replacement for lines 29 to 35**

> Constant aligned unit gradients give the product laws studied here. Section 5.7 of the referee report gives a separate mathematical argument that these gradients attain the worst-case hospital privacy curve for each sampler. Worst-case optimality over gradients is outside this Lean file. The theorem `flat_adaptive_hundred_lt` extends the flat upper bound to adaptive runs satisfying the stated one-step domination hypothesis at every history.

**Replacement for lines 69 to 72**

> The comparison assumes hidden sampling indicators, data-independent sampling probabilities, a common positive noise scale and whole-hospital addition or removal. The hospital sum receives no further clipping. This file does not derive the count-mixture laws from the sampling mechanism or establish their worst-case optimality over adaptive gradients.

### 4.5. Prior art

**Verdict: OK.**

[arXiv 2401.10294v2](https://arxiv.org/html/2401.10294v2), revised 13 March 2024, gives the binomial Gaussian product account in Theorem 3.1. Section 3.3 gives the constant aligned-gradient attainment construction.

The event lower bound and the second-moment upper bound are standard methods.

The statement at line 82 is appropriately narrow.

The referee report's numerical Chernoff comparisons at lines 1863 to 1880 are also accurately described. The relevant numerical examples were reproduced.

| Noise scale | Two-level Chernoff information | Flat Chernoff information |
|---:|---:|---:|
| 0.4 | 0.19625 | 0.21760 |
| 1 | 0.06028 | 0.04879 |

The file correctly labels this discussion as numerical.

## 5. M6. `DPLean/Sampling/TwoLevelThreeCrossings.lean`

### 5.1. Definitions and theorem statements

**Verdict: OK.**

Lines 79 to 100 correctly construct the product of Gaussian count mixtures.

Lines 314 to 331 establish that the removal direction bounds the addition direction for nonnegative ε under normalized nonnegative weights and positive noise.

Lines 336 to 339 define the signed difference in the correct order.

\[
D(\varepsilon)=H_\varepsilon(P_W\Vert Q)
-H_\varepsilon(P_F\Vert Q).
\]

Lines 361 to 379 prove that this difference has the same comparison signs as the two-sided curves. The proof explicitly excludes infinite divergence values before using `ENNReal.toReal`.

Lines 470 to 482 give four quantitative approximations. Lines 485 to 506 establish four strict comparisons. Lines 510 to 524 apply continuity to three disjoint open intervals.

Lines 528 to 538 correctly formalize the internal conjecture through the absence of three strictly alternating signed values. The witness satisfies every parameter constraint in the universal statement.

The theorem is nonvacuous. It refutes the conjecture through a valid interior participation probability, positive noise and two genuine steps.

The exact number of crossings remains undetermined. Line 55 states this limitation correctly.

### 5.2. Independent recomputation

**Verdict: OK.**

The parameters are

\[
K=T=2,\quad h=1/2,\quad u=1,\quad \sigma=1/100.
\]

The one-step count probabilities are

\[
w_W=(1/2,0,1/2),\qquad
w_F=(1/4,1/2,1/4).
\]

Their products give nine possible count vectors. Their squared lengths belong to

\[
\{0,1,2,4,5,8\}.
\]

The shifted-component likelihood-ratio mean under its own distribution is

\[
\frac{\|v\|^2}{2\sigma^2}=5000\|v\|^2.
\]

I enumerated the nine vectors with exact rational arithmetic.

| \(N\) | ε | Two-level tail probability | Flat tail probability | Difference |
|---:|---:|---:|---:|---:|
| 0 | 2500 | \(3/4\) | \(15/16\) | \(-3/16\) |
| 1 | 7500 | \(3/4\) | \(11/16\) | \(1/16\) |
| 4 | 22500 | \(1/4\) | \(5/16\) | \(-1/16\) |
| 5 | 27500 | \(1/4\) | \(1/16\) | \(3/16\) |

The quantitative proof at lines 405 to 438 is correct.

For \(s=1/20\) and integer \(N\le5\), the upper and lower exponential estimates both have exponent at most \(-50\).

The proof uses

\[
e^{-50}\le2^{-50}
\]

and

\[
9\cdot2^{-50}
=7.993605777301127\cdot10^{-15}
<10^{-14}.
\]

Thus each mixture has error below \(10^{-14}\). Each difference has error below \(2\cdot10^{-14}\).

The four approximation errors are Lean-certified.

The earlier report's Chebyshev certificate also checks out.

\[
\frac{80000}{2500^2}=0.0128<\frac1{64},
\]

\[
\frac{80000}{2490^2}+0.001
\approx0.013903018<\frac1{64}.
\]

The constant \(1/64\) at line 48 belongs to the report's analytical proof. It is explicitly attributed there. The audited file proves the stronger estimate.

All three stated crossing intervals are correct.

### 5.3. Scope qualifications

**Verdict: PROBLEM in several short sentences.**

Line 11 states the earlier unique-crossing theorem without parameter restrictions. The actual theorem is `hospitalCurve_unique_crossing` in `TwoLevelHospital.lean`, lines 1169 to 1173.

**Replacement for line 11**

> For one step, \(K\ge2\), \(0<h<1\), \(0<u\le1\) and \(\sigma>0\), the two privacy curves cross exactly once on \(\varepsilon\ge0\).

Line 32 describes general finite Gaussian mixtures. The formal bounds compare a finite mixture of shifts of a common isotropic Gaussian with its centered reference.

**Replacement for lines 32 to 35**

> `mixCall_le` and `le_mixCall` bound the hockey-stick divergence between a finite mixture of Gaussian shifts and the centered Gaussian with the same positive isotropic noise scale. For every normalized count law and \(\varepsilon\ge0\), the removal divergence is at least the addition divergence.

The phrase “the larger one” at line 35 can suggest strictness. Equality holds at ε zero.

Lines 42 to 43 leave the law of the likelihood-ratio mean implicit. Under the centered Gaussian the mean has the opposite sign.

**Replacement for lines 42 to 44**

> For a shift \(v\), the log-likelihood ratio against the centered Gaussian has mean \(5000\|v\|^2\) under the shifted Gaussian. At \(\varepsilon=5000(N+1/2)\), the mixture divergence is close to the total probability of components satisfying \(\|v\|^2>N\).

Line 37 is also somewhat broader than the example establishes.

**Replacement for lines 37 to 38**

> After composition, the order of these two privacy curves can change repeatedly as \(\varepsilon\) increases. This counterexample uses very small noise and privacy levels in the thousands. It establishes failure of the unrestricted crossing conjecture in a practically extreme regime.

### 5.4. Numerical search between 0.5 and 5

**Verdict: OK.**

Line 57 explicitly records that the research note found no second sign change for noise scales between 0.5 and 5.

I reran the original search in `scratch/night8/two_level_multistep/more.py`, lines 14 to 20.

The search uses 250 random cases, hospital sizes from 2 through 15, sampling probabilities drawn between 0.03 and 0.97, and noise drawn on a logarithmic scale between 0.5 and 5. The tested horizons are 2, 3, 5, 10 and 30.

The reproduced counts are as follows.

| Observed sign changes | Cases |
|---:|---:|
| 0 | 103 |
| 1 | 147 |
| 2 or more | 0 |

This agrees with `scan8_two_level_multistep.md`, line 172.

The search is numerical. It does not establish uniqueness throughout that parameter range. The docstring correctly states this limitation.

The same script emitted overflow warnings in separate Chernoff calculations at extreme parameter choices. Those warnings concern a separate computation from the 250-case crossing search.

### 5.5. Conjecture 1 of arXiv 2407.07737

**Verdict: PROBLEM. This is the most important publication finding.**

Lines 63 to 67 correctly identify the crossing conjecture as an internal research conjecture. They also explicitly say that the file does not refute Conjecture 1 of arXiv 2407.07737.

Those two statements need to be distinguished carefully.

[Section 3 of arXiv 2407.07737v1](https://arxiv.org/html/2407.07737v1) defines the example-level and user-level noise multipliers as infima of sufficient positive noise scales. Conjecture 1 asserts

\[
\sigma_{\mathrm{ELS}}\le K\sigma_{\mathrm{ULS}}
\]

when the maximal group sizes agree and \(p=q\). It quantifies over all ε, δ, T, p and K.

This is a calibrated-noise inequality. The internal conjecture concerns the number of crossings at a fixed noise scale.

However, at \(u=1\), the two experiments are directly related.

* The flat count is \(\operatorname{Bin}(K,h)\). This is the ELS count.
* The two-level count is \(K\operatorname{Bern}(h)\).
* Dividing the two-level transcript by \(K\) produces the ULS pair with noise scale \(\sigma/K\).

The existing `TwoLevelHospital.lean`, lines 90 to 92, already records this rescaling.

A negative sign of the M6 difference therefore has implications for the calibrated-noise comparison.

#### A concrete calibrated counterexample

I checked the following parameters.

\[
K=T=2,\quad p=q=1/2,\quad
\varepsilon=22500,\quad \delta=9/32.
\]

The M6 estimates imply

\[
H_{\mathrm{two}}(0.01)
<\frac14+10^{-14}
<\frac9{32},
\]

\[
H_{\mathrm{flat}}(0.01)
>\frac5{16}-10^{-14}
>\frac9{32}.
\]

For a strict comparison of infima, a gap in sufficient noise scales must also be established.

I proved the required gap in scratch Lean using the actual ELS and ULS definitions of `Literature/ElsUlsSteps.lean`, lines 43 to 60.

The proof gives

\[
\sigma_{\mathrm{ULS}}\le\frac1{200},
\qquad
\sigma_{\mathrm{ELS}}\ge\frac{101}{10000}.
\]

It follows that

\[
\boxed{
2\sigma_{\mathrm{ULS}}
\le0.01
<0.0101
\le\sigma_{\mathrm{ELS}}.
}
\]

The proof for the ELS lower bound uses `le_mixCall` from the audited file. It applies uniformly to every positive scale at most \(101/10000\).

For the count vectors with squared length greater than four, the total flat weight is \(5/16\). Their Gaussian divergence parameters are at least 24000 throughout that noise interval. The exponential estimate bounds the total error by \(9/512\). Hence the flat divergence remains above \(9/32\).

For ULS, dividing the two-level output by two gives a sufficient noise scale of \(1/200\).

I also verified that both calibrated noise multipliers are positive and finite.

The relevant scratch results are in `Threshold.lean`.

| Lines | Result |
|---|---|
| 9 to 29 | `threshold_test`, the strict separation at \(9/32\) |
| 35 to 86 | `flat_test`, insufficiency of every flat noise scale through \(101/10000\) |
| 88 to 123 | `user_test`, sufficiency of the ULS scale \(1/200\) |
| 125 to 135 | `calibration_test`, the strict reverse calibrated inequality |
| 139 onward | `calibration_range`, positivity and finiteness of both multipliers |

All these checks compiled successfully. The axiom output for `threshold_test`, `calibration_test` and `calibration_range` was exactly

```lean
[propext, Classical.choice, Quot.sound]
```

The existing library already has general counterexamples to the calibrated conjecture. See `Literature/ElsUlsInterior.lean`, lines 337 to 348. The present audit establishes an explicit calibrated consequence of the particular M6 example.

Consequently, the requested disclaimer is present in the docstring, but its unrestricted mathematical reading is unsafe. The audited module itself stops at the crossing statements. Its example also supplies a counterexample to the arXiv calibration conjecture through a separate argument.

**Replacement for lines 63 to 67**

> The multiple-crossing conjecture was stated in our research note. Conjecture 1 of arXiv 2407.07737v1 concerns calibrated noise multipliers. The present module proves the crossing statements. At \(u=1\), rescaling the two-level transcript relates its count law to user-level sampling. A separate calibration argument shows that the same example also violates the arXiv noise-multiplier inequality at \(K=T=2\), \(p=q=1/2\), \(\varepsilon=22500\) and \(\delta=9/32\).

There is a further bibliographical qualification. `Literature/ElsUlsDefs.lean`, lines 29 to 34, records that Conjecture 1 occurs in the arXiv version and is absent from the conference version. I did not independently compare the conference publication. The wording above identifies the arXiv version explicitly.

### 5.6. Novelty

**Verdict: OK for the multiple-crossing claim.**

The sources and verdicts at lines 68 to 69 agree with Section 8.5 of the referee report.

[arXiv 2401.10294v2](https://arxiv.org/html/2401.10294v2) supplies the Gaussian-mixture product machinery.

[arXiv 2407.07737v1](https://arxiv.org/html/2407.07737v1) supplies the related sampling comparison and its noise-calibration conjecture.

The novel claim under review is the explicit multiple-crossing construction for these two hospital count laws. The previous report did not find an earlier construction of this kind.

**Publication wording**

> The Gaussian-mixture product accounting is established in arXiv 2401.10294. The example-level and user-level comparison at \(u=1\), after rescaling, appears in arXiv 2407.07737. We did not find an earlier construction exhibiting multiple crossings of these two hospital privacy curves.

## 6. Numerical publication labels

| File and lines | Numbers | Status |
|---|---|---|
| M1, 47 to 48 | 0.3413, 0.1915 | Correct numerical evaluations. Already labelled. |
| M1, 50 to 52 | 0.04741, 0.02758, 0.04088, 0.04740 | Correct numerical evaluations. Already labelled. |
| M1, 59 to 61 | Exponents \(3/4\), \(1/4\), threshold \(m/2\) | Analytical construction implemented in Lean. |
| M2, 35 to 44 | Example parameters, 49, \(49/200\), 48, \(1/2\), \(1/3600\), 27 | Lean-certified parameters and inequalities. |
| M2, 45 to 46 | 0.002424, 242 | Correct numerical evaluations. The script attribution and “about” identify them adequately. |
| M2, 63 to 64 | \(3/2\), 2, \(1/5\), 12, 100000 | Lean-certified analytical certificate. |
| M2, 78 to 79 | Figure 5 verdicts | **Needs explicit numerical qualification and accountant uncertainty.** |
| M2, 119 to 124 | 0.484853, 0.00242 | **Correct but missing explicit numerical labels.** |
| M5, 39 to 43 | 10, \(1/100\), 1, 2, 100, 0.5944, 0.2909 | Lean-certified example and inequalities. |
| M5, 51 to 57 | 7, \(7/2\), \(-3/2\), 0.99, 0.01, 0.9997672, 0.066808, 30, 10, 1.002919, 1.284026 | Lean-certified proof constants. |
| M6, 20 to 27 | All example parameters, levels, fractions, error and intervals | Lean-certified. |
| M6, 42 to 50 | Nine vectors, squared lengths, 5000, tail probabilities, \(1/20\), \(e^{-50}\) | Analytical quantities established in the Lean proof. |
| M6, 48 | \(1/64\) | Analytical certificate from the referee report. Correctly attributed. |
| M6, 57 | 0.5 to 5 | Numerical search range. Correctly attributed and independently reproduced. |

The absent Lean proofs that matter for publication are the general hidden-schedule attainment classification, the realized-divisor counterexample, the Figure 5 calculations and the worst-case hospital-gradient argument. The additional calibrated consequence of M6 has now been checked separately in scratch Lean.