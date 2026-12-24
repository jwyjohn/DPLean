# codex review (lean audit c1: sampling: split of the rate, participation counts, realized divisor), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review; they differ from the line numbers in this repository. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Finding |
|---|---|---|
| Lean compilation and axioms | OK | All three source files pass individual Lean checks. All 63 axiom checks use only the three standard axioms. |
| Patient supremum sets | OK | The sets are the original sets from `TwoLevelMultiStep.lean`. Both are nonempty. Their quantifiers and observers are correct. |
| M3 patient rates and ordering | OK | The extended nonnegative real divisions have their intended meaning. Both weak inequalities and the stated strict inequalities hold. |
| M3 patient model description | PROBLEM | The description omits positive noise, the dimension assumption and some independence requirements. |
| M3 equality at one step | OK | The theorem explicitly proves the removal value. I independently verified the addition value in Lean. |
| M3 hospital comparisons | OK | The comparisons concern the aligned unit-gradient pair. The limitation is explicit. |
| M3 Rényi definition and finiteness | OK | The definition is standard on the stated domain. The relevant moments are finite and positive. |
| M3 reverse Rényi comparison | OK | The small-noise qualification is explicit. I independently reproduced nonmonotonicity at noise level 2. |
| M3 reverse limit example | PROBLEM | The module description omits the one-step qualification. |
| M3 prior art | PROBLEM | The weak comparison follows easily from earlier work and the patient supremum theorem. Strictness needs a separate argument. |
| M3 numerical examples | OK | Every displayed numerical estimate agrees with my recomputation. |
| M4 Rényi comparison | OK | The Jensen comparison and equality condition are correct. The limitation to a formula is explicit. |
| M4 Gaussian crossing | OK | The Gaussian profile, uniqueness, signs and connection to the exact patient suprema are correct. |
| M4 general mixture description | PROBLEM | The description omits nonconstancy. A constant positive signal gives equality at every level. |
| M4 schedule assumptions and attainment | PROBLEM | The independence assumption and the hypotheses of the cited nonattainment theorem need clarification. |
| M4 general record rate | OK | The eventual inequality is proved. The uniqueness claim is correctly labelled ONLY NUMERIC. |
| M4 private imports | OK | All four private declarations exist and are used. They create a maintenance dependency. |
| M4 prior art | PROBLEM | Earlier option pricing results substantially overlap the mathematics of the Gaussian crossing. |
| M4 numerical examples | OK | Both roots and all four displayed profile values agree with my recomputation. |
| M2B printed formula | OK | The integer-order expression and the full-rate real-order expression match the indicated readings of equation (8). |
| M2B Algorithm 3 | PROBLEM | The realized divisor is faithful at the stated parameters. The description needs the microbatch convention and both occurrences of the learning rate. |
| M2B removal adjacency | OK | Equation (6) specifies removal. Replacement with a fixed record count eliminates this variance effect at full record sampling. |
| M2B two-record counterexample | OK | The event, numerical certificate and both infimum statements are correct. |
| M2B full participation | PROBLEM | The theorem is correct. The prose should identify the failure of the local numerical bound explicitly. |
| M2B 200-record counterexample | OK | Both local order-49 bounds hold. The server inequality fails for both order domains. |
| M2B modelling-choice table | PROBLEM | Several choices from the reference report are missing. Two further algorithm conventions need explicit treatment. |
| M2B publication wording | PROBLEM | The opening needs a more precise conditional verdict. The examples also need a practical-parameter qualification. |
| M2B prior art | PROBLEM | Earlier documentation explicitly warns about privacy leakage from dividing by the actual batch size. |
| M2B numerical examples | OK | All displayed estimates and rational certificates agree with my recomputation. |

## 1. Verification and scope

I checked the three source files individually with `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false`. All three returned exit status zero.

I also imported the three modules together in a scratch file. I ran `#print axioms` on every public theorem identified in the three files and on `isProbabilityMeasure_realizedMean`.

| File | Declarations checked | Axioms |
|---|---:|---|
| `TwoLevelSplit.lean` | 22 | `propext`, `Classical.choice`, `Quot.sound` |
| `FixedCountCrossing.lean` | 21 | `propext`, `Classical.choice`, `Quot.sound` |
| `RealizedDivisor.lean` | 20 | `propext`, `Classical.choice`, `Quot.sound` |

No checked declaration depends on `sorryAx` or an additional project axiom.

The scratch checks also establish the following facts.

1. Both patient value sets are nonempty.
2. The extended nonnegative real quotient is positive, at most one, and agrees with ordinary real division.
3. The hospital reverse Rényi moment is nonzero. The real divergence agrees with `RenyiLE` on the relevant domain.
4. The fresh participation crossing has a concrete instance with \(T=2\), \(m=1\), \(h=1/2\), \(\sigma=1\), and a deterministic competing schedule.
5. The one-step addition supremum has the same closed form as the removal supremum at \(\varepsilon=0\).
6. The full-participation divisor counterexample also works for the real-order infimum.

All audit files are inside the permitted scratch directory. I made no changes to the audited modules. I did not run `lake build`.

## 2. Shared patient model and extrema

### 2.1. The sets are correct

The relevant definitions are in `DPLean/Sampling/TwoLevelMultiStep.lean`, lines 947 to 961.

`removeValues E π u σ ε` quantifies over

* a natural number \(K\),
* a gradient rule indexed by time, previous outputs and records in `Fin K`,
* measurability in the output history,
* a target in `Fin K`,
* the bound \(\|g(t,y,i)\|\leq1\) for every record, time and history.

The two datasets are `Finset.univ` and `Finset.univ.erase i₀`.

The same gradient rule appears on both sides. In particular, common records cannot change their gradient at the same history just because the target was removed.

`addValues` exchanges the two measures.

The sets contain the values generated by \(K=1\), target zero and identically zero gradients. I verified this witness in Lean for arbitrary schedule, rate, noise and privacy level.

The observer receives the complete sequence of noisy sums. The observer does not receive the schedule or the record masks.

`scheduledKernel`, lines 482 to 484, releases pure Gaussian noise on an inactive step. `hospitalRun`, lines 491 to 497, first draws the schedule and then runs the sampling and noise kernels.

The released-indicator comparison experiment is a separate mathematical representation of the supremum.

### 2.2. Least upper bounds and attainment

The three new files contain no new `IsGreatest`, `IsLeast` or `IsLUB` statements.

The relevant imported results are as follows.

| `TwoLevelMultiStep.lean` | Set and conclusion |
|---|---|
| 990 to 1000 | `isLUB_removeValues` gives the average removal curve. |
| 1003 to 1013 | `isLUB_addValues` gives the average addition curve. |
| 1016 to 1020 | `isLUB_patientValues` gives the average removal curve for the union. |
| 1025 to 1035 | `isLUB_patientValues_fresh` identifies the binomial average and the released-indicator product divergence. |
| 1038 to 1043 | `isLUB_addValues_fresh` provides the corresponding addition result. |
| 1064 to 1069 | `isLUB_patientValues_count` covers any schedule with count \(m\) almost surely. |
| 1125 to 1145 | The deterministic schedule results establish actual greatest elements. |
| 1262 to 1293 | `lt_of_mem_patientValues` establishes nonattainment under additional hypotheses. |

The upper bounds range over all permitted hospital sizes and gradient rules. The lower-bound construction uses hospitals of increasing size. Both parts concern the same sets.

A fixed participation **count** can still have a random schedule. The deterministic schedule attainment results alone do not establish attainment for every fixed-count law.

No empty-set convention or infinite supremum explains any of the main comparisons.

### 2.3. Missing assumptions in both module descriptions

**PROBLEM.** `TwoLevelSplit.lean`, lines 11 to 20. `FixedCountCrossing.lean`, lines 14 to 18.

Both descriptions need the positive-noise and ambient-space assumptions. They also need to specify the randomness in the conditional experiment.

This matters especially for M4. Independence from the data alone is insufficient. `noise_dependent_schedule_breaks`, `TwoLevelMultiStep.lean`, lines 1311 to 1317, gives a formal counterexample.

**Replacement sentences for both files**

> Fix a nonzero finite-dimensional real inner product space and a noise level \(\sigma>0\). The hidden participation schedule is independent of the data, the record sampling coins and the Gaussian noises. Conditional on the schedule, each participating step uses fresh independent record sampling and Gaussian noise. An inactive step releases pure Gaussian noise. The observer receives the complete sequence of noisy sums. Common records use the same measurable gradient rule on both neighbouring datasets at each given history.

For M3, retain the additional requirement that the participation coins are independent across steps.

## 3. `DPLean/Sampling/TwoLevelSplit.lean`

### 3.1. The split rates

**OK.** Lines 118 to 168, 210 to 246 and 580 to 637.

The parameters satisfy

\[
0<q\leq h\leq h'\leq1.
\]

In `ℝ≥0∞`, these conditions imply that \(q,h,h'\) are finite and the two denominators are nonzero.

The rates satisfy

\[
0<q/h'\leq q/h\leq1,
\qquad
h(q/h)=h'(q/h')=q.
\]

The file proves the multiplication identities in `split_shift`. The independent scratch check also verifies

\[
(q/h).\mathrm{toReal}
=q.\mathrm{toReal}/h.\mathrm{toReal}.
\]

The boundary cases \(q=h\) and \(h'=1\) have their intended meanings.

The replacement probability in `splitRate` is

\[
r=\frac{h'-h}{1-h}.
\]

Its use in the strict comparison has \(h<h'\leq1\), so the denominator is positive. `dominates_split` handles equal rates separately.

### 3.2. Patient comparisons

**OK.** Lines 210 to 246, 495 to 572 and 584 to 637.

`releasedStep_bind_splitKernel` establishes both output-law identities. The shifted weight stays \(q\), the unshifted real weight becomes \(h'-q\), and the null weight becomes \(1-h'\).

`dominates_split` proves both directed product comparisons for every real privacy level.

`patient_split_le`, lines 604 to 613, then compares exactly the three intended suprema. It covers every natural number of steps, including zero.

`patient_split_lt`, lines 617 to 626, has precisely the two strictness cases requested.

| Conditions | Removal | Addition | Union |
|---|---|---|---|
| \(T\geq1,\ \varepsilon>0\) | Strict | Weak | Strict |
| \(T\geq2,\ \varepsilon=0\) | Strict | Strict by TV symmetry | Strict |
| \(T=1,\ \varepsilon=0\) | Equal | Equal | Equal |
| \(T=0,\ \varepsilon\geq0\) | Equal | Equal | Equal |

The hypotheses do not assume the desired strict inequality.

For positive \(\varepsilon\), the proof uses the empty original schedule and absolute continuity. It also proves that a branch of positive probability has positive removal divergence.

For zero \(\varepsilon\), the proof uses two distinct singleton schedules. The conflict set has positive measure and gives opposite signs for their likelihood-ratio differences.

The argument works at both \(q=h\) and \(h'=1\).

**PROBLEM.** Lines 65 to 67 omit the positive-divergence part of the first strictness argument. Equality of laws in one branch and absolute continuity alone would permit every branch to have equal laws.

**Replacement**

> For \(\varepsilon>0\), an optimal event in the empty original schedule must have probability zero there. Every other branch is absolutely continuous with respect to that branch. The all-active schedule has positive probability and positive removal divergence, so no event can be optimal in every branch.

### 3.3. One-step equality and addition

**OK.** Lines 628 to 637.

`patient_split_one_step` explicitly establishes the removal supremum

\[
q\left(2\Phi\left(\frac1{2\sigma}\right)-1\right).
\]

I verified its addition counterpart in scratch Lean using `toReal_hockeyStick_swap`. The union has the same value by the imported least-upper-bound theorem.

**PROBLEM.** Line 34 attributes the entire equality to a theorem whose conclusion mentions only removal.

**Replacement**

> At \(T=1\) and \(\varepsilon=0\), `patient_split_one_step` gives the removal supremum \(q(2\Phi(1/(2\sigma))-1)\) for every split. Symmetry of total variation gives the same addition value, and the two-sided supremum agrees with it.

The statement about addition in line 81 is mathematically sound. For \(q<h<h'\), the tagged removal likelihood ratios are bounded below by \(1-q/h\) in each coordinate. Both addition divergences vanish for

\[
\varepsilon\geq -T\log(1-q/h).
\]

This is also consistent with the reference report, lines 1986 to 1990. The new module does not establish this particular threshold.

### 3.4. Hospital pair and convex order

**OK.** Lines 21 to 23, 36 to 42, 82 to 86 and 643 to 746.

`hospitalWeight` in `TwoLevelHospital.lean`, lines 559 to 560, is exactly

\[
w_h(j)=(1-h)\mathbf1_{\{j=0\}}
+h\binom Kj(q/h)^j(1-q/h)^{K-j}.
\]

`hospitalOutput`, lines 985 to 986, convolves this count with \(N(0,\sigma^2)\).

`hospitalProdRun` and `noiseRun` in `TwoLevelReversal.lean`, lines 242 to 246, form the intended independent products.

The hospital observer sees the noisy scalar sums. The count and participation indicator are hidden.

`hospital_split_convexLE` proves the convex comparison for every positive scaling factor. Taking that factor to be one gives the count comparison.

The algebraic statements at lines 672 and 694 omit \(h'\leq1\). Their definitions permit signed weights outside the probability range. The probability interpretation is valid under the module's stated restriction \(h'\leq1\). The actual output-law and Rényi comparison theorems include that restriction.

`hospital_split_moment_lt` proves strict comparison of both `mixMoment` and `mixEntropy`. The latter is the one-step likelihood-ratio expression for removal KL divergence.

The module correctly limits its hospital results to constant aligned unit gradients. Section 5.7 of the reference report remains a separate argument on paper.

**PROBLEM.** Lines 50 to 52 give the clinical interpretation without repeating the hospital-pair qualification. A public document could easily extract these sentences independently.

**Replacement**

> For the hospital with constant aligned unit gradients, increasing \(h\) decreases the removal Rényi divergence and increases the one-step total variation distance. The preferred split therefore depends on the privacy measure and the observation horizon.

### 3.5. Real-valued Rényi divergence

**OK.** Lines 756 to 925.

The definition is

\[
D_\alpha(P\Vert Q)
=\frac{\log\int(dP/dQ)^\alpha\,dQ}{\alpha-1}.
\]

It is standard for probability measures with \(P\ll Q\), \(\alpha>1\), and a finite moment.

Lean's `ENNReal.toReal` maps infinity to zero. Lean's real logarithm is also total. Consequently, this particular definition requires domain checks whenever it is used.

Those checks are available here.

* `renyiLE_iff_renyiDivergence_le`, lines 762 to 765, explicitly requires absolute continuity, a nonzero moment and a finite moment.
* `hospital_moment_eq`, lines 828 to 842, proves absolute continuity and identifies the forward moment with a finite real expression.
* Lines 807 to 825 and 838 to 839 establish the required integrability.
* `hospital_reverse_moment_eq`, lines 860 to 893, proves the reverse identity and absolute continuity.
* Lines 844 to 853 bound the negative power by \(w_0^{1-\alpha}\).
* Lines 922 to 925 establish positivity for the forward strict comparison.
* Lines 985 to 1002 establish positive zero-count mass for both splits in the reverse comparison.

I independently proved the nonzero-moment condition for absolutely continuous probability measures and instantiated the reverse `RenyiLE` equivalence in Lean.

There is no use of an infinite moment converted to zero in the hospital results.

**PROBLEM.** Lines 756 to 758 describe the general definition without mentioning that the equivalence theorem requires a nonzero moment. This is automatic for the intended probability measures.

**Replacement**

> For probability measures \(P\ll Q\), order \(\alpha>1\), and a finite positive Rényi moment, `renyiDivergence` is the usual real-valued Rényi divergence. `renyiLE_iff_renyiDivergence_le` gives its equivalence with `RenyiLE` on this domain.

### 3.6. Reverse direction and small noise

**OK.** Lines 43 to 46, 84 and 929 to 1023.

The reverse result has the correct quantifier order.

For fixed \(K,q,h,h',\alpha,T\) satisfying the hypotheses, there exists \(\sigma_0>0\) such that the reverse divergence is strictly larger for \(h'\) whenever \(0<\sigma<\sigma_0\).

No uniform threshold is asserted.

The general comparison is stronger than the particular example in Section 5.6 of the reference report. The extra generality is proved in Lean through strict ordering of the zero-count masses.

For the example,

\[
w_{1/2}(0)=1/2,\qquad w_1(0)=1/4.
\]

The one-step limits are

\[
\log2=0.693147180560\ldots,\qquad
\log4=1.386294361120\ldots.
\]

**PROBLEM.** Lines 45 to 46 omit \(T=1\). The preceding sentence states a limit proportional to \(T\).

**Replacement**

> For one step, \(K=2\) and \(q=1/2\), `reverse_renyi_example` gives the limits \(\log2\) at \(h=1/2\) and \(\log4\) at \(h'=1\).

I also independently reproduced the warning about larger noise. These are numerical integrations of the reverse order-2 moment for \(K=5\), \(q=0.1\), \(\sigma=2\), \(T=1\).

| \(h\) | Numerical \(D_2(Q\Vert P_h)\) |
|---:|---:|
| 0.10 | 0.0621868684 |
| 0.37 | 0.0545967088 |
| 1.00 | 0.0553935921 |

The reverse divergence decreases and subsequently increases. The existing small-noise qualification is essential.

### 3.7. Numerical audit

**OK.** Lines 54 to 57.

For the patient calculation, I discretized the one-step privacy loss using its Gaussian mixture CDF, included the inactive atom and composed 100 independent copies by FFT. I repeated the calculation with finer grids and a wider integration range.

The parameters are \(q=0.04\), \(T=100\), \(\sigma=1\), \(\varepsilon=2\).

| \(h\) | \(u=q/h\) | Docstring interval | Recomputed estimate |
|---:|---:|---:|---:|
| 0.2 | 0.2 | 0.044296 to 0.044322 | 0.04430916645 |
| 0.5 | 0.08 | 0.004997 to 0.005011 | 0.00500369088 |
| 1 | 0.04 | 0.000308 to 0.000311 | 0.00030931663 |

All three estimates lie inside the stated intervals. These remain numerical checks without certified rounding bounds.

For the hospital calculation, I used

\[
D_2(P_h\Vert Q)
=\log\sum_{i,j}w_h(i)w_h(j)e^{ij/\sigma^2}.
\]

I computed TV from the unique threshold at which the likelihood ratio equals one.

The parameters are \(K=5\), \(q=0.2\), \(\sigma=1\), \(T=1\).

| Hospital rate | Recomputed removal \(D_2\) | Recomputed TV |
|---:|---:|---:|
| 0.2 | 21.7811241755 | 0.1975161339 |
| 1 | 9.2087792153 | 0.3333698386 |

The four rounded values in the docstring are correct.

All these decimal estimates are covered by the numerical qualification at line 54.

### 3.8. Prior art

**PROBLEM.** Lines 92 to 93.

The reference report, Section 8.3, correctly identifies the disclosed-client experiment in [Privacy Amplification via Random Participation in Federated Learning](https://arxiv.org/html/2205.01556), Section 5.1.2 and Theorem 5.2.

Section 5.4 explicitly studies variation of the two sampling probabilities at fixed product. It reports the direction of the trade-off numerically.

The additional ingredients for the present weak theorem are the null-replacement kernel, product postprocessing and the exact hidden-schedule supremum.

The strict comparison requires an additional argument. Ordinary data processing supplies only a weak inequality.

**Replacement**

> The weak patient ordering follows easily from the disclosed-client experiment of arXiv:2205.01556, Theorem 5.2, by applying the kernel independently in each step and using the exact hidden-schedule supremum. Section 5.4 of that paper also studies the two rates at fixed product. The strict inequalities require a separate argument.

The hospital prior-art verdict **PARTLY KNOWN** is appropriate.

I checked the following precedents.

* [Fine-Tuning Large Language Models with User-Level Differential Privacy](https://arxiv.org/html/2407.07737), Lemma 1, gives the integer-order one-sided boundary comparison after rescaling.
* [Tight Group-Level DP Guarantees for DP-SGD](https://arxiv.org/html/2401.10294), Theorem 3.1 and Section 3.3, gives the flat binomial Gaussian mixture, composition and attainment.
* [Unified Mechanism-Specific Amplification](https://arxiv.org/html/2403.04867), Theorem 3.8, treats Gaussian group mixtures.
* [Privacy Amplification by Structured Subsampling](https://arxiv.org/html/2502.02410) discusses the interaction of two sampling levels and the choice of the lower-level sampling count.

For [arXiv:2408.09943](https://arxiv.org/abs/2408.09943), I verified the paper identification and subject. Its full HTML theorem text was unavailable. The specific Theorem 4.1 attribution remains supported by the reference report, lines 2830 to 2832.

My renewed search did not identify an earlier general proof of the combined arbitrary-split hospital comparison.

The existing last sentence of line 98 is appropriately qualified.

## 4. `DPLean/Sampling/FixedCountCrossing.lean`

### 4.1. Rényi comparison

**OK.** Lines 94 to 154 and 443 to 457.

The count law has support `Fin (T + 1)`. Its weights are nonnegative, sum to one, and have natural-number mean \(m\).

`renyi_fixedCount_le` proves

\[
\frac{m\log M}{\alpha-1}
\leq
\frac{\log\mathbb E[M^N]}{\alpha-1}
\]

for \(M>1\) and \(\alpha>1\).

The equality condition is exactly that every count of positive probability equals \(m\). Zero-probability entries impose no restriction.

`one_lt_stepMoment` proves the required strict lower bound for \(0<u\leq1\), \(\sigma>0\), \(\alpha>1\).

`renyi_fixedCount_lt_binomial` derives strictness for \(0<h<1\) and \(Th=m\geq1\). In particular, the zero-count event has positive probability.

The general Jensen theorem even permits \(m=0\). Its equality condition remains correct.

Lines 60 to 61 correctly distinguish the formula comparison from the exact patient Rényi supremum. The latter is established on paper in Section 2.8 of the reference report.

**PROBLEM.** Lines 35 to 36 can be read as a claim that the Lean file establishes the corresponding mechanism-level Rényi comparison.

**Replacement**

> The fixed count has the smaller Rényi formula. At \(u=1\), it has the larger exact patient hockey-stick supremum below the crossing. The identification of the Rényi formula with the patient supremum is proved separately in the referee report.

The same qualification would improve the theorem comment at lines 122 to 124.

### 4.2. The Gaussian profile

**OK.** Lines 158 to 200 and 464 to 480.

`shiftProfile ε s` is exactly the function in Section 6.2.

`gaussCall` is defined in `DPLean/OneDirection/ImpliedGDP.lean`, lines 29 to 31. Its closed form appears at lines 49 to 51.

For \(s>0\),

\[
G(\varepsilon,s)=
\Phi\left(\frac{\sqrt{s}}2-\frac{\varepsilon}{\sqrt{s}}\right)
-e^\varepsilon
\Phi\left(-\frac{\sqrt{s}}2-\frac{\varepsilon}{\sqrt{s}}\right).
\]

The value at \(s=0\) is zero for \(\varepsilon\geq0\).

The derivative used in the proof is

\[
\partial_s G(\varepsilon,s)=
\frac{e^{-s/8}}{2\sqrt{2\pi s}}
\exp\left(\frac{\varepsilon}{2}
-\frac{\varepsilon^2}{2s}\right).
\]

The factors in `fccW` and `fcc_hasDerivAt` agree with this expression.

`sgdCurve_full_rate` derives the shift length \(\sqrt{n/\sigma^2}\) from the Euclidean norm of the standardized product shift. The result also covers zero participations.

### 4.3. General mixture and count crossing

**PROBLEM.** Line 30.

`shiftProfile_mixture_crossing`, lines 328 to 332, requires

```lean
hne : ∃ i, 0 < p i ∧ s i ≠ a
```

This is essential.

For \(S=a>0\) almost surely,

\[
\mathbb E G(\varepsilon,S)-G(\varepsilon,a)=0
\]

at every privacy level. Positive mean alone cannot establish a unique crossing.

**Replacement**

> `shiftProfile_mixture_crossing` gives the general result for a nonconstant, finitely supported nonnegative random variable \(S\) with positive mean.

The remaining hypotheses and conclusions are correct.

`randomCount_unique_crossing`, lines 408 to 417, requires an integer mean \(m\geq1\), positive noise and a count different from \(m\) with positive probability.

It establishes a positive zero and strict signs on both sides.

`randomCount_existsUnique_crossing`, lines 421 to 429, explicitly proves uniqueness among all nonnegative privacy levels.

The nonconstancy and mean assumptions imply \(m<T\) and positive probability of a count above \(m\). They are jointly satisfiable. The scratch instance with \(T=2\) and \(m=1\) verifies this directly.

### 4.4. Exact patient suprema

**OK.** Lines 483 to 588.

`averageCurve_unique_crossing` takes an arbitrary probability measure on schedules. It requires the stated mean and failure of almost-sure equality with \(m\).

`patientSup_unique_crossing` uses two schedule laws.

* The first law has nonconstant count with mean \(m\).
* The second law has count \(m\) almost surely.

Both sides are precisely

```lean
sSup (removeValues E π 1 σ ε ∪ addValues E π 1 σ ε)
```

with the appropriate schedule law.

The proof applies `isLUB_patientValues` and `isLUB_patientValues_count` to identify their values. It does not assume equality with the Gaussian mixture as a hypothesis.

`patientSup_unique_crossing_fresh` specializes the random law to `bernoulliMask`. It proves the binomial mean and uses the positive mass of the empty schedule to establish nonconstancy.

`ENNReal.ofReal h` is legitimate because \(0<h<1\).

`sSup_patientValues_full_rate`, lines 525 to 531, establishes equality of the removal, addition and two-sided suprema for every nonnegative privacy level.

The claimed patient crossing is genuine.

### 4.5. General record sampling rate

**OK.** Lines 58 to 59 and 593 to 677.

For \(0<u\leq1\), the upper-tail theorem requires

```lean
hπ : π {s | m < participations s} ≠ 0
```

This assumption is weaker than the module's nonconstant equal-mean setting. It follows from that setting.

The proof establishes the two estimates

\[
d_m^-(\varepsilon)
\leq G(\varepsilon,m/\sigma^2)
\]

and

\[
d_n^-(\varepsilon)
\geq
u^nG(\varepsilon-n\log u,n/\sigma^2).
\]

The offset \(-n\log u\) is essential. It is present in `pow_mul_sgdCurve_le`, lines 618 to 638.

A count \(n>m\) with positive probability eventually dominates the fixed-count upper bound.

The theorem gives no explicit threshold. It establishes no small-\(\varepsilon\) comparison or uniqueness for \(0<u<1\).

The existing **ONLY NUMERIC** qualification accurately reflects Section 6.4 of the report. The reported numerical search included unresolved cases.

**PROBLEM.** Line 51 says that the larger count has a Gaussian tail with a larger exponent. The wording leaves the sign of the decay rate ambiguous.

**Replacement**

> A count \(n>m\) has a more slowly decaying Gaussian upper tail, since its leading logarithmic term is \(-\varepsilon^2\sigma^2/(2n)\).

### 4.6. Nonattainment

**PROBLEM.** Lines 62 to 63.

The cited `lt_of_mem_patientValues` theorem requires

\[
0<\Pr(N=0)<1,\qquad
u>0,\qquad \sigma>0,\qquad\varepsilon>0.
\]

The reference to a hidden random schedule is too broad without these qualifications.

A nonconstant count may have no probability mass at zero.

**Replacement**

> The patient suprema range over all finite hospital sizes and admissible gradient rules. If \(0<\Pr(N=0)<1\), \(u>0\) and \(\varepsilon>0\), `lt_of_mem_patientValues` proves that every individual hospital and gradient rule has a strictly smaller value than the two-sided supremum.

The positive-noise assumption is covered by the proposed shared setting.

### 4.7. Private declarations

**OK.** Lines 82 to 85.

| Private declaration | Original location | Use in this file |
|---|---|---|
| `binomial_mean` | `Sampling/ConvexOrder.lean`, 273 | 440, 453, 578 |
| `mix_one'` | `Sampling/TwoLevelMultiStep.lean`, 690 | 472, 597, 632 |
| `pi_smul_le` | `Literature/ElsUlsRefute.lean`, 666 | 625 |
| `Dominates.pi_const` | `OneDirection/PaperConjectures.lean`, 64 | 596 |

The imported statements supply ordinary proved mathematical results. None introduces an additional axiom.

The dependency on private declarations makes these proofs sensitive to changes in the defining modules. The same observation applies to `TwoLevelSplit.lean`, lines 106 to 111.

### 4.8. Numerical audit

**OK.** Lines 38 to 40.

I evaluated the Gaussian profile directly and solved the finite binomial mixture equation.

All examples have \(u=1\) and \(\sigma=1\).

| \(T\) | \(m\) | \(h\) | Docstring crossing | Recomputed crossing |
|---:|---:|---:|---:|---:|
| 10 | 5 | 0.5 | 3.1499 | 3.14986684726054 |
| 2 | 1 | 0.5 | 0.8152 | 0.81515762277739 |

For \(T=10\) and \(m=5\),

| \(\varepsilon\) | Random count | Fixed count |
|---:|---:|---:|
| 0 | 0.721337418535 | 0.736447522717 |
| 6 | 0.044013174794 | 0.029729709871 |

All four rounded values are correct.

The phrase “By numbers” identifies the examples as computational. The estimates have no corresponding numerical Lean theorems.

**Replacement for the opening of line 38**

> Numerical estimates for fresh participation at \(u=1\), computed separately from the Lean proofs, are as follows.

### 4.9. Earlier mathematical precedent for the Gaussian crossing

**PROBLEM.** Lines 68 to 74.

The reference report correctly describes the nearest differential privacy papers it identified.

The renewed search on 24 December 2026 found a significant earlier mathematical precedent in option pricing.

The identity is exact. Write \(Z\sim N(0,1)\). Then

\[
G(\varepsilon,s)
=\mathbb E\left[
\left(e^{\sqrt{s}Z-s/2}-e^\varepsilon\right)_+
\right].
\]

This is the normalized Black–Scholes call price with total variance \(s\), forward price one and strike \(e^\varepsilon\).

Consequently, M4 compares a mixture of option prices over random total variance with the option price at the mean total variance.

Two earlier sources matter.

* Hull and White, 1987, [The Pricing of Options on Assets with Stochastic Volatilities](https://onlinelibrary.wiley.com/doi/full/10.1111/j.1540-6261.1987.tb02568.x), equation (8) and the subsequent convexity discussion. They derive the variance-mixture representation and discuss the lower price at the money and higher price sufficiently far out of the money.
* Renault and Touzi, 1996, [Option Hedging and Implied Volatilities in a Stochastic Volatility Model](https://onlinelibrary.wiley.com/doi/abs/10.1111/j.1467-9965.1996.tb00117.x), Theorem 4.2 and Appendix A. The [HTML transcription of the article](https://www.academia.edu/17124507/OPTION_HEDGING_AND_IMPLIED_VOLATILITIES_IN_A_STOCHASTIC_VOLATILITY_MODEL) gives the theorem and its treatment of finite positive variance mixtures. Their result establishes the increasing side of the implied-volatility smile for out-of-the-money calls.

The connection to uniqueness is direct. Define the implied total variance \(v(\varepsilon)\) by

\[
G(\varepsilon,v(\varepsilon))
=\mathbb E G(\varepsilon,S).
\]

For fixed \(\varepsilon\), the call price is strictly increasing in positive variance. Therefore the sign of the M4 difference is the sign of

\[
v(\varepsilon)-\mathbb E S.
\]

Monotonicity of the implied variance gives the central uniqueness argument. Strict concavity at zero and the upper-tail comparison give existence. Finite mixtures with a zero-variance atom can be obtained by a limiting argument. Analyticity on positive strikes excludes an interval of equality once the endpoint signs are strict.

The Lean file supplies its own direct proof, including the zero-count case. I did not find an earlier statement of the complete patient-supremum theorem or the same transformed-gap proof.

The broad assertion that the Gaussian crossing has no external proof is too strong. The mathematical component is **partly known**.

The two DP precedents already named remain relevant.

* [Less Random, More Private](https://arxiv.org/html/2605.07072v1) studies balanced iteration sampling and Poisson sampling in extreme noise regimes.
* [Privacy Amplification Without Independence](https://arxiv.org/html/2609.01944v1), Theorem 6.2 and Conjecture 6.3, establishes an eventual ordering and poses uniqueness for hidden allocation.

Their likelihood ratios differ from the conditional Gaussian experiment used to calculate the patient supremum.

**Replacement for lines 68 to 74**

> The fixed-count Rényi formula comparison follows easily from the moment mixture identity and Jensen's inequality. The Gaussian crossing is partly known in another setting. The profile \(G\) is a normalized Black–Scholes call price. Hull and White (1987) study the corresponding variance mixture and its comparison with mean variance. Renault and Touzi (1996), Theorem 4.2 and Appendix A, establish the related monotonicity of implied volatility. Here we give a direct proof for finite nonnegative signal laws, including a possible atom at zero, and apply it to exact patient privacy suprema. We did not find this patient-supremum statement in the differential privacy literature. Related sampling comparisons appear in arXiv:2605.07072v1 and arXiv:2609.01944v1. The hidden-allocation comparison in Section 6 of the latter paper uses a different observation model.

## 5. `DPLean/Sampling/RealizedDivisor.lean`

### 5.1. Paper versions and exact printed statement

**OK.** Lines 22 to 25 and 72 to 80, subject to the wording changes below.

I checked the HTML of all three arXiv versions. I used the version-specific HTML directly for v1 and v2.

| Version | Submission date | Relevant HTML statement |
|---|---|---|
| [v1](https://arxiv.org/html/2401.16251v1) | 29 January 2024 | Theorem 3, equation (8), note (2). Algorithm 3, lines 11 to 16. |
| [v2](https://arxiv.org/html/2401.16251v2) | 30 January 2024 | Same server expression, local bound and realized divisor. |
| [v3](https://arxiv.org/html/2401.16251v3) | 29 June 2024 | Same relevant expressions and removal adjacency. |

The dates agree with the [arXiv submission history](https://arxiv.org/abs/2401.16251).

The reference report, lines 21 to 25, records Theorem 1 in the typeset text and Theorem 3 in HTML. I independently verified the HTML numbering. I did not open the typeset files during this audit.

The stable citation is Section 5.1, equation (8), note (2), together with the preceding Type I display.

### 5.2. The printed formulas

**OK.** `DPLean/Sampling/RandomRoundsBound.lean`, lines 422 to 456.

For integer \(\alpha\geq2\), the imported expression is

\[
A_\alpha(q,\sigma)=
\sum_{\ell=0}^{\alpha}
\binom{\alpha}{\ell}
(1-q)^{\alpha-\ell}q^\ell
\exp\left(\frac{\ell(\ell-1)}{2\sigma^2}\right).
\]

The first two terms combine to

\[
(1-q)^{\alpha-1}(1+(\alpha-1)q).
\]

This agrees with the local expression displayed in [v3, Sections 3.2 and 5.1](https://arxiv.org/html/2401.16251v3).

The remaining definitions are

\[
r_\alpha=\frac{\tau}{\alpha-1}\log A_\alpha,
\qquad
\rho_I=\lambda T r_\alpha,
\]

and

\[
\widehat\varepsilon=
\inf_\alpha
\left(\rho_I+\frac{\log(1/\delta)}{\alpha-1}\right).
\]

For \(q=1\),

\[
r_\alpha=\frac{\tau\alpha}{2\sigma^2}.
\]

`printedLocalRho_one` proves the integer-order specialization. The real-order expression directly uses the ordinary Gaussian formula.

The paper permits the relevant choices.

* The sampling rates can equal one.
* The specified theorem requires \(0<\delta<1\).
* The client selection probability can be \(1/100\) or one.
* The fixed-scale analysis uses \(L=1\).
* The examples use a single round and a single local step.
* I found no requirement that \(\lambda T\) be an integer.
* I found no restriction excluding order 49 or noise multiplier 10.

Equation (8) does not itself specify a particular finite order list. Section 3.2 discusses real orders and practical finite collections. The sampled Gaussian sum in equation (2) is stated for integer orders.

**PROBLEM.** Lines 24 to 25 and 94 describe a single smallest value without explaining the two Lean order domains.

**Replacement**

> Equation (8), note (2), uses the Type I expression \(\lambda T r_\alpha+\log(1/\delta)/(\alpha-1)\). `printedServerEps` takes its infimum over integer orders \(\alpha\geq2\). At \(q=1\), `printedServerEpsReal` takes the corresponding Gaussian expression over real orders \(\alpha>1\). Order 49 alone suffices for the examples below.

### 5.3. Literal Algorithm 3 and Section 5

**PROBLEM.** Lines 10 to 16, 27 to 30 and 133 to 137.

The distinction between the fixed-scale Gaussian query and the realized divisor is mathematically essential.

Section 5 analyzes an abstraction involving a sensitivity-bounded function and Gaussian noise of fixed scale. Its use for the clipped sum is natural.

[Algorithm 3 of v3](https://arxiv.org/html/2401.16251v3), lines 11 to 16, specifies a sampled minibatch, clipping, Gaussian noise and normalization by the minibatch cardinality.

The line-14 expression is

\[
\widetilde g
=\frac{\eta}{|S|}
\left(\sum_{\xi\in S}\overline g_\xi
+N(0,\sigma^2L^2)\right).
\]

There are three qualifications.

**First, the divisor.** The displayed divisor is the realized cardinality \(|S|\). The Gaussian noise is inside the parentheses.

**Second, the clipping unit.** Line 12 uses the word “microbatch.” Section 4.1 and the sampling construction operate on records. The Lean implementation takes each microbatch to consist of one record. This is a natural specialization. It should be stated explicitly.

**Third, the learning rate.** Line 14 contains \(\eta\). Line 15 again multiplies the resulting quantity by \(\eta\).

Writing

\[
X=\frac{\sum \operatorname{clip}_C(g)+\sigma CZ}{|S|},
\]

the literal two lines yield \(w-\eta^2X\). The uploaded difference is \(-\eta^2X\).

`realizedMean` represents \(X\). `realizedStepView` represents \(w-\eta X\) with a single effective coefficient.

At \(\eta=1\), these choices agree directly. For an arbitrary nonzero public learning rate, the theorem at lines 388 to 408 applies with the effective coefficient \(\eta^2\).

The discrepancy is harmless for the examples. The existing prose is imprecise about the general correspondence.

**Replacement for lines 27 to 30**

> We take each microbatch to contain one record and give every local record sampling probability one. Let \(X=(\sum\operatorname{clip}_C(g)+\sigma CZ)/|S|\), with \(Z\sim N(0,1)\). `realizedMean` is the law of \(X\). Lines 14 and 15 of Algorithm 3 together give the update \(w-\eta^2X\) when both displayed learning-rate factors are retained. We use \(\eta=1\) in the examples. A server observing the uploaded difference can recover \(X\) for any known nonzero effective coefficient.

### 5.4. Adjacency and observation

**OK.** Lines 23 to 29 and 261 to 289.

Equation (6) states the removal-direction probability inequality. The local neighbouring dataset is obtained by deleting the target record.

The minor inconsistency in the printed indexing of the federated dataset is immaterial when the target is the first record of the first client.

The examples use exactly this orientation.

The server selects clients and receives individual local updates. The Type I adversary therefore knows whether the target client was selected.

`realizedView` represents

\[
(1-\lambda)\delta_{\mathrm{absent}}
+\lambda\,\operatorname{tag}_{\mathrm{present}}(P).
\]

This is a measurable projection of the server transcript. A violation for the projection establishes a violation for the complete transcript.

The proof needs no knowledge of other clients' gradients or updates.

For Type II, the paper describes access to intermediate or final global models. The tagged individual-client observation is outside that observation model.

**Replacement adjacency.** With full record sampling and the same number of records on both sides, the divisor is identical. The noise variances are identical. The equal-gradient example then gives identical laws.

The fixed-count replacement sensitivity of a clipped sum can reach \(2C\). The original removal-sensitivity calibration cannot automatically be transferred to replacement adjacency.

For \(q<1\), an additional analysis would be required for the random divisor and empty batches.

### 5.5. Proposed opening of the module

The existing opening already signals that the verdict depends on a reading of the paper. Its first lines need a sharper statement of the analyzed experiment and the failure claim.

**Replacement for lines 8 to 18**

> This file studies the Type I inequality in arXiv:2401.16251v3, Section 5.1, equation (8), note (2), applied to the realized batch divisor displayed in Algorithm 3, line 14.
>
> Section 5 analyzes a fixed-scale Gaussian query. Algorithm 3 adds Gaussian noise to the clipped sum and divides by the realized batch cardinality. Under record removal, that cardinality can change. The two mechanisms therefore have different output laws.
>
> We take one record per microbatch, full record sampling, one local step and one communication round. The server observes client selection and the uploaded update. Under this reading, the inequality as printed fails for the explicit parameters below.
>
> The examples concern the analytic privacy calculation at given sampling rates. They establish no effect on the reported experimental results. We did not independently verify the public implementation or compare the ACM CCS 2024 text.

This wording permits the precise counterexample verdict. The two experiments and their respective assumptions are identified before the result is announced.

### 5.6. Realized mean and unequal variances

**OK.** Lines 136 to 194.

`realizedMean_eq` establishes the Gaussian law

\[
N\left(
\frac{\sum \operatorname{clip}_C(g)}n,
\frac{\sigma^2C^2}{n^2}
\right).
\]

The clipping function in `DPLean/Core/Sensitivity.lean`, line 78, agrees with Algorithm 3 for the nonzero gradients in the examples.

`realizedMean_remove_record` and `realizedMean_remove_record_ne` require \(n\geq2\). The smaller batch remains nonempty.

For identical gradients \(a\), the means are equal and the variances differ whenever \(\sigma C\neq0\).

Lean gives its totalized value for division by zero on an empty list. The module explicitly documents this convention, and none of the privacy counterexamples uses it.

**PROBLEM.** Line 34 and the theorem comment at lines 179 to 180 say the noise shows the number of records. The two laws overlap. A single observation does not determine the record count exactly.

**Replacement**

> The variance of the release carries information about the number of records, even when removal leaves the mean unchanged.

### 5.7. The two-record certificate

**OK.** Lines 285 to 376.

The parameters are

\[
\lambda=0.01,\quad
T=\tau=q=\sigma=C=\eta=1,\quad
\delta=10^{-5}.
\]

Both records have gradient one. The selected-client laws are

\[
P=N(1,1/4),\qquad Q=N(1,1).
\]

At order 49,

\[
e_{49}=\frac{49}{200}+\frac{\log100000}{48}
=0.4848526138535464\ldots.
\]

Both printed infima are at most \(e_{49}\). The imported proof establishes this through a concrete order in a nonempty, bounded-below family.

For the event of participation and \(|X-1|\leq1/2\),

\[
P_{\rm selected}(A)=0.682689492137086\ldots,
\]

\[
Q_{\rm selected}(A)=0.382924922548026\ldots.
\]

Including the participation probability gives

\[
P(A)-e^{e_{49}}Q(A)
=0.000608440608272\ldots.
\]

The exact hockey-stick divergence at this privacy level, evaluated numerically using the optimal centered interval, is

\[
0.000720084615022\ldots.
\]

The optimal radius is approximately \(0.372643320712\).

The elementary proof is valid. In particular,

\[
2\kappa\left(\frac56-\frac{33}{40}\right)
=\frac{\kappa}{60}
>\frac1{180}.
\]

Multiplication by \(1/100\) gives \(1/18000\), which exceeds \(10^{-5}\).

The Lean proof actually establishes the stronger auxiliary bound \(\kappa>39/100\) at line 201.

`realizedDivisor_printedServerEps_fails` proves the required strict inequalities at both printed infima.

**PROBLEM.** Lines 47 to 49 use a broader failure phrase than the requested publication wording.

**Replacement**

> Under the realized-divisor interpretation of Algorithm 3, the inequality as printed fails for these parameters. The formal certificate covers the integer-order infimum and the full-rate real-order infimum. Numerically, at \(e_{49}\), the stated event has discrepancy approximately \(0.00060844\), and the removal hockey-stick divergence is approximately \(0.00072008\).

### 5.8. General event estimate

**PROBLEM.** Line 50.

`realizedView_pair_event_gt` requires only \(\lambda>0\). This works algebraically because the event is confined to the selected branch.

For \(\lambda>1\), `realizedView` is no longer a probability measure. The probability interpretation requires \(0<\lambda\leq1\).

The general event is also rescaled. Its radius is \(\sigma C/2\), as shown at lines 285 to 288.

**Replacement**

> For \(0<\lambda\leq1\), \(\sigma>0\), \(C>0\), \(|a|\leq C\) and \(\varepsilon\leq1/2\), the event of participation and \(|X-a|\leq\sigma C/2\) has discrepancy greater than \(\lambda/180\).

The theorem itself remains correct on its wider algebraic domain.

### 5.9. Full participation isolates the local problem

**PROBLEM.** Lines 51 to 52, 104 to 105 and 425 to 432.

The full-participation theorem is mathematically correct.

At

\[
\lambda=T=\tau=q=C=\eta=1,\qquad
\sigma=10,\qquad\delta=10^{-5},
\]

the two selected-client laws are

\[
N(1,25),\qquad N(1,100).
\]

The printed local order-49 expression becomes

\[
r_{49}=\frac{49}{200}=0.245.
\]

The server multiplier is \(\lambda T=1\). The converted parameter is again \(e_{49}\).

The theorem proves a hockey-stick divergence greater than \(1/180\). It directly challenges application of the local fixed-scale numerical formula to the realized-divisor release.

There is no random participation effect in this example.

As an additional numerical check, the actual forward order-49 Rényi divergence is approximately \(0.6555334523\). The reverse moment is infinite at this order. These last two observations are independent mathematical checks outside the module's stated theorem.

`realizedDivisor_full_participation_fails` explicitly uses the integer-order infimum. I independently verified the real-order counterpart in scratch Lean.

**Replacement for lines 51 to 52**

> At full participation, \(\lambda=1\), with \(\sigma=10\) and the other parameters unchanged, the Type I expression reduces to the converted local Gaussian bound. For the realized-divisor release, the inequality as printed fails for these parameters. This example isolates the local normalization issue.

**Replacement for lines 104 to 105**

> An exactly fixed participation count permits ordinary sequential Rényi composition when the actual local release satisfies the required conditional Rényi bound. This includes full participation. The full-participation example here shows that the fixed-scale local numerical bound cannot in general be applied to the realized-divisor release.

### 5.10. The 200-record example

**OK.** Lines 437 to 486 and 570 to 627.

The list has one gradient of value one and 199 gradients of value \(2/5\).

The two means are

\[
\frac{1+199(2/5)}{200}
=\frac{403}{1000},
\qquad
\frac25.
\]

The variances are \(1/200^2\) and \(1/199^2\).

The common affine transformation \(Y=200(X-2/5)\) gives

\[
P=N(3/5,1),\qquad
Q=N\left(0,(200/199)^2\right).
\]

The transformed second variance is approximately \(1.010075503144\).

For two Gaussian laws with means \(m_1,m_2\) and variances \(v_1,v_2\), put

\[
w=\alpha v_2-(\alpha-1)v_1.
\]

When \(w>0\),

\[
D_\alpha(P\Vert Q)
=
\frac{\alpha\log(v_2/v_1)+\log(v_1/w)}
{2(\alpha-1)}
+
\frac{\alpha(m_1-m_2)^2}{2w}.
\]

This agrees with the moment formula proved at lines 491 to 566.

At order 49,

| Direction | \(w\) in transformed coordinates | Recomputed Rényi divergence |
|---|---:|---:|
| Removal | 1.4936996540 | 5.9057387477 |
| Addition | 0.5163758491 | 17.0824539811 |

Both values are below \(49/2=24.5\).

`renyiLE_longBatch` proves both inequalities against `printedLocalRho 1 1 1 49`. It does not assume either local inequality.

For the event of participation and \(Y>3/5\), the two conditional probabilities are

\[
\frac12,\qquad
\Phi(-597/1000)=0.275253690303709\ldots.
\]

The server event discrepancy at \(e_{49}\) is approximately

\[
0.000530057207361.
\]

The formal lower certificate is

\[
\frac1{3000}
=0.000333333333\ldots
>33\delta.
\]

`realizedDivisor_longBatch_fails` establishes this for both infima.

The limitation at lines 116 to 117 is important. The local conclusion concerns this particular pair at this particular order. It supplies no universal local RDP guarantee for the realized-divisor mechanism.

**PROBLEM.** Lines 57 to 58 attribute the transformed laws directly to `realizedMean_longBatch`. Its formal conclusion gives the original \(X\) laws. The \(Y\) laws follow by elementary algebra.

**Replacement**

> `realizedMean_longBatch` proves the laws \(N(403/1000,1/200^2)\) and \(N(2/5,1/199^2)\). Applying the common affine transformation \(Y=200(X-2/5)\) gives \(N(3/5,1)\) and \(N(0,(200/199)^2)\).

**PROBLEM.** Lines 61 to 62 should identify the pair-specific scope and use the requested failure wording.

**Replacement**

> The inequality as printed fails for these parameters. The server hockey-stick divergence exceeds \(1/3000>33\delta\), even though the two selected-client laws satisfy the printed local order-49 bound in both directions.

**PROBLEM.** Line 63 omits the finiteness condition for the unequal-variance moment.

**Replacement**

> `lintegral_rnDeriv_gaussian_var` proves the standard Gaussian Rényi moment formula for positive variances \(v_1,v_2\) satisfying \(\alpha v_2-(\alpha-1)v_1>0\).

### 5.11. Modelling-choice table

**PROBLEM.** Lines 82 to 97.

The table does not reproduce all relevant distinctions in Section 1.3 of the reference report.

The following rows give publication-safe replacements and additions.

| Modelling choice | Proposed wording |
|---|---|
| Adjacency | Equation (6) compares a dataset containing the target with the dataset obtained by deleting it. We take the first record of the first client. |
| Replacement adjacency | Equal-size replacement is a different adjacency relation. With full record sampling, it removes the change in the noise variance caused by the divisor. |
| Client selection | Clients are selected by independent Bernoulli variables with probability \(\lambda\). |
| Repeated selection | The paper repeats client sampling in each round. The one-round counterexamples require no cross-round independence assumption. |
| Participation count | Under the stated sampling procedure, \(\lambda T\) is the expected participation count. An exactly fixed count is a separate sampling law. |
| Type I observer | The server selects clients and receives their individual uploaded updates. The selected-client indicator and update are a projection of its view. |
| Type II observer | Untrusted clients and third parties observe global models. The counterexample uses the Type I observation. |
| Record sampling | Every record in the examples has sampling probability one. Both adjacent batches are nonempty. |
| Microbatch | We take one record per microbatch in Algorithm 3, lines 12 and 13. |
| Clipping and loss | The examples use a scalar model with constant gradients within the clipping bound. Such gradients can arise from linear losses. Lean takes the gradients as inputs. |
| Section 5 normalization | A fixed public scaling of a noisy sum is data-independent postprocessing of the fixed-scale Gaussian query. |
| Algorithm 3 normalization | Line 14 divides the noisy sum by the realized batch cardinality and includes a learning-rate factor. |
| Learning rate | Lines 14 and 15 contain two learning-rate factors. We set \(\eta=1\), and any known nonzero effective scaling preserves the observable information. |
| Order domain | The formal checks cover integer orders at least two and, at full record sampling, real orders greater than one. Both calculations include order 49. |
| Fitted sampling probabilities | Section 5 takes the sampling rates as given. The examples do not analyze the fitted inverse function or the budget-monitoring procedure of Section 6. |
| Experimental order list | The exact order list used in the reported experiments was not independently verified. |
| Empty communication round | The test event requires selection of the target client. It excludes an empty communication round. |
| Empty local batch | The convention for an empty sampled batch is immaterial to these full-record-sampling examples. |

The existing parameter rows are correct. The paper's Algorithm 2 also explicitly permits the estimator to return one at sufficiently large assigned budgets.

### 5.12. Practical relevance

**PROBLEM.** Lines 41 to 55 and 111 to 117 omit the distance between these counterexamples and the reported training settings.

The main example has two records, one communication round, one local step, full record sampling and expected participation count \(0.01\).

The full-participation example has only two records and noise multiplier 10.

The 200-record example has a more realistic local dataset cardinality. It retains the one-round, full-record, low-participation construction.

[V3, Section 7, Table 1](https://arxiv.org/html/2401.16251v3) reports client participation probabilities of 0.5 or 1, local step counts of 10 or 50, and communication-round counts of 15 or 30.

**Replacement**

> These examples test the stated analytic inequality at permitted parameters. The two-record constructions are far from typical training settings. The 200-record example retains one communication round, one local step, full record sampling and client participation probability \(0.01\). The reported experiments use different training schedules and participation rates. These counterexamples establish no effect on the reported utility measurements.

### 5.13. Which claims remain valid

**OK**, subject to the local-release qualification. Lines 99 to 109.

The following conclusions agree with Sections 1.10 and 1.12 of the reference report.

* Rényi-to-DP conversion remains valid.
* Adaptive Rényi composition remains valid.
* Averaging preserves an established joint privacy guarantee.
* The fixed-scale Poisson-sampled Gaussian bound remains valid under its sensitivity and order hypotheses.
* Conditional local analysis with different record probabilities is valid when the other records retain their sampling probabilities across neighbours.
* The logarithmic two-stage bound and Type II composition remain valid given an actual conditional local Rényi bound.
* An exactly fixed participation count permits linear composition given that local bound.

For the tagged server observation, the appropriate conditional moment is

\[
1-\lambda+\lambda e^{(\alpha-1)r_\alpha}.
\]

This gives

\[
\frac{T}{\alpha-1}
\log\left(1-\lambda+\lambda e^{(\alpha-1)r_\alpha}\right).
\]

`renyiLE_serverRun`, `RandomRoundsBound.lean`, lines 803 to 810, proves the corresponding directed bound with a local hypothesis for every history.

The logarithmic expression cannot establish a guarantee for the realized-divisor release without a valid local input bound.

**PROBLEM.** The heading at line 99 includes the unsupported realized-divisor application among statements that “stay valid.”

**Replacement heading**

> Scope of the counterexamples and validity of the remaining results

**Replacement for line 108**

> Applying the numerical fixed-scale Gaussian bound to the realized-divisor release requires a separate local analysis. The full-participation example gives a failure of that application.

**Replacement for the version-table verdicts at lines 76 to 78**

> Under the stated realized-divisor interpretation, the inequality as printed fails for the two-record parameters.

**Replacement for line 79**

> For an exactly fixed participation count, the linear composition bound is valid when the actual local release satisfies the required Rényi guarantee.

### 5.14. Earlier work and novelty

**PROBLEM.** Lines 121 to 123.

The reference report's specific counterexample verdict remains supported. My renewed search did not find an earlier source identifying this exact equation (8) violation with the two-record or 200-record parameters.

The general normalization concern has an earlier precedent.

The [JAX Privacy documentation, Common Pitfalls in DP Training](https://jax-privacy.readthedocs.io/en/latest/sharp_edges_dp_training_pitfalls.html), under division by batch size, explicitly discusses leakage caused by normalization with the actual random batch size under Poisson sampling. It also discusses the sensitivity of dataset cardinality under addition and removal adjacency.

That warning is directly relevant to the general modelling issue.

The particular equal-mean Gaussian variance certificate, its application to the printed server formula, and the order-49 200-record example remain distinct claims.

The reference report also records its examination of [arXiv:2505.13655](https://arxiv.org/html/2505.13655) and [arXiv:2511.19015](https://arxiv.org/html/2511.19015). I found no identification of the present counterexample in the relevant material.

**Replacement**

> Privacy leakage from normalization by an actual sampled batch size has been discussed previously, including in the JAX Privacy documentation on division by batch size. We did not find an earlier report of the particular equation (8) violation studied here, the equal-mean two-record certificate, or the 200-record example with a valid local order-49 bound. Our comparison concerns the indicated arXiv versions and the stated interpretation of Algorithm 3.

## 6. Numerical claims and formal status

The following inventory distinguishes displayed numerical computations from exact consequences of formal statements.

| File and lines | Numbers or expressions | Status |
|---|---|---|
| `TwoLevelSplit.lean`, 34 | \(q(2\Phi(1/(2\sigma))-1)\) | Exact Lean theorem for removal. Addition independently checked in scratch Lean. |
| `TwoLevelSplit.lean`, 45 to 46 | \(K=2,\ q=1/2,\ \log2,\ \log4\) | Exact Lean theorem for one step. Missing qualification in prose. |
| `TwoLevelSplit.lean`, 54 to 56 | Three patient intervals | Numerical. Correctly labelled. |
| `TwoLevelSplit.lean`, 56 to 57 | 21.781, 9.209, 0.1975, 0.3334 | Numerical. Correctly labelled. |
| `FixedCountCrossing.lean`, 38 to 40 | 3.1499, 0.8152, 0.7213, 0.7364, 0.0440, 0.0297 | Numerical. Correct. The introductory label could be clearer. |
| `RealizedDivisor.lean`, 41 to 47 | Two-record parameters, \(1/4\), \(1\), \(e_{49}\), \(1/18000\), \(10^{-5}\) | Exact formal statements and imported definitions. |
| `RealizedDivisor.lean`, 48 to 49 | 0.00060844, 0.00072008 | Numerical. Correctly identified as computations. |
| `RealizedDivisor.lean`, 50 | \(\lambda/180\) | Exact Lean inequality. The probability interpretation needs \(\lambda\leq1\). |
| `RealizedDivisor.lean`, 51 to 52 | \(\lambda=1,\ \sigma=10\) | Exact integer-order Lean counterexample. Real-order counterpart verified independently. |
| `RealizedDivisor.lean`, 54 to 57 | 200, 199, \(2/5\), \(403/1000\), the two original variances | Exact Lean statements. |
| `RealizedDivisor.lean`, 57 to 58 | Transformed means \(3/5,0\) and variances \(1,(200/199)^2\) | Exact algebraic consequences. No separate transformed-law theorem in the module. |
| `RealizedDivisor.lean`, 59 | \(r_{49}=49/2\) | Exact equality established inside `renyiLE_longBatch`. |
| `RealizedDivisor.lean`, 60 | 5.90574, 17.08245 | Numerical. Correctly identified as computations. |
| `RealizedDivisor.lean`, 61 | \(1/3000>33\delta\) | Exact Lean theorem. |
| `RealizedDivisor.lean`, 67 to 70 | \(5/6,\ 1/2,\ 33/20,\ 33/40,\ \kappa/60,\ 1/3,\ 597/1000\) | Exact elementary bounds or algebraic consequences of the formal proof. |
| `RealizedDivisor.lean`, 72 to 80 | Version numbers and submission dates | Bibliographic facts verified against the arXiv record. Typeset numbering follows the reference report. |

I found no incorrect rounded decimal and no unlabelled empirical decimal estimate. The transformed Gaussian laws at `RealizedDivisor.lean` lines 57 to 58 are the main instance where the prose should distinguish a formal theorem from an exact calculation derived from it.