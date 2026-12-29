# codex review (audit of rounds 11 and 12, part g4: theorems V1 of round 11 and M1 of round 12), 29 December 2026

> Note for this repository: this is the original text of the review. The reviewer's own check files (the paths that start with `work/`), the files in `scratch/` and other working files are not in this repository. After the review, an independent instance of another model (Claude Opus 5.6) checked each finding again, and the text of the Lean files and of the documents was corrected; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files and documents at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. This audit had eight parts. The sixth part (theorems I1, I2, I3 of round 12) did not finish, so it has no report.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Severity | Finding |
|---|---|---|---|
| V1. Main GDP theorem | OK | | The formula and the quantifiers agree with Lean. |
| V1. Exact approximate DP profile | OK | | The Gaussian profile is exact for the stated class. |
| V1. Steady gradient fields | OK | | The exact value holds for measurable fields independent of the step. |
| V1. Meaning of arbitrary losses | PROBLEM | moderate | `GradRecord` permits fields that are not gradients of any loss. |
| V1. Theorem 4.6 of arXiv 2407.19286v2 | OK | | The inequality as printed fails for these parameters and this reading. The qualification about hidden local states is essential. |
| V1. Location of the disputed argument | PROBLEM | moderate | Lemma 4.5 is valid post-processing. The missing justification concerns the application of Lemma 4.4. |
| V1. Convex counterexample | OK | | It uses genuine convex differentiable losses. The steps are also nonexpansive. |
| V1. Reset and copying explanations | PROBLEM | minor | Some sentences omit the conditions under which reset and copying are exact. |
| V1. Synchronization and practical advice | PROBLEM | moderate | Synchronization is sufficient. The text presents it as necessary in places. |
| V1. Optimal weights | OK | | The `IsLeast` statement is correct for the defined query adjacency. |
| V1. Interpretation of optimal weights | PROBLEM | moderate | The text omits the unrestricted query domain and some parameter conditions. |
| V1. Gaussian numerical example | OK | | All three GDP values and all three approximate DP values agree with independent computation. |
| V1. Related paper arXiv 2604.20985v3 | PROBLEM | moderate | The endorsement is too broad. Its sensitivity must bound differences between arbitrary hidden states. |
| V1. Earlier related guarantees | PROBLEM | minor | Algorithm 4 of arXiv 1812.03224v2 has a denominator of \(t-1\). |
| M1. Main GDP and approximate DP theorems | OK | | Both exact values hold for the specified adjacency. |
| M1. Hidden chain and merged certificate | OK | | The one-sided Lipschitz assumption and the payment conditions have mathematical content. |
| M1. Patient-level theorem | OK | | The stated expression is a valid upper bound. |
| M1. Scalar-link theorem | OK | | The sufficient condition is correct. Its public description needs more precise quantifiers. |
| M1. Meaning of total smoothness | PROBLEM | serious | One definition includes the step size. Later instructions multiply by the step size again. |
| M1. Range of the two-step bound | PROBLEM | moderate | The entire range \(0\le L<1\) is impossible for finite clipped data in positive dimension. |
| M1. Explicit expansive example | OK | | The loss, gradients, inner product, and distance calculations are correct. |
| M1. Prior art for the expansive example | PROBLEM | serious | A June 2026 paper already gives the phenomenon and a construction yielding this very loss. |
| M1. Prior art for Lemma C | PROBLEM | moderate | Its constant follows easily from an earlier theorem on compositions of firmly nonexpansive operators. |
| M1. Numerical convex privacy example | PROBLEM | serious | The docstring calls \(0.2370\) the GDP parameter. It is the total variation bound. |
| M1. Simulation reproducibility | PROBLEM | moderate | The original data and statistical procedure are missing. An independent construction confirms the claimed effect. |
| M1. Softmax example | PROBLEM | moderate | The numbers agree. The general assertion about every positive step size needs a separate argument. |
| M1. Description of Theorem 5.3 of arXiv 2006.06783 | PROBLEM | moderate | The description drops important hypotheses. |
| Both. Finite attainment and non-attainment | PROBLEM | moderate | The claims are defensible. The supplied explanation omits essential arguments. |
| Both. File lengths and theorem lists | OK | | The two Section 7 entries agree with the sources. |

## 1. Files and scope

I use the following abbreviations for line references.

- **V** is `DPLean/Sampling/MergedLocalModels.lean`.
- **M** is `DPLean/Sampling/MergedNonexpansive.lean`.
- **VD** is `docs/数据处理、误差反馈、模型合并与推测解码.md`.
- **MD** is `docs/训练程序的细节、评委与版本、提前停止与三个公开问题.md`.

I inspected the supplied definitions and theorem statements. I accepted the compilation and axiom facts in the question. I did not run Lean.

I wrote and ran `work/check.py`. It uses Python's standard library. It includes numerical integration, simulation, exact rational calculations, and independent checks of the formulas.

I searched the literature on 29 December 2026. I used HTML and abstract pages. I did not consult the earlier reviews or another copy of the project.

## 2. What the Lean definitions actually mean

### 2.1. Privacy definitions

The relevant definitions are in these files.

- `DPLean/Core/Indist.lean:77–79, 106–110, 172–177`
- `DPLean/Core/Curve.lean:103–105, 189–191, 254–259`
- `DPLean/Core/GaussianProfile.lean:28–30`
- `DPLean/Core/GaussianMulti.lean:26`
- `DPLean/Core/GaussianTight.lean:136–138, 159–162`
- `DPLean/Core/Sensitivity.lean:75–104`

`Indist c P Q` means that every measurable event \(A\) satisfies

\[
Q(A)\le c(P(A)).
\]

`SymIndist` requires both orders. `DP` quantifies over all ordered pairs in the specified adjacency relation.

On probabilities strictly between zero and one, the GDP curve is

\[
p\longmapsto \Phi(\Phi^{-1}(p)+\mu).
\]

The approximate DP curve is \(e^\varepsilon p+\delta\).

The Gaussian profile is

\[
G_\varepsilon(\mu)
=
\Phi\left(\frac{\mu}{2}-\frac{\varepsilon}{\mu}\right)
-e^\varepsilon
\Phi\left(-\frac{\mu}{2}-\frac{\varepsilon}{\mu}\right).
\]

The exact-profile theorems use positive values of \(\mu\). Thus the division by \(\mu\) causes no problem.

The type of \(\delta\) permits values above one and infinity. Those cases give trivial bounds. The equivalences remain correct on the ordinary privacy range \(0\le\delta\le1\).

The GDP parameter in the equivalences is a real number. The necessity proofs also exclude negative values.

### 2.2. The release and adjacency

**V:158–216, 272–286.**

Each hospital has a finite multiset of records. A record contains a measurable map \(g_t:E\to E\) for every natural number \(t\).

The actual recursion is

\[
X_{i,0}=0,\qquad
X_{i,t+1}=X_{i,t}-\sum_{g\in D_i}\operatorname{clip}_1(g_t(X_{i,t}))
+\xi_{i,t}.
\]

The noises are independent over hospitals and steps. Each has law \(N(0,\sigma^2I)\).

The observer receives

\[
Y=\sum_{i=1}^{N}X_{i,T}.
\]

`MergeAdj` requires exactly one multiset insertion or deletion at one hospital. Every other hospital has identical data in the two runs.

There is no restriction on the number of records. There is no sampling. A hospital can have an empty multiset. It still takes noisy steps.

The definition allows equal gradient fields in different hospitals. This causes no difficulty for the paper's disjointness condition. Distinct records can have identical gradient fields. One can attach distinct sample identifiers without changing the recursion.

The mechanism is faithful to the full-batch version of the stated model.

### 2.3. The meaning of a record

**Problem. V:26–30, 164–170, 103–105. M:8–12. VD:474, 481–484. MD:685, 689.**

`GradRecord` requires measurability. It has no loss function, differentiability condition, or integrability condition.

For example, a rotation field in the plane can be a `GradRecord`. It need not be the gradient of a scalar function.

`HasConvexLoss`, at V:1065–1067, supplies the missing mathematical structure for the convex results. It requires a single convex function whose Fréchet derivative gives the specified field at every step.

The unrestricted exact theorem concerns all measurable update fields. The upper bound consequently covers genuine gradients. The unrestricted lower bound initially uses step-dependent fields. The steady lower bound uses a discontinuous field.

This distinction matters for the descriptions of exactness and for the comparison with a fixed training loss.

**Replacement for V:164–165**

> A record supplies a measurable vector field at each local step. The general definition does not require the field to be the gradient of a loss.

**Replacement for M:9–12 and MD:685**

> V1 gives the least uniform GDP parameter over all finite data sets of measurable record fields. It also gives a lower bound using fixed convex losses. M1 gives the exact uniform value under a nonexpansiveness condition on the clipped updates.

**Replacement for VD:474 and MD:689**

> Each hospital uses all its records in every step. It clips each record field to norm 1, subtracts their sum, and adds fresh independent Gaussian noise with covariance \(\sigma^2I\). The step size is 1.

## 3. V1. Main mathematical statements

### 3.1. Exact unrestricted value

**V:507–536, 1039–1062, 1161–1198. VD:30, 42, 481–482.**

Write

\[
\mu_V=\frac{\sqrt{T-1+1/N}}{\sigma}.
\]

`mergedSum_gdp` is a uniform upper bound. Its assumptions are \(T>0\) and \(\sigma>0\).

The upper bound also permits \(N=0\). That case is vacuous because `MergeAdj` requires an index in `Fin N`.

The exact theorem `mergedSum_gdp_iff` excludes this case. It requires

\[
N\ge1,\qquad T\ge1,\qquad \sigma>0,\qquad E\text{ nontrivial}.
\]

It states exactly

\[
\left[
\forall D,D',\ \operatorname{MergeAdj}(D,D')
\Rightarrow
\operatorname{Indist}(G_{\mu_0},Y_D,Y_{D'})
\right]
\iff
\mu_V\le\mu_0.
\]

The left side quantifies over every adjacent pair of finite multisets of measurable fields in the given space. The observer sees only the sum.

The class is nonempty. V:722–726 supplies actual adjacent copying data.

`mergedSum_approx_iff` has the same data domain. For every finite \(\varepsilon\ge0\), it gives exactly

\[
G_\varepsilon(\mu_V)\le\delta.
\]

There is no hidden restriction to selected events or Gaussian output laws.

The upper-bound argument has the following accounting.

1. Reveal the states after \(T-1\) steps. Only one hospital changes. This costs at most \(\sqrt{T-1}/\sigma\).
2. Given those states, the last centers differ by at most one.
3. The last independent noises sum to a Gaussian with covariance \(N\sigma^2I\).

The squares of the two GDP costs add. This gives the stated expression.

The sensitivity condition at a common state is essential. It is proved from clipping at V:272–280.

### 3.2. The lower bounds have the right direction

**V:679–726, 752–773, 790–835, 890–1011.**

Put \(n=T-1\). The limiting readout with gain \(c\) has signal and variance

\[
s_c=cn+1,\qquad v_c=\sigma^2(c^2n+N).
\]

Its exact GDP parameter is

\[
\frac{cn+1}{\sigma\sqrt{c^2n+N}}.
\]

The choices \(c=1\) and \(c=N\) give the convex lower bound and the unrestricted exact value.

The proof uses pointwise eventual equality for every fixed noise realization. The required number of records can depend on that realization.

`indist_of_eventually_eq`, V:653–675, transfers a privacy inequality that holds for infinitely many record counts to the limiting experiment.

The quantifier reversal is correct. When the limiting Gaussian experiment violates a bound, every sufficiently large record count violates it. This is stronger than merely producing a subsequence.

The lower bounds are therefore substantive.

### 3.3. Reset and copying are conditional

**Problem. V:74–79, 683–690, 752–755. VD:486.**

The reset hospital has \(r\) records. Each has gradient \(x/r\).

Its deterministic step is

\[
x\longmapsto x-\operatorname{clip}_r(x).
\]

It resets exactly to zero when \(\|x\|\le r\). Outside that ball, a residual remains.

The Gaussian noises have unbounded support. At any fixed finite \(r\), the reset is not certain.

The copying records have a similar condition. The amplification is exact when the input stays in the appropriate clipping region.

The theorem statements contain these conditions. Some explanatory sentences drop them.

**Replacement for V:752 and VD:486**

> When a reset hospital's incoming state has norm at most \(r\), the next state equals its new noise. For any fixed realization of finitely many noises, this happens at every required step once \(r\) is sufficiently large.

**Replacement for the copying explanation at V:75–77 and VD:486**

> In the copying construction, the changed hospital multiplies its previous state by \(N\) in the last step whenever \((N-1)\|x\|\le r\). This condition eventually holds for each fixed noise realization.

**Replacement for V:689–690**

> For \(r>0\) and \(\kappa\ge0\), the copying record has gradient \(-(\kappa/r)x\) in step \(n\) and zero in other steps. The \(r\) copies add \(\kappa x\) when \(\kappa\|x\|\le r\).

The last qualification matters because the definition itself accepts arbitrary real \(\kappa\).

### 3.4. Convex losses and stability

**V:1013–1037, 1065–1121, 1124–1159. VD:484.**

The changed hospital contains either no record or one linear-loss record.

The other hospitals contain \(r\) copies of a quadratic-loss record.

The losses are

\[
\ell_{\rm add}(x)=-\langle e,x\rangle,\qquad
\ell_{\rm reset}(x)=\frac{\|x\|^2}{2r},
\qquad \|e\|=1.
\]

The convexity proof is genuine. It concerns differentiable convex functions independent of the step.

`convexData_lipschitz` establishes that the total clipped field of each hospital is 1-Lipschitz. This is the stated notion of stability in VD:484.

M:840–859 also proves that these particular clipped step maps are nonexpansive.

The limiting parameter is

\[
\mu_C=\frac{T}{\sigma\sqrt{T+N-1}}.
\]

`convexData_not_gdp` excludes every \(\mu_0<\mu_C\) for all sufficiently large \(r\), in both orders.

`printedParam_fails_convex` gives a finite witness with \(r\ge1\). Its conclusion explicitly contains adjacency, convexity, the Lipschitz condition, and the violation of the proposed GDP bound.

These hypotheses are consistent. The example works in every positive finite dimension.

The linear loss is unbounded below. The quadratic reset records are repeated. The construction is artificial. These features do not violate the mathematical assumptions of the comparison.

### 3.5. Steady fields and smooth losses

**V:46–50, 81–84, 109–113, 1229–1400. VD:483, 649.**

`mergedSum_steady_iff` quantifies over adjacent data sets in which every record in both data sets satisfies

```lean
∀ t, g.grad t = g.grad 0
```

The exact value is still \(\mu_V\).

`clockData_steady`, `clockData_adj`, and `clockData_not_gdp` establish that this class has the required witnesses.

For \(T=2\), `steadyCopy_two` gives a direct equality of local models using the steady quadratic field.

For \(T\ge3\), the clock construction has a jump. The transition locations in the docstring are in the correct order.

\[
T-2<T-\frac74<T-\frac32<T-\frac54<T-1.
\]

The written smooth-loss argument can be made valid. Choose a smooth cutoff of \(\langle e,x\rangle/r\). Use it to interpolate between the two scalar loss functions. Outside the transition strip, the gradient agrees exactly with the corresponding branch. Every fixed finite noise realization eventually avoids the strip.

Interpolating the scalar losses is important. An arbitrary interpolation of vector fields need not be a gradient.

**Replacement for V:111–113 and VD:483**

> For \(T\ge3\), a smooth cutoff can interpolate between the two scalar losses inside the stated transition strip. Outside the strip their gradients agree with the corresponding clock branches. For each fixed noise realization, all sufficiently large \(r\) avoid the strip at every evaluation. This extension is a mathematical argument outside Lean.

### 3.6. Mean, joint release, and synchronization

**V:411–415, 449–458, 1200–1225, 1404–1452. VD:481–482, 496.**

`mergedMean_gdp_iff` is stronger than its name suggests. It gives an equivalence for every `Curve`, every pair of inputs, every \(T\), and every \(\sigma\), provided \(N>0\).

Multiplication by \(N\) and division by \(N\) are inverse measurable maps. Thus the exact results transfer to the mean.

`allModels_gdp` concerns the joint release of all final local models. It gives the valid bound \(\sqrt T/\sigma\).

`syncRelease_gdp` concerns the last synchronized average. Its recursion starts every step at the common preceding average.

It gives

\[
\mu_{\rm sync}=\frac{\sqrt{T/N}}{\sigma}.
\]

The document correctly distinguishes this from releasing the entire sequence of averages. The latter statement is absent from these modules.

**Problem. VD:611.**

The practical conclusion treats synchronization as necessary for earlier noises to help.

Consider constant record fields. No client forgets its earlier noise. The entire merged release is Gaussian. The exact worst signal for one added constant record is \(T\). Its standard deviation is \(\sigma\sqrt{NT}\). This gives \(\sqrt{T/N}/\sigma\) without synchronization.

M1 itself supplies another class with an improved guarantee.

**Replacement for VD:611**

> Synchronizing after every step is sufficient to obtain the parameter \(\sqrt{T/N}/\sigma\). Without further assumptions on the local updates, the sharp uniform accounting charges the first \(T-1\) steps at the single-hospital rate.

## 4. V1. Comparison with the printed guarantee

### 4.1. The source and its mathematical content

I read [arXiv 2407.19286v2](https://arxiv.org/html/2407.19286v2). The [submission history](https://arxiv.org/abs/2407.19286v2) confirms 24 March 2025.

The comparison has the following correspondence.

| Paper | Lean |
|---|---|
| Section 3.1, sample-level add/remove adjacency | `MergeAdj` |
| Assumption 4.1, disjoint client data | One hospital changes, with distinct sample identities available |
| Assumption 4.1, common fixed number \(S\) of local steps | \(T=S\) |
| Common step size and clipping threshold | Both equal to 1 |
| Algorithm 2, clipped per-sample gradients accumulated in a sum | `gradSum` |
| Algorithm 2, Poisson sampling probability \(q\) | \(q=1\) |
| Example 4.3, independent Gaussian noises | `allNoise` |
| Equations (6) and (7), aggregate updates | `mergedSum` and `mergedMean` |
| Theorem 4.6, one final aggregated update | Only the final sum |

The step noise has opposite sign in the two recursions. Gaussian symmetry removes this difference.

With a public starting model, the aggregate update and the sum of the final models differ by a public translation. They carry the same information.

The paper permits a general neighborhood definition. Its experiments use add/remove adjacency. The Lean specialization is legitimate.

The paper's Section 4 and Appendix A.2 explicitly relate the analysis to multiple local optimization steps. Algorithm 2 evaluates gradients at the preceding local model.

### 4.2. Derivation of the tested expression

**V:9–18, 211–216. VD:30, 470, 477.**

Theorem 4.6 does not print the expression \(\sqrt{T/N}/\sigma\).

It gives an accounting rule using a vector of sum-dominating mechanisms.

Example 4.3 supplies a Gaussian dominating pair. In the common-noise case, the pair has unit mean difference and variance \(N\sigma^2\).

Each step therefore contributes

\[
\frac{1}{\sigma\sqrt N}
\]

in GDP units. The product of \(T\) such Gaussian experiments gives

\[
\mu_P=\frac{\sqrt{T/N}}{\sigma}.
\]

This matches `printedParam`.

The Chinese document already explains the distinction at VD:477. The opening comparison in V also describes the formula as the result of the accounting.

The name `printedParam` is acceptable with that explanation.

### 4.3. Verdict and the role of the reading

For \(N,T\ge2\),

\[
\sigma^2(\mu_C^2-\mu_P^2)
=
\frac{T(T-1)(N-1)}{N(T+N-1)}>0.
\]

Thus the convex construction suffices.

**The inequality as printed fails for these parameters and this reading.**

The parameters are all \(N,T\ge2\), all \(\sigma>0\), and all positive finite dimensions. The reading uses actual hidden local states as the auxiliary values. It uses the Gaussian specialization and full participation of records.

The opening lines of V and VD:470 state this reading. That qualification is present early enough.

The theorem in the paper is expressed in approximate DP. The general Lean theorem `printedParam_fails` is expressed in GDP. There is a direct connection.

For each fixed \(\varepsilon\ge0\), the Gaussian profile is strictly increasing in the positive parameter. This is also proved in `DPLean/OneDirection/ImpliedGDP.lean:365–369`.

Combining strict monotonicity with `convexData_not_approx` gives

\[
G_\varepsilon(\mu_P)<G_\varepsilon(\mu_C).
\]

For each fixed \(\varepsilon\), sufficiently large finite convex data violate the approximate DP guarantee supplied by the Gaussian accounting rule.

I include an explicit Lean test for this implication below.

The numerical example at V:1947–1965 already proves a concrete approximate DP separation.

The conclusion does not establish failure of every looser numerical accountant. In particular, it does not establish that the experimental RDP accountant exceeded a reported budget.

**Replacement for the general verdict at V:14–19, VD:470 and VD:610**

> For the full-batch Gaussian specialization of Theorem 4.6, with auxiliary values equal to the actual hidden local states, the inequality as printed fails for these parameters and this reading. The counterexamples exist for every \(N,T\ge2\), every \(\sigma>0\), and every positive finite dimension. They do not establish a violation of the reported experimental budgets.

### 4.4. The exact location of the missing justification

**Problem. V:86–88. VD:504.**

The paper's Lemma 4.5 states that privacy of the vector of stepwise sums implies privacy of their total sum.

That implication is valid. The sum is a deterministic function of the vector. Exchanging the order of two finite sums causes no privacy problem.

The issue occurs earlier.

Lemma 4.4 applies adaptive composition to the stepwise sums. Its cited composition theorem requires domination conditional on each common earlier output.

This condition is explicit in [arXiv 2106.08567v3, Theorem 10, footnote 4](https://arxiv.org/html/2106.08567).

Knowing the earlier sums does not determine the individual hidden states. Conditional on the same earlier sums, neighboring data sets can induce different distributions of those states.

A sensitivity bound comparing gradients at the same fixed local state does not by itself supply the required conditional bound.

The proof of Theorem 4.6 suppresses the auxiliary values after introducing them. Footnote 6 gives the noisy gradient expression. It supplies no additional argument resolving this conditional distribution issue.

**Replacement for V:86–88 and VD:504**

> The application of Lemma 4.4 requires a privacy bound for the next sum conditional on a common history of earlier sums. The individual local states are generally undetermined by that history. The fixed-state sensitivity bound in the proof of Theorem 4.6 does not establish the required conditional bound. Lemma 4.5 remains valid whenever its premise holds.

### 4.5. What stays valid

**V:16–18, 60–66, 96–105. VD:57, 470, 496, 505.**

The following claims are justified.

- With one local step, the stated Gaussian parameter is exact.
- With synchronization after each step, the parameter is valid for the final average.
- With fixed public auxiliary values, the Gaussian accounting argument works.
- With auxiliary values determined by the previously accounted outputs, the usual adaptive argument works under uniform conditional domination.
- A single noisy release of a clipped whole-client update is a separate valid construction.
- The bound \(\sqrt T/\sigma\) applies even to the joint release of the final local models under the stated record adjacency.

The full paper also discusses non-Gaussian mechanisms. The present comparison does not validate every possible sum-dominating mechanism or every extension to those mechanisms.

**Replacement for V:16–18 and the corresponding sentence at VD:470**

> In this Gaussian specialization, the accounting is valid when the auxiliary values are fixed public values or measurable functions of the previously accounted sums. The synchronized final-average guarantee is proved in Lean.

**Problem. V:98–99.**

A public divisor in a recurrent update changes the subsequent models and hence the subsequent gradients. It can be absorbed into the common learning rate or a suitable change of variables when those changes are made consistently. It need not simply rescale the final output of a fixed training problem.

**Replacement**

> Algorithm 2 uses a sum of clipped gradients. A fixed public divisor applied to both the gradient sum and its noise can be absorbed into a common learning rate, with the update rule and its assumptions adjusted consistently.

### 4.6. Practical distance from the experiments

**V:19, 100–102, 120–121. VD:470, 505, 509, 683.**

The distinction is substantially disclosed.

The paper uses Skellam noise in its experiments. Appendix A.5 describes an RDP accountant and Poisson amplification. Appendix A.6 describes the experimental setup. The displayed Gaussian example uses neither those noise laws nor those sampling rates.

The values \(N=10,T=2,\sigma=5/3\) are modest mathematical parameters. The counterexample does not require astronomical client counts or local step counts.

The deliberately constructed losses, empty hospital in one neighbor, repeated quadratic records, and full participation make the example distant from a typical training experiment.

For an independent check, in dimension one at these parameters, ten reset records per unchanged hospital already suffice for the convex numerical separation. The probability that any of the nine first-step noises exceeds the reset radius is about \(1.78\times10^{-8}\). This gives a numerical lower bound above \(0.00050514\) for the relevant divergence at \(\varepsilon=1\).

This record-count calculation is outside Lean.

## 5. V1. Optimal weights

### 5.1. The exact domain

**V:1483–1500, 1544–1589, 1648–1739, 1740–1753. VD:498.**

The theorem concerns one weighted Gaussian release.

`PatientAdj Δ h x x'` permits changes in any set \(S\) of at most \(h\) coordinates. In each changed coordinate,

\[
\|x'_i-x_i\|\le\Delta_i.
\]

The \(x_i\) are arbitrary vectors. This is an abstract sensitivity model.

The observer sees

\[
\sum_i w_i(x_i+Z_i),\qquad Z_i\sim N(0,s_i^2I)
\]

with independent noises.

`weightedMerge_gdp_iff` establishes that the least uniform GDP parameter is

\[
\frac{\displaystyle\max_{|S|\le h}\sum_{i\in S}w_i\Delta_i}
{\displaystyle\sqrt{\sum_i(w_is_i)^2}}.
\]

Its assumptions include positive \(\Delta_i,s_i\), nonnegative weights, a nonzero weight vector, \(h\ge1\), and a nontrivial space.

The lower bound is achievable because the abstract query domain permits all the selected changes to point along the same unit vector.

For a particular collection of hospital queries, those simultaneous changes might be impossible. The formula is then a valid sensitivity-based upper bound. It need not equal the actual privacy parameter of those particular queries.

### 5.2. The `IsLeast` statement

`weightParam_isLeast` minimizes over exactly the set

\[
\{p:\exists w,\ (\forall i,\ w_i\ge0)\land
w\ne0\land p=\operatorname{weightParam}(\Delta,s,h,w)\}.
\]

It assumes \(1\le h\le H\) and a nonempty finite hospital index type.

There is no requirement that all hospitals participate with positive weight. There is no utility requirement. The weights do not have to sum to one. Positive global scaling leaves the parameter unchanged.

The set is nonempty. The proof gives the two explicit candidates.

- All weight on one hospital with the smallest \(\Delta_i/s_i\).
- Weights proportional to \(1/\Delta_i\).

Writing \(\mu_i=\Delta_i/s_i\), the minimum is

\[
\min\left\{\min_i\mu_i,\frac{h}{\sqrt{\sum_i\mu_i^{-2}}}\right\}.
\]

The proof establishes attainment. There is no issue with an empty infimum or a zero noise denominator.

### 5.3. The equal-hospital comparison

For \(\mu>0\) and \(H>0\),

\[
\frac{h\mu}{\sqrt H}<\mu
\iff H>h^2.
\]

`equal_merge_lt_iff` is precisely this numerical equivalence. It does not itself mention a release or adjacency. The interpretation follows by combining it with the preceding results.

For \(h=3\), the ratios relative to one hospital are

- \(H=9\). The ratio equals \(1\).
- \(H=10\). The ratio is approximately \(0.9486832981\).

The numerical comparison in VD:498 is correct.

The distinction from the joint release of all hospitals is also correct in V:1742–1743, subject to \(1\le h\le H\). That comparison is outside Lean.

**Replacement for V:54–58 and VD:498**

> Consider arbitrary hospital query vectors with independent Gaussian noises of positive standard deviations \(s_i\). A patient may change any \(h\) or fewer coordinates by at most the positive sensitivities \(\Delta_i\), where \(1\le h\le H\). Over all nonnegative weight vectors with at least one positive entry, the least uniform GDP parameter is \(\min\{\min_i\mu_i,h/\sqrt{\sum_i\mu_i^{-2}}\}\), where \(\mu_i=\Delta_i/s_i\). This minimum concerns privacy alone.

**Replacement for the equal-hospital example at VD:498**

> For \(h=3\), nine equal hospitals give the same parameter as one hospital. Ten give approximately \(0.9487\) times that parameter, by numerical evaluation of the formula.

## 6. M1. Main mathematical statements

### 6.1. The hidden chain

**M:25–30, 197–225, 289–303.**

`chainLaw_gdp` has a common probability law for the initial state. It adds fresh independent Gaussian noise at each step.

The assumptions include

\[
\begin{aligned}
&v_t>0,\quad L_t\ge0,\quad a_t\ge0,\\
&\|\phi'_t(x)-\phi_t(x)\|\le c_t,\\
&\|\phi_t(x)-\phi_t(y)\|\le L_t\|x-y\|,\\
&D_0=D_T=0,\\
&D_{t+1}=L_tD_t+c_t-a_t\ge0.
\end{aligned}
\]

Both maps must be measurable. Only \(\phi_t\) needs the Lipschitz bound.

The conclusion is closeness in both orders with parameter

\[
\sqrt{\sum_{t<T}(a_t/v_t)^2}.
\]

The statement is accurate.

It is nonvacuous. One can always choose \(D_t=0\) and \(a_t=c_t\) under the other assumptions. A better feasible choice can improve the bound.

The shared starting law, pointwise comparison, and one-chain Lipschitz condition carry the main content.

### 6.2. The merged certificate

**M:334–346, 378–393, 405–454.**

Let \(S\) be the changed hospitals and \(k=|S|\). The data agree outside \(S\).

For each hospital in \(S\), the pointwise difference between the two clipped sums is at most one. The same side of the comparison supplies the Lipschitz bounds.

For \(n+1\) steps, the certificate gives

\[
\mu^2=
k\sum_{t<n}\frac{a_t^2}{\sigma^2}
+
\frac{k^2(L_nD_n+1)^2}{N\sigma^2}.
\]

The certificate requires nonnegative distances and payments, with

\[
L_tD_t+1-a_t\le D_{t+1}.
\]

The last noise has covariance \(N\sigma^2I\).

The theorem permits a positive initial distance certificate. Choosing zero is valid and gives the intended applications.

The certificate is a sufficient bound. Neither the theorem nor its proof optimizes every possible certificate.

### 6.3. Nonexpansive adjacency

**M:487–490, 571–581, 861–938. MD:690–699.**

`StepNonexpansive T d` requires the bound for every pair \(x,y\) and every \(t<T\).

The condition is global. It cannot be established by checking a finite training trajectory.

`NonexpansiveAdj` requires one insertion or deletion at one hospital. It also requires

\[
\operatorname{StepNonexpansive}(T,D_i)
\ \lor\
\operatorname{StepNonexpansive}(T,D'_i).
\]

The disjunction surrounds the entire sequence of steps. One side must work for the whole run. It cannot change with the step.

There is no corresponding requirement for unchanged hospitals.

`ConvexNonexpansiveAdj` requires both sides and every hospital to have nonexpansive clipped steps. Every record on both sides must have a fixed convex loss.

Both adjacency classes are nonempty. M:879–884 constructs members of the smaller class.

For \(N,T\ge1,\sigma>0,d\ge1\), the exact equivalences give

\[
\mu_0\ge\frac{T}{\sigma\sqrt{T+N-1}}.
\]

The approximate DP equivalence has the correct Gaussian profile for `NonexpansiveAdj`.

The lower bound uses the same convex family as V1. Its membership in the smaller class is proved, rather than assumed.

**Wording problem. MD:32, 681, 698.**

The opening formulations can be read as a statement about an individual pair of data sets. The equivalence concerns a single parameter that works for all pairs in the class.

**Replacement**

> For \(N,T\ge1\), \(\sigma>0\), and positive finite dimension, the least GDP parameter valid uniformly over all adjacent pairs is \(T/(\sigma\sqrt{T+N-1})\), provided that every clipped step of the changed hospital is nonexpansive on one fixed side of each pair.

### 6.4. The patient-level bound

**M:37–38, 62–64, 492–553, 555–569. MD:701.**

The hypotheses allow one record insertion or deletion in each member of a set \(S\) with \(k=|S|\le h\).

Different hospitals may have different insertion directions. The theorem therefore covers the ordinary case of adding or removing one patient's records simultaneously.

It requires all changed hospitals to be nonexpansive on the same side of the comparison.

The proof chooses

\[
a=\frac{kT}{k(T-1)+N}.
\]

Since \(k\le N\), \(a\le1\). The accumulated residual after \(t\) steps is \(t(1-a)\).

Substitution yields

\[
\mu_k=\frac{kT}{\sigma\sqrt{k(T-1)+N}}.
\]

The monotonicity theorem then replaces \(k\) by \(h\).

The theorem even permits \(h>N\). The resulting bound is valid and can be loose.

The text correctly calls it an upper bound. No lower-bound theorem for this setting appears here.

### 6.5. Scalar-link gradients

**M:39–41, 704–753, 756–784. MD:700.**

The sufficient condition is

\[
g_t(x)=\psi_t(\langle a_t,x\rangle)a_t,
\]

with nondecreasing \(\psi_t\) and Lipschitz constant \(k_t\).

The Lean theorem has a common bound \(b(g)\) for every record. It requires

\[
k_t\|a_t\|^2\le b(g)
\quad\text{for every }t<T,
\qquad
\sum_{g\in d}b(g)\le2.
\]

The same record can have different scalar links and different feature vectors at different steps.

The public formulation mentions the sum of \(k\|a\|^2\). For time-dependent fields, a pointwise sum condition is slightly weaker than the displayed Lean hypotheses. A separate argument applying the one-step result at every step would establish that version.

The logistic-regression example is appropriate for a fixed feature representation and an ordinary scalar logit loss. It does not establish the same property for an arbitrary trainable feature extractor or a multiclass softmax head.

**Replacement for M:39–41 and MD:700**

> For each record \(g\), suppose there is a nonnegative bound \(b_g\) such that at every step its gradient has the form \(\psi_t(\langle a_t,x\rangle)a_t\), where \(\psi_t\) is nondecreasing and \(k_t\)-Lipschitz with \(k_t\|a_t\|^2\le b_g\). The clipped steps are nonexpansive when \(\sum_g b_g\le2\) in the unit-step model.

**Replacement for the example at MD:700**

> A binary logistic-regression output layer with fixed input features is an example when the stated smoothness bound holds. This application is outside Lean.

## 7. M1. Smoothness and the two-step theorem

### 7.1. The step size is counted twice in the prose

**Serious problem. M:76, 86–93. MD:700, 714–717, 724.**

M:76 defines total smoothness to mean the step size times the sum of smoothness constants.

M:86–87 and M:91 then require the step size times total smoothness to be below a threshold.

Taken literally, this uses

\[
\eta^2\sum_g L_g
\]

where the intended quantity is

\[
\beta=\eta\sum_g L_g.
\]

The distinction matters when \(\eta<1\).

For example, take one scalar quadratic with gradient \(30x\), clipping norm one, and step size \(0.1\).

The double-counted quantity is \(0.3\), below two. The correct quantity is \(3\).

Near zero the clipped step is

\[
x\longmapsto x-0.1(30x)=-2x.
\]

It expands distances by a factor of two.

A literal reading can therefore authorize the nonexpansive privacy guarantee when its prerequisite fails.

The Lean theorems use unit step size. Their statements are correct.

There is a second distinction. The code sums per-record smoothness or cocoercivity constants. A Lipschitz constant of the total unclipped gradient can be smaller than this sum. The written conditions should identify which quantity they use.

**Replacement for M:76**

> Let \(L_g\) bound the Lipschitz constant of the gradient of record \(g\). Define \(B=\sum_gL_g\) and \(\beta=\eta B\), where \(\eta\) is the common step size. The Lean model uses \(\eta=1\).

**Replacement for M:86–87 and MD:700**

> For convex scalar-link losses, the sufficient condition is \(\eta\sum_gL_g\le2\), where each \(L_g\) bounds the smoothness of one record before clipping.

**Replacement for M:91–93 and MD:714–717**

> For other convex losses with globally Lipschitz gradients, let \(\beta=\eta\sum_gL_g\). When \(0\le\beta<4\), the clipped step has Lipschitz constant at most \(2/\sqrt{4-\beta}\). This constant can be used in the merged certificate.

The connection between convex smoothness and the stated cocoercivity condition is mathematically correct. It follows from the [Baillon–Haddad theorem, Theorem 1.1](https://arxiv.org/html/0906.0807). M:80 correctly identifies this implication as outside Lean.

### 7.2. Lemma C

**M:42–44, 69–70, 589–651, 786–838.**

The Lean definition is

\[
\|g(x)-g(y)\|^2
\le\beta\langle x-y,g(x)-g(y)\rangle.
\]

This is the convention often called \(1/\beta\)-cocoercivity when \(\beta>0\).

The theorem permits \(0\le\beta<4\) and \(C\ge0\).

It establishes

\[
\|(x-\operatorname{clip}_C(g(x)))-
(y-\operatorname{clip}_C(g(y)))\|
\le
\frac{2}{\sqrt{4-\beta}}\|x-y\|.
\]

The multiset version assumes nonnegative constants for the individual records whose sum is at most \(\beta\).

The inequality is correct.

The endpoint \(\beta=0\) forces a constant field. Its update is a translation. The bound becomes one.

### 7.3. The infeasible range \(L<1\)

**Problem. M:45–47, 950–959. MD:717.**

The two-step theorem gives

\[
\mu_L=\frac{L+1}{\sigma\sqrt{L^2+N}}
\]

under \(0\le L\le N\) and the global Lipschitz hypothesis on both steps of the changed hospital on one side.

For any finite multiset \(d\), let \(m\) be its cardinality. Clipping gives

\[
\|G(x)\|\le m
\]

everywhere.

Consequently, with \(F(x)=x-G(x)\),

\[
\|F(x)-F(0)\|\ge\|x\|-2m.
\]

If \(F\) were globally \(L\)-Lipschitz with \(L<1\), then

\[
(1-L)\|x\|\le2m
\]

for every \(x\).

That is impossible in a nontrivial normed vector space.

This applies to both adjacent data sets. It even applies to the empty multiset.

Thus the interval \(0\le L<1\) is vacuous for the stated finite-data mechanism in positive dimension. The generic `chainLaw_gdp` permits genuine strict contractions because it allows more general maps.

The two-step theorem has useful instances throughout \(1\le L\le N\). The optimization used in its proof is correct.

**Replacement for M:45–47, M:950–952 and MD:717**

> For two local steps, suppose the changed hospital has globally \(L\)-Lipschitz clipped updates on one fixed side of the pair. For finite data in positive dimension the feasible range here is \(1\le L\le N\). The resulting GDP upper bound is \((L+1)/(\sigma\sqrt{L^2+N})\).

### 7.4. The two-step cocoercive corollary

**M:989–1005.**

This corollary requires \(N\ge2\), \(T=2\), and \(\sigma>0\).

It uses the same nonnegative per-record bounds on both steps of one side. Their sum is at most \(\beta\le3\).

The nonnegativity of \(\beta\) follows from these hypotheses.

For \(\beta\le3\),

\[
1\le\frac2{\sqrt{4-\beta}}\le2\le N.
\]

The substitution is valid. The theorem is nonvacuous.

### 7.5. Weight decay and linear terms

**Problem. M:87–90. MD:726.**

A linear term parallel to the scalar-link feature can remain a scalar link. An arbitrary added linear term need not have this property.

A gradient with weight decay inside clipping can also satisfy a separately proved nonexpansiveness condition. The general theorem uses that condition directly.

The claim about weight decay outside clipping is plausible under suitable conditions. The public text gives no actual condition.

For example, with a convex scalar-link clipped field of smoothness bound \(B\), nonnegative decay \(\lambda\), and an update

\[
x\mapsto (1-\eta\lambda)x-\eta G(x),
\]

the sufficient condition \(\eta(B+\lambda)\le2\) follows from cocoercivity of the combined field. This argument is outside the stated merged mechanism.

**Replacement for M:87–90 and MD:726**

> Adding weight decay or another term inside clipping requires checking the scalar-link or nonexpansiveness condition again. Weight decay applied outside clipping changes the update rule. That rule is outside the merged-model theorems in this file.

## 8. M1. Counterexamples and numerical claims

### 8.1. The explicit quadratic example

**M:48–51, 1009–1111. MD:683, 703–710, 916.**

The loss is

\[
f(x_1,x_2)=\frac14(x_1+x_2)^2+x_1.
\]

Its Hessian is

\[
\frac12
\begin{pmatrix}
1&1\\
1&1
\end{pmatrix}.
\]

The eigenvalues are zero and one. The loss is convex and its gradient is 1-Lipschitz.

At the two stated points, the raw gradients are

\[
(1,0),\qquad(4,3).
\]

The second norm is five. The clipped gradients are

\[
(1,0),\qquad(4/5,3/5).
\]

Their difference is \((-1/5,3/5)\). Its inner product with \((6,0)\) is \(-6/5\).

The squared distance after a step of size \(\eta\) is

\[
36+\frac{12}{5}\eta+\frac25\eta^2.
\]

At \(\eta=1\), it is \(194/5=38.8\). It exceeds 36 for every positive \(\eta\).

All these calculations agree with Lean.

**Important scope issue.**

The example disproves nonexpansiveness. It does not prove that the merged privacy guarantee fails for the singleton data set.

Indeed, the adjacent pair consisting of the empty multiset and `{warnRec}` satisfies `NonexpansiveAdj`. The empty side is nonexpansive. The merged upper bound therefore applies to this pair.

A separate privacy example is required.

The named sections give a numerical privacy example later. The opening warning and description of the rejected conjecture can easily conflate these conclusions.

**Replacement for M:14–15, MD:683 and MD:916**

> A convex smooth loss can give an expansive clipped update for every positive step size. The two-dimensional example proves this failure of nonexpansiveness. A separate constructed example gives evidence that the merged privacy parameter can also exceed the nonexpansive value.

**Replacement for M:1076**

> The clipped gradient of `warnLoss` is not monotone. Its inner product with the difference of the two stated input points is \(-6/5\).

### 8.2. The GDP parameter and total variation are different numbers

**Serious problem. M:104–106. MD:724.**

At \(N=10,T=2,\sigma=1\),

\[
\mu_C=\frac{2}{\sqrt{11}}
=0.6030226891555273.
\]

At \(\varepsilon=0\),

\[
G_0(\mu_C)
=2\Phi(1/\sqrt{11})-1
=0.2369753994470049.
\]

M:106 explicitly assigns \(0.2370\) to the expression \(T/(\sigma\sqrt{T+N-1})\). That is a numerical error.

MD:724 gives the correct interpretation. It describes \(0.2370\) as the allowed value of \(\delta(0)\).

**Replacement for M:106**

> Numerical values outside Lean are \(\mu_C=2/\sqrt{11}\approx0.6030\) and \(G_0(\mu_C)\approx0.2370\).

### 8.3. Independent reproduction of the convex privacy separation

**M:104–106. MD:724, 960.**

The text reports 600 convex quadratic records and total smoothness 1.05. It omits the quadratic coefficients, the added record, the other hospital data, the event used to estimate total variation, the sample count, and the random seed.

I could not reproduce that particular simulation or verify its reported standard error.

I constructed an independent finite example with the same numerical scale. It establishes the claimed separation.

Take

\[
N=10,\quad T=2,\quad \sigma=1,\quad d=2.
\]

Set

\[
c=\frac7{4000},\qquad R=1.01,
\]

and, for \(s\in\{-1,1\}\), define

\[
u_s=(1/2,s\sqrt3/2),\qquad
n_s=(\sqrt3/2,s/2).
\]

In the changed hospital, use 150 copies of each of the four losses

\[
f_{s,p}(x)=
\frac c2\langle u_s,x\rangle^2
+pR\langle n_s,x\rangle,
\qquad p\in\{-1,1\}.
\]

There are 600 such records. Their smoothness constants sum to \(600c=1.05\).

Add or remove one additional record with loss \(-x_1\).

In each other hospital, use eight copies of the reset record with loss \(\|x\|^2/16\).

All these losses are fixed convex differentiable functions.

The common quadratic records have zero total clipped gradient at the origin. The first state of the changed hospital is therefore \(Z+be_1\), where \(Z\) is standard bivariate Gaussian and \(b\) indicates the added record.

Let

\[
A=1+\frac{1.05}{8R}=1.129950495049505.
\]

Use the event that the first coordinate of the released sum exceeds

\[
\frac{A+1}{2}=1.0649752475247525.
\]

I integrated the final Gaussian noise analytically. I then integrated over the changed hospital's first noise.

| Independent check | Result |
|---|---:|
| Numerical integration, \(128\times128\) grid | 0.2488602745640688 |
| Numerical integration, \(256\times256\) grid | 0.2488602745640690 |
| Simulation, 100,000 samples | 0.2488501590859787 |
| Estimated standard error | 0.0000613074210820 |
| Nonexpansive Gaussian bound | 0.2369753994470049 |

The other hospitals' reset approximation has probability of failure at most

\[
9e^{-32}\approx1.14\times10^{-13}.
\]

I also obtained an analytic error bound for this construction.

For the normalized vector function \(q(a)=(Rn+au)/\|Rn+au\|\), the third derivative has norm at most 36 whenever the denominator is at least one.

On the event \(|\langle u_s,Z\rangle|\le5\) for both signs \(s\), all required normalizations stay outside the clipping ball. Indeed,

\[
c(5+1/2)=0.009625<R-1.
\]

Taylor expansion of the opposite-sign pair cancels its even terms. The error of the pair is at most \(12|a|^3\).

The resulting linear approximation to the first coordinate of the changed hospital's step has gain \(A\). Its event probability gap is approximately \(0.2488602882\).

Using the Gaussian fourth moment to bound the third absolute moment gives a combined smoothing error below \(0.0000275625\).

A union bound on the excluded Gaussian tails contributes less than \(0.000005\). The reset error contributes less than \(0.00000001\).

The alternating series for the normal integral gives a rational lower bound of \(0.2488531526\) for the linear approximation. Combining the estimates gives a lower bound above \(0.2488205\).

Thus this particular finite construction has total variation greater than \(0.2488\). This is an independent mathematical argument outside Lean.

The event probability gap is a lower bound on total variation. Its calculation does not require identifying the optimal event.

The example uses specially chosen quadratics and a designed test. It is far from an ordinary empirical training experiment.

**Replacement for M:104–106 and MD:724**

> For a constructed two-dimensional example with ten hospitals, two full-batch steps, unit Gaussian noise, and 600 common convex quadratic records of total smoothness 1.05 in the changed hospital, an explicit event has a probability gap greater than 0.2488. The nonexpansive formula gives \(\mu=2/\sqrt{11}\) and allows total variation of approximately 0.2370. This comparison is outside Lean.

That replacement requires the explicit construction above to accompany the claim. The supplied files alone do not document the original simulation sufficiently.

**Replacement for MD:960**

> The exact uniform parameter for general convex smooth losses remains open. Constructed convex data can exceed the nonexpansive value. This separation is outside Lean.

### 8.4. Three-class softmax

**M:99–101. MD:725.**

I independently searched the three-class cross-entropy gradient with a unit feature and a clipping threshold of one.

Using the first class as the observed label, the gradient in logit coordinates is

\[
g=p-e_1.
\]

At a point with \(\|g\|>1\), the derivative of the clipped update is

\[
I-\frac{\eta}{\|g\|}
\left(I-\frac{gg^\top}{\|g\|^2}\right)
(\operatorname{diag}(p)-pp^\top).
\]

I calculated the maximum singular value in the plane orthogonal to the constant vector. I also checked actual pairs of logits separated by \(10^{-5}\).

| Step size | Example probability vector | Computed distance ratio | Text |
|---:|---|---:|---:|
| 2 | \((0.1,0.7254,0.1746)\) | 1.0165979274 | 1.0166 |
| 1 | \((0.1,0.73791,0.16209)\) | 1.0073225790 | 1.0073 |
| 0.1 | \((0.1,0.74664,0.15336)\) | 1.0006658455 | 1.0007 |

All three numerical values agree.

A finite numerical search alone does not establish the assertion about every smaller positive step size.

There is a short exact argument for that assertion. Take

\[
p=(1/10,3/4,3/20),\qquad v=(-3,2,1).
\]

Let \(H=\operatorname{diag}(p)-pp^\top\) and \(g=p-e_1\).

My rational calculation gives

\[
\|g\|^2=\frac{279}{200}>1,
\]

and

\[
v^\top Hv-
\frac{(v^\top g)(g^\top Hv)}{\|g\|^2}
=-\frac{27}{248}.
\]

Thus the derivative of the clipped gradient has a negative quadratic form in the direction \(v\). The clipped step expands in that direction for every \(\eta>0\).

This statement concerns the specified three-class example. A softmax model with inactive clipping need not expand.

**Replacement for M:99–101 and MD:725**

> For a three-class cross-entropy head with a unit feature and clip norm 1, numerical examples give distance ratios of approximately 1.0166, 1.0073, and 1.0007 at step sizes 2, 1, and 0.1. At \(p=(1/10,3/4,3/20)\), the derivative of the clipped gradient has a negative quadratic form along \((-3,2,1)\). Hence this model has an expansive direction for every positive step size. These calculations are outside Lean.

### 8.5. Sharpness of Lemma C

**M:102–103.**

The numerical claim is consistent with my checks for positive clipping radius.

| \(\beta\) | Computed near-extremal ratio | \(2/\sqrt{4-\beta}\) |
|---:|---:|---:|
| 0.1 | 1.01273937 | 1.01273937 |
| 1 | 1.15470049 | 1.15470054 |
| 1.05 | 1.16444497 | 1.16444502 |
| 2 | 1.41421320 | 1.41421356 |
| 2.9 | 1.90692411 | 1.90692518 |
| 3 | 1.99999997 | 2.00000000 |
| 3.1 | 2.09999997 | 2.10818511 |
| 3.5 | 2.49999996 | 2.82842712 |
| 3.99 | 2.98999996 | 20.00000000 |

There is also a simple analytic explanation.

Normalize \(\|x-y\|=1\). Let \(p\) denote the difference of the clipped gradients and \(s=\|p\|\).

The inequalities in M:69–70 imply

\[
\|x-y-p\|^2
\le1+2s-\left(\frac4\beta-1\right)s^2,
\qquad 0\le s\le\beta.
\]

The maximum is attained at \(s=\beta/(4-\beta)\) when \(\beta\le3\). For \(\beta>3\), the maximum on the allowed interval occurs at \(s=\beta\).

The resulting upper constant is

\[
\begin{cases}
2/\sqrt{4-\beta},&0<\beta\le3,\\
\beta-1,&3\le\beta<4.
\end{cases}
\]

For the first range, a rank-one convex quadratic with a linear term gives derivatives approaching the upper constant at the boundary of active clipping. For the second range, \(g(x)=\beta x\) near zero already gives \(\beta-1\).

The claim about sharpness needs a positive clipping radius. At \(C=0\), every clipped update is the identity.

The claim is explicitly labeled numerical in M. Its universal wording is stronger than a numerical search.

**Replacement for M:102–103**

> For a positive clipping radius in dimension at least two, the single-record constant is sharp for \(0<\beta\le3\). For \(3<\beta<4\), the sharp constant is \(\beta-1\). These sharpness statements follow from a separate analytic argument outside Lean.

## 9. Numerical audit of V1

**V:51–53, 1759–1760, 1823–1945, 1947–1965. VD:488–494. MD:712.**

Using \(N=10,T=2,\sigma=5/3,\varepsilon=1\), I obtained the following results.

| Quantity | Independent value | Published approximation | Lean inequality |
|---|---:|---:|---|
| Printed GDP parameter | 0.268328157300 | 0.268 | |
| Convex limiting GDP parameter | 0.361813613493 | 0.362 | |
| Unrestricted GDP parameter | 0.629285308902 | 0.629 | |
| Printed \(G_1\) | 0.00001017283780 | \(1.02\times10^{-5}\) | \(\le1/40000\) |
| Convex limiting \(G_1\) | 0.00050521226557 | \(5.05\times10^{-4}\) | \(>1/10000\) |
| Unrestricted \(G_1\) | 0.02385616631648 | \(2.386\times10^{-2}\) | \(>1/100\) |

The convex limiting readout has signal \(2\) and variance \(275/9\).

The copying readout has signal \(11\) and variance \(2750/9\).

The proof's auxiliary numerical estimates also check out.

| Quantity | Independent value |
|---|---:|
| \(\sqrt{2\pi}\) | 2.506628274631 |
| \(\sqrt5\) | 2.236067977500 |
| \(\sqrt{11}\) | 3.316624790355 |
| \(\exp(2.8382^2/2)\) | 56.13107720 |
| \(\exp(3.2^2/2-1)\) | 61.55924226 |
| \(\exp(1.771^2/2)\) | 4.79810237 |
| \(\exp(2.4^2/2-1)\) | 6.55350486 |
| Convex proof's explicit lower estimate | 0.000103722025 |
| Unrestricted proof's explicit lower estimate | 0.010192683608 |

The stated inequalities have the correct direction.

The rounded GDP values and Gaussian-profile values are explicitly labeled numerical in the document. The module's approximate profile values are also labeled numerical.

The theorem `ten_hospitals_example` proves the rational bounds and the existence of suitable finite data. It does not assert that an individual finite example has exactly the displayed limiting decimal profile.

The threshold comparison for three hospitals out of nine or ten follows from the Lean equivalence by substitution. Its decimal ratio is a numerical calculation.

I found no incorrect V1 decimal in the named sections.

## 10. Attainment and the limits of the exact results

**V:115–118. VD:507. M:97–98. MD:727.**

The distinction between a least uniform parameter and the largest parameter of a particular adjacent pair is important.

The Lean exactness proofs establish a least uniform bound. They establish examples approaching it.

They do not prove that no finite pair attains it.

The text explicitly identifies non-attainment as outside Lean. That is good. The supplied explanation is incomplete.

Merely showing that another hospital retains some noise is insufficient. One also has to exclude equality at a fixed interior testing level and equality approached through increasingly rare tests.

I checked the following argument.

### 10.1. Boundary cases

For \(T=1\), take an empty collection of records and add a single constant unit-gradient record in one hospital.

The two output laws are Gaussian shifts with mean difference one and variance \(N\sigma^2\).

For \(N=1\), the same construction over \(T\) steps gives mean difference \(T\) and variance \(T\sigma^2\).

Both attain the claimed parameter. Both satisfy the relevant nonexpansiveness condition.

### 10.2. Interior testing levels

For \(N,T\ge2\), use the richer experiment in the upper-bound proof. Retain the earlier comparison variables and the last Gaussian release.

Each unchanged hospital contributes a random last-step center independent of the changed hospital's comparison variables.

For finite records, that center differs from the incoming model by a bounded vector. The incoming model has a nondegenerate Gaussian component. Consequently, the center has unbounded projections in every nonzero direction.

If the last Gaussian comparison has a smaller shift than its bound, an independent auxiliary Gaussian coordinate can complete the shift to the bound. Discarding that coordinate prevents equality in the optimal likelihood-ratio test.

When the final shift reaches its bound, the optimal conditional test is a half-space. Its threshold depends on the contribution from the unchanged hospitals. That contribution is unobserved and nonconstant in the relevant direction.

The final Gaussian has a strictly positive density. A test of the sum alone therefore cannot coincide almost surely with all these conditional optimal tests.

This rules out equality at an interior testing level.

The argument also applies to the shifted comparison used by M1. Its final Gaussian contribution is positive.

### 10.3. Very small testing levels

For a fixed finite pair, regard all local increments as coordinates of a Gaussian reference experiment.

There are \(NT\) independent noise vectors. The deterministic drifts in these coordinates are bounded because all record multisets are finite.

Conditional on their sum \(y\), the centered Gaussian reference increments split into a common component \(y/(NT)\) and a Gaussian residual on the zero-sum subspace.

At common increment histories, the two sets of drifts differ at only one hospital. Each difference has norm at most one.

The logarithm of the conditional likelihood ratio has the upper estimate

\[
\frac{\|y\|}{N\sigma^2}
+O\!\left(1+\sqrt{\|y\|}\right)
\]

after integration over the Gaussian residual. The residual estimate follows by Gaussian tail integration under the bounded-drift likelihood weights.

The marginal output has Gaussian tails at scale \(\sigma\sqrt{NT}\), up to bounded translations.

The resulting upper limit of the implied GDP parameter at vanishing test probability is at most

\[
\frac{\sqrt{T/N}}{\sigma}.
\]

The reverse ordering gives the corresponding estimate at the other endpoint.

This value is strictly below both \(\mu_V\) and \(\mu_C\) when \(N,T\ge2\).

Together with strictness in the interior and continuity of the testing curve, this supports the non-attainment claims for finite data.

These arguments are outside Lean. The one-sentence explanation currently given in V does not contain them.

**Replacement for V:115–118, VD:507, M:97–98 and MD:727**

> The Lean theorems establish the least uniform parameter and give finite examples approaching it. For \(N=1\) or \(T=1\), a constant unit-gradient record attains the value. For \(N,T\ge2\), non-attainment by any finite pair requires an additional argument about strictness of the testing inequality and its two endpoint limits. That argument is outside Lean.

## 11. Earlier work and novelty

### 11.1. V1. The objection is already known

**V:131–139. VD:30, 65, 500, 610, 631.**

I verified [arXiv 2101.11693v2, Section 2, “Single vs. Multiple Local Updates”](https://arxiv.org/html/2101.11693).

The discussion concerns the strategy in Section 5.2 of the earlier federated learning paper. It identifies the potential failure of the sequential assumption when each next local update starts from the preceding local model.

The cited passage gives neither the V1 quantitative lower bound nor its exact formula.

Footnote 2 of [arXiv 2407.19286v2](https://arxiv.org/html/2407.19286v2) indeed cites that objection in connection with the earlier method.

The public description of the objection is accurate.

The one-model precedents are also relevant.

- [arXiv 2407.06496v3, Section 4.2 and Algorithm 1](https://arxiv.org/html/2407.06496) constructs record gradients that preserve information from earlier noisy steps.
- [arXiv 2405.14457v3, Section 6, equation (3) and the proposed worst-case adversary](https://arxiv.org/html/2405.14457) studies how the later gradient landscape can preserve information about an early insertion.

The local predecessor `DPLean/Sampling/LocalStepsAggregation.lean:392–396, 928–930, 984–989, 1400–1416` has a different data domain. It samples individual records and uses replacement adjacency. Its asymptotic construction already uses suppression of other clients' earlier noise.

I did not find an earlier statement of the exact unrestricted V1 formula, its fixed-\(N,T\) convex separation, or the specific verdict on Theorem 4.6 under the stated reading.

**Replacement for V:131–139 and the novelty sentences at VD:500, 610 and 631**

> The objection to applying standard sequential accounting to several hidden local steps is known from arXiv 2101.11693v2, Section 2. Earlier one-model constructions appear in arXiv 2407.06496v3 and 2405.14457v3. We did not find the exact merged-model formula or this quantitative counterexample to the Gaussian accounting rule of arXiv 2407.19286v2.

### 11.2. V1. Related multi-step accounting

**Problem. V:140–142. VD:631.**

I checked all three named papers.

- [arXiv 1812.03224v2, Section 5.2, Algorithm 4](https://arxiv.org/html/1812.03224) uses Gaussian variance \(c^2\sigma^2/(t-1)\), where \(t\) is the minimum number of honest noncolluding parties. Its update also divides by the minibatch size.
- [arXiv 2003.13761v4, Section V, Theorem 1, equation (10)](https://arxiv.org/html/2003.13761) includes the factor \(1/r\) in its zCDP cost. It has sampling and divisibility conditions.
- [arXiv 2111.09278v3, Theorem 4.1 and its proof](https://arxiv.org/html/2111.09278) uses a gain involving the selected client count \(lM\) in its third-party analysis. Its theorem uses asymptotic notation, a high-privacy regime, and a separate server guarantee.

The description in V rounds the first denominator to the number of honest parties. This loses a real distinction.

The Chinese document describes all three as division by the client count. That is too imprecise.

The files correctly refrain from giving a verdict on these other results.

**Replacement for V:140–142 and VD:631**

> Related accounting appears in arXiv 1812.03224v2, Section 5.2, Algorithm 4, with noise variance divided by \(t-1\) for a threshold \(t\) of honest noncolluding parties. ArXiv 2003.13761v4, Theorem 1, uses a factor \(1/r\) in its zCDP cost. The proof of arXiv 2111.09278v3, Theorem 4.1, uses the selected client count \(lM\) in its third-party analysis. We give no verdict on those guarantees.

### 11.3. V1. The optimal-weight formula has a clear mathematical precedent

**V:143. VD:500, 631.**

The statement that the formula follows easily from the geometry of the largest \(h\) entries is justified.

An exact reference is [Zeng and Figueiredo, arXiv 1409.4271v5, Theorem 1, equations (11) through (13)](https://arxiv.org/html/1409.4271).

Apply their atomic representation of an ordered weighted \(\ell_1\) norm with the first \(h\) coefficients equal to one and the rest zero.

After setting \(x_i=w_i\Delta_i\), the relevant unit ball has atoms supported on \(k\) coordinates with common magnitude \(1/\min(k,h)\).

Maximizing the convex function

\[
\sum_i x_i^2/\mu_i^2
\]

over these atoms selects either one coordinate or all coordinates.

Taking the reciprocal square root gives exactly the V1 minimum.

I also checked the atomic optimization numerically for heterogeneous positive parameters and all \(1\le h\le H\le10\).

**Replacement for V:143 and VD:500, 631**

> The optimal one-step weights follow easily from the atomic representation of the ordered weighted \(\ell_1\) norm in Zeng and Figueiredo, arXiv 1409.4271v5, Theorem 1.

### 11.4. V1. The related model-merging paper

**Problem. V:123–127. VD:508, 631.**

I read [arXiv 2604.20985v3, dated 18 December 2026](https://arxiv.org/html/2604.20985v3).

The relevant locations are Section 2, Definition 2.1, Section 6.2, Theorems 6.2 and 6.3, Appendices C.6 and C.7, and Appendix D.2.

Its mathematical model is materially different.

- All input models use a common data set.
- The adjacency is replacement of one record.
- The input models are trained independently.
- The analysis in Section 6.2 uses full-batch updates.
- Its displayed update clips a whole gradient to norm \(C_i^{(t)}\).
- The observer receives a linear combination of models.
- The proof explicitly considers different hidden histories \(H,H'\).

For nonnegative weights and step sizes, the whole-gradient clipping assumption implies

\[
\left\|\sum_i\lambda_i\eta_i
\bigl(\widetilde g_i(D;H)-\widetilde g_i(D';H')\bigr)\right\|
\le2\sum_i\lambda_i\eta_i C_i.
\]

The accumulated noise variance is

\[
s_\lambda^2=\sum_i(\lambda_i\eta_i\sigma_i C_i)^2.
\]

The resulting Gaussian RDP bound is

\[
\frac{\alpha\Delta_\lambda^2}{2s_\lambda^2},
\qquad
\Delta_\lambda=2\sum_i\lambda_i\eta_i C_i.
\]

The all-history bound also supports the one-step Gaussian tradeoff comparison.

There are two publication issues.

First, the statement in Section 6.2 calls \(\Delta_i^{(t)}\) the sensitivity of the mechanism. The proof uses \(2C_i^{(t)}\) uniformly over arbitrary hidden histories. A smaller sensitivity valid only at a common fixed state would not justify that proof.

Second, ordinary per-record clipping followed by a sum does not imply a whole-gradient norm bound \(C_i\). A mean of individually clipped vectors does satisfy that norm bound. An analysis with a correspondingly scaled noise level can therefore be possible.

The assertion that the theorems do not apply to per-example clipping is too categorical. The aggregation and normalization of the clipped gradients matter.

Section 2 and Appendix D.2 do describe per-sample clipping. The comparison does not establish that the reported experimental accounting uses the whole-gradient bound with consistently scaled noise.

I found no basis for the unqualified endorsement of all the paper's theorems.

**Replacement for V:123–127, VD:508 and the corresponding clause at VD:631**

> ArXiv 2604.20985v3 studies independently trained models on a common data set under replacement adjacency. Its Section 6.2 and Appendices C.6 and C.7 use a uniform bound \(2\sum_i\lambda_i\eta_iC_i\) on the difference of the combined gradients for arbitrary hidden histories. This bound follows when each entire update gradient has norm at most \(C_i\). Per-record clipping followed by an unnormalized sum does not supply that assumption. The application to separately normalized or experimental updates requires checking their gradient and noise scales.

### 11.5. M1. Privacy amplification by iteration

**M:112–117. MD:63, 720, 920, 938.**

The method is correctly attributed.

[Privacy Amplification by Iteration, arXiv 1808.06651v2, Definition 19 and Theorem 22](https://arxiv.org/html/1808.06651) treats contractive noisy iterations and shifted Rényi divergence. Its sequence of noise distributions can vary with the step.

[Shifted Interpolation for Differential Privacy, arXiv 2403.00278v2, Lemma 3.2 and Theorem C.3](https://arxiv.org/html/2403.00278) gives the GDP tradeoff formulation. Theorem C.3 takes a common noise standard deviation, a common Lipschitz bound, and Lipschitz assumptions on both chains.

The Lean result allows step-dependent \(v_t\) and \(L_t\). It requires the Lipschitz bound for only one chain.

The merged upper bound is a short application of this method. The unchanged hospitals' final noises provide the additional variance at the final comparison.

For a single changed hospital, choose the pre-final payment

\[
a=\frac{T}{T+N-1}.
\]

The last payment has size \(Na\). The squared cost is

\[
\frac{(T-1)a^2}{\sigma^2}
+\frac{N^2a^2}{N\sigma^2}
=
\frac{T^2}{\sigma^2(T+N-1)}.
\]

The exactness additionally requires the reset construction.

I did not find the exact merged-hospital expression stated in an earlier publication.

**Replacement for M:112–117 and the corresponding material in MD:720, 920, 938**

> The upper bound follows easily from privacy amplification by iteration and shifted interpolation. Relevant precedents are arXiv 1808.06651v2, Theorem 22, and arXiv 2403.00278v2, Lemma 3.2 and Theorem C.3. Our chain statement allows varying noise and Lipschitz bounds and requires a Lipschitz condition on one chain. We did not find an earlier statement of the exact merged-hospital value.

### 11.6. M1. An earlier construction for the expansive example

**Serious novelty problem. M:119–120. MD:32, 683, 720, 916, 938.**

I found a directly relevant earlier paper.

[Boudou, Le Bars, Gupta and Bellet, *Dangerous Liaisons of Convex Learning and Non-Affine Aggregation*, arXiv 2606.28123v1, 26 June 2026](https://arxiv.org/html/2606.28123).

The exact relevant places are

- Section 2, Theorem 1, proof Step 1, equation (4) and the following rank-one quadratic construction.
- Section 2, Theorem 3 and its proof, which imposes a prescribed smoothness bound.
- Section 3, Corollary 7 and its proof, which gives expansion for positive learning rates.
- Section 5, the discussion titled “Gradient clipping and differentially private learning.”

The paper explicitly treats individual gradient clipping as a non-affine aggregation.

Its proof constructs a quadratic loss with Hessian

\[
H=\frac{(u-v)(u-v)^\top}{\langle u-v,\delta\rangle}
\]

and linear term \(v^\top x\).

Take

\[
u=(4,3),\qquad v=(1,0),\qquad \delta=(6,0).
\]

These choices satisfy the required two strict inner-product inequalities. They give

\[
H=
\frac1{18}
\begin{pmatrix}9&9\\9&9\end{pmatrix}.
\]

The resulting loss is exactly

\[
\frac14(x_1+x_2)^2+x_1.
\]

The earlier paper chooses a particular separating direction in its general proof. The convenient rational direction above satisfies the same separation conditions. The particular numerical coordinates in M1 need not appear verbatim for this precedent to matter.

The phenomenon and the construction are already available. The claim that only a related softmax fact was known is unsafe.

The Lean formalization and the concrete rational witness remain useful contributions.

**Replacement for M:119 and MD:720, 938**

> Expansion of clipped updates for smooth convex losses is partly known. Boudou et al., arXiv 2606.28123v1, Theorem 1, proof Step 1, Theorem 3, and Corollary 7 give a general construction and the expansion argument. Our two-dimensional loss follows easily from their rank-one quadratic construction with explicit rational choices.

**Replacement for the novelty clause at MD:32**

> The iteration method and the expansion phenomenon have earlier precedents. We did not find the exact merged-hospital value. The general convex case remains open.

**Replacement for the history of the conjecture at MD:683 and 916**

> Convexity and a small positive step size do not imply nonexpansiveness after clipping. The explicit Lean example is a special case of an earlier general construction in arXiv 2606.28123v1.

### 11.7. M1. An earlier mathematical result gives the clipping constant

**Problem. M:118. MD:720, 938.**

The cited [Kong and Ribero, arXiv 2407.05237v3, Proposition 2.1](https://arxiv.org/html/2407.05237), is relevant. Its part (b) gives a different constant and a restricted step-size regime. In the convex specialization, that displayed factor is \(\sqrt2\).

There is a closer mathematical precedent.

[Ryu, Hannah and Yin, *Scaled Relative Graphs*, arXiv 1902.09788v4, Fact 16 and its appendix proof](https://arxiv.org/html/1902.09788) characterize the possible scaled relative graphs of compositions of two firmly nonexpansive operators.

The region is the cardioid

\[
0\le r\le\cos^2(\varphi/2).
\]

For \(\beta>0\), the field \(g/\beta\) is firmly nonexpansive under M1's cocoercivity assumption.

Projection onto the ball of radius \(C/\beta\) is firmly nonexpansive.

Their composition equals \(\operatorname{clip}_C(g)/\beta\).

For a point \(z=re^{i\varphi}\) in the cited region,

\[
\cos\varphi\ge2r-1.
\]

It follows that

\[
|1-\beta z|^2
\le1+2\beta r-\beta(4-\beta)r^2.
\]

Maximizing this quadratic over \(0\le r\le1\) gives the constant in Lemma C for \(\beta\le3\), and the improved constant \(\beta-1\) above three.

Thus the single-record upper bound follows easily from Fact 16. The finite-sum bound follows by a weighted combination of the corresponding scaled updates.

I did not find the exact formula stated specifically for per-record gradient clipping in the papers searched. The earlier operator result is sufficiently close that the novelty description should name it.

**Replacement for M:118 and MD:720, 938**

> The clipped-step upper bound follows easily from the characterization of compositions of firmly nonexpansive maps in Ryu, Hannah and Yin, arXiv 1902.09788v4, Fact 16. Kong and Ribero, arXiv 2407.05237v3, Proposition 2.1, give related bounds for private gradient updates. We did not find this exact constant stated specifically for per-record clipping in the sources searched.

### 11.8. M1. The earlier softmax theorem

**Problem. M:119–120. MD:720, 938.**

I read [arXiv 2006.06783v2, Lemma 5.1 and Theorem 5.3](https://arxiv.org/html/2006.06783).

Lemma 5.1 concerns convex scalar-link losses. It identifies clipping with a modified convex scalar loss having linear tails. The attribution is appropriate.

Theorem 5.3 has important conditions.

- At least three classes.
- A nonzero feature.
- A positive clipping bound.
- A nonempty region where clipping is active.
- A domain whose interior intersects that region.
- The stated regularity condition on a proposed potential function.

The result concerns the absence of a suitable potential function. It does not itself prove a violation of monotonicity.

The public sentence drops enough hypotheses to become false. For example, a sufficiently large clipping threshold leaves the softmax gradient unchanged.

**Replacement for M:119–120 and MD:720, 938**

> For multiclass softmax regression with at least three classes and a nonzero feature, arXiv 2006.06783v2, Theorem 5.3, excludes a potential function of the stated regularity on a domain whose interior intersects the active-clipping region. Lemma 5.1 gives a convex modified loss for clipped scalar-link gradients.

## 12. Differences between the documents and module docstrings

| References | Finding |
|---|---|
| V:9–19 and VD:470, 477 | They agree on the reading, tested parameters, and source of the formula. |
| V:26–30 and VD:474 | The module specifies independence and measurability more clearly. |
| V:35–37 and VD:481 | The document omits \(\varepsilon\ge0\) when mentioning the approximate DP equivalence. |
| V:46–50 and VD:483 | The module gives the separate two-step steady construction. The document omits it. |
| V:74–79 and VD:486 | The document loses the condition on the reset radius. |
| V:54–58 and VD:498 | Both omit some domain qualifications from the weight theorem. |
| V:86–88 and VD:504 | Both need a more precise account of the composition issue. |
| V:115–118 and VD:507 | Both label non-attainment as outside Lean. The module additionally asserts a small-test-level limit. |
| M:25–30 and MD:720, 938 | The document gives only a short description of the hidden-chain theorem. |
| M:31–36 and MD:698–699 | The exact adjacency and parameter agree. |
| M:39–41 and MD:700 | The document omits the common per-record smoothness bounds required by the theorem statement. |
| M:76, 86–93 and MD:700, 714 | The module introduces an inconsistent definition of total smoothness. |
| M:99–101 and MD:725 | The document omits the unit-feature and clipping-radius conditions. |
| M:102–103 and MD:714–728 | The numerical sharpness discussion appears only in the module. |
| M:104–106 and MD:724 | The module misidentifies \(0.2370\). The document interprets it correctly. |
| M:104–106 and MD:724 | The document also omits the dimension, record count, and claimed standard error. |
| M:107–108 and MD:728, 960 | The listed limitations agree substantially. |

**Replacement for VD:481**

> For every \(\varepsilon\ge0\), `mergedSum_approx_iff` gives the exact uniform lower threshold \(G_\varepsilon(\mu_V)\) for \(\delta\). The equivalence for the average follows from `mergedMean_gdp_iff`.

The following source and document counts agree.

- V has 1,967 lines. VD:666 reports 1,967.
- M has 1,113 lines. MD:980 reports 1,113.

I checked every theorem name in those two Section 7 rows. All are present.

There are no `IsGreatest` or `IsLUB` statements in these two modules. V has the one `IsLeast` statement audited above. The equivalences in both modules are covered in Sections 3, 5, and 6 of this report.

## 13. Numerical labels and unsupported historical statements

### 13.1. Numbers requiring separate identification

The following values and ranges deserve explicit status labels.

| Location | Value or claim | Status |
|---|---|---|
| V:51–53 and VD:490–494 | Three rounded GDP and approximate DP values | Correctly labeled numerical |
| V:1759–1760 | Bounds on \(\sqrt{2\pi}\) | Lean theorem |
| V:1823–1945 | Rational bounds for the Gaussian profiles | Lean theorems |
| V:112–113 | Smooth transition boundaries | Written construction outside Lean |
| V:116–118 | Endpoint testing behavior | Written argument outside Lean |
| V:1742–1743 | \(\sqrt h\,\mu\) and \(H>h\) for the joint release | Explicitly outside Lean |
| VD:498 | Three, nine, and ten hospitals | Direct substitutions into the Lean comparison |
| M:48–51 and MD:703–710 | \(5,36,194/5,-6/5\) | Exact calculations supported by Lean |
| MD:712 | \(0.362\) and \(0.629\) | Correctly labeled numerical |
| M:99–101 and MD:725 | Three softmax expansion factors | Numerical values reproduced |
| M:102–103 | Sharpness for the full interval of \(\beta\) | Labeled numerical, with a separate analytic justification available |
| M:104–106 | 600 records, 1.05, 0.2488, standard error below 0.0005 | Labeled numerical, original simulation unverifiable |
| M:106 | 0.2370 | Incorrect identification of the quantity |
| MD:724 | 0.2370 | Correctly identified as a numerical total variation bound |

The nonnumerical statements about smooth interpolation, finite attainment, replacement adjacency, and external weight decay need the written qualifications given above.

### 13.2. Earlier review assertions and aggregate build statistics

**VD:36, 466, 614, 621, 672–676, 685. MD:39, 679, 927, 987–991, 1000.**

The supplied facts establish successful compilation and the permitted axioms. They do not establish the historical counts of 9,217 and 9,230 build tasks, or 19,968 and 21,472 checked theorems.

Those are reports of particular past executions. The supplied folder contains the sources and documents. I cannot independently reconstruct those execution counts here.

I also cannot verify the historical claims about which earlier reviewer discovered each issue or whether every earlier prose problem was resolved.

Statements assigning a discovery to the previous review are particularly problematic for the expansive example because there is an earlier published construction.

**Replacement for the V1 and M1 review-status assertions**

> The library passed the reported Lean build and axiom checks. The mathematical correspondence with the cited papers and the numerical calculations require separate verification.

**Replacement for the V1 and M1 historical novelty assertions**

> The prior-work descriptions identify the sources available in the literature search. A statement that we did not find an earlier result records the scope of that search.

The named Section 7 model descriptions at VD:683 and MD:998 correctly state that these results use full-batch local steps.

## 14. Limits of the literature check

I read the relevant HTML statements, proofs, or algorithms of all papers explicitly cited for V1 and M1 in the named sections.

I checked the versions of the main comparison papers and the versions of the directly relevant precedents.

I did not independently compare the separate journal edition or implementation of arXiv 2407.19286v2. I did not read public reviews or PDF-only material.

One additional literature lead, [arXiv 2610.17993v1](https://arxiv.org/abs/2610.17993), had an accessible abstract but no accessible arXiv HTML text in this search. I cannot determine the precise generality of its shifted-interpolation result.

I did not find an earlier statement of either exact merged-hospital formula. The literature findings for the expansive example and the clipping constant substantially narrow the novelty claims for M1.

## 15. Lean tests requested

The following is a complete proposed test file. I have not executed it. It imports the supplied modules.

The first example tests the approximate DP reading of Theorem 4.6 for every fixed nonnegative \(\varepsilon\).

The second example tests the impossibility of the Lipschitz hypothesis below one.

The third example checks that the explicit expansive singleton still satisfies the one-sided adjacency when compared with the empty hospital.

```lean
import DPLean.Sampling.MergedNonexpansive
import DPLean.OneDirection.ImpliedGDP

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace DPLean.MergedLocal

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

example {N T : ℕ} (hN : 2 ≤ N) (hT : 2 ≤ T)
    {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε)
    (i₀ : Fin N) {e : E} (he : ‖e‖ = 1) :
    ∀ᶠ r : ℕ in atTop, ∀ b : Bool,
      ¬ Indist
        (Curve.approx ε (deltaGauss ε (printedParam N T σ)))
        (mergedSum σ T (convexData i₀ e r b))
        (mergedSum σ T (convexData i₀ e r (!b))) := by
  have hN' : 0 < N := by omega
  have hT' : 0 < T := by omega
  have hp : 0 < printedParam N T σ := by
    unfold printedParam
    positivity
  exact convexData_not_approx i₀ hT' hσ he hε
    (deltaGauss_strictMono ε hp (printedParam_lt hN hT hσ))

example [Nontrivial E] (d : Multiset (GradRecord E))
    (t : ℕ) {L : ℝ}
    (h : ∀ x y : E,
      ‖(x - gradSum d t x) - (y - gradSum d t y)‖
        ≤ L * ‖x - y‖) :
    1 ≤ L := by
  have hb : ∀ (s : Multiset (GradRecord E)) (x : E),
      ‖gradSum s t x‖ ≤ (s.card : ℝ) := by
    intro s x
    induction s using Multiset.induction_on with
    | empty =>
        simp
    | cons g s ih =>
        rw [gradSum_cons, Multiset.card_cons]
        have h1 := norm_add_le (clip 1 (g.grad t x))
          (gradSum s t x)
        have h2 := norm_clip_le zero_le_one (g.grad t x)
        push_cast
        linarith
  by_contra! hL
  have hp : 0 < 1 - L := sub_pos.mpr hL
  obtain ⟨x, hx⟩ := exists_norm_eq E
    (show 0 ≤ (2 * (d.card : ℝ) + 1) / (1 - L) by
      positivity)
  have hx' : ‖x‖ * (1 - L) = 2 * (d.card : ℝ) + 1 := by
    rw [hx, div_mul_cancel₀ _ hp.ne']
  have h1 := h x 0
  rw [sub_zero] at h1
  have h2 := norm_add_le
    ((x - gradSum d t x) - (0 - gradSum d t 0))
    (gradSum d t x - gradSum d t 0)
  have heq :
      (x - gradSum d t x) - (0 - gradSum d t 0)
        + (gradSum d t x - gradSum d t 0) = x := by
    abel
  rw [heq] at h2
  have h3 := norm_sub_le (gradSum d t x) (gradSum d t 0)
  linarith [hb d x, hb d 0]

example (T : ℕ) :
    NonexpansiveAdj T
      (fun _ : Fin 1 =>
        (0 : Multiset (GradRecord (EuclideanSpace ℝ (Fin 2)))))
      (fun _ : Fin 1 =>
        ({warnRec} :
          Multiset (GradRecord (EuclideanSpace ℝ (Fin 2))))) := by
  refine ⟨0, warnRec, Or.inl ?_, ?_, Or.inl ?_⟩
  · simp
  · intro i hi
    exact (hi (Subsingleton.elim _ _)).elim
  · intro t ht x y
    simp

end DPLean.MergedLocal
```

The independent calculations in this report do not depend on the coordinator accepting these additional Lean tests.