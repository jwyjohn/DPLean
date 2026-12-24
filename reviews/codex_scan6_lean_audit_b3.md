# codex review (lean audit b3: sampling), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names (`scan6_*.md`, `scan5_*.md`, `scan4_*.md`), the files in `scratch/` and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the documents, of `README.md` and of the Lean files at the time of the review; they differ from the line numbers in this repository.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Finding |
|---|---|---|
| C6, real ratios | OK | Both inequalities have the correct direction and parameter scaling. |
| C6, integer step counts | OK | The squared-signal equation gives exactly the intended inverse scaling of the noise variance. |
| C6, proof sketch | OK | The minimum principle, boundary conditions and covariance argument match Lean. |
| C6, prose | PROBLEM | Some passages omit positivity conditions or confuse real powers with actual training runs. C4 uses different scaling. |
| C7, optimisation theorem | OK | Lean proves existence, feasibility, budget saturation, optimality and uniqueness. |
| C7, budget normalisation | OK | The factor \(\alpha-1\) is correct. |
| C7, variance interpretation | PROBLEM | The interpretation needs a fixed clipping bound and division by the expected batch size. |
| C7, proof sketch | PROBLEM | The supporting-plane argument is described in the wrong logical order. The multiplier identification needs rescaling. |
| C7, limits | PROBLEM | The restriction concerning accountants that optimise over several orders is unnecessarily strong. |
| E4, moment comparison | OK | The distributions, intersection formula, inequality and strictness conditions agree with the intended theorem. |
| E4, proof sketch | PROBLEM | The explanation of the restriction \(2K\le M\) is incomplete. |
| C6 numerical examples | OK | All eight displayed numbers round correctly. |
| C7 counterexample | OK | Both divergences and both fixed quantities check out. |
| E4 numerical examples | OK | All four moments round correctly. |
| Section 7, novelty | PROBLEM | The three main novelty verdicts agree with the earlier reviews. Two descriptions of prior work need greater precision. |
| Section 8, open questions | PROBLEM | The lower bound on \(r\) is missing. The enumeration coverage is incomplete. |
| Section 9, file rows | OK | All three paths and all listed theorem names are correct. |
| Second document, Section 6 | PROBLEM | The count of four formalised results is correct. The heading and some scope descriptions need revision. |
| README, Section 3.6 and English summary | PROBLEM | The main results are correctly directed. Several assumptions and the C7 objective need to be explicit. |
| Module docstrings | PROBLEM | There are several overstatements concerning composition, strictness, supporting planes and the E4 proof. |
| Independent Lean checks | OK | All three source files and five additional scratch checks passed. |

## 1. Definitions and verification

I ran `lake env lean` separately on all three new files. Each command finished successfully without diagnostics.

I also checked five additional Lean statements importing the complete library in `scratch/night6/codex_lean_b3/AccountingChecks.lean`.

| Lines | Independently checked statement |
|---|---|
| 5–12 | The one-step moment gives the expected `RenyiLE` condition for the Gaussian mixture. |
| 14–24 | Substitution of \(a_i=1/\sigma_i\) into the integer C6 theorem gives the intended noise equation and step-count ordering. |
| 26–29 | `IsSchedule` implies that the sum of one-step Rényi divergences is at most \(B\). |
| 31–49 | Under E4's strict conditions, there exists a Rényi bound satisfied by circular sampling and violated by nested sampling. |
| 51–76 | One constant schedule with the same total rate and variance simultaneously improves or preserves the log-moment sum at every real order above one. |

I did not run `lake build` or repeat the full axiom audit. I used the supplied results for those checks.

All files I created are inside the permitted scratch directory.

### The one-step experiment

`DPLean/Allocation/OrderSharp.lean:20` defines

\[
\operatorname{stepRatio}(a,z)=e^{az-a^2/2}.
\]

`DPLean/Allocation/ScalarCurvature.lean:16` defines

\[
M_\alpha(a,q)
=\operatorname{stepMoment}(a,\alpha,q)
=\mathbb E_{Z\sim N(0,1)}
  \left(1-q+qe^{aZ-a^2/2}\right)^\alpha.
\]

This is the likelihood-ratio moment for

\[
P=(1-q)N(0,1)+qN(a,1),\qquad Q=N(0,1).
\]

The direction is \(P\Vert Q\), the removal direction.

`DPLean/Sampling/ConvexOrder.lean:412–417` identifies this expression with the two-point Gaussian mixture moment.

`DPLean/Sampling/ConvexOrderLimits.lean:107–123` connects the mixture moment to `RenyiLE`.

`DPLean/Renyi/Basic.lean:18–21` defines `RenyiLE` using absolute continuity and the inequality

\[
\int (dP/dQ)^\alpha\,dQ
\le e^{(\alpha-1)\varepsilon}.
\]

Thus the divergence for \(\alpha>1\) is

\[
D_\alpha(P\Vert Q)=\frac{\log M_\alpha(a,q)}{\alpha-1}.
\]

The definitions have the intended probabilistic meaning. The relevant integrability and positivity proofs also prevent spurious results from Lean's conventions for undefined integrals or logarithms.

## 2. C6

### 2.1 The real-ratio inequalities

**Verdict: OK.**

`DPLean/Sampling/FixedEpochsReal.lean:873–887` proves

\[
M_\alpha(a/\sqrt r,rq)\le M_\alpha(a,q)^r
\]

under \(r\ge1,\ q\ge0,\ rq\le1,\ \alpha\ge1\).

Lines 890–900 prove

\[
M_\alpha(a,q)^r\le M_\alpha(a/\sqrt r,rq)
\]

under \(0<r\le1,\ 0\le q\le1,\ \alpha\ge1\).

Both directions are correct.

For \(a=1/\sigma\), the transformed noise multiplier is \(\sqrt r\,\sigma\). Its variance is \(r\sigma^2\).

For \(r>1\), the transformed setting has the larger expected batch and fewer steps. Its total moment is at most that of the original setting.

For \(0<r<1\), the transformed setting has the smaller expected batch and more steps. Its total moment is at least that of the original setting.

The Lean statements allow arbitrary real signals. Symmetry in the signal is established in `ScalarCurvature.lean:269–280`.

Equality occurs at \(\alpha=1\), \(q=0\), \(a=0\), or \(r=1\). The general theorem is substantive.

### 2.2 Two integer step counts

**Verdict: OK.**

`FixedEpochsReal.lean:905–925` requires

\[
\begin{aligned}
&T_1,T_2\in\mathbb N,\quad T_2>0,\\
&0<q_1\le q_2\le1,\\
&T_1q_1=T_2q_2,\\
&a_2^2T_1=a_1^2T_2.
\end{aligned}
\]

It concludes

\[
M_\alpha(a_2,q_2)^{T_2}
\le M_\alpha(a_1,q_1)^{T_1}.
\]

The first three conditions imply

\[
T_1\ge T_2>0,\qquad
r=\frac{T_1}{T_2}=\frac{q_2}{q_1}\ge1.
\]

Substituting \(a_i=1/\sigma_i\) into the remaining hypothesis gives

\[
\frac{T_1}{\sigma_2^2}
=\frac{T_2}{\sigma_1^2}
\iff
T_1\sigma_1^2=T_2\sigma_2^2.
\]

This is exactly inverse proportionality between noise variance and step count.

For example, \(T_1=3,\ T_2=2,\ q_1=0.2,\ q_2=0.3\) gives equal expected participation counts. The second noise variance must be \(1.5\) times the first.

The comparison is correct for independent repetitions of the stated experiment. The theorem itself establishes an inequality between powers of scalar moments. It contains no training mechanism or adaptive composition theorem.

### 2.3 Proof sketch

**Verdict: OK.**

`docs/提取风险与凸序定理.md:318` accurately describes the mathematical argument.

The correspondence is as follows.

| Proof component | `FixedEpochsReal.lean` |
|---|---|
| Gaussian integration by parts | 35–69 |
| Integrability and continuity | 71–168 |
| Derivatives with respect to rate and signal | 175–215, 279–345 |
| Covariance inequality | 402–446 |
| Definition of \(H\) | 474–480 |
| Differential identity | 598–618 |
| Sign argument at a minimum | 647–691 |
| Boundary values | 693–718 |
| Minimum principle | 720–781 |
| Derivative along the ratio path | 823–866 |

Lean works directly in \(a\), with \(s=a^2\). The prose uses \(s\).

Writing \(F=\log M\), the derivative is indeed

\[
\frac{d}{dr}\frac{F(rq,s/r)}r
=-\frac{H(rq,s/r)}{r^2},
\qquad H=F+sF_s-qF_q.
\]

The minimum principle uses a small positive linear perturbation in the signal. It handles a minimum at the upper signal boundary using a one-sided derivative argument.

The source-term explanation is fair. The actual lemma `numA_nonneg` also uses the nonnegative second derivative at a minimum.

### 2.4 Prose problems

**`docs/提取风险与凸序定理.md:33,311–316`**

The integer statement omits \(q_1>0\) and positive step counts. The phrase “any rational number” needs the restriction \(r\ge1\).

The quantities raised to the powers \(T_i\) are one-step moments. Calling them the moments of two training runs before exponentiation is ambiguous.

Proposed replacement:

> For positive integer step counts \(T_1,T_2\), positive noise multipliers and \(0<q_1\le q_2\le1\), suppose \(T_1q_1=T_2q_2\) and \(T_1\sigma_1^2=T_2\sigma_2^2\). Then \(M_2^{T_2}\le M_1^{T_1}\), where \(M_i\) is the one-step removal moment. The ratio \(T_1/T_2\) can be any rational number at least one that satisfies the rate constraints.

**Lines 320–327**

The values are correct. The table labels would be clearer with explicit one-step formulas.

Proposed replacement:

> The left column gives \(M_\alpha(a/\sqrt r,rq)-1\). The right column gives \(M_\alpha(a,q)^r-1\).

**Line 329**

C4 concerns one step with fixed \(\sigma/q\). C6 changes the number of steps and fixes \(\sigma^2/q\).

The reference to C4 does not establish reversal of the exact privacy comparison under C6's assumptions.

There is a direct counterexample.

Take

\[
(T_1,q_1,\sigma_1)=(2,1/2,0.1),
\qquad
(T_2,q_2,\sigma_2)=(1,1,\sqrt2/10).
\]

Both runs satisfy \(T_iq_i=1\) and \(T_i\sigma_i^2=0.02\).

At \(\varepsilon=0\), the first run has total variation at most \(3/4\). With probability \(1/4\), the record participates in neither step.

The second run has total variation

\[
2\Phi(5/\sqrt2)-1
=0.999593047982555\ldots.
\]

Thus the larger batch can have a smaller order-two moment and a larger exact \(\delta\) at zero epsilon under C6's own scaling.

Proposed replacement:

> C6 compares removal moments at a fixed order. At order one both moments equal one. It gives no ordering of the exact privacy curves. For example, at \(\varepsilon=0\), the settings \((2,1/2,0.1)\) and \((1,1,\sqrt2/10)\), written as \((T,q,\sigma)\), have respectively \(\delta\le0.75\) and \(\delta\approx0.999593\).

**Line 561**

The statement \(r<1\) includes zero and negative ratios.

Proposed replacement:

> C6 proves the comparison for every real \(r\ge1\) satisfying \(rq\le1\), and the reverse comparison for \(0<r\le1\) with \(q\le1\). The KL forms of C5 and C6 have no Lean proof.

## 3. C7

### 3.1 The optimisation problem

**Verdict: OK.**

`DPLean/Sampling/JointSchedule.lean:598–612` defines

\[
F_\alpha(q,\sigma)=\log M_\alpha(1/\sigma,q)
\]

and the feasible set

\[
0<q_t\le1,\quad \sigma_t>0,\quad
\sum_tq_t=E,\quad
\sum_t F_\alpha(q_t,\sigma_t)\le(\alpha-1)B.
\]

The objective is precisely

\[
V=\sum_t\frac{\sigma_t^2}{q_t^2}.
\]

`constant_schedule_optimal`, lines 755–776, requires

\[
\alpha>1,\quad T>0,\quad 0<E\le T,\quad B>0.
\]

It produces a positive \(\sigma_0\) satisfying all of the following.

1. \(q_0=E/T\).
2. \(TF_\alpha(q_0,\sigma_0)=(\alpha-1)B\).
3. The constant schedule satisfies `IsSchedule`.
4. Its variance is at most that of every feasible schedule.
5. Equality implies equality of both schedule functions with the constant functions.

This proves genuine uniqueness.

The feasible set is nonempty by construction. `exists_noise_eq`, lines 726–750, proves that every positive target log-moment is attained. Its proof uses continuity, a lower bound growing quadratically in the signal and the intermediate value theorem.

`constant_schedule_le`, lines 642–663, and `constant_schedule_logMoment_le`, lines 667–677, have the correct inequality directions.

The order-two closed form and its consequence at lines 781–809 are also correct.

### 3.2 Budget normalisation

**Verdict: OK.**

For every fixed \(\alpha>1\),

\[
\sum_tD_{\alpha,t}
=\frac{\sum_tF_\alpha(q_t,\sigma_t)}{\alpha-1}.
\]

Consequently,

\[
\sum_tD_{\alpha,t}\le B
\iff
\sum_tF_\alpha(q_t,\sigma_t)\le(\alpha-1)B.
\]

The factor in `IsSchedule.budget` is exact.

The theorem also implies optimality when the total accountant expenditure is constrained to equal \(B\). Its stated feasible set permits unused budget, which is stronger.

`IsSchedule` itself contains no condition \(\alpha>1\). The optimisation theorem supplies that condition.

### 3.3 Physical interpretation of the variance

**Verdict: PROBLEM in the qualifications.**

`docs/提取风险与凸序定理.md:345`, `README.md:207` and `JointSchedule.lean:6–9,611` use a valid interpretation under the usual expected-batch normalisation.

Let \(N\) be the fixed dataset size and \(C\) the fixed clipping bound. Add Gaussian noise with covariance \(C^2\sigma_t^2 I\) to the clipped gradient sum. Divide by \(Nq_t\).

The added noise in one coordinate then has variance

\[
\frac{C^2\sigma_t^2}{N^2q_t^2}.
\]

The sum of these variances is

\[
\left(\frac CN\right)^2V.
\]

The constant is independent of the schedule.

There are four relevant qualifications.

* Poisson sampling fixes the expected amount of data processed. The realised amount is random.
* Division by the realised batch size changes the variance expression.
* Changing clipping bounds or weighting steps by different learning rates changes the objective.
* The objective excludes sampling variance, clipping bias and propagation of noise through later optimisation steps.

Proposed replacement:

> Fix the dataset size \(N\) and clipping bound \(C\). Divide each noisy gradient sum by the expected batch size \(Nq_t\). Then \(NE\) is the expected total number of sampled records, and the sum of the per-coordinate Gaussian noise variances is \((C/N)^2\sum_t\sigma_t^2/q_t^2\).

### 3.4 Proof sketch and supporting planes

**Verdict: PROBLEM.**

`docs/提取风险与凸序定理.md:355` says that strict convexity gives a supporting plane at every point.

This implication needs qualifications at the boundary \(q=1\). Strict convexity alone does not guarantee a finite supporting slope there.

For example,

\[
f(q,v)=-\sqrt{1-q}+v^2
\]

is strictly convex on \(0<q\le1,\ v>0\). Its left derivative in \(q\) is unbounded at \(q=1\).

Lean proves the stronger property directly.

| Proof component | `JointSchedule.lean` |
|---|---|
| Calculus inequality and segment derivatives | 42–197 |
| Supporting plane and first-contact argument | 199–286 |
| Log-convexity of the shifted Gaussian expectation | 400–426 |
| Supporting line on the real line | 439–452 |
| Hölder dual bound | 476–503 |
| Strict supporting plane | 509–555 |
| Strict convexity deduced from supporting planes | 559–594 |
| Summation and uniqueness | 647–663 |

The supporting inequality has the form

\[
F(q,v)\ge F(q_0,v_0)
+k(q-q_0)-\ell(v-v_0),
\qquad \ell>0,
\]

with strict inequality away from the contact point.

Summing cancels the rate term. The negative slope in \(v\) gives the required direction for the variance comparison.

The statement identifying the slopes with the Lagrange multipliers also needs qualification.

For the variance-minimisation problem, write

\[
\mathcal L
=\sum_tv_t
+\lambda\left(\sum_tF_t-(\alpha-1)B\right)
+\mu\left(\sum_tq_t-E\right).
\]

The corresponding multipliers are

\[
\lambda=\frac1\ell,\qquad
\mu=-\frac{k}{\ell}.
\]

Proposed replacement:

> Hölder's inequality, a supporting line for a shifted Gaussian expectation and a first-contact argument give a strict supporting plane at every \((q,v)\), including \(q=1\). Its slope in \(v\) is negative. These planes imply strict convexity. Summing their inequalities proves optimality and uniqueness.

The statement that the proof avoids differentiating Gaussian integrals is accurate.

### 3.5 Limits and multiple orders

**Verdict: PROBLEM in the description of multiple orders.**

`docs/提取风险与凸序定理.md:358–360` correctly distinguishes the variance objective from training accuracy. It also correctly identifies the missing mechanism-level composition result.

Line 359 understates the consequence for accountants that optimise over orders.

For any schedule, define

\[
\bar q=\frac1T\sum_tq_t,\qquad
\bar v=\frac1T\sum_t\frac{\sigma_t^2}{q_t^2},
\qquad
\bar\sigma=\bar q\sqrt{\bar v}.
\]

These three quantities are independent of \(\alpha\).

`constant_schedule_logMoment_le` gives

\[
\forall\alpha>1,\quad
T F_\alpha(\bar q,\bar\sigma)
\le\sum_tF_\alpha(q_t,\sigma_t).
\]

I checked this precise quantifier order in Lean at `AccountingChecks.lean:51–76`.

Therefore an accountant that applies an orderwise monotone conversion and takes the best resulting bound across orders also preserves the comparison at equal variance.

This does not establish an ordering of exact privacy curves. It also leaves separate questions about attainment and uniqueness for arbitrary multi-order optimisation procedures.

Proposed replacement:

> C7 states the budget-constrained optimisation problem at one fixed order. At equal total rate and variance, the same constant schedule has no larger log-moment sum at every order above one. This comparison also passes through monotone orderwise conversions followed by taking the best bound. Exact privacy curves and mechanism-level composition are outside the formalised result.

### 3.6 The alternative objective

**Verdict: OK.**

`docs/提取风险与凸序定理.md:361` correctly distinguishes fixing

\[
\sum_t q_t^2/\sigma_t^2
\]

from fixing the variance objective.

The counterexample is valid. The numerical verification appears in Section 5 below.

## 4. E4

### 4.1 Sampling distributions

**Verdict: OK.**

`DPLean/Correlated/SamplerOrder.lean:217–218` defines `circFam` using both conditions

\[
j-i\ge b,\qquad j-i+b\le T
\]

for every selected pair \(i<j\).

Together they impose circular distance at least \(b\), including wraparound.

Lines 225–226 define `nestedFam` by requiring all selected indices to have the same residue modulo \(b\).

When \(T=bM\) and \(K\ge1\), every eligible nested set belongs to exactly one residue class. Each residue class contains \(\binom MK\) eligible sets. Uniform sampling from the family therefore agrees with the two-stage description.

Lines 29–37 define `samplerMix` and `samplerRatio`. The mechanism with the record is a uniform mixture of Gaussian product measures. The comparison measure is the standard Gaussian product measure.

An empty family would give a zero measure. This creates no vacuity in E4.

`DPLean/Correlated/CircularNested.lean:577–581,595–600` proves positivity of both family cardinalities. The new file invokes those results at lines 607–608 and 633–634.

### 4.2 The third moment and the Rényi comparison

**Verdict: OK.**

`DPLean/Correlated/CircularNestedThree.lean:41–47` defines the two moments with the correct normalisation \(|F|^3\).

For three independent uniform draws, write \(u_i=C\mathbf1_{S_i}\). Then `gramMomentThree` equals

\[
\mathbb E\exp\left[
a^2\left(
\langle u_1,u_2\rangle+
\langle u_1,u_3\rangle+
\langle u_2,u_3\rangle
\right)\right].
\]

For \(C=I\) and \(t=e^{a^2}\), this becomes

\[
\mathbb E\,t^{
|S_1\cap S_2|+
|S_1\cap S_3|+
|S_2\cap S_3|}.
\]

An element present in all three draws contributes three to the exponent. This is correct.

The file establishes the complete connection.

| Lines | Result |
|---|---|
| 85–98 | Integral of the cubed likelihood ratio equals `gramMomentThree`. |
| 101–111 | The Radon–Nikodym formulation gives the same moment. |
| 114–121 | `RenyiLE 3 ε` is equivalent to the moment bound \(M_3\le e^{2\varepsilon}\). |
| 124–134 | The identity matrix gives `tripleMoment`. |
| 601–622 | Circular moment is at most nested moment for \(t\ge1\). |
| 625–655 | Strict inequality holds for \(b\ge2,\ K\ge2,\ t>1\). |
| 658–662 | Every nested order-three Rényi bound transfers to circular sampling. |

The direction is correct throughout.

For finite \(\sigma>0\), \(a=1/\sigma\) gives \(t>1\). The strict comparison therefore has exactly the stated noise range.

The assumption \(2K\le M\), together with \(K\ge1\), already implies \(K<M\). No additional strictness hypothesis is missing.

### 4.3 Proof sketch

**Verdict: PROBLEM in the explanation of one step.**

`docs/提取风险与凸序定理.md:491–493` accurately describes the moment identity and theorem.

Line 497 gives too little information about the role of \(2K\le M\).

Writing \(s=t-1\) and \(p(J)=\Pr(J\subseteq S)\), lines 175–198 establish

\[
M_3(1+s)=
\sum_{A,B,C}
s^{|A|+|B|+|C|}
p(A\cup B)p(A\cup C)p(B\cup C).
\]

The proof separates terms with an empty edge set from terms with three nonempty edge sets.

For the latter, it bounds the first inclusion probability. It then expands the bound over \(L\subseteq A\cap B\). The expansion produces nonnegative multiples of squared inclusion probabilities.

Lines 518–562 contain the relevant counting identity.

For \(|A|=i,\ |B|=j,\ |L|=\ell\), the count requires \(i+j-\ell\) specified present points and \(\ell\) specified absent points.

It therefore requires \(i+j\) distinct designated positions in an \(M\)-element population.

The condition

\[
i+j\le2K\le M
\]

makes that construction valid.

Counts are always nonnegative. The difficulty outside the range is establishing the decomposition into valid counts.

Proposed replacement:

> Expand the third moment over subsets of the three pairwise intersections. The nonempty terms require a counting identity with \(|A|+|B|\) distinct designated positions. The condition \(2K\le M\) guarantees enough positions and yields nonnegative coefficients. The general case \(2K>M\) remains open.

### 4.4 Limits

The following restrictions are genuine.

* The comparison concerns the removal direction.
* The participation set is hidden.
* The contributions have equal magnitude and a common direction.
* The two sampling laws are uniform on the specified families.
* The strategy matrix is the identity.
* The Gaussian coordinates are independent with the stated common noise scale.
* The theorem compares order three.
* The proof requires \(1\le K\) and \(2K\le M\).

The general order-three comparison for \(2K>M\) remains open according to the material reviewed. The general order-four comparison also remains open.

The boundary cases \(b=1\), \(K=1\) or \(K=M\) have identical sampling laws whenever applicable. Statements about the open dense regime concern the general nontrivial case.

The exact privacy-curve comparison remains open.

## 5. Independent numerical verification

I used multiprecision Gaussian quadrature at 34 and 58 decimal digits. The two evaluations agreed to more than 30 decimal places for the tested C6 values.

I also checked the order-two values against the closed form.

The E4 computation constructed both families independently and enumerated every ordered triple.

The calculations are in `scratch/night6/codex_lean_b3/verify_moments.py:6–66`.

### 5.1 C6

`docs/提取风险与凸序定理.md:320–327`

I evaluated

\[
L=M_\alpha(a/\sqrt r,rq)-1,\qquad
R=M_\alpha(a,q)^r-1.
\]

| \(a\) | \(q\) | \(\alpha\) | \(r\) | Recomputed \(L\) | Recomputed \(R\) | Verdict |
|---:|---:|---:|---:|---:|---:|---|
| 0.3 | 0.1 | 2 | 1.5 | 0.001391322297 | 0.001412946783 | OK |
| 1 | 0.1 | 2 | 2.5 | 0.030739043603 | 0.043512220036 | OK |
| 1 | 0.3 | 1.5 | 3.1416 | 0.112887129993 | 0.158318989747 | OK |
| 2 | 0.3 | 2 | 1.5 | 2.711863009268 | 13.054436114031 | OK |

The third row uses exactly \(r=3.1416\).

I also checked the reverse direction at \(a=1,q=1,\alpha=2,r=0.5\). It gives \(L=1.597264024733\) and \(R=0.648721270700\), as required.

### 5.2 C7 counterexample

`docs/提取风险与凸序定理.md:361`

`reviews/codex_scan4_optim_check.md:735–749`

Set \(u_t=q_t^2/\sigma_t^2\). The divergence is

\[
D_2(q,u)=\log\left(1+q^2(e^{u/q^2}-1)\right).
\]

| Schedule | Rates | Values of \(u_t\) | Total divergence | Variance objective |
|---|---|---|---:|---:|
| Constant | 0.5, 0.5 | 0.01, 0.01 | 0.0203019947991482 | 200 |
| Variable | 0.4, 0.6 | 0.006, 0.014 | 0.0202701514630367 | 238.0952380952 |

Both have \(\sum q_t=1\) and \(\sum u_t=0.02\).

The variable schedule has the smaller divergence. It also has the larger variance objective. There is no conflict with C7.

The displayed values `0.0203020` and `0.0202702` are correct.

### 5.3 E4

`docs/提取风险与凸序定理.md:495`

Here \(\sigma=1\), so \(t=e\).

| \((b,M,K)\) | Circular sets | Nested sets | Circular moment | Nested moment | Verdict |
|---|---:|---:|---:|---:|---|
| (2,4,2) | 20 | 12 | 9.210120730311 | 11.644764112429 | OK |
| (3,4,2) | 42 | 18 | 4.891556438176 | 6.467794239566 | OK |

For the first example, the exact expressions obtained by enumeration are

\[
M_{\rm circ}
=\frac{984+3648e+2292e^2+576e^3+480e^4+20e^6}{8000},
\]

\[
M_{\rm nest}
=\frac{216+864e+396e^2+96e^3+144e^4+12e^6}{1728}.
\]

All four displayed values are correctly rounded.

## 6. Novelty and literature search

I searched the general web and scientific literature on 24 December 2026. I included recent publications, fixed-epoch scaling, real-order Gaussian moments, joint batch and noise schedules, circular minimum separation, nested allocation, cyclic participation and balls-in-bins sampling.

**I found no external source stating any of the three complete theorems.**

This search supports the limited wording “we did not find an earlier statement.” It cannot establish priority.

### 6.1 C6

`reviews/codex_scan4_optim_check.md:3,1148–1188` classifies R as **NOT FOUND** for real ratios.

The closest fixed-epoch source remains [On Optimal Hyperparameters for Differentially Private Deep Transfer Learning, Section 6](https://arxiv.org/html/2510.20616v2). It calculates cumulative noise \(\sigma\sqrt T\) numerically with a PRV accountant. It studies how that quantity changes with batch size.

The earlier [Subsampling is not Magic](https://proceedings.mlr.press/v235/raisa24a.html) studies effective noise under different step-count assumptions.

I found no statement of the exact real-ratio monotonicity

\[
F(rq,s/r)\le rF(q,s)
\]

for every admissible real ratio and real order above one.

`docs/提取风险与凸序定理.md:539` gives the correct novelty verdict.

The wording “same as C5” could obscure the distinction between the integer proof and the real-ratio result.

Proposed replacement:

> We found no earlier statement of the real-ratio inequality. Earlier work studies square-root noise scaling and numerical comparisons at fixed epochs. C5 proves the positive-integer case.

### 6.2 C7

`reviews/codex_scan4_optim_check.md:6–8,1306–1362` distinguishes three claims.

| Claim | Earlier verdict | Current audit |
|---|---|---|
| S1, fixed sampling rate | Follows easily from prior work | Consistent |
| S2, joint optimisation at order two | NOT FOUND | Consistent |
| S3, joint optimisation at every real order above one | NOT FOUND | Consistent |

The [Rényi variational formula, Theorem 3.1](https://arxiv.org/pdf/2007.03814) supplies a starting point for the fixed-rate result.

[Dynamic Privacy Budget Allocation Improves Data Efficiency of Differentially Private Gradient Descent](https://arxiv.org/pdf/2101.07413) gives an explicit weighted Gaussian noise-allocation result. In the currently accessible version, the relevant result is **Lemma 4.3**, equation (10).

[When to spend privacy: optimal allocation in private learning](https://arxiv.org/pdf/2610.39954) studies allocation under a zCDP budget with a terminal tracking objective.

I found no exact statement of C7's joint optimisation problem or its strict convexity result.

`docs/提取风险与凸序定理.md:540` describes the fixed-rate statement as known. The earlier review at line 1344 makes a more precise distinction. It gives a short derivation and reports that it did not locate the exact subsampled optimisation statement.

Proposed replacement:

> At a fixed sampling rate, constant-noise optimality follows readily from existing results. We found no earlier statement of the joint optimisation theorem at order two or at general real orders above one.

The wording at line 362 concerning several known models is defensible.

### 6.3 E4

`reviews/codex_scan4_cross_check.md:755–897,1493–1543` classifies X3a as **NOT FOUND**.

[Better Batches, Better Privacy, Appendix B](https://arxiv.org/html/2610.12712v2) gives the nested sampler and the circular modification of minimum separation. Theorem 8 gives the circular counting formula. Appendix B.1 discusses empirical comparisons and the difficulty of establishing general dominance.

[Privacy Amplification Without Independence, Lemma 3.1](https://arxiv.org/html/2609.01944v1) gives the integer-order moment identity. Its negative-dependence comparison has a different reference sampler.

I found no complete circular-versus-nested order-three theorem.

`docs/提取风险与凸序定理.md:545` cites Section 7 of the earlier review. Section 7 contains the correctness proof. Section 17 contains the prior-art analysis.

Proposed replacement:

> We found no earlier statement of this order-three comparison. The sampling laws and integer moment formula are known. See Sections 7 and 17 of `reviews/codex_scan4_cross_check.md` for the proof and prior-art review.

## 7. Remaining documentation findings

### 7.1 `docs/提取风险与凸序定理.md`

**Section 0, lines 33–34 and 40**

The E4 row is accurate in the context of E2.

The C6 row needs to separate real powers from integer runs. The C7 row should identify the budget as an upper bound on the sum of one-step removal divergences.

Proposed C6 replacement:

> C6 extends the one-step moment comparison to every admissible real ratio \(r\ge1\). The inequality reverses for \(0<r\le1\). It also gives the comparison for two compatible positive integer step counts.

Proposed C7 replacement:

> At a fixed real order \(\alpha>1\), fix the positive number of steps and the sum of the sampling rates. Bound the sum of one-step removal divergences by \(B>0\). The constant schedule uniquely minimises \(\sum_t\sigma_t^2/q_t^2\).

**Section 8, line 564**

The stated enumeration range \(b\le5,\ M\le7\) omits additional dense examples.

`reviews/codex_scan4_cross_check.md:1023–1042` records exact checks for \((2,16,15)\) and \((2,26,25)\).

Lines 1063–1077 record 34 order-three cases and 18 order-four cases in the main enumeration.

The general open-problem description remains correct.

Proposed replacement:

> E4 proves the order-three comparison for \(2K\le M\). The general order-three comparison for \(2K>M\), the general order-four comparison and the full privacy-curve comparison remain open. Finite checks include the small-parameter enumeration and the dense order-three cases \((2,16,15)\) and \((2,26,25)\).

**Section 9, lines 582–583 and 589**

All listed theorem names match their files. `DPLean.lean:214–216` imports all three modules.

The surrounding verification statement at line 600 still gives 7398 theorems. The supplied current audit and `README.md:530–533` give 8798.

Proposed replacement:

> The current axiom audit checks 8798 theorems and finds only `propext`, `Classical.choice` and `Quot.sound`.

### 7.2 `docs/离散高斯、解码、抽样率与审计.md`

**Lines 689–691**

The heading says these results have not been put into Lean. The following paragraph correctly identifies four formalised results, including G6.

Proposed heading:

> Paper results and their Lean verification status

Proposed introductory sentence:

> Four results in this table received Lean proofs on 24 December 2026. They are the single-release vector bound, the real-ratio fixed-epochs comparison, the joint schedule theorem and the order-three circular sampling comparison. The remaining claims have the verification status indicated in their respective rows.

**Line 697**

The formula is correct. The training interpretation needs the independent-repetition or accountant qualification.

Proposed replacement:

> For Poisson sampling with Gaussian noise, at a fixed removal order \(\alpha>1\), \(F(rq,s/r)\le rF(q,s)\) whenever \(r\ge1\), \(q\ge0\), \(rq\le1\) and \(s=1/\sigma^2\). For compatible positive integer step counts, multiplying the rate and noise variance by \(r\) and dividing the step count by \(r\) cannot increase the sum of one-step divergences.

**Line 698**

The mathematical result and the attribution of the general-order proof agree with the earlier review. The budget description needs the same precision as Section 4.5.

Proposed replacement:

> With positive sampling rates at most one, positive noise multipliers, fixed \(T\), fixed \(\sum_tq_t=E\) and \(\sum_tF_\alpha(q_t,\sigma_t)\le(\alpha-1)B\), the constant schedule uniquely minimises \(\sum_t\sigma_t^2/q_t^2\) for every fixed real \(\alpha>1\).

**Line 700**

The conditions and direction are correct. The reference identifies the location through E2. E4 now has its own name.

Proposed replacement:

> For \(T=bM\), \(b\ge1\), \(1\le K\), \(2K\le M\), aligned unit contributions and independent Gaussian noise of common scale \(\sigma>0\), the circular sampler has at most the nested sampler's removal moment of order three. See Theorem E4 in Section 6.3 of `docs/提取风险与凸序定理.md`.

### 7.3 `README.md`

**Line 201, Section 3.6, convex-order item 2**

The integer result and the nonintegral compatible step-count result are correct. The extension to every real ratio needs the real-power qualification.

Proposed replacement:

> At fixed expected epochs, multiply the sampling rate by \(r\ge1\) and the noise multiplier by \(\sqrt r\). The new one-step removal moment is at most the original moment raised to the real power \(r\). For compatible positive integer step counts, the setting with the larger batch has no larger total moment under independent repetition.

**Line 207, joint schedule paragraph**

The objective, uniqueness and order range are correct. The paragraph needs the budget and expected-batch qualifications.

Proposed replacement:

> For a fixed order \(\alpha>1\), fix the step count and the sum of the sampling rates. Bound the sum of one-step removal divergences by a positive budget. The constant schedule uniquely minimises \(\sum_t\sigma_t^2/q_t^2\). With a fixed clipping bound and division by the expected batch size, this quantity is proportional to the sum of the per-coordinate Gaussian noise variances.

**Line 212, correlated-noise item 2**

The comparison is correct. The short description omits the aligned-input assumption and removal direction.

Proposed replacement:

> For hidden participation sets, aligned unit inputs and independent Gaussian noise, circular minimum separation has no larger removal moment than nested sampling at order two. The order-three comparison also holds when \(1\le K\) and \(2K\le M\).

**Line 5, English summary**

The three additions describe genuine results. The phrase “optimality of the constant schedule” is too broad without an objective.

The file count of 216 and the count of 4618 named theorems and lemmas agree with the source declarations. The distinct axiom-audit count of 8798 is explained at line 533.

Proposed replacement for the three additions:

> The fixed-epochs removal-moment comparison holds for every admissible real batch ratio \(r\ge1\), with a corresponding result for integer step counts. For every fixed real order \(\alpha>1\), jointly constant sampling rates and noise multipliers uniquely minimise \(\sum_t\sigma_t^2/q_t^2\) under fixed step count, fixed total sampling rate and a bound on the sum of one-step removal divergences. For aligned unit contributions and independent Gaussian noise, the circular participation sampler has no larger order-three removal moment than the nested sampler when \(1\le K\) and \(2K\le M\).

## 8. Module docstrings

### 8.1 `DPLean/Sampling/FixedEpochsReal.lean`

**Lines 6–19**

The introductory training interpretation omits the composition qualification. The paragraph about the third theorem should explicitly distinguish the accountant from the training mechanism.

Proposed replacement:

> The first two theorems compare one-step removal moments using real powers. The third compares powers with positive integer step counts and equal expected participation counts. These powers are the total moments for independent repetitions of the Gaussian mixture experiment. The file does not formalise adaptive training composition.

**Lines 902–904**

“The smaller total Rényi moment” suggests a strict inequality. The theorem concludes a weak inequality.

Proposed replacement:

> The setting with the larger sampling rate has a total Rényi moment at most as large as that of the other setting.

The proof description at lines 23–28 is accurate.

### 8.2 `DPLean/Sampling/JointSchedule.lean`

**Lines 6–14 and 602–603**

“The total Rényi divergence ... is at most \(B\)” can be read as a formal mechanism-level guarantee. `IsSchedule` constrains a sum of one-step log-moments.

Proposed replacement:

> Fix \(T\ge1\), \(0<E\le T\), \(B>0\) and a real order \(\alpha>1\). The rates sum to \(E\), and the sum of one-step removal log-moments is at most \((\alpha-1)B\). The optimisation compares schedules under this accountant constraint.

**Lines 8–9 and 611**

Proposed replacement:

> With fixed dataset size and clipping bound, and division by each expected batch size, the objective is proportional to the sum of the per-coordinate Gaussian noise variances in the averaged gradients.

**Lines 19 and 507–508**

The slopes require the multiplier rescaling described in Section 3.4 of this report.

Proposed replacement:

> The supporting plane has slopes \(k\) and \(-\ell\), with \(\ell>0\). For variance minimisation under the log-moment budget and rate-sum constraint, the corresponding multipliers are \(1/\ell\) and \(-k/\ell\).

**Line 618**

The expression is affine in \((q,\sigma^2/q^2)\). Calling it a tangent plane in \((q,\sigma)\) is inaccurate.

Proposed replacement:

> The supporting-plane inequality in \((q,v)\), written using \(v=\sigma^2/q^2\).

**Lines 27–30**

The alternate signal-to-noise objective has a valid numerical counterexample. The module does not prove that counterexample.

Proposed replacement:

> A separate order-two numerical counterexample shows that fixing the sum of squared signal-to-noise ratios can make a variable schedule preferable for minimising total divergence.

The remaining proof and limitation descriptions are fair.

### 8.3 `DPLean/Correlated/CircularNestedThree.lean`

**Lines 6–13**

The description needs \(b\ge1\). The probabilistic interpretation of a general family \(F\) requires nonemptiness.

Proposed replacement:

> Let \(b\ge1\), \(T=bM\), \(1\le K\) and \(2K\le M\). For a nonempty family \(F\), the sampler draws uniformly from \(F\). The third moment formula holds for every real strategy matrix \(C\). The circular-versus-nested comparison uses \(C=I\).

**Lines 18–20**

The statement that the inclusion bound is used for \(A\cup B\) only omits a later application.

Lines 445–448 apply the bound to \(A\cup B\). Lines 449–455 regroup the expression and apply the bound again to \(p(C\cup L)^2\).

Proposed replacement:

> When all three edge sets are nonempty, first bound the inclusion probability of \(A\cup B\). Expand that bound over \(L\subseteq A\cap B\) using nonnegative coefficients. Regroup the terms into weighted squares of inclusion probabilities and apply the inclusion bound again.

**Lines 22–26**

The stated restriction of the comparison to order three, identity strategy and \(2K\le M\) is accurate. The attribution of the sampling laws and integer moment identity is supported by the cited literature.