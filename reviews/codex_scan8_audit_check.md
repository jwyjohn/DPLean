# codex review (one-run audit and label privacy check), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names (`scan8_*.md` and earlier notes), the files in `scratch/` and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan8.md`; its claim names differ from the theorem names of the final document `docs/曲线审计、解码、多步抽样、整数噪声与标签隐私.md`. Claims that are not in the final document were not used. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Claim | Correctness verdict | Prior-art verdict | Closest source with date | Collision risk |
|---|---|---|---|---|
| Q1. Universal power ceiling for one run and \(R\) runs | **FULLY PROVED** | PARTLY KNOWN | [2305.08846, Algorithm 4, 15 May 2023](https://arxiv.org/html/2305.08846v1) | Medium |
| Q1. Asymptotic sharpness for independent ideal Gaussian canaries | **FULLY PROVED** | NOT FOUND | [2503.07199, March 2025](https://arxiv.org/html/2503.07199v4) | Medium |
| Q2. Infimum of the exact single-budget bounds | **FULLY PROVED** | FOLLOWS EASILY | [2410.22235, 29 October 2024](https://arxiv.org/html/2410.22235v1), together with `oneRun_audit_upper` | High |
| Q2. Claimed limit for every continuous privacy profile | **FALSE** | NOT FOUND | [2410.22235, 29 October 2024](https://arxiv.org/html/2410.22235v1) | Low |
| Q2. Limit with a positive profile at the critical likelihood ratio | **FULLY PROVED** | NOT FOUND | [2503.07199, March 2025](https://arxiv.org/html/2503.07199v4) | Low |
| Q3. Theorem 9 with every subset is sufficient for the optimal tail | **FULLY PROVED** | PARTLY KNOWN | [2410.22235, Theorem 9, 29 October 2024](https://arxiv.org/html/2410.22235v1) | Low to medium |
| Q4. Failure of the unconditional independent-channel comparison | **FULLY PROVED** | KNOWN | [2509.08704v2, Appendix C-C, 18 September 2026](https://arxiv.org/html/2509.08704v2) | High |
| Q4. Bounded privacy loss counterexample with pure DP | **FULLY PROVED** | NOT FOUND | [2509.08704v2, 18 September 2026](https://arxiv.org/html/2509.08704v2) | High |
| Q4. Sufficiency of v2 Assumption 1 for score-dependent filtering | **FALSE** under Definition 7 | NOT FOUND | [2509.08704v2, equations (33) and (35), 18 September 2026](https://arxiv.org/html/2509.08704v2) | Medium |
| Q5. Exact user-level mean for arbitrary \(k\) | **PROVED UP TO A NAMED GAP** | NOT FOUND | [2606.09161v2, 15 October 2026](https://arxiv.org/html/2606.09161v2) | Low |
| Q5. Exact user-level mean for \(1\leq k\leq20\), every budget and every \(\delta\) | **FULLY PROVED**, computer-assisted | NOT FOUND | [2606.09161v2, 15 October 2026](https://arxiv.org/html/2606.09161v2) | Low |
| Q6. No fixed \(2U+C\) threshold for the all-correct product at \(k=3\) | **FULLY PROVED** | NOT FOUND | The existing two-user theorem and the earlier audit report, December 2026 | Low |
| L1. Failure of the printed pure label-DP bound in Theorem 3 | **FULLY PROVED** | NOT FOUND | [2505.18407v2, 15 October 2025](https://arxiv.org/html/2505.18407v2) | Medium |
| L1. Repaired pure bound, with bounded estimates | **FULLY PROVED** | FOLLOWS EASILY | [2505.18407v2, Appendix D, 15 October 2025](https://arxiv.org/html/2505.18407v2) | Medium to high |
| L1. Failure of the approximate bandit bound in Theorem 1 | **FULLY PROVED**, both versions with the appropriate examples | NOT FOUND | [2505.18407v1, 23 May 2025](https://arxiv.org/html/2505.18407v1), [v2, 15 October 2025](https://arxiv.org/html/2505.18407v2) | Medium |
| L2. Exact annotator curve after one randomized response per label | **FULLY PROVED** | PARTLY KNOWN | [2403.04867v3, Theorems 3.7 and 3.8, 31 October 2024](https://arxiv.org/html/2403.04867v3) | Low to medium |
| L2. Exact patient curve when only the prompt changes | **FULLY PROVED** | FOLLOWS EASILY | [1905.02383v3, 30 May 2019](https://arxiv.org/html/1905.02383v3) | High |
| L2. Exact joint curve, including an explicit optimal shift | **FULLY PROVED** | NOT FOUND | [2403.04867v3, 31 October 2024](https://arxiv.org/html/2403.04867v3) | Low |
| L3. Exact Gaussian privacy of unconstrained objective perturbation | **FULLY PROVED** | PARTLY KNOWN | [2310.19733, Theorem 5.2, 30 October 2023](https://arxiv.org/html/2310.19733v1) | Medium |
| L4. Exact minimax risk for one annotator | **FULLY PROVED** | PARTLY KNOWN | [0811.2841v3, Theorem 3.1, 20 March 2009](https://arxiv.org/html/0811.2841v3) | Medium |
| L4. Exact central-model small-budget result for the other tabulated \(n\) | **FULLY PROVED**, computer-assisted | PARTLY KNOWN | [0811.2841v3, 20 March 2009](https://arxiv.org/html/0811.2841v3) | Low to medium |
| L4. General cutoff formula for every \(n\) | **PROVED UP TO A NAMED GAP** | NOT FOUND | [2611.28460, 21 November 2026](https://arxiv.org/html/2611.28460v1) | Low |
| L5. Optimal ranking release and the 24 exact values | **FULLY PROVED** | PARTLY KNOWN | [2605.02319v2, Corollary 12, 11 November 2026](https://arxiv.org/html/2605.02319v2) and [2612.28090, Theorem 1, 17 December 2026](https://arxiv.org/html/2612.28090v1) | Medium |

## 1. Scope and verification

The cutoff date for this review is 24 December 2026.

I read both research notes in full. I inspected the relevant local theorem declarations, proof passages, previous reviews, and numerical programs. Section 13 gives the reading record.

I performed independent calculations in `scratch/night8/codex_s8_audit/`. I used exact rational arithmetic, symbolic polynomial arithmetic, and 85-digit arithmetic for the printed counterexamples.

I did not run `lake build`. I did not edit project source files, research notes, or previous reviews. I used the installed Python environment containing NumPy, SciPy, SymPy and mpmath.

The following notation is used throughout.

* \(E=e^\varepsilon\).
* \(H_E(P,Q)=\sup_A(P(A)-E Q(A))\).
* \(\delta_M(E)\) is the supremum of \(H_E\) over ordered neighbouring inputs.
* \(\Phi\) is the standard normal distribution function.
* \(G_\mu(s)=\Phi(\mu/2-s/\mu)-e^s\Phi(-\mu/2-s/\mu)\) for \(\mu>0\).
* \(G_0(s)=0\) for \(s\geq0\).

I distinguish exact worst-case guarantees over a class of mechanisms from the actual privacy of a specified training algorithm.

## 2. Q1. A universal limit on the power of an audit

### 2.1. Complete theorem

Let \(\mathcal S\) be the input space with a fixed adjacency relation. Let \(\mathcal Y\) be a fixed measurable output space. Fix a distribution for the audit inputs.

Let \(M\) be a probability kernel from \(\mathcal S\) to \(\mathcal Y\). Fix \(E_0\geq1\), \(0<\delta_0\leq1\), and \(0\leq\alpha\leq1\).

Let a possibly randomized test observe the audit inputs and the outputs of \(R\geq1\) independent executions. Its rejection function takes values in \([0,1]\).

Suppose its rejection probability is at most \(\alpha\) for every \((\log E_0,\delta_0)\)-DP kernel on this domain and output space.

Then its power against \(M\) satisfies

\[
\boxed{
\Pr_M[\mathrm{reject}]
\leq
\min\left\{1,\alpha
\max\left(1,\frac{\delta_M(E_0)}{\delta_0}\right)^R
\right\}.
}
\]

The executions may use the same input. They may also use fresh inputs drawn according to a fixed audit protocol.

For an entire null profile \(d_0(E)\), define

\[
\lambda=
\min\left\{
1,\inf_{\substack{E\geq1\\\delta_M(E)>0}}
\frac{d_0(E)}{\delta_M(E)}
\right\}.
\]

An empty infimum gives \(\lambda=1\). For \(\lambda>0\), the bound is \(\min(1,\alpha/\lambda^R)\). For \(\lambda=0\), this argument gives only the trivial bound.

### 2.2. Complete proof

Choose a probability distribution \(N\) independent of the input, on the same output space.

Set

\[
M_\lambda(s)=\lambda M(s)+(1-\lambda)N.
\]

For every ordered neighbouring pair \(s,s'\) and measurable event \(A\),

\[
\begin{aligned}
M_\lambda(s)(A)-E M_\lambda(s')(A)
&=\lambda\big(M(s)(A)-EM(s')(A)\big)\\
&\quad +(1-\lambda)(1-E)N(A)\\
&\leq\lambda\delta_M(E).
\end{aligned}
\]

The selected \(\lambda\) therefore makes \(M_\lambda\) a member of the null class.

For one run, nonnegativity of the rejection function gives

\[
\Pr_{M_\lambda}[\mathrm{reject}]
\geq\lambda\Pr_M[\mathrm{reject}].
\]

For \(R\) runs, independently select the mixture component in each execution. The probability that all executions use the \(M\) component is \(\lambda^R\). Conditional on that event, the audit transcript has exactly the distribution under \(M\).

Consequently,

\[
\alpha\geq
\Pr_{M_\lambda}[\mathrm{reject}]
\geq\lambda^R\Pr_M[\mathrm{reject}].
\]

This proves the result.

The same construction works with adaptive input selection if null validity covers the complete adaptive protocol and the component coins are fresh and independent.

**The public coin in the note requires a qualification.** Adding a public bit changes the output space. A test can treat the enlarged output differently. The proof above uses a private mixture coin and preserves the original experiment.

### 2.3. Gaussian example

For \(\mu=1\), I solved the Gaussian privacy-profile equation independently.

| Quantity | Recomputed value |
|---|---:|
| \(G_1(\varepsilon)=10^{-5}\) | 4.377178095681 |
| \(G_1(\varepsilon)=19\cdot10^{-5}\) | 3.629985891508 |
| \(G_1(\varepsilon)=95\cdot10^{-5}\) | 3.154857844662 |

For a one-run test with \(\alpha=0.05\) and desired power \(0.95\), the necessary condition is

\[
\delta_M(E_0)\geq19\delta_0.
\]

Thus the note's 3.63 ceiling is correct.

The other rows also reproduce.

| \(\mu\) | True \(\varepsilon\) | Ceiling at \(\alpha=0.05\) | Ceiling at \(\alpha=0.01\) |
|---:|---:|---:|---:|
| 0.5 | 1.993091 | 1.607804 | 1.360730 |
| 1 | 4.377178 | 3.629986 | 3.154858 |
| 2 | 9.997256 | 8.536600 | 7.612676 |

For \(R\) runs, the necessary condition becomes

\[
\delta_M(E_0)\geq
\delta_0(\beta/\alpha)^{1/R}
\]

when the desired power \(\beta\) exceeds \(\alpha\).

A particular observed audit can exceed the ceiling by chance. The theorem concerns rejection probability. It does not impose a deterministic upper limit on every reported realization.

### 2.4. Sharpness

There are three distinct sharpness questions.

**A fixed finite mechanism.** Equality need not hold.

Consider one fair input bit. Let \(M\) be randomized response with accuracy \(3/4\). Take \(E_0=1\) and \(\delta_0=1/10\).

The universal factor is five. However, the null contains randomized response with accuracy \(11/20\). On each input-output pair, the likelihood ratio between \(M\) and this null is at most

\[
\frac{3/4}{11/20}=\frac{15}{11}.
\]

Every level-\(\alpha\) test therefore has power at most \(15\alpha/11\). The profile-ratio bound can be strictly loose for a specified finite experiment.

**An unrestricted class of mechanisms.** The factor is best possible as a uniform supremum.

Take a uniform secret from \(N\) possible values, with complete adjacency. Let \(M\) reveal the secret with probability \(d\) and otherwise output a distinguished erasure symbol.

For \(E_0\geq1\), this mechanism has \(\delta_M(E_0)=d\).

The success event \(Y=S\) has probability at most

\[
b_N=\frac{E_0+(N-1)\delta_0}{E_0+N-1}
\]

under every null mechanism. This follows from the single-guess bound. It is attained by symmetric randomized response.

Randomize rejection on this event with probability \(\min(1,\alpha/b_N)\). As \(N\to\infty\), its power tends to \(\min(d,\alpha d/\delta_0)\) when \(\alpha\leq\delta_0\).

For the full range of \(\alpha\), use the independent-canary construction below. It reaches the capped factor asymptotically even when \(\alpha>\delta_0\).

**Independent Gaussian canaries.** The capped factor is asymptotically attainable for every \(0<\alpha<1\).

Here is a complete proof that also fixes the random guess-count issue in the note.

Let each independent binary canary induce the symmetric Gaussian pair with separation \(\mu>0\). Let \(L\) denote its log-likelihood ratio. Classify by the more likely secret when \(|L|>\varepsilon_0\).

Write

\[
a=\Phi(\mu/2-\varepsilon_0/\mu),\qquad
b=\Phi(-\mu/2-\varepsilon_0/\mu).
\]

The respective probabilities of a correct and an incorrect classified guess are \(a,b\).

Put

\[
\rho=a+b,\qquad c=\frac{a}{a+b}.
\]

Then

\[
\rho\big(c-E_0(1-c)\big)=a-E_0b
=\delta_M(E_0)>0.
\]

For each \(m\), use the deterministic cap

\[
r_m=\lfloor m\rho-m^{2/3}\rfloor.
\]

When enough canaries pass the test, choose exactly \(r_m\) of them using their original order. Otherwise fill the missing guesses arbitrarily.

The probability of insufficient canaries tends to zero by Chebyshev's inequality. Conditional on the classification indicators, the selected correctness indicators are independent with success probability \(c\).

Set

\[
v_m=\lfloor cr_m-r_m^{2/3}\rfloor.
\]

The alternative probability of \(W\geq v_m\) tends to one.

The null probability is at most the exact single-budget audit bound \(A_m\). The binomial-tail calculation in Section 4 gives

\[
A_m\longrightarrow
\min\{1,\delta_0/\delta_M(E_0)\}.
\]

Reject on \(W\geq v_m\) with independent probability \(\min(1,\alpha/A_m)\).

The test is valid for every \(m\). Its limiting power is

\[
\min\left(1,\alpha
\max\{1,\delta_M(E_0)/\delta_0\}\right).
\]

For \(R\) independent audits with fresh independent audit inputs, require all \(R\) events and randomize with probability \(\min(1,\alpha/A_m^R)\). The null event probability is at most \(A_m^R\). This gives the \(R\)-th power factor.

Fresh independent audit inputs matter here. If the same secret vector is reused, unconditional probabilities of the audit events need not multiply under every null.

The finite upper theorem covers both protocols. The sharpness construction establishes the result for the fresh-input protocol.

### 2.5. Prior art

[2305.08846, Algorithm 4 and its surrounding discussion](https://arxiv.org/html/2305.08846v1) contain the essential common-randomness construction. Its two branches use different randomized-response accuracies. It outputs the guesses. Its displayed algorithm does not release the branch coin.

The paper identifies the \(m/(r\beta)\) amplification of the approximate-DP slack. Figure 11 reports 2.675 at the Gaussian example described in the note.

I did not find the universal test-function inequality or the \(R\)-run theorem there.

[2503.07199v4](https://arxiv.org/html/2503.07199v4) studies audit efficacy, including an all-or-nothing example and asymptotic conditions for its audit framework.

[2501.17750v1](https://arxiv.org/html/2501.17750v1) studies bit transmission and gives an audit principle with an independence hypothesis.

[2606.12733v3](https://arxiv.org/abs/2606.12733) uses a model for white-box canary observations. Its Theorem 1 is a distributional approximation theorem. I found no corresponding universal power ceiling.

The title *Few-run privacy auditing: trading off computational cost and tightness* occurs in a [Master IASD internship listing](https://www.masteriasd.eu/en/stages-propositions/). I verified the listing and its link. The linked resource serves a PDF. I did not read that document. I found no independently accessible HTML paper under that title.

The remaining collision risk for Q1 is therefore medium.

## 3. Q3. Exactness of all the inequalities in Theorem 9

### 3.1. Complete statement

Let \(K\geq2\), \(1\leq v\leq r\leq m\). Let \(S\) be uniform on \([K]^m\). Neighbours differ in one coordinate, with arbitrary replacement in that coordinate.

Let \(f\) be a symmetric trade-off function. Write \(d(E)\) for its associated privacy profile for \(E\geq1\).

Take the supremum over all \(f\)-DP mechanisms, followed by any measurable auditor that makes at most \(r\) guesses. Let \(W\) count correct guesses.

Define the finite-dimensional feasible region

\[
\mathcal F=\left\{a\in\mathbb R_{\geq0}^{r+1}:
\sum_{j=0}^r a_j=1,\
\sum_{j=0}^{r-1}
\left[(j+1)a_{j+1}
-\frac{E(r-j)}{K-1}a_j\right]_+
\leq md(E)
\quad\forall E\geq1\right\}.
\]

Then

\[
\boxed{
\max\Pr[W\geq v]
=\max_{a\in\mathcal F}\sum_{j=v}^r a_j.
}
\]

More generally, for every nondecreasing \(h:\{0,\ldots,r\}\to\mathbb R\),

\[
\max\mathbb E[h(W)]
=\max_{a\in\mathcal F}\sum_j h(j)a_j.
\]

Both maxima are attained.

The forward inequalities suffice for these objectives. They do not characterize every realizable distribution of the number of correct guesses.

### 3.2. Correspondence to the printed Theorem 9

[2410.22235, Theorem 9](https://arxiv.org/html/2410.22235v1) uses \(c'\) for the guess cap and \(k\) for the alphabet size. Its hypotheses permit abstentions and use uniform independent secrets.

In the present notation its family is

\[
\sum_{i\in T}\frac{i}{m}a_i
\leq
(1-f)\left(
\sum_{i\in T}\frac{r-i+1}{m(K-1)}a_{i-1}
\right)
\]

for every \(T\subseteq\{1,\ldots,r\}\).

The binary case used in the note is correct.

Here is one detail needed for the equivalence to the positive-part constraints.

Call the two arguments \(A,B\), respectively. Their sum is at most one. Indeed, the coefficient contributed by \(a_j\) to \(m(A+B)\) is at most

\[
j+\frac{r-j}{K-1}\leq r\leq m.
\]

The symmetric profile is equivalent to the forward inequalities with slopes \(E\geq1\) and their complementary counterparts. This is the dual characterization in [1905.02383v3, Proposition 2.12](https://arxiv.org/html/1905.02383v3).

For \(A+B\leq1\),

\[
(1-B)-E(1-A)
\leq A-EB
\]

because the difference of the left side and the right side is \((1-E)(1-A-B)\).

Thus the forward inequality alone implies the complementary one for this pair.

Maximizing \(A-EB\) over every choice of \(T\) gives exactly the sum of the positive parts in \(\mathcal F\).

### 3.3. Complete proof of necessity

Fill missing guesses with independent uniform guesses until exactly \(r\) positions are guessed. Every nondecreasing score weakly improves.

Postprocess the released output to the guess vector.

Average this kernel over all coordinate permutations and all independent permutations of the alphabet at each coordinate. Apply the corresponding inverse transformation to its guesses.

These transformations preserve adjacency and the uniform input law. Averaging preserves every privacy inequality.

The symmetrized law assigns a uniform set of \(r\) guessed coordinates. Given this set and an input, each guess pattern with \(j\) correct coordinates has probability

\[
x_j=\frac{a_j}{w_j},
\qquad
w_j=\binom rj(K-1)^{r-j}.
\]

For a fixed changed coordinate, outputs that abstain at that coordinate have equal probabilities under the two inputs.

Among the other outputs, those guessing a third alphabet symbol also have equal probabilities.

For each \(j\), the number of patterns agreeing with the old secret at the changed coordinate and having \(j\) correct guesses elsewhere gives the contribution

\[
\frac1m\left[(j+1)a_{j+1}
-\frac{E(r-j)}{K-1}a_j\right]_+.
\]

Those agreeing with the new secret give the reverse contribution

\[
\frac1m\left[
\frac{r-j}{K-1}a_j-E(j+1)a_{j+1}
\right]_+.
\]

Their sum is the exact hockey-stick divergence.

Dropping the reverse contributions gives membership in \(\mathcal F\).

For an original auditor making fewer guesses, this establishes the required upper bound on its objective.

### 3.4. Complete proof of sufficiency

Start with any \(a\in\mathcal F\). Set \(x_j=a_j/w_j\).

Partition the sequence into singleton blocks. Whenever two consecutive blocks have descending weighted means, merge them. Continue until the block means are nondecreasing.

Each merge decreases the number of blocks. The construction terminates in at most \(r\) merges.

Let \(y_j\) be the final block mean containing \(j\).

The following invariant holds for each block of mean \(b\).

* Every nonempty prefix has weighted mean at least \(b\).
* Every nonempty suffix has weighted mean at most \(b\).

It holds for singleton blocks.

Suppose blocks of means \(b_1>b_2\) are merged. Their new mean lies between \(b_1\) and \(b_2\).

A prefix contained in the first block has mean at least \(b_1\). A prefix containing the whole first block and part of the second has mean at least the mean obtained by replacing that partial second block by its own block mean. Giving the second block its entire weight can only decrease this latter mean.

This proves the prefix property. Reversing the argument proves the suffix property.

Every completed block preserves total weighted mass. Every prefix within a block loses or preserves mass when all entries are replaced by its mean.

Therefore,

\[
\sum_{j=0}^{t}w_jy_j
\leq\sum_{j=0}^{t}w_jx_j
\quad(0\leq t\leq r).
\]

Equality holds at \(t=r\).

Consequently every upper tail weakly increases. Summation by parts gives the same conclusion for every nondecreasing score.

The forward privacy expression can be written as

\[
\sum_{j=0}^{r-1}
(j+1)w_{j+1}[x_{j+1}-Ex_j]_+.
\]

Inside a final block, \(y_{j+1}=y_j\), so its term vanishes.

At a boundary between two blocks, the suffix and prefix properties imply

\[
y_j\geq x_j,\qquad y_{j+1}\leq x_{j+1}.
\]

Thus the associated positive part cannot increase.

Every forward constraint remains valid, simultaneously for all \(E\geq1\).

Since \(y\) is nonnegative and nondecreasing, every reverse contribution vanishes:

\[
[y_j-Ey_{j+1}]_+=0.
\]

Construct a mechanism by choosing a uniform \(r\)-subset and assigning probability \(y_j\) to each guess pattern having \(j\) correct coordinates in that subset.

Normalization follows from \(\sum_jw_jy_j=1\). The divergence calculation proves all the required privacy inequalities.

The constructed mechanism attains an objective at least as large as that of the original feasible \(a\).

Finally, \(\mathcal F\) is an intersection of closed subsets of a compact probability simplex. It is nonempty because uniform guesses are feasible. Its linear objective attains a maximum.

This proves equality and attainment.

### 3.5. Independent calculations

I formulated separate linear programs with and without the reverse terms.

I tested \(K=2,3\), \(1\leq r\leq m\leq4\), every threshold, and two families of profile constraints. There were 80 objective comparisons.

For each optimum I reconstructed rational primal and dual values. I verified all constraints and equality of primal and dual objectives using exact arithmetic.

For \(m=r=4\), the following are exact.

| Alphabet | Profile constraints \((E,\delta)\) | \(v=1\) | \(v=2\) | \(v=3\) | \(v=4\) |
|---:|---|---:|---:|---:|---:|
| 2 | \((3,1/20)\) | \(1\) | \(4977/5120\) | \(11809/15360\) | \(359/1024\) |
| 2 | \((1,1/4),(2,1/12),(4,0)\) | \(907/912\) | \(451/496\) | \(15/26\) | \(43/186\) |
| 3 | \((3,1/20)\) | \(1\) | \(2698/3125\) | \(4906/9375\) | \(541/3125\) |
| 3 | \((1,1/4),(2,1/12),(4,0)\) | \(163/168\) | \(367/492\) | \(35/93\) | \(7/60\) |

The single-budget answers also agree exactly with the existing Lean formula.

### 3.6. Prior art and scope

The earlier local scan already contains the two-direction program.

The published Theorem 9 establishes necessity. Its surrounding discussion describes a restriction on the realizable vectors. The paper proceeds to a numerical procedure in Algorithm 3 and a validity theorem for that procedure.

I found no proof there that the entire forward family suffices for monotone objectives.

The weighted pooling argument is the distinct mathematical contribution.

A finite grid of \(E\) values gives an outer approximation to the feasible set. A feasible solution on that grid alone does not certify a lower bound for the full Gaussian-profile problem.

The Gaussian brackets in the note therefore remain **ONLY NUMERIC**. I did not independently reproduce every large numerical row of its Algorithm 3 comparison.

## 4. Q2. The finite bound and its exact asymptotic scope

### 4.1. Finite theorem

Assume binary secrets and \(1\leq v\leq r\leq m\).

Put

\[
p_E=\frac E{1+E},\qquad
B_E=\Pr[\operatorname{Bin}(r,p_E)\geq v],\qquad
b_E=\Pr[\operatorname{Bin}(r,p_E)=v].
\]

For a valid privacy profile \(d(E)\),

\[
\boxed{
\Pr[W\geq v]
\leq\inf_{E\geq1}
\min\left\{1,B_E+
\frac{md(E)}v\frac{B_E(1-B_E)}{b_E}\right\}.
}
\]

**Proof.** For each fixed \(E\), apply `oneRun_audit_upper` with \(\varepsilon=\log E\) and \(\delta=d(E)\). Intersect its conclusion with the probability bound one. The left side is a lower bound of the resulting family of right sides. It is therefore at most their infimum.

This argument does not require continuity.

For a single privacy budget the capped bound is attained by `oneRun_audit_attained`. For a general profile the finite infimum can be strictly larger than the exact maximum of Section 3.

### 4.2. Counterexample to the claimed limit

Take the continuous privacy profile of randomized response with accuracy \(3/4\):

\[
d(E)=\left[\frac34-\frac E4\right]_+.
\]

Take \(r=m\) and \(v=\lceil3m/4\rceil\).

The claimed formula gives

\[
V(1,3/4)=
\inf_{1\leq E<3}
\frac{(3-E)/4}{(3-E)/4}=1.
\]

At \(E=3\), pure DP holds. The exact maximum is therefore

\[
\Pr[\operatorname{Bin}(m,3/4)\geq\lceil3m/4\rceil].
\]

Independent randomized response attains it and satisfies the entire profile.

The central limit theorem gives limit \(1/2\).

My independent calculations for multiples of four were as follows.

| \(m\) | Exact maximum |
|---:|---:|
| 100 | 0.55347082 |
| 1,000 | 0.51698655 |
| 10,000 | 0.50537408 |
| 1,000,000 | 0.50053744 |

The proposed lower construction fails because it requires accuracy \(c'>c\) while satisfying pure DP at \(E=3\).

Continuity of the privacy profile does not resolve this issue.

The assumptions \(v/r\to c\) alone also permit \(v=cr+r^{2/3}\) and \(v=cr-r^{2/3}\), up to rounding. For this same profile the respective limits are zero and one.

### 4.3. Corrected limit theorem away from the boundary

Let \(m\to\infty\), \(r/m\to\rho>0\), and \(v/r\to c\in(1/2,1)\).

Let \(d\) be a continuous, nonnegative, nonincreasing privacy profile. Put

\[
C=\frac c{1-c}.
\]

Assume \(d(C)>0\).

Let \(P_m\) denote the exact optimal tail under the entire profile. Let \(A_m\) denote the infimum of the single-budget bounds.

Then

\[
\boxed{
\lim_mP_m=\lim_m A_m=
\min\left\{1,\inf_{1\leq E<C}
\frac{d(E)}{\rho(c-E(1-c))}\right\}.
}
\]

The finite \(P_m\) is attained. The displayed limiting value is an asymptotic optimum.

**Proof of the upper bound.**

Fix \(E<C\). Then \(p_E<c\). Chebyshev's inequality gives \(B_E\to0\).

Write the tail-to-point ratio as

\[
\frac{B_E}{b_E}
=\sum_{\ell=0}^{r-v}
\prod_{i=0}^{\ell-1}
\frac{E(r-v-i)}{v+i+1}.
\]

Each fixed factor tends to \(E(1-c)/c\), which is strictly less than one.

For all large enough \(m\), every factor is bounded above by the same number \(q<1\). The series is dominated by \(\sum_{\ell\geq0}q^\ell\).

Therefore,

\[
\frac{B_E}{b_E}\longrightarrow
\frac{c}{c-E(1-c)}.
\]

Since \(m/v\to1/(\rho c)\),

\[
\limsup_m A_m
\leq
\min\left(1,\frac{d(E)}{\rho(c-E(1-c))}\right).
\]

Take the infimum over \(E<C\).

**Proof of the lower bound.**

Write the proposed limit as \(V\). Take any \(0<\lambda<V\).

For \(1\leq E<C\),

\[
d(E)\geq V\rho(c-E(1-c)).
\]

The inequality

\[
d(E)>\lambda\rho(c-E(1-c))_+
\]

holds on \([1,C]\), including the right endpoint because \(d(C)>0\).

By continuity, \(d\) is positive on some interval \([C,C+\eta]\). The difference between the two sides has a strictly positive minimum on \([1,C+\eta]\).

Choose \(c'>c\) sufficiently close to \(c\) that

\[
\frac{c'}{1-c'}<C+\eta.
\]

For every sufficiently large \(m\), uniform continuity then gives

\[
\lambda\frac rm(c'-E(1-c'))_+\leq d(E)
\]

throughout that compact interval. Outside it the left side vanishes.

With probability \(\lambda\), choose a uniform \(r\)-subset and use independent randomized response with accuracy \(c'\). Otherwise make independent fair guesses on a uniform \(r\)-subset.

The probability that the changed coordinate is guessed is \(r/m\). Convexity of hockey-stick divergence proves the displayed profile bound for the mixture.

Conditional on the first branch, \(W\sim\operatorname{Bin}(r,c')\). Its probability of reaching \(v\) tends to one because \(c'>c\).

Thus \(\liminf_mP_m\geq\lambda\).

Let \(\lambda\uparrow V\). The inequalities \(P_m\leq A_m\) complete the proof.

For \(V=0\), the upper bound already proves convergence.

### 4.4. Exact correction when the profile touches zero

There is a stronger result for the excluded case.

Assume the same asymptotic hypotheses, with \(d(C)=0\). Define \(V\) by the same infimum, including the cap at one.

Let

\[
B_m^*=\Pr[\operatorname{Bin}(r,c)\geq v].
\]

Then

\[
\boxed{P_m-VB_m^*\longrightarrow0.}
\]

In particular, the critical Gaussian-scale displacement of the threshold now matters.

**Proof.**

For the lower bound, put

\[
\lambda_m=\min\left\{1,
\frac mr\inf_{1\leq E<C}\frac{d(E)}{c-E(1-c)}
\right\}.
\]

Then \(\lambda_m\to V\).

The mixture of a uniform \(r\)-subset randomized-response mechanism of accuracy \(c\) and fair guesses, with first-branch probability \(\lambda_m\), satisfies the profile. Its tail is at least \(\lambda_m B_m^*\).

For the upper bound, symmetrize as in Section 3.

Pure DP at \(C\) implies

\[
(j+1)a_{j+1}\leq C(r-j)a_j.
\]

If \(b_j=\Pr[\operatorname{Bin}(r,c)=j]\), then \(a_j/b_j\) is nonincreasing.

For every \(l\leq v\), the weighted average of this nonincreasing ratio above \(v\) is at most its weighted average above \(l\). Hence

\[
\Pr_a[W\geq v]
\leq
\Pr_a[W\geq l]\,
\frac{B_m^*}{\Pr[\operatorname{Bin}(r,c)\geq l]}.
\]

Choose

\[
l=\min\{v,\lfloor cr-r^{2/3}\rfloor\}.
\]

Then \(l/r\to c\), and the denominator tends to one.

The fixed-\(E<C\) upper argument of Section 4.3 applies at threshold \(l\). It gives

\[
\limsup_m\Pr_a[W\geq l]\leq V
\]

uniformly over the feasible kernels.

The lower and upper estimates prove the assertion.

### 4.5. The finite infimum can lose accuracy even in the limit

Take

\[
d(E)=\frac12(3/4-E/4)_+,\qquad r=m,\quad v=3m/4.
\]

The last theorem gives \(P_m\to1/4\).

Here are the numerical values from a separate minimization of the single-budget bound.

| \(m\) | Infimum bound, numerical | Half the critical binomial tail |
|---:|---:|---:|
| 100 | 0.455760 | 0.276735 |
| 1,000 | 0.437681 | 0.258493 |
| 10,000 | 0.430994 | 0.252687 |
| 100,000 | 0.428785 | 0.250850 |

The separation can also be proved without relying on the minimizer.

For \(E<3\), the corresponding single-budget class contains the equal mixture of randomized response of accuracies \(3/4\) and \(p_E\). Its tail is \((B_m^*+B_E)/2\).

Suppose a sequence of single-budget bounds tended to \(1/4\). The preceding mixture forces \(B_E\to0\). Values \(E\geq3\) are excluded because their binomial tails are at least \(B_m^*\).

For \(E<3\), \(B_E\to0\) forces \((3-E)\sqrt m\to\infty\). Otherwise a convergent subsequence of standardized thresholds would have a positive Gaussian tail.

Set \(q=E/3\). The binomial ratios in Section 4.3 are bounded above by \(q\). For \(\ell\leq L/(1-q)\), their product divided by \(q^\ell\) tends uniformly to one for fixed \(L\), since \(\ell^2/m\to0\).

Truncating the geometric series and then sending \(L\) to infinity proves

\[
(1-q)B_E/b_E\to1.
\]

Substitution into the single-budget expression now gives limit \(1/2\), a contradiction.

Thus its liminf is strictly greater than \(1/4\).

### 4.6. Gaussian values

Every nondegenerate Gaussian profile satisfies the positivity condition of Section 4.3.

For \(\rho=1,c=0.8\), I obtained

\[
V_{\mu=1}=0.469436868836,
\qquad
V_{\mu=0.5}=0.0176308231034.
\]

These agree with the note.

## 5. Q4. Independent-channel dominance in 2509.08704

### 5.1. Version-specific verdicts

| Version and example | Verdict | Basis |
|---|---|---|
| v1, two bits and zero errors | **DEPENDS ON A READING** | The numerical inequality fails. Definition 8 writes \(u\in[n]\), which may exclude zero. |
| v1, four bits and at most one error | **CONFIRMED AS PRINTED FAILS** | Positive threshold, all guesses released, bounded privacy loss. |
| v1, ten bits and at most one error | **CONFIRMED AS PRINTED FAILS** | The example in the note satisfies the printed hypotheses. |
| v2, common-coin example, main theorem read alone | **CONFIRMED AS PRINTED FAILS** | The theorem body retains the unconditional quantifier. |
| v2, common-coin example, including Appendix C-C Assumption 1 | **NOT CONFIRMED** | The example violates Assumption 1. |
| v2, three-bit filtered example below, errors defined by equation (9) | **CONFIRMED AS PRINTED FAILS** | Every pre-filter conditional error inequality holds. The released tail exceeds the independent benchmark. |
| v2, same example, conditioning additionally on the released set | **NOT CONFIRMED** | This stronger hypothesis excludes the example. |

### 5.2. What the two versions state

I checked [v1, 10 September 2025](https://arxiv.org/html/2509.08704v1) and [v2, 18 September 2026](https://arxiv.org/html/2509.08704v2).

Definitions 1, 4 and 6 through 10 establish the following experiment.

There are \(n\) independent fair secret bits. The dataset construction represents one-bit changes by valid neighbouring datasets. A mechanism satisfying the trade-off guarantee \(f\) is run once.

The decoder produces a guessed bit and a nonnegative score for each input bit. Filtering releases the \(r\) highest-scoring positions. The remaining positions are marked as abstentions.

Definition 7 defines the error bit by

\[
E_i=B_i\oplus A_i
\]

using the full decoder output.

Definition 8 compares probabilities that the number of errors among released positions is at most \(u\).

The comparator uses \(n\) independent copies of a binary experiment realizing \(f\). Each copy uses its maximum posterior probability decision and its absolute log-likelihood ratio as score.

Theorem 1 in both versions asserts the corresponding transmission dominance for every eligible mechanism, dataset constructor and decoder.

In v2, Appendix C-C adds

\[
\Pr[E_k=1\mid E_{-k}=e_{-k}]\geq e^{\mathrm{opt}}
\tag{33}
\]

for every realized conditioning value. The appendix explicitly treats this as an assumption of the theorem.

The appendix gives an example that reveals the complete secret vector with probability \(\delta\) and otherwise reveals nothing. It explains the failure of the theorem in that example.

The note reads this part correctly.

### 5.3. Modelling choices

| Choice | v1 | v2 | Finding |
|---|---|---|---|
| Independent uniform input bits | MATCHES THE PAPER | MATCHES THE PAPER | Definition 6. |
| Replacement of one input bit | MATCHES THE PAPER | MATCHES THE PAPER | Dataset construction and equation (8). |
| Mechanism with public auxiliary randomness | MATCHES THE PAPER | MATCHES THE PAPER | No restriction forbids this output. |
| Common branch across coordinates | MATCHES THE PAPER | MATCHES THE PAPER | The mechanism need not factor across bits. |
| Decoder sees the mechanism output | MATCHES THE PAPER | MATCHES THE PAPER | Definition 6. |
| All positions released in the note's example | MATCHES THE PAPER | MATCHES THE PAPER | \(r=n\) is permitted. |
| Zero-error threshold | CANNOT TELL | CANNOT TELL | Definition 8 and subsequent uses of zero differ. |
| Positive error threshold | MATCHES THE PAPER | MATCHES THE PAPER | Both definitions allow it. |
| Exact trade-off function of the mixed channel | MATCHES THE PAPER | MATCHES THE PAPER | Definitions 9 and 10. |
| Replacing this \(f\) by the weaker pure-DP envelope | DIFFERS | DIFFERS | That change gives a different comparator. |
| Common-coin example satisfies the added conditional assumption | CANNOT TELL | DIFFERS | v1 lacks the condition. The v2 conditional probability is \(7/20\). |
| Errors before filtering in my three-bit example | MATCHES THE PAPER | MATCHES THE PAPER | Equation (9). |
| Conditioning the error inequality on the selected subset | DIFFERS | DIFFERS | Equation (33) does not explicitly condition on that subset. |

### 5.4. Exact common-coin counterexample

Generate a fair public bit \(C\).

If \(C=1\), independently transmit every input bit with accuracy \(3/4\).

If \(C=0\), independently transmit fair random bits.

Release \(C\) and the transmitted vector. Guess the transmitted bits. Release all guesses.

For neighbouring inputs the likelihood ratio is one in branch zero. In branch one it is \(3\) or \(1/3\). The other coordinates have identical conditional laws. Hence this is pure \(\log 3\)-DP.

For every \(E\geq1\), the exact profile is

\[
d(E)=\frac12(3/4-E/4)_+.
\]

The exact binary trade-off function is that of the single-coordinate experiment with the same public branch.

The optimal single-channel accuracy is

\[
\frac12\cdot\frac34+\frac12\cdot\frac12=\frac58.
\]

Thus the independent comparator has independent errors of probability \(3/8\).

For \(n=2,u=0\),

\[
P_{\mathrm{common}}
=\frac12(3/4)^2+\frac12(1/2)^2
=\frac{13}{32},
\]

whereas

\[
P_{\mathrm{independent}}=(5/8)^2=\frac{25}{64}.
\]

The gap is \(1/64\).

My exact computations also give the following.

| \(n\) | \(u\) | Common branch | Independent benchmark |
|---:|---:|---:|---:|
| 4 | 1 | \(269/512\) | \(2125/4096\) |
| 10 | 1 | \(267143/2097152\) | \(68359375/1073741824\) |
| 100 | 25 | 0.276735553 | 0.005567282 |

For four bits the gap is exactly \(27/4096\). This avoids the ambiguity about zero.

In the two-bit example,

\[
\Pr[E_1=1\mid E_2=0]
=
\frac{\frac12(1/4)(3/4)+\frac12(1/2)^2}{5/8}
=\frac7{20}<\frac38.
\]

This verifies the note's calculation concerning v2.

One distinction is essential for public wording. The mechanism is pure DP. The comparator uses its finer, exact \(f\). The pure-\(\log3\) envelope by itself gives independent accuracy \(3/4\), and that comparison remains valid.

### 5.5. A filtered counterexample satisfying v2 equation (33)

This is an additional finding of this review.

Take \(n=3,r=2,u=1\). Set

\[
b=\frac1{1000}.
\]

The mechanism has four public modes. In every mode choose an independent uniform position \(I\in\{1,2,3\}\).

A strong observation transmits its bit by randomized response with error \(b\). A weak observation transmits a fair bit. All transmissions are conditionally independent.

| Mode probability | Observations | Decoder | Discarded position |
|---:|---|---|---|
| \(4/5\) | Position \(I\) strong, others weak | Use observations directly | The cyclic successor of \(I\) |
| \(13/100\) | All strong | Use observations directly | \(I\) |
| \(4/100\) | All strong | Flip the two observations outside \(I\) | The cyclic successor of \(I\) |
| \(3/100\) | All strong | Flip all observations | \(I\) |

Assign score zero to the discarded position and score one to each retained position.

The theorem allows arbitrary decoders. In particular, it permits these deliberate flips.

The probability a given coordinate is weak is \(8/15\). Its probability of being strong is \(7/15\).

The exact adjacent experiment is therefore the public mixture of a fair channel and a strong randomized-response channel. This follows by conditioning on the public mode and index. Given them, all other observations have identical probabilities for the two neighbouring inputs.

It is pure \(\log999\)-DP. Its optimal single-bit error is

\[
e^{\mathrm{opt}}=
\frac8{15}\frac12+\frac7{15}\frac1{1000}
=\frac{4007}{15000}.
\]

The full pre-filter error vector is exchangeable. My rational enumeration of its eight patterns gives the following probability **per individual pattern**.

| Number of errors | Probability of each pattern |
|---:|---:|
| 0 | \(16470521493/50000000000\) |
| 1 | \(6671152507/50000000000\) |
| 2 | \(12008520479/150000000000\) |
| 3 | \(1507500507/50000000000\) |

For the three possible numbers of errors among the other two positions, the conditional error probabilities are

\[
\frac{6671152507}{23141674000},
\qquad
\frac{12008520479}{32021978000},
\qquad
\frac{4522501521}{16531022000}.
\]

Their decimal values are approximately \(0.2882744,0.3750087,0.2735766\).

Every one exceeds \(4007/15000\approx0.2671333\).

Thus every instance of equation (33), using the error vector defined in equation (9), holds.

The probability that both released guesses are wrong is

\[
\begin{aligned}
F&=\frac45\frac b2+
\frac{13}{100}b^2+
\frac4{100}b(1-b)+
\frac3{100}(1-b)^2\\
&=\frac{759503}{25000000}\\
&=0.03038012.
\end{aligned}
\]

For the independent comparator, let \(J\) be the number of strong observations. Then

\[
J\sim\operatorname{Bin}(3,7/15).
\]

Filtering selects strong observations first. The failure probability is

\[
F_{\mathrm{ind}}=
\sum_{j=0}^3
\binom3j
(7/15)^j(8/15)^{3-j}
b^{\min(j,2)}
(1/2)^{2-\min(j,2)}
=\frac{42891173}{1125000000}.
\]

It is approximately \(0.0381254871\).

Consequently,

\[
\boxed{
\Pr[\text{at most one released error}]
=0.96961988
>
0.961874512889.
}
\]

All privacy losses are finite. The threshold is positive. The filtering choice has no ties across the selection boundary.

This is a counterexample to the reading of v2 in which Assumption 1 concerns the pre-filter error bits of Definition 7.

### 5.6. Failed proof steps

In v1 the critical transition is the inequality marked 1 in Appendix B-B, equation (31).

The proof conditions on other input bits and uses the optimal marginal error of an independent channel.

The random threshold in that comparison depends on the other errors. Conditional on the other input bits, the original error can remain dependent on them. A marginal Bernoulli bound does not justify the comparison with this random threshold.

The common-coin construction exhibits precisely that dependence.

In v2, Appendix C-C, equation (35), the conditioning variable changes to other errors.

This handles the unfiltered case. The filtered event also depends on which positions were released. That information may change the conditional error probability. The three-bit construction verifies that this distinction affects the claimed inequality.

There is a second issue in the replacement argument. Independence of the auxiliary channel's internal coins does not establish independence of its error from every variable in the original experiment. Its input can also occur in those variables.

A direct conditional coupling avoids both issues.

### 5.7. Complete repaired statement and proof

Let \(J\) be the random released subset of size \(r\). Order its members deterministically as \(j_1,\ldots,j_r\).

Assume that for every realized conditioning value,

\[
\Pr[E_{j_l}=1\mid J,E_{j_1},\ldots,E_{j_{l-1}}]
\geq e^{\mathrm{opt}}
\]

for \(1\leq l\leq r\).

It suffices to assume the analogous inequality conditional on \(J\) and every other pre-filter error bit. Averaging gives the displayed hypothesis.

Then for every integer \(u\),

\[
\Pr\left[\sum_{i\in J}E_i\leq u\right]
\leq
\Pr[\operatorname{Bin}(r,e^{\mathrm{opt}})\leq u]
\leq
\Pr[\text{independent optimal channels have at most }u
\text{ released errors}].
\]

**Proof.**

Condition on \(J\). Generate independent uniform variables \(U_1,\ldots,U_r\).

At step \(l\), let \(p_l\) be the conditional error probability given the subset and errors already generated. Generate

\[
E_{j_l}=\mathbf1\{U_l\leq p_l\},
\qquad
F_l=\mathbf1\{U_l\leq e^{\mathrm{opt}}\}.
\]

The generated error vector has the required conditional law. Since \(p_l\geq e^{\mathrm{opt}}\), every \(E_{j_l}\geq F_l\) pointwise.

The \(F_l\) are independent Bernoulli variables of parameter \(e^{\mathrm{opt}}\). This gives the first inequality after averaging over \(J\).

For the independent-channel experiment, first consider the fixed subset of the first \(r\) coordinates. Its errors have the binomial law in the middle.

Condition on all independent-channel observations. Their posterior errors are independent Bernoulli variables with parameters

\[
\frac1{1+\exp(|L_i|)}.
\]

The \(r\) largest scores select the \(r\) smallest error parameters. A coordinatewise uniform coupling shows that this selection maximizes every lower error-count tail.

Average over the observations. This gives the second inequality.

For \(r=n\), v2's existing Assumption 1 implies the repaired condition immediately.

### 5.8. Statements that remain valid

The optimal single-channel decision in Lemma 2 is valid. The posterior-error formula in v2 Lemma 3 is valid.

For genuinely independent channels, selecting the largest absolute likelihood ratios is optimal for the lower tails of the error count.

The classical continuous order-statistic density in v1 Theorem 2 is valid under its continuity hypothesis.

For v2's independent experiment, the beta-mixture formula for the selected count follows for \(r<n\) from a continuous score quantile or a properly randomized quantile at atoms. Conditional on the cut, the unordered retained draws have the upper-truncated law. Their sum has the stated binomial mixture.

A discrete score needs care. Applying an ordinary score CDF to an atom does not yield a uniform random variable. The case \(r=n\) uses the direct binomial law because the beta parameter \(n-r\) then vanishes.

The filtered example prevents the general transfer of the independent benchmark to arbitrary mechanisms under the literal pre-filter assumption.

I did not verify the empirical claims about which particular training experiments satisfy the conditional assumption.

### 5.9. Prior reports and public wording

The authors themselves report the unconditional obstruction in v2. I found no external report of the bounded-loss example or the filtered example satisfying equation (33).

Careful public wording:

> The inequality in Theorem 1 of arXiv:2509.08704v1 fails for a four-bit pure-DP mechanism when the comparator uses the mechanism's exact trade-off function. Version 2 introduces a conditional error assumption in Appendix C-C and gives a separate counterexample to the unconditional statement. For score-dependent filtering, the assumption on the error bits defined in equation (9) still permits the three-bit example given here. Conditioning additionally on the released set yields a valid comparison.

## 6. Q5. The exact expected number of correct user-level guesses

### 6.1. Statement and status

Let \(U,k\geq1\). Every user has \(k\) independent fair bits. The mechanism satisfies \((\log E,\delta)\)-DP for replacement of the entire vector of one user, with \(E\geq1\), \(0\leq\delta\leq1\).

Let \(C_u\) count correct bit guesses for user \(u\). Define

\[
\mu_k(E)=
\max_{0\leq t\leq k+1}
\frac{\sum_{j=0}^k j\binom kj
[1+(E-1)\mathbf1_{j\geq t}]}
{\sum_{j=0}^k \binom kj
[1+(E-1)\mathbf1_{j\geq t}]}.
\]

The conjectured maximum is

\[
\boxed{
U\big(\delta k+(1-\delta)\mu_k(E)\big).
}
\]

I verified this formula for every \(E\geq1\), every \(\delta\in[0,1]\), every \(U\), and every \(k\leq20\), using exact finite certificates.

The arbitrary-\(k\) transport existence theorem remains unresolved.

### 6.2. Reduction and attainment

For a fixed user, condition on the other users' inputs. The restricted mechanism satisfies the same privacy inequality for arbitrary changes to this user's vector.

The one-user upper bound therefore applies conditionally. Average over the remaining inputs and sum over users.

For the lower bound, independently use the following mechanism for each user.

With probability \(\delta\), output the true vector. With probability \(1-\delta\), use the pure-DP optimum whose probability is proportional to \(E\) on patterns having at least \(t\) correct positions, and one on the remaining patterns.

The pure component is \(E\)-private. The reveal component contributes at most \(\delta\) to every privacy discrepancy.

The output distributions of unchanged users are common factors. Thus the full product satisfies user-level approximate DP.

Its expectation is exactly the displayed quantity.

This proves the general lower bound and reduction. The construction attains the value whenever the upper bound holds.

### 6.3. General transport certificate

For one user, average over translations of the binary cube. Let \(x_A\) be the probability of the error pattern \(A\subseteq[k]\).

The translated mechanism has privacy constraints

\[
\sum_A[x_A-Ex_{A\triangle D}]_+\leq\delta
\qquad(D\subseteq[k]).
\]

Put \(h=k-\mu_k(E)\) and \(g=k-h\).

Define

\[
H(h)=\sum_A(h-|A|)_+,\qquad
G(g)=\sum_B(g-|B|)_+.
\]

The pure optimum satisfies

\[
EH(h)=G(g).
\]

Indeed the pure optimal distribution gives weight \(E\) to error counts below \(h\) and weight one above \(h\). The weighted mean error is \(h\), giving the equality. Ties have zero contribution.

The result also follows directly from `gridUserMean_eq_iff`.

The sufficient transport certificate is a nonnegative array \(\pi(A,B)\) satisfying

\[
\begin{aligned}
\sum_B\pi(A,B)&=(h-|A|)_+,\\
\sum_A\pi(A,B)&=(g-|B|)_+/E,\\
\pi(A,B)&\leq\pi(\varnothing,A\triangle B).
\end{aligned}
\]

Here \(B\) denotes the set of correct positions at the destination. The associated destination error set is \(B^c\).

**Proof from the certificate.**

The original and destination error patterns have displacement

\[
A\triangle B^c=(A\triangle B)^c.
\]

For each fixed \(D=A\triangle B\),

\[
\begin{aligned}
&\sum_{A\triangle B=D}
\pi(A,B)(x_A-Ex_{B^c})\\
&\leq
\pi(\varnothing,D)
\sum_A[x_A-Ex_{A\triangle D^c}]_+\\
&\leq\delta\pi(\varnothing,D).
\end{aligned}
\]

Sum over \(D\). The right side is \(\delta h\).

The row and column sums turn the left side into

\[
\sum_A(h-|A|)x_A
=h-\mathbb E|A|.
\]

Hence

\[
\mathbb E|A|\geq(1-\delta)h.
\]

Equivalently,

\[
\mathbb E C_1\leq
\delta k+(1-\delta)\mu_k(E).
\]

This is the required upper bound.

The named gap for arbitrary \(k\) is the existence of the displayed transport.

### 6.4. Exact certification for all budgets through \(k=20\)

The script `interval.py` uses a finite interpolation argument. It verifies substantially more than the 504 floating-point cases.

First normalize the source distribution to

\[
P_h(A)=\frac{(h-|A|)_+}{H(h)}
\]

and the destination distribution to

\[
Q_g(B)=\frac{(g-|B|)_+}{G(g)}.
\]

The capacity inequality is homogeneous and preserved by convex combinations.

Between any consecutive integer breakpoints of \(h\), the unnormalized source vector is affine. Its normalized version is consequently a convex combination of its normalized endpoint vectors.

The same fact holds independently for \(g\).

For an interval \([s,t]\) on which both unnormalized vectors are affine, it therefore suffices to certify the four endpoint pairs

\[
(h,g)\in\{s,t\}\times\{k-s,k-t\}.
\]

Mix their normalized transports using the products of the two interpolation weight vectors. The mixture has the desired normalized marginals and obeys the same capacity inequalities.

Multiplication by \(H(h)\) recovers the required unnormalized certificate.

The relevant range is \(0<h\leq k/2\). When \(h\leq1\), only the empty source has positive mass, so the certificate is immediate.

For \(h>1\), use breakpoints

\[
1,2,\ldots,\lfloor k/2\rfloor,k/2
\]

with repetitions removed.

I checked 288 distinct endpoint problems for \(k=3,\ldots,20\).

For completeness, the finite linear system used for each such problem is as follows.

Let \(a=|A|,\ b=|B|,\ d=|A\triangle B|\). For each feasible triple let \(z_{abd}\) denote its total transport mass.

For a specified displacement of size \(d\), the number of possible sets \(A\) in the triple is

\[
t_{abd}=
\binom d{(a+d-b)/2}
\binom{k-d}{(a-d+b)/2}.
\]

Impossible or nonintegral indices are omitted.

The constraints are

\[
\sum_{b,d}z_{abd}=
\binom ka(h-a)_+G(g),
\]

\[
\sum_{a,d}z_{abd}=
\binom kb(g-b)_+H(h),
\]

and

\[
0\leq z_{abd}\leq t_{abd}z_{0dd}.
\]

Uniform distribution of each triple's mass over its constituent pairs gives the required array after scaling.

I used SciPy to identify a feasible support. I solved the resulting equalities with exact integer and rational matrices in SymPy. The script verifies nonnegativity, every capacity inequality, and every marginal equality exactly.

This constitutes a computer-assisted finite proof. I have not put the certificates into Lean.

### 6.5. Additional LP tests

A separately formulated exact optimization over the radial error law gave these maxima at \(\delta=1/5\).

| \(E\) | \(k=1\) | \(k=2\) | \(k=3\) | \(k=4\) |
|---:|---:|---:|---:|---:|
| 1 | \(3/5\) | \(6/5\) | \(9/5\) | \(12/5\) |
| 2 | \(11/15\) | \(34/25\) | \(2\) | \(92/35\) |
| 3 | \(4/5\) | \(22/15\) | \(21/10\) | \(36/13\) |
| 5 | \(13/15\) | \(8/5\) | \(11/5\) | \(44/15\) |
| 8 | \(41/45\) | \(94/55\) | \(59/25\) | \(52/17\) |

Each value has matching rational primal and dual certificates.

### 6.6. Prior art

[2606.09161v2](https://arxiv.org/html/2606.09161v2) studies extreme points of approximate local-DP channels in restricted input-size regimes.

[2605.02319v2](https://arxiv.org/html/2605.02319v2) gives general structure and symmetry reductions for pure local DP.

I found no closed form for approximate user replacement, uniform binary vectors and Hamming accuracy covering this conjecture.

The existing pure-DP result and the earlier proof for \(k=2\) are already available locally.

## 7. Q6. Three canaries per user

### 7.1. Exact finite witnesses

For two users, \(k=3,E=3,v=5\), the unrestricted optimum is

\[
\frac{63}{202}\approx0.3118811881.
\]

The best identical independent threshold product has value

\[
\frac{27}{100}=0.27.
\]

The relative improvement is approximately \(15.51\%\).

For four users, the highest threshold at which the all-correct product fails depends on the privacy budget.

| \(E\) | \(v\) | Exact optimum | All-correct product |
|---:|---:|---:|---:|
| 3 | 11 | \(1053/25198\) | \(81/2000\) |
| 8 | 11 | \(6656/32481\) | \(2048/10125\) |
| 20 | 11 | \(256000/531441\) | \(256000/531441\) |
| 20 | 10 | \(373600/531441\) | \(373600/531441\) |
| 20 | 9 | \(150320/177147\) | \(150320/177147\) |
| 20 | 8 | \(8251/8883\) | \(164507/177147\) |

I checked these with rational primal and dual certificates.

For \(k=4,U=2,E=8,v=7\), the corresponding values are \(576/1705\) and \(128/529\). This confirms the approximately 40% gap.

### 7.2. A general impossibility theorem

For \(k=3\), there is no fixed integer \(C\) such that the all-correct product is optimal for every \(U\) and every threshold \(v\geq2U+C\).

This already fails at the fixed privacy budget \(E=3\).

**Proof.**

Compare two independent product mechanisms. Their one-user probability generating functions are

\[
P_2(z)=\frac{1+3z+9z^2+3z^3}{16},
\qquad
P_3(z)=\frac{1+3z+3z^2+3z^3}{10}.
\]

The subscript is the threshold receiving weight \(E\). Both mechanisms satisfy the same pure user-level privacy guarantee.

Let \(z>1\) be the positive solution of

\[
3z^3=2+3z.
\]

It lies strictly between 1 and 2.

For both generating functions,

\[
\frac{zP_i'(z)}{P_i(z)}=2.
\]

Moreover,

\[
P_2(z)-P_3(z)
=\frac3{80}(-1-3z+7z^2-3z^3)
=\frac3{80}(7z^2-6z-3).
\]

At the selected root this difference is positive. One direct verification uses \(z>6/5\), obtained by substituting \(6/5\) into the cubic. The last quadratic is positive at \(6/5\) and increasing thereafter.

For mechanism 3, Chernoff's inequality gives

\[
\Pr_3[S_U\geq2U+C]
\leq P_3(z)^U z^{-2U-C}.
\]

For mechanism 2, introduce the exponentially tilted one-user law

\[
\widetilde p_j=\frac{p_jz^j}{P_2(z)}.
\]

Its mean is two and its variance is positive.

Under the tilted product law, the central limit theorem gives a fixed positive lower bound on

\[
\Pr[2U+C\leq S_U\leq2U+C+\lceil\sqrt U\rceil]
\]

for all sufficiently large \(U\).

Undoing the tilt yields, for some constant \(a>0\),

\[
\Pr_2[S_U\geq2U+C]
\geq
aP_2(z)^U z^{-2U-C-\lceil\sqrt U\rceil}.
\]

The ratio of the latter lower bound to the former upper bound tends to infinity, since \(P_2(z)>P_3(z)\).

Thus the all-correct product fails for all sufficiently large \(U\) at this threshold.

This proves the assertion.

My exact convolution checks give the following ratios of the threshold-two product tail to the threshold-three product tail.

| \(U\) | \(C=2\) | \(C=5\) | \(C=10\) |
|---:|---:|---:|---:|
| 40 | 1.4898 | 1.1800 | 0.5515 |
| 100 | 2.5700 | 2.3103 | 1.6945 |
| 400 | 30.2959 | 29.3249 | 26.8879 |

The general optimal distribution for arbitrary \(U,v,E\) remains open. The theorem rules out the proposed fixed-offset form.

## 8. L1. KL-regularized bandits and RLHF

### 8.1. Version-specific verdicts

| Version and example | Verdict | Basis |
|---|---|---|
| v1 Theorem 3, \(n=4,\eta=1\), unit-norm features | **CONFIRMED AS PRINTED FAILS** | Exact loss \(\log2>1/2\). |
| v2 Theorem 3, same example | **CONFIRMED AS PRINTED FAILS** | The pure label-DP formula is unchanged. |
| Both versions, bounded MLE interpretation | **CONFIRMED AS PRINTED FAILS** | Both estimates belong to the prescribed ball. |
| Both versions, compared differences bounded by one, evaluation features of norm one | **CONFIRMED AS PRINTED FAILS** | Separate training and evaluation contexts give loss \(0.478027>0.416660\). |
| Both versions, every within-context feature difference bounded by one and estimates bounded | **NOT CONFIRMED** | That stronger model admits a proof of the printed constant. |
| Both versions, diameter one and only the true parameter bounded | **CONFIRMED AS PRINTED FAILS** | A separate ten-comparison example gives \(\log2>0.4\). |
| v1 Theorem 1, the note's bandit parameters | **NOT CONFIRMED** | The v1 formula gives \(\delta>1\). |
| v2 Theorem 1, the note's bandit parameters | **DEPENDS ON A READING** | The violation is in the \(D^+\) to \(D\) direction with the constants evaluated at \(D\). |
| v1 Theorem 1, my second bandit pair | **CONFIRMED AS PRINTED FAILS** | Both directed discrepancies exceed the printed value. All counts exceed one. |
| v2 Theorem 1, my second bandit pair | **CONFIRMED AS PRINTED FAILS** | The forward discrepancy alone suffices, even with constants attached to the first dataset. |
| v2 Corollary 1, either bandit example | **NOT CONFIRMED** | Both examples use \(\beta_0=1/2\). The corollary requires \(\beta_0>1\). |

### 8.2. Versions, mechanisms and hypotheses

I checked [2505.18407v1](https://arxiv.org/html/2505.18407v1), dated 23 May 2025, and [2505.18407v2](https://arxiv.org/html/2505.18407v2), dated 15 October 2025.

The arXiv HTML rendering of v2 omits part of Appendix B. I recovered the complete proof from the [v2 text rendering](https://www.alphaxiv.org/abs/2505.18407v2.md), including equations (14), (15), (16) and the final comparison of counts.

Both versions define ordinary DP using add/remove adjacency in the subsequent development. A label neighbour changes exactly one preference bit. Prompts and response pairs stay fixed.

The released object is one sampled action for a fixed evaluation state or prompt.

The RLHF reward is linear, \(r_\theta(x,a)=\theta^\top\phi(x,a)\). The explicit boundedness assumptions are

\[
\max_{x,a}\|\phi(x,a)\|_2\leq1,
\qquad
\|\theta^*\|_2\leq B.
\]

The paper's Section 4.3 uses the logistic likelihood of the reward difference for estimating \(\theta\). Define

\[
x_i=\phi(x_i^{\rm prompt},a_i^1)-
\phi(x_i^{\rm prompt},a_i^2),
\qquad
S=\sum_i x_ix_i^\top,\qquad \Sigma=S+\lambda I.
\]

The action distribution is proportional to

\[
\pi_0(a\mid x)
\exp\left(
\frac{\widehat\theta^\top\phi(x,a)-
\beta_0\|\phi(x,a)\|_{\Sigma^{-1}}}{\eta}
\right).
\]

The policy formula is equation (11) in v1 and equation (13) in v2.

Both Theorem 3 statements claim pure label privacy at

\[
\varepsilon_{\mathrm{print}}=
\frac{2+2e^{2B}}{\eta\lambda_{\min}(S)}.
\]

The displayed MLE definition itself does not impose the bound on the estimate that the Hessian proof uses.

For bandits the reward samples lie in \([0,R]\). The action set is finite. The policy is proportional to

\[
\pi_0(a)
\exp\left(
\frac{\bar r_a-\beta_0/\sqrt{N_a}}{\eta}
\right).
\]

Version 2 imposes \(\sigma\)-regularity of the reference policy. The uniform reference satisfies it with \(\sigma=0\).

The pure part of Theorem 1 requires minimum count above one. The approximate part is presented as allowing arbitrary positive thresholds and weaker coverage.

### 8.3. Modelling choices

| Choice | v1 | v2 | Finding |
|---|---|---|---|
| Single action released | MATCHES THE PAPER | MATCHES THE PAPER | Sections 3.3 and 4. |
| One preference-label flip | MATCHES THE PAPER | MATCHES THE PAPER | Label-DP definitions. |
| Fixed features and response pairs across neighbours | MATCHES THE PAPER | MATCHES THE PAPER | Same public comparison design. |
| One-dimensional linear model | MATCHES THE PAPER | MATCHES THE PAPER | No higher-dimensional restriction. |
| Features \(+1,-1\) | MATCHES THE PAPER | MATCHES THE PAPER | Each has norm one. |
| Comparison difference of norm two | MATCHES THE PAPER | MATCHES THE PAPER | Follows from the permitted feature values. |
| Additional restriction \(\|x_i\|\leq1\) | DIFFERS | DIFFERS | The stated boundedness applies to individual features. |
| Bound on the true parameter | MATCHES THE PAPER | MATCHES THE PAPER | The example sets \(\theta^*=0\). |
| Both fitted parameters inside the ball | MATCHES THE PAPER | MATCHES THE PAPER | The example also satisfies this extra condition. |
| Logistic likelihood of linear reward differences | MATCHES THE PAPER | MATCHES THE PAPER | Section 4.3 and Appendix D. |
| Logistic model using exponentiated reward differences | CANNOT TELL | CANNOT TELL | Section 3.2 prints this different preference-generation expression. |
| Equal reference probabilities | MATCHES THE PAPER | MATCHES THE PAPER | Satisfies regularity. |
| Equal confidence penalties at the evaluation actions | MATCHES THE PAPER | MATCHES THE PAPER | Equal absolute evaluation features. |
| One added bandit observation | MATCHES THE PAPER | MATCHES THE PAPER | Ordinary adjacency. |
| Count one in the original bandit example | MATCHES THE PAPER | MATCHES THE PAPER | Approximate theorem's weak-coverage reading. |
| Minimum count two in my second example | MATCHES THE PAPER | MATCHES THE PAPER | Also satisfies the pure theorem's coverage hypothesis. |
| \(\beta_0=1/2\) in Theorem 1 | MATCHES THE PAPER | MATCHES THE PAPER | The theorem allows positive \(\beta_0\). |
| \(\beta_0=1/2\) in v2 Corollary 1 | CANNOT TELL | DIFFERS | v2 requires \(\beta_0>1\). |
| Computing both directed privacy inequalities using one anchored budget | CANNOT TELL | CANNOT TELL | The statements use dataset-dependent parameters within an ordinary DP definition. |

### 8.4. Theorem 3 counterexample

Use four comparisons of the same two actions.

Take features \(+1,-1\), true parameter zero, a uniform reference, \(\eta=1\), and any \(\lambda>0\).

The first dataset has two positive labels. The second has three.

For \(n\) comparisons with \(k\) positive labels, the log-likelihood derivative is

\[
2k-2n\operatorname{sigmoid}(2\theta).
\]

The second derivative is strictly negative for every finite \(\theta\). So the unique estimates are

\[
\widehat\theta_D=0,\qquad
\widehat\theta_{D'}=\frac12\log3.
\]

Set \(B=\frac12\log3\).

The covariance contribution is \(16\). Both evaluation features have the same confidence penalty. Thus

\[
\pi_D(a_2)=\frac12,\qquad
\pi_{D'}(a_2)=\frac14.
\]

The printed privacy parameter is

\[
\frac{2+2e^{2B}}{16}=\frac12.
\]

The actual ratio is exactly two.

Hence

\[
\boxed{2>e^{1/2}.}
\]

The data have positive probability under the stated preference-generation process with \(\theta^*=0\). The counterexample also applies to maximum likelihood constrained to the ball of radius \(B\).

#### Other readings of the model

Section 3.2 writes the preference probability using the sigmoid of a difference of exponentiated rewards. Section 4.3 and Appendix D use the ordinary reward difference.

Under the Section 3.2 expression used literally as the fitted model, the second estimate in the same example becomes

\[
\operatorname{arsinh}(\log3/2)
=0.5248723915526\ldots
\]

The log action ratio becomes \(0.6567222470424\ldots\). The same \(B=\log3/2\) is admissible, and the printed bound still fails.

If only training differences are restricted to norm one, use separate training and evaluation contexts. Set the training features to \(\pm1/2\) and the evaluation features to \(\pm1\).

With 100 comparisons, 50 versus 51 positive labels, and \(\eta=0.1\), the exact fitted displacement is

\[
\log(51/49).
\]

The log ratio is \(0.478027101552\), exceeding \(0.416659725115\).

If every within-context feature diameter is at most one and both estimates are bounded, the stronger assumptions suffice for the printed constant. Section 8.6 proves this.

If only the true parameter is bounded, even the diameter-one restriction does not suffice.

Take ten comparisons with training and evaluation features \(\pm1/2\). Use eight versus nine positive labels, \(\theta^*=0,B=0,\eta=1\). The two MLEs are \(\log4\) and \(\log9\). The action probability ratio for the second action is two, while the printed parameter is \(4/10\).

A strictly positive, sufficiently small \(B\) gives the same violation.

### 8.5. Failed steps in Appendix D

The proof contains several mathematically separate issues.

**Boundedness.** The Hessian lower bound uses \(\|\theta\|\leq B\) along the interpolation segment. A bound on the generating parameter does not impose this property on the sample MLE.

**Matrix order.** After equation (28) in v1 and equation (33) in v2, the proof applies a Loewner matrix inequality inside a bilinear form involving two different vectors.

From \(A\succeq B\), one can infer

\[
u^\top Au\geq u^\top Bu.
\]

The inequality for \(u^\top Av\) and \(u^\top Bv\) with arbitrary \(v\) does not follow.

This affects the passage leading to equations (29) and (34), respectively.

**Feature differences.** In v1 equation (30) and v2 equation (35), the norm estimate for the comparison difference requires a factor of two under the stated individual feature bound.

The later confidence-penalty analysis itself uses a squared difference bound of four.

**Label changes.** The proof begins with an added record. Its final paragraph treats a label flip through deletion followed by addition.

For a fixed-design label flip, the gradient difference of the negative log likelihood is exactly \(\pm x_i\). Directly using this identity gives the correct sensitivity calculation.

The note correctly diagnoses the size of the missing constant. Its explanation in terms of two separate factors of exactly two is too specific. The matrix-order issue is independent of that constant calculation.

**Appendix naming.** In v1 the generalized Theorem 4 associates the primed pure parameter with the label expression. In v2 its prose and displayed assignments associate the primes differently. This does not change the unambiguous pure formula in the main Theorem 3.

Under the literal v2 Appendix D label parameter, choosing \(\lambda=1,\beta_0=1\) in the four-comparison example gives approximately \(0.280317\). It also falls below \(\log2\).

### 8.6. Complete repaired theorem and proof

Let \(\|\phi(x,a)\|\leq1\), and let \(\|x_i\|\leq2\). Assume

\[
s=\lambda_{\min}\left(\sum_i x_ix_i^\top\right)>0.
\]

Fix a finite action set, a public reference policy, public features, fixed evaluation context, public \(\eta>0\) and a label-independent confidence penalty.

Assume either of the following.

* The two unconstrained logistic MLEs exist and have norms at most \(B\).
* The mechanism uses logistic minimization over the closed Euclidean ball of radius \(B\).

For one label change, releasing one sampled action is pure label-DP at

\[
\boxed{
\varepsilon=
\frac{4(2+e^{2B}+e^{-2B})}{\eta s}.
}
\]

**Proof.**

Write

\[
F_y(\theta)=
\sum_i\{\log(1+e^{x_i^\top\theta})-y_ix_i^\top\theta\}.
\]

For \(\|\theta\|\leq B\),

\[
\nabla^2F_y(\theta)
=\sum_i
\frac{x_ix_i^\top}
{2+e^{x_i^\top\theta}+e^{-x_i^\top\theta}}
\succeq\gamma S,
\]

where

\[
\gamma=(2+e^{2B}+e^{-2B})^{-1}.
\]

Let \(\theta,\theta'\) be the two minimizers and \(d=\theta'-\theta\).

Integrate the Hessian along the segment to get

\[
\gamma s\|d\|^2
\leq
\langle\nabla F_y(\theta')-\nabla F_y(\theta),d\rangle.
\]

The first-order optimality inequalities on the common convex constraint set give

\[
\langle\nabla F_y(\theta),d\rangle\geq0,
\qquad
\langle\nabla F_{y'}(\theta'),d\rangle\leq0.
\]

For unconstrained interior minimizers both gradients vanish.

Therefore,

\[
\begin{aligned}
\gamma s\|d\|^2
&\leq
\langle\nabla F_y(\theta')-
\nabla F_{y'}(\theta'),d\rangle\\
&\leq\|x_i\|\|d\|\\
&\leq2\|d\|.
\end{aligned}
\]

If \(d=0\), the output laws coincide. Otherwise,

\[
\|d\|\leq\frac2{\gamma s}.
\]

Let \(\Delta_a=d^\top\phi(x,a)\). The largest absolute log ratio of normalized exponential weights is at most

\[
\frac{\max_a\Delta_a-\min_a\Delta_a}{\eta}.
\]

This follows because the ratio of normalization constants is a weighted average of the exponentials of the score differences.

The action-feature diameter is at most two. Consequently,

\[
\max_a\Delta_a-\min_a\Delta_a
\leq2\|d\|
\leq\frac4{\gamma s}.
\]

This proves the repaired guarantee.

For the stronger model with every within-context diameter at most one, the training and evaluation factors both become one. The curvature denominator becomes \(2+e^B+e^{-B}\). For \(B\geq0\),

\[
2+e^B+e^{-B}\leq2+2e^{2B}.
\]

Thus the printed constant is sufficient under that stronger model with bounded estimates.

#### Sharpness of the repaired multiplier

For the symmetric two-action construction with even \(n>2\),

\[
t_n=\frac12\log\frac{n+2}{n-2},
\qquad B=t_n.
\]

The supremum of the action log ratio over strictly positive reference policies is \(2t_n/\eta\).

The repaired bound equals

\[
\frac{2+e^{2t_n}+e^{-2t_n}}{n\eta}.
\]

Their ratio tends to one because \(nt_n\to2\).

For fixed \(n\), the supremum over positive reference probabilities is approached as one reference probability tends to zero. It need not be attained.

Each reference policy in the approximating sequence has some finite regularity parameter. This establishes sharpness over the unrestricted family of finite regularity parameters.

The repaired multiplier four is optimal in that uniform sense.

### 8.7. A further consequence for the approximate RLHF statement

The pure counterexample alone does not establish a failure of an approximate inequality with an independently specified positive \(\delta\).

I checked a separate instance.

Use the four training comparisons above, \(\lambda=1\), \(\eta=1\), \(B=\log3/2\). At a second evaluation context choose feature values \(\pm0.9\).

Set \(\beta_0=2000\) and \(c=0.95\). Choose

\[
\lambda_0=\frac{17}{c^2}.
\]

The confidence penalties are equal, so the output ratio is unchanged by increasing \(\beta_0\).

For v2 Theorem 3 and Corollary 3, the stated expression gives

\[
\delta\approx5.85924\cdot10^{-11},
\qquad
\varepsilon\approx0.475000000059.
\]

The discrepancy for the second action is

\[
\frac12-\frac{e^\varepsilon}{1+3^{0.9}}
\approx0.06397273983.
\]

For v1's approximate Theorem 3 expression the corresponding \(\delta\) is approximately \(9.42175\cdot10^{-11}\). The discrepancy remains approximately \(0.06397\).

These approximate inequalities also fail for the displayed parameters and the stated feature domain.

This calculation concerns RLHF. It has no bearing on the additional \(\beta_0>1\) condition in the bandit Corollary 1.

### 8.8. Theorem 1 of the bandit paper

For compact notation let

\[
a(t)=\frac1\eta\left(\frac{4R}{t}+
\frac{\beta_0}{t^{3/2}}\right).
\]

Both versions give the pure parameter \(a(\min_aN_a-1)\), assuming minimum coverage above one.

**Version 1.** For every \(N_0>0\), its approximate part claims

\[
\varepsilon=a(N_0),
\]

\[
\delta=|\mathcal A|\exp\left(
a(N_0)+
\frac{\beta_0}{\eta}
\left(\frac1{\sqrt{N_{\max}}}
-\frac1{\sqrt{N_0}}\right)\right).
\]

**Version 2.** Its approximate part instead claims

\[
\begin{aligned}
C_1&=\frac{\beta_0}{\eta\sqrt{N_{\bar a}(D)-1}},\\
C_2&=\frac R\eta+\sigma+
\frac{\beta_0}{\eta\sqrt{N_{\max}(D)-1}},\\
\delta&=|\mathcal A|\exp\left(
\min(C_1,C_2)-\frac{\beta_0}{\eta\sqrt{N_0+1}}\right),\\
\varepsilon&=a(N_0)-\log(1-\delta).
\end{aligned}
\]

Here \(\bar a\) maximizes the empirical reward plus \(\eta\log\pi_0(a)\) in \(D\).

The two versions have materially different approximate claims.

### 8.9. Rebuilding the note's bandit example

Set \(R=1,\beta_0=1/2,\eta=1/100,N_0=10\), with two arms and a uniform reference.

The first arm has one reward zero. The second has 100 rewards of \(1/100\). Add one reward one to the first arm.

Write \(p,q\) for the probabilities of choosing arm one before and after the addition.

I obtained

\[
p=1.05306173575538123786524305475\cdot10^{-20},
\]

\[
q=0.999999992006690428019923452215.
\]

The v2 privacy parameters are

\[
\delta=0.0000863388426895400258215849810,
\]

\[
\varepsilon=41.5812251726542916330370037448.
\]

Then

\[
q-e^\varepsilon p
=0.987951006673985959871613657781.
\]

The inequality fails with the displayed parameters used for the pair.

The reverse comparison using the first dataset's arm-two event is vacuous with this large \(\varepsilon\).

If the parameter is evaluated afresh at \(D^+\) for the reverse direction, the best arm has changed and the resulting bound is vacuous.

This is why my verdict for the precise original example is **DEPENDS ON A READING**.

For v1 this example gives approximately \(4.61\cdot10^{13}\) for \(\delta\). It cannot refute v1.

### 8.10. A counterexample resolving the directional and coverage ambiguities

Use two arms and a uniform reference. Set

\[
R=1,\quad
\beta_0=\frac12,\quad
\eta=\frac1{1000},\quad
N_0=400.
\]

Dataset \(D\) contains two observations of arm one with reward zero and 10,000 observations of arm two with reward \(1/100\).

Dataset \(D^+\) adds one observation of arm one with reward one.

The best unpenalized arm changes from two to one.

The arm-one selection probabilities are

\[
p=1.91531847405948345\cdot10^{-156},
\]

\[
q=0.999999999999999994020524019928.
\]

Both datasets have minimum count above one.

| Quantity | v1 | v2 |
|---|---:|---:|
| Printed \(\varepsilon\), evaluated at \(D\) | 10.0625 | 10.062500004254 |
| Printed \(\delta\) | \(9.66559473349\cdot10^{-5}\) | \(4.25397808147\cdot10^{-9}\) |
| \(P_D(a_2)-e^\varepsilon P_{D^+}(a_2)\) | 0.9999999999998598 | 0.9999999999998598 |
| \(P_{D^+}(a_1)-e^\varepsilon P_D(a_1)\) | 0.999999999999999994 | 0.999999999999999994 |

The forward inequality already fails with the constants attached to its first dataset.

This example excludes the interpretation under which the original example failed only because a reverse-direction comparison used the initial dataset's budget.

### 8.11. Failed proof steps and complete repair

**Version 1.** Appendix B equation (12) bounds the probability of low-count arms using the smallest confidence penalty. The arm minimizing the penalty need not maximize the unpenalized score.

For real vectors \(s_a,c_a\),

\[
\max_a s_a-\max_a(s_a-c_a)
\leq c_{\arg\max s}.
\]

There is no general upper bound by \(\min_a c_a\).

The original approximate argument also needs control on both neighbouring output distributions to pass from a low-probability event to a normalized policy comparison.

**Version 2.** Equation (14) correctly uses the maximizing arm in the dataset currently being bounded.

Equation (15) uses a reward-range and reference-policy bound.

The invalid step is the final comparison after equations (14) and (15), where the count of the maximizing arm in \(D'\) is replaced by the count of the maximizing arm in \(D\), decreased by one.

The one-record adjacency relation controls counts of a fixed arm. It does not preserve the identity of the maximizing arm.

**A repaired statement.**

Assume every relevant empirical mean is defined. Alternatively, define the weight of an unobserved arm to be zero. Assume at least one observed arm in every dataset considered.

Let \(D,D'\) be add/remove neighbours. Let \(t>0\), \(\beta_0>0\), \(\eta>0\), and assume the stated reward bound and a positive reference policy.

For \(Z\in\{D,D'\}\), define

\[
s_Z(a)=\bar r_Z(a)+\eta\log\pi_0(a)
\]

on observed arms. Choose a maximizer \(a_Z^*\).

Define

\[
K_Z=
\min\left\{
\frac{\beta_0}{\eta\sqrt{N_Z(a_Z^*)}},
\frac R\eta+\sigma+
\frac{\beta_0}{\eta\sqrt{N_{\max}(Z)}}
\right\}.
\]

Set

\[
d=|\mathcal A|\exp\left(
\max(K_D,K_{D'})
-\frac{\beta_0}{\eta\sqrt{t+1}}
\right).
\]

For \(d<1\) the pair satisfies both directed inequalities with

\[
\boxed{\varepsilon=a(t),\qquad\delta=d.}
\]

This even removes the normalization surcharge in the v2 formula.

A still smaller textual change to v2 is to retain its \(C_2\) bound alone, use the corresponding \(\delta\), and retain the printed \(-\log(1-\delta)\) surcharge. The proof below covers that weaker version too.

**Proof.**

Use the common good set

\[
I=\{a:\min(N_D(a),N_{D'}(a))>t\}.
\]

If \(a\notin I\), adjacency gives \(N_Z(a)\leq t+1\) in both datasets.

For a fixed dataset \(Z\), every bad arm's unnormalized weight is at most

\[
\exp\left(\max_a s_Z(a)/\eta
-\beta_0/(\eta\sqrt{t+1})\right).
\]

The normalization constant is at least the weight of \(a_Z^*\). This gives the first alternative in \(K_Z\).

It is also at least the weight of a most frequently observed arm. The reward range bounds the difference of empirical rewards by \(R\), and reference regularity bounds the log-prior difference by \(\sigma\). This gives the second alternative.

Summing the bad-arm weights proves

\[
P_D(I^c)\leq d,\qquad P_{D'}(I^c)\leq d.
\]

For a good arm with smaller count \(l>t\), adding one bounded observation changes the mean by at most \(R/(l+1)\leq R/t\).

The mean value theorem gives

\[
|l^{-1/2}-(l+1)^{-1/2}|
\leq\frac1{2t^{3/2}}.
\]

Hence the unscaled utility changes by at most

\[
\Delta=\frac{2R}{t}+\frac{\beta_0}{2t^{3/2}}.
\]

The conditional policies on \(I\) are normalized exponential weights on the same support. Their likelihood ratios are at most

\[
e^{2\Delta/\eta}=e^{a(t)}.
\]

Let \(P,Q\) be the original policies. Write \(p=P(I^c)\), \(q=Q(I^c)\), and \(K=e^{a(t)}\).

For any event \(S\), let \(z=Q(S\mid I)\). Then

\[
P(S)\leq p+(1-p)\min(1,Kz),\qquad
Q(S)\geq(1-q)z.
\]

When \(Kz\leq1\),

\[
P(S)-KQ(S)\leq p+(q-p)Kz\leq\max(p,q).
\]

When \(Kz\geq1\),

\[
P(S)-KQ(S)\leq1-(1-q)Kz\leq q.
\]

Both bounds are at most \(d\). Exchange \(P,Q\) for the other direction.

This proves the repaired pairwise result.

A uniform DP statement over a domain follows when the displayed constants are uniformly bounded over its neighbouring pairs.

### 8.12. Other statements

The pure bandit part of Theorem 1 is valid under its positive coverage hypothesis. The same per-arm sensitivity argument, applied to the complete action set, gives the printed pure bound.

The pure exponential-policy lemma holds with a public reference and a uniform bound on utility sensitivity.

The v2 low-probability-set lemma is sufficient when the bad set has the required probability bound on every relevant neighbour. Section 8.11 proves a stronger pairwise statement.

The first direction of Proposition 1 follows by applying add/remove DP twice along the intervening deletion dataset. It gives \((2\varepsilon,(1+e^\varepsilon)\delta)\) replacement DP.

The converse as printed fails for the mechanism releasing dataset size. This mechanism is pure zero-DP under replacement. An insertion changes its output with certainty.

The v2 Proposition 3 conclusion follows from multiplying its two pointwise policy approximation comparisons with the assumed DP inequality.

Neither bandit example tests v2 Corollary 1. I did not establish that corollary independently. The original proof of its parent theorem cannot establish it in full without the additional argument.

I did not verify Theorem 2, the general full-record RLHF bounds, or all utility and composition corollaries.

### 8.13. Prior reports and public wording

I searched the theorem title, its arXiv identifier, statements about the sensitivity constant, counterexamples, corrections and the best-arm dependence.

[2608.26324, Appendix A](https://arxiv.org/html/2608.26324v1) cites the KL-regularization result in its discussion of private alignment. I found no report of either counterexample there.

I found no external erratum or independent publication of these numerical examples in the accessible sources.

Careful public wording:

> Under the individual feature-norm assumption in Section 3.2, the pure label-DP inequality in Theorem 3 of arXiv:2505.18407v1 and v2 fails for four comparisons. The action probability ratio is two and the displayed bound is \(e^{1/2}\). A bound with numerator \(4(2+e^{2B}+e^{-2B})\) holds when the fitted parameters are bounded.

> The approximate bandit inequalities in Theorem 1 of the two versions fail for the specified neighbouring datasets. In v2 the maximizing arm used in the low-probability estimate can change after one observation is added. The reward-range alternative and a calculation using the maximizing arms of both datasets yield valid bounds. These examples do not test the additional hypotheses of v2 Corollary 1.

## 9. L2. Randomized labels followed by Gaussian-private training

### 9.1. Complete theorem

Consider a public design with \(k\) binary labels belonging to a single annotator. Other labels and records may also be present.

Each label independently undergoes randomized response exactly once, with parameter \(\varepsilon_0\geq0\).

Let

\[
p=\frac{e^{\varepsilon_0}}{1+e^{\varepsilon_0}},
\qquad q=1-p.
\]

A training kernel \(M\) receives the perturbed labels and patient input. Its complete output satisfies the following guarantees.

* Changing one perturbed label gives \(\mu_L\)-GDP.
* Changing the patient input while keeping all perturbed labels fixed gives \(\mu_X\)-GDP.

Both guarantees hold uniformly over all other inputs. The parameters are finite and nonnegative.

The observer sees the final training output. The randomized-response labels and their coins are private internal quantities.

Let \(P_i=\binom ki p^iq^{k-i}\) and \(Q_i=\binom ki q^ip^{k-i}\).

**Annotator only.** The exact worst-case profile for simultaneous replacement of up to \(k\) labels is

\[
\boxed{
H_{e^s}\left(
\sum_{i=0}^kP_iN(i\mu_L,1),
\sum_{i=0}^kQ_iN(i\mu_L,1)
\right).
}
\]

**Patient only.** The exact worst-case profile for a patient-input change with labels unchanged is

\[
\boxed{G_{\mu_X}(s).}
\]

**Patient and annotator together.** In fact, the joint result extends to every \(k\geq1\).

For \(\mu_X>0\), set

\[
t_*=\min\left\{\mu_L,\frac{2\varepsilon_0}{\mu_X}\right\}.
\]

For \(\mu_X=0\), set \(t_*=\mu_L\).

The exact worst-case joint profile is

\[
\boxed{
H_{e^s}\left(
\sum_{i=0}^kP_iN(\mu_X+i t_*,1),
\sum_{i=0}^kQ_iN(i t_*,1)
\right).
}
\]

All three worst-case profiles are attained by scalar Gaussian mechanisms. The same attaining mechanism works simultaneously for every \(s\geq0\) within each statement.

This gives an explicit optimizer for the note's \(k=1\) variational formula.

### 9.2. Complete proof

A pair of output distributions satisfies \(\mu\)-GDP precisely when every test \(\varphi\) obeys the Gaussian testing inequality in both directions.

For event probabilities strictly between zero and one, this is equivalent to

\[
\left|\Phi^{-1}(\mathbb E_P\varphi)
-\Phi^{-1}(\mathbb E_Q\varphi)\right|\leq\mu.
\]

The endpoint cases follow by continuity. A zero or unit probability propagates along every edge of finite GDP parameter.

Fix a test \(\varphi\). Average over all randomized-response labels that agree between the original inputs. Their common distribution can be coupled identically.

Orient each differing label so that the first original input is one and the second is zero.

For the \(k\) differing positions, condition on exactly \(i\) perturbed ones. Their positions are uniform among all \(i\)-subsets under either original input.

Two successive uniform subset layers admit a coupling by adding one uniformly chosen missing position. Joint convexity of the testing inequalities preserves the GDP guarantee under this coupling.

Let \(z_i\) be the probit of the resulting test probability for the second patient input. Let \(w_i\) be the corresponding probit for the first patient input.

Then

\[
|z_{i+1}-z_i|\leq\mu_L,\qquad
|w_{i+1}-w_i|\leq\mu_L,\qquad
|w_i-z_i|\leq\mu_X.
\]

The test advantage is

\[
\sum_i\{P_i\Phi(w_i)-e^sQ_i\Phi(z_i)\}.
\]

For fixed \(z\), increasing all \(w_i\) to \(z_i+\mu_X\) respects every constraint. It weakly increases the advantage.

It remains to optimize

\[
F(z)=\sum_i F_i(z_i),\qquad
F_i(u)=P_i\Phi(u+\mu_X)-e^sQ_i\Phi(u)
\]

over the Lipschitz chain \(z\).

#### Annotator only

Put \(\mu_X=0\).

The coefficient

\[
P_i-e^sQ_i
\]

changes sign at most once, from negative to positive, because

\[
P_i/Q_i=e^{(2i-k)\varepsilon_0}.
\]

If all coefficients are nonpositive, the optimum is zero.

Otherwise choose the first positive index \(j\). Fix \(z_j\). The affine chain

\[
\widetilde z_i=z_j+(i-j)\mu_L
\]

has \(\widetilde z_i\leq z_i\) for earlier indices and \(\widetilde z_i\geq z_i\) for later indices.

It therefore weakly increases every summand.

Every such affine chain is realized by adding scalar standard Gaussian noise to \(\mu_L\) times the number of perturbed ones and using an upper-threshold test.

The mixture likelihood ratio is nondecreasing in the observation. To verify this, write the component likelihood as a positive common Gaussian factor times

\[
e^{i\mu_L y-i^2\mu_L^2/2}.
\]

The ratio of the two coefficient sequences \(P_i/Q_i\) is nondecreasing. Cross multiplication of the two sums at \(y_2>y_1\), grouping the pairs \(i>j\), gives nonnegative terms.

Thus the optimal hockey-stick event is an upper threshold. The announced mixture attains the upper bound.

#### Patient only

The perturbed labels have the same distribution under the two neighbouring original inputs.

Condition on this common randomized label vector. The patient guarantee applies for each realization. Mixing preserves GDP.

The scalar mechanism with means zero and \(\mu_X\) that ignores all labels attains the Gaussian profile.

#### Joint change

Suppose \(\mu_X>0\).

The derivative of \(F_i\) satisfies

\[
F_i'(u)=P_i\phi(u+\mu_X)-e^sQ_i\phi(u),
\]

where \(\phi\) is the standard normal density.

The unique maximum occurs at

\[
u_i=
\frac{\log(P_i/Q_i)-s}{\mu_X}
-\frac{\mu_X}{2}.
\]

The sequence \(u_i\) has constant increment \(2\varepsilon_0/\mu_X\). Each \(F_i\) increases below its maximum and decreases above it.

If \(2\varepsilon_0/\mu_X\leq\mu_L\), all individual maximizers form a feasible chain. This gives the stated \(t_*\).

Otherwise, put \(L=\mu_L\). For any feasible \(z\), the sequence \(z_i-u_i\) is strictly decreasing.

If the sequence has both signs, choose an affine chain \(a+iL\) whose intercept lies between the consecutive crossing constraints

\[
u_j-jL\leq a\leq z_j-jL,
\]

\[
z_{j+1}-(j+1)L\leq a\leq u_{j+1}-(j+1)L.
\]

Such an intercept exists. The two lower endpoints are each at most the two upper endpoints. This follows from feasibility of \(z\), the crossing inequalities, and the fact that \(u\) has larger slope.

For every earlier index, the affine replacement lies between \(u_i\) and \(z_i\). For every later index, it lies between \(z_i\) and \(u_i\). Thus no summand decreases.

If all differences have the same sign, anchor the affine chain at the appropriate endpoint individual maximizer. The same inequalities apply.

It follows that a maximizing chain exists with slope \(t_*\).

The Gaussian mechanism

\[
Y=\mu_X X+t_*\sum_{i=1}^k\widetilde y_i+Z,
\qquad Z\sim N(0,1),
\]

where \(X\in\{0,1\}\) indicates the patient input, satisfies both GDP hypotheses.

Threshold tests on \(Y\) realize every affine chain obtained above.

Any test on this Gaussian mechanism is covered by the preceding upper-bound argument. Conversely, its threshold tests achieve the supremum over the affine chains. Thus its hockey-stick divergence equals the worst-case value.

The reversed neighbouring pair gives the same profile by reflection of the real observation about \((\mu_X+kt_*)/2\).

If fewer than \(k\) labels change, the corresponding maximum cannot exceed the \(k\)-label maximum. This follows by embedding its mechanism into the larger experiment and ignoring the extra labels.

This proves all three claims.

### 9.3. One-label closed form

For \(k=1\), let \(A=N(\mu_L,1)\), \(B=N(0,1)\).

The two annotator distributions are \(pA+qB\) and \(qA+pB\).

For \(0\leq s<\varepsilon_0\),

\[
\begin{aligned}
&(pA+qB)-e^s(qA+pB)\\
&=(p-e^sq)
\left(A-\frac{e^sp-q}{p-e^sq}B\right).
\end{aligned}
\]

Taking positive mass gives

\[
\boxed{
\delta_L(s)=(p-e^sq)
G_{\mu_L}\left(
\log\frac{e^sp-q}{p-e^sq}
\right).
}
\]

For \(s\geq\varepsilon_0\), the divergence is zero.

This identity is an elementary signed-measure calculation. It is closely related to [1807.01647v2, Theorem 2](https://arxiv.org/html/1807.01647v2).

### 9.4. Independent numerical results

At \(\delta=10^{-5}\), my root solves gave the following.

| \(k\) | \(\varepsilon_0\) | \(\mu_X\) | \(\mu_L\) | Patient | Annotator | Joint |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 0.5 | 0.5 | 1.993091 | 0.685275 | 2.769213 |
| 1 | 1 | 1 | 1 | 4.377178 | 0.937317 | 5.297178 |
| 1 | 4 | 1 | 1 | 4.377178 | 3.395144 | 8.183015 |
| 10 | 0.5 | 1 | 0.2 | 4.377178 | 1.774590 | 6.507088 |

I separately integrated the positive density differences for four examples. The largest discrepancy with the threshold formula was below \(3\cdot10^{-11}\).

The note's example \(\varepsilon_0=0.5,\mu_X=2,\mu_L=1,s=1\) has

\[
t_*=\frac{2(0.5)}2=\frac12.
\]

Its exact optimizer follows analytically. It is independent of \(s\).

### 9.5. Prior art and clinical interpretation

[1905.02383v3, Theorem 2.14](https://arxiv.org/html/1905.02383v3) gives the \(k\mu\) GDP group bound.

[2403.04867v3, Theorems 3.7 and 3.8](https://arxiv.org/html/2403.04867v3) gives a closely related binomial-mixture construction for subsampling and Gaussian base mechanisms. Its proof uses coupling of groups and aligned one-dimensional Gaussian shifts.

The present theorem has different mixture weights, simultaneous patient and annotator adjacency, and a base mechanism constrained through GDP testing inequalities. The explicit joint optimizer is an additional result.

I found no matching theorem for this full setting.

The patient guarantee assumes that the specified \(\mu_X\) protects the complete change belonging to that patient. A per-example bound does not establish that condition for a patient contributing many records.

The annotator guarantee assumes one randomized draw for each label. Repeated access to the same perturbed label belongs inside the training kernel. Fresh randomized responses at subsequent iterations define a different experiment.

The exact values are worst-case guarantees from the two GDP hypotheses. A particular model with additional structure can have smaller privacy loss.

## 10. L3. Objective perturbation under label privacy

### 10.1. Complete theorem

Let \(x_1,\ldots,x_n\in\mathbb R^d\) be fixed public comparison features. Let \(y_i\in\{0,1\}\).

Fix \(\sigma>0\). Let \(W\sim N(0,\sigma^2I_d)\) be independent of the labels.

Consider

\[
F_{y,W}(\theta)
=\sum_i\left\{
\log(1+e^{x_i^\top\theta})-y_ix_i^\top\theta
\right\}+R(\theta)+W^\top\theta.
\]

The regularizer and constraint set are public.

For an annotator owning the positions \(S\), define

\[
D_S=\max_{s_i\in\{-1,1\}}
\left\|\sum_{i\in S}s_i x_i\right\|_2.
\]

Allow arbitrary replacement of that annotator's label vector.

Every measurable output computed solely from the perturbed objective, public information and independent additional randomness is \(D_S/\sigma\)-GDP.

This includes a measurable minimizer selection whenever the minimum exists and the selection rule depends only on the perturbed objective.

Assume additionally that the domain is \(\mathbb R^d\), that \(R\) is differentiable, that the public part of the objective is strictly convex and differentiable, and that a unique minimizer exists for every perturbation. Assume the minimizer map is measurable.

Releasing the exact minimizer then has exact GDP parameter

\[
\boxed{\mu_S=D_S/\sigma.}
\]

Its exact privacy profile is \(G_{\mu_S}(s)\).

### 10.2. Complete proof

Write

\[
A(\theta)=
\sum_i\log(1+e^{x_i^\top\theta})+R(\theta),
\qquad
V_y=\sum_i y_i x_i-W.
\]

Then

\[
F_{y,W}(\theta)=A(\theta)-V_y^\top\theta.
\]

The entire random objective is a measurable function of \(V_y\) and the public functions.

For neighbouring annotator labels, the difference of the Gaussian means is

\[
\sum_{i\in S}(y_i-y_i')x_i.
\]

The coefficients lie in \(\{-1,0,1\}\).

Every such coefficient vector is a convex combination of sign vectors. The norm of the resulting linear image cannot exceed its largest value at a sign vector.

Conversely, every sign vector is realized by choosing the two complementary binary label assignments on \(S\).

The exact Gaussian sensitivity is therefore \(D_S\).

For equal-covariance Gaussian distributions the exact trade-off parameter is the distance of their means divided by \(\sigma\). One proof rotates the mean difference into the first coordinate. The remaining coordinates have a common independent law. The first-coordinate likelihood ratio gives precisely the Gaussian trade-off function.

The Gaussian statistic \(V_y\) is consequently \(D_S/\sigma\)-GDP. Every allowed release is its postprocessing.

In the unconstrained differentiable case, the first-order equation gives

\[
\nabla A(\widehat\theta)=V_y.
\]

This is a single public recovery map. Hence \(V_y\) is also a postprocessing of the released minimizer.

The data-processing inequality applies in both directions, so the minimizer and the Gaussian statistic have identical binary testing regions for every pair of inputs.

A maximizing sign vector exists because the sign set is finite. Its complementary label pair attains the stated parameter and profile.

This completes the proof.

### 10.3. Scope of exactness

The measurable selection rule must be a function of the public information and perturbed objective. An arbitrary tie-breaking rule allowed to inspect the raw labels separately need not preserve the guarantee.

The unconstrained assumption in the equality theorem matters.

For example, a constraint restricting \(\theta\) to a singleton makes the released minimizer constant. Its exact GDP parameter is zero even if \(D_S>0\).

The same issue is relevant to the cited reward-estimation paper. Its parameter set includes a zero-sum constraint and a norm bound.

The Gaussian statistic always supplies the upper bound. Exact recovery of the whole statistic from that constrained minimizer requires further conditions.

Approximate minimizers obtained by processing only the perturbed objective inherit the bound. An optimization routine that accesses individual unperturbed private gradients outside this representation requires a separate argument.

### 10.4. Theorem 5.2 of 2310.19733

I checked Section 2, Section 5, equation (8), Algorithm 2 and Appendix D.2 of [2310.19733v1](https://arxiv.org/html/2310.19733v1).

Assumption 2.1 bounds the individual features by \(L\). Consequently \(\|x_i\|\leq2L\).

Algorithm 2 writes the loss in averaged form and divides the regularization and noise terms by \(n\). Multiplying its objective by \(n\) gives the sum-loss form needed above.

Its chosen standard deviation is

\[
\sigma=\frac{L\sqrt{8\log(2/\delta)+4\varepsilon}}{\varepsilon}.
\]

This suffices.

Indeed, the Gaussian statistic has parameter at most

\[
\mu=
\frac{\varepsilon}{\sqrt{2\log(2/\delta)+\varepsilon}}.
\]

Put \(a=\sqrt{2\log(2/\delta)}\). Then

\[
\frac{\varepsilon}{\mu}-\frac\mu2
=\frac{a^2+\varepsilon/2}{\sqrt{a^2+\varepsilon}}
\geq a,
\]

since the squared numerator exceeds \(a^2(a^2+\varepsilon)\) by \(\varepsilon^2/4\).

The Gaussian hockey-stick divergence is bounded above by the first Gaussian tail in its expression. Thus

\[
G_\mu(\varepsilon)\leq\Phi(-a)
\leq e^{-a^2/2}=\delta/2.
\]

This establishes the printed privacy guarantee for the stated parameter range.

The direct Gaussian calculation gives smaller sufficient noise.

| \(\varepsilon\) | Exact Gaussian-statistic \(\delta\) at the paper's noise, target \(10^{-5}\) | Exact required Gaussian noise divided by printed noise |
|---:|---:|---:|
| 0.1 | \(1.47475\cdot10^{-9}\) | 0.621081 |
| 1 | \(1.39554\cdot10^{-8}\) | 0.740051 |
| 10 | \(6.45982\cdot10^{-8}\) | 0.852153 |

These are values for the maximum-sensitivity Gaussian statistic. They provide upper bounds for the constrained estimator.

### 10.5. Independent multidimensional check

I used public Gaussian feature matrices in dimensions 1, 2 and 4. I enumerated all sign choices and all coefficients in \(\{-1,0,1\}^4\). The two maxima agreed.

I then solved 40 nonsingular regularized logistic problems in each dimension and recovered the perturbed statistic through the public gradient.

| Dimension | Largest recovery residual |
|---:|---:|
| 1 | \(2.23\cdot10^{-16}\) |
| 2 | \(6.29\cdot10^{-16}\) |
| 4 | \(1.26\cdot10^{-15}\) |

The proof of exactness is independent of this numerical check.

### 10.6. Prior art

I read the relevant theorem statements and mechanism descriptions of both requested recent papers.

[2610.02716v1, 2 October 2026](https://arxiv.org/html/2610.02716v1) analyzes finite gradient descent on a single randomly perturbed objective. Theorem 4.1 and Corollary 4.4 use smoothness, strong convexity and properties of the perturbation-to-iterate map. Its main result concerns general neighbouring empirical objectives.

[2605.05905v2, 30 July 2026](https://arxiv.org/html/2605.05905v2) introduces random quadratic perturbation. Its Theorem 3.1 provides an approximate-DP guarantee with several randomness components. Section 5 compares linear objective perturbation.

[2401.00583, Section 3](https://arxiv.org/html/2401.00583v1) gives refined general-record objective-perturbation analysis and a Gaussian comparison.

The fixed-design label case has a common public nonlinear objective and a private linear coefficient. I found no theorem in those papers giving the exact annotator-level sign-vector sensitivity and the two-way postprocessing equivalence above.

The individual ingredients are established. The full specialization has medium collision risk.

## 11. L4. Exact minimax risk for few annotators

### 11.1. Complete one-annotator theorem

Let \(m\geq1\). Let \(Y_1,\ldots,Y_m\) be independent Bernoulli variables of parameter \(p\in[0,1]\).

The mechanism outputs an estimate of \(p\) and satisfies pure \(\varepsilon\)-DP for arbitrary replacement of the whole \(m\)-label vector.

Define

\[
R_m(\varepsilon)=
\inf_M\sup_{p\in[0,1]}
\mathbb E_p[(M(Y)-p)^2].
\]

For

\[
0\leq\varepsilon\leq
2\operatorname{artanh}(1/\sqrt2)
=\log(3+2\sqrt2),
\]

one has

\[
\boxed{
R_m(\varepsilon)=
\frac{1}{4\cosh^2(\varepsilon/2)}.
}
\]

The minimax mechanism exists for every \(m\). It only needs one label.

**Lower bound.**

Consider the equal prior on \(p=0\) and \(p=1\).

The two input vectors are deterministic. Their output laws \(P_0,P_1\) obey both likelihood-ratio inequalities with factor \(E=e^\varepsilon\).

Under the equal prior, the posterior probability \(T\) that \(p=1\) lies in

\[
\left[\frac1{1+E},\frac E{1+E}\right]
\]

almost surely.

The posterior mean minimizes conditional squared loss. Its Bayes risk is

\[
\mathbb E[T(1-T)]\geq\frac E{(1+E)^2}.
\]

Worst-case risk is at least Bayes risk.

**Upper bound.**

Put

\[
c=\tanh(\varepsilon/2)=\frac{E-1}{E+1}.
\]

Apply randomized response of accuracy \((1+c)/2\) to the first label.

Release \((1+c)/2\) on a positive randomized response and \((1-c)/2\) otherwise.

This is pure \(\varepsilon\)-DP under whole-vector replacement.

Writing \(u=p-1/2\), the squared risk is

\[
\frac{c^2}{4}+(1-2c^2)u^2.
\]

When \(c^2\leq1/2\), the maximum occurs at the endpoints and equals

\[
\frac{1-c^2}{4}
=\frac E{(1+E)^2}.
\]

This matches the lower bound.

At the critical privacy parameter the risk is constant over the whole interval.

For a finite logistic parameter, \(p\in(0,1)\). The supremum is unchanged by continuity. Below the positive cutoff it is approached at the excluded endpoints. At the cutoff it is attained at every interior parameter as well.

### 11.2. General endpoint lower bound

Let \(n\) annotators each contribute \(m\) independent Bernoulli labels. Adjacency replaces all labels of one annotator.

Set \(r=e^{-\varepsilon}\), temporarily using \(r\) for the geometric mechanism's decay parameter.

For every \(m\),

\[
\boxed{
B_n=
\frac1{1+r}
\left[
\frac{r^n}{1+r^n}
+
\frac{1-r}{2}
\sum_{j=1}^{n-1}\frac{r^n}{r^j+r^{n-j}}
\right]
}
\]

is a lower bound on minimax squared risk.

Here is a proof that covers unrestricted real-valued estimates.

Consider a path of deterministic datasets indexed by \(i=0,\ldots,n\). In dataset \(i\), exactly \(i\) annotators provide all-one labels and all others provide all-zero labels.

Adjacent path vertices are user-level neighbours.

Let \(P_i\) be the output law at vertex \(i\).

For any test with acceptance probabilities \(a_i\), the pure-DP inequalities imply

\[
a_{i+1}\leq U(a_i),\qquad
U(x)=\min\{x/r,1-r+rx\}.
\]

Therefore \(a_n\leq U^{\circ n}(a_0)\).

Define the clipped geometric mechanism on counts by

\[
K(i,j)=
\begin{cases}
r^i/(1+r),&j=0,\\
(1-r)r^{|i-j|}/(1+r),&0<j<n,\\
r^{n-i}/(1+r),&j=n.
\end{cases}
\]

For \(r=1\) its two endpoint columns each have mass \(1/2\), with zero interior mass.

Every adjacent ratio is at most \(1/r\). Direct summation gives, for \(1\leq l\leq n\),

\[
K(0,\{l,\ldots,n\})=\frac{r^l}{1+r},
\]

\[
K(n,\{l,\ldots,n\})
=1-\frac{r^{n-l+1}}{1+r}.
\]

These are the breakpoints of the piecewise-linear function \(U^{\circ n}\). Randomizing between consecutive threshold tests covers every intervening segment.

Thus the geometric endpoint pair has the best possible binary testing region permitted by the path.

The binary Blackwell comparison, or the elementary convex-order characterization of the posterior, implies that its Bayes risk under the equal endpoint prior is a lower bound for every permissible output experiment.

The posterior mean for output \(j\) is

\[
t_j=\frac{r^{n-j}}{r^j+r^{n-j}}.
\]

Its Bayes risk equals

\[
\frac12\sum_{j=0}^n
\frac{K(0,j)K(n,j)}{K(0,j)+K(n,j)}.
\]

Substitution gives the displayed \(B_n\).

The experiment comparison is also closely related to [0811.2841v3, Theorem 3.1](https://arxiv.org/html/0811.2841v3), which proves optimality of remapped geometric mechanisms for count queries and monotone losses.

### 11.3. Exact upper bound through the risk polynomial

Use the first label of each annotator. Let \(I\) count the positive labels.

Then

\[
I\sim\operatorname{Bin}(n,p).
\]

Apply the clipped geometric mechanism \(K\) above and release \(t_J\).

This is user-level private for every \(m\).

Its risk is the following explicit polynomial in \(p\):

\[
R_n(p,r)=
\sum_{i=0}^n\binom ni p^i(1-p)^{n-i}
\sum_{j=0}^n K(i,j)(t_j-p)^2.
\]

It satisfies

\[
R_n(0,r)=R_n(1,r)=B_n.
\]

Thus \(R_n(p,r)\leq B_n\) on the whole interval is sufficient for the exact minimax identity for every \(m\).

For \(n=2\), direct symbolic calculation gives

\[
\frac{R_2(p,r)-B_2}{p(1-p)}
=
\frac{3r^5-3r^4-2r^3-6r^2-r+1}
{2(1+r^2)^2}.
\]

The numerator has a unique root \(r_*\) in \((0,1)\).

One proof substitutes \(r=1/(1+t)\) and multiplies by \((1+t)^5\). The resulting polynomial has one coefficient sign change. Its value at zero is negative and its leading coefficient is positive.

Therefore

\[
\varepsilon_2^*=-\log r_*
=1.151284948280254\ldots.
\]

The value \(\log(10)/2\) is approximately \(1.151292546497023\). They differ by approximately \(7.60\cdot10^{-6}\).

For every \(m\) and every \(\varepsilon\leq\varepsilon_2^*\), the minimax risk is exactly \(B_2\).

### 11.4. Exact certificates for the other tabulated central-model cases

I verified the following cutoffs by a polynomial-sign argument. These are cutoffs for the endpoint-posterior geometric estimator to establish the exact minimax value for every \(m\).

| \(n\) | Certified lower endpoint for \(e^{\varepsilon_n^*}\) | Certified upper endpoint | \(\varepsilon_n^*\), approximately |
|---:|---:|---:|---:|
| 1 | 5.828427124 | 5.828427125 | 1.762747174 |
| 2 | 3.162253632 | 3.162253633 | 1.151284948 |
| 3 | 2.242031164 | 2.242031165 | 0.807382225 |
| 4 | 1.865261406 | 1.865261407 | 0.623401207 |
| 5 | 1.660830187 | 1.660830188 | 0.507317590 |
| 6 | 1.533695120 | 1.533695121 | 0.427679935 |
| 8 | 1.384819709 | 1.384819710 | 0.325569957 |
| 10 | 1.300696990 | 1.300696991 | 0.262900267 |
| 20 | 1.143569307 | 1.143569308 | 0.134154342 |

Here is the complete certificate method.

Put \(x=2p-1\), \(u=x^2\) and

\[
h_j=2t_j-1.
\]

Set

\[
D(r)=
(1+r)
\prod_{\substack{1\leq l\leq n\\ l\equiv n\pmod2}}
(1+r^l)^2.
\]

This denominator is strictly positive for \(0<r\leq1\).

The polynomial

\[
Y(x,r)=2^nD(r)\,4R_n((1+x)/2,r)
\]

has integer coefficients. Its odd coefficients in \(x\) vanish by symmetry.

Write \(Y=\sum_{a=0}^M y_a(r)u^a\). Then

\[
Y(u,r)-Y(1,r)=(1-u)F(u,r),
\]

where

\[
F(u,r)=\sum_{j=0}^{M-1} f_j(r)u^j,\qquad
f_j(r)=-\sum_{a=j+1}^M y_a(r).
\]

It suffices to prove \(F(u,r)\leq0\) for \(u\in[0,1]\).

With \(N=M-1\), the Bernstein coefficients of \(F(u,r)-F(0,r)\) are

\[
b_i(r)=
\sum_{j=1}^i
f_j(r)\frac{\binom ij}{\binom Nj}
\qquad(1\leq i\leq N).
\]

For each listed \(n\), I constructed these integer or rational polynomials exactly.

For each nonzero \(b_i\), substituting \(r=1/(1+t)\) and clearing powers of \(1+t\) gave only nonpositive coefficients in \(t\).

Thus every \(b_i(r)\leq0\) on \(0<r\leq1\).

Since every Bernstein basis function is nonnegative,

\[
F(u,r)\leq F(0,r).
\]

For \(f_0(r)=F(0,r)\), the same substitution produced exactly one sign change. I checked \(f_0(1)<0\) and evaluated the two rational endpoints in the table with exact arithmetic.

Descartes' rule of signs gives exactly one positive root in \(t\). The stated brackets isolate it.

For \(\varepsilon\) below the corresponding cutoff,

\[
F(0,r)\leq0.
\]

This establishes \(R_n(p,r)\leq B_n\) simultaneously for every \(p\in[0,1]\). Combining with the endpoint lower bound proves the exact minimax result.

The excess-risk polynomial becomes positive at \(p=1/2\) above the cutoff. That establishes failure of this particular estimator to attain the endpoint bound there. I have not established a general impossibility for every alternative estimator and every \(m\) above the cutoff.

The certificate is implemented in `risk.py`. Its coefficient-sign tests and root brackets passed for all nine rows.

### 11.5. A general sufficient interval for all \(n\)

There is also a dimension-independent proof of a smaller sufficient interval.

Define

\[
c=\tanh(n\varepsilon/2),\qquad
b=\tanh(\varepsilon/2).
\]

If

\[
2c^2\leq1,\qquad c^2+ncb\leq1,
\]

then the clipped geometric posterior estimator attains \(B_n\) for every \(m\).

**Proof.**

Set \(x=2p-1\) and \(Z=2t_J-1\). By symmetry take \(x\in[0,1]\).

Write

\[
A(x)=\mathbb E_x Z,\qquad
B(x)=\mathbb E_x Z^2.
\]

The variable \(Z\) lies in \([-c,c]\).

At the endpoint, posterior calibration under the symmetric two-point prior gives \(A(1)=B(1)\).

The function \(Z^2\) increases with \(|J-n/2|\). The clipped symmetric geometric law centered at any interior count puts at least as much mass in every central integer interval as the law centered at an endpoint. This follows by summing its symmetric, decreasing noise probabilities over the interval. Therefore \(B(x)\leq B(1)\).

Two adjacent geometric rows have total variation at most \(b\), by pure-DP likelihood ratios. Their expectations of \(Z\) differ by at most \(2cb\).

Couple a binomial count at parameter \(p\) to the deterministic count \(n\). The expected count difference is \(n(1-p)=n(1-x)/2\). Hence

\[
A(1)-A(x)\leq ncb(1-x).
\]

The risk difference obeys

\[
\begin{aligned}
4(R(x)-R(1))
&=x^2-1+B(x)-B(1)
+2A(1)-2xA(x)\\
&\leq
(1-x)\{-1-x+2c^2+2xncb\}.
\end{aligned}
\]

The expression in braces is affine in \(x\). The two displayed hypotheses make it nonpositive at both endpoints. It is therefore nonpositive everywhere.

This proves the sufficient interval.

The named gap for the general sharp cutoff is a proof of the appropriate risk-polynomial inequalities for arbitrary \(n\), together with the necessity statement beyond the cutoff if the threshold is intended to characterize every estimator.

### 11.6. Prior art

[0811.2841v3](https://arxiv.org/html/0811.2841v3) supplies the geometric mechanism and its optimal-remapping principle.

[2502.17515](https://arxiv.org/html/2502.17515v1) studies user-level private RLHF and rate guarantees.

[2611.28460v1](https://arxiv.org/html/2611.28460v1) studies user-level stochastic convex optimization and mean estimation under moment assumptions. Its Theorems 3.1 and 3.5 concern rate bounds under sample-size and privacy conditions.

I found no exact finite-sample cutoff or equality for all \(m\) in those sources.

I did not independently certify the note's local-model numerical cutoffs.

## 12. L5. Optimal release of rankings

### 12.1. Complete theorem

A single annotator ranks \(K_i\) alternatives at each of \(N\) prompts. The input is a ranking profile

\[
X\in\prod_{i=1}^N S_{K_i}.
\]

Adjacency permits replacing the entire profile. The mechanism satisfies pure \(\varepsilon\)-DP.

The output may be any assignment of pairwise labels, including inconsistent assignments.

Loss is the total number of incorrectly released pair labels.

Define

\[
J=\sum_i\binom{K_i}{2},\qquad
\sum_{j=0}^JA_jq^j
=\prod_{i=1}^N\prod_{l=1}^{K_i}
(1+q+\cdots+q^{l-1}).
\]

Then the exact minimum of the worst-case expected loss is

\[
\boxed{
L(E)=
\min_{0\leq t\leq J}
\frac{\sum_{j=0}^J jA_j
[1+(E-1)\mathbf1_{j\leq t}]}
{\sum_{j=0}^J A_j
[1+(E-1)\mathbf1_{j\leq t}]}.
}
\]

The minimum is attained by a mechanism supported on ranking profiles. It assigns weight \(E\) inside a Kendall-distance ball and weight one outside.

### 12.2. Proof

Fix an output \(y\). Its probabilities as the input varies form a column of the privacy kernel.

A nonzero column can be divided by its smallest entry. Its normalized entries then lie in \([1,E]\).

Let \(F_y\) denote the Hamming loss against \(y\) under a uniform input ranking profile.

For any \(u\),

\[
\mathbb E[w(F_y-u)]
\geq
\mathbb E[F_y-u]-(E-1)\mathbb E[(u-F_y)_+].
\]

The right side is attained by choosing weight \(E\) below \(u\) and one above \(u\).

Thus the smallest possible weighted mean for this column is the unique zero of

\[
u-\mathbb EF_y+(E-1)\mathbb E[(u-F_y)_+].
\]

To compare columns, regard every output assignment at one prompt as a tournament \(T\). Let \(F_T\) count its backward edges in a uniformly random ranking.

Let \(I_K\) be the inversion count of a uniform permutation on \(K\) elements.

For every convex function \(\psi\),

\[
\mathbb E\psi(F_T)\leq\mathbb E\psi(I_K).
\]

Prove this by induction on \(K\). Condition on the last vertex \(v\).

The loss becomes

\[
d_T^+(v)+F_{T-v}.
\]

Induction bounds its expected convex loss by

\[
\frac1K\sum_v
\mathbb E\psi(d_T^+(v)+I_{K-1}),
\]

where the auxiliary inversion count is independent of \(v\).

For any set of \(s\) vertices, its sum of outdegrees is at most

\[
\binom s2+s(K-s)
=\sum_{j=K-s}^{K-1}j.
\]

The sum of all outdegrees is \(K(K-1)/2\).

Thus the degree vector is majorized by \((0,1,\ldots,K-1)\).

Apply the convex majorization inequality to

\[
z\longmapsto\mathbb E\psi(z+I_{K-1}).
\]

The resulting upper bound is

\[
\frac1K\sum_{j=0}^{K-1}\mathbb E\psi(j+I_{K-1})
=\mathbb E\psi(I_K),
\]

by insertion of one element into a uniform ranking.

This establishes the induction.

Independent addition preserves convex order. Apply the argument successively to each prompt and use the hinge function \((u-z)_+\).

All columns have mean \(J/2\) before weighting. Ranking columns have maximal hinge expectation, so their minimal weighted mean is smallest.

Summing the resulting column inequalities proves the uniform-prior lower bound. Worst-case loss dominates uniform-prior loss.

For a ranking output, the count of ranking inputs at each distance \(j\) is \(A_j\). Reversing the roles of input and output gives the same counts. Therefore the proposed kernel has an input-independent normalizer.

Every likelihood ratio is at most \(E\). Every input has the same expected loss. This gives equality with the lower bound and proves attainment.

For \(\varepsilon>0\) and \(J\geq2\), the distance-exponential rule with weights \(e^{-\varepsilon j/J}\) is strictly inferior. Its intermediate weights lie strictly between the extremal allowed values. The column minimization above requires extremal weights away from an optimal-mean tie. For \(J=2\), its intermediate distance has positive weight and the optimal mean is strictly below one. For \(J>2\), more than one intermediate distance has positive mass, so they cannot all be tied with the optimal mean.

At \(\varepsilon=0\), both rules reduce to input-independent release. For \(J=1\), both give binary randomized response.

### 12.3. The 24 exact values

Each entry contains the optimal expected number of wrong pair labels followed by one minimizing radius.

| Alternatives per prompt | Prompts | \(E=2\) | \(E=3\) | \(E=10\) | \(E=50\) |
|---:|---:|---:|---:|---:|---:|
| 2 | 1 | \(1/3\ (0)\) | \(1/4\ (0)\) | \(1/11\ (0)\) | \(1/51\ (0)\) |
| 2 | 2 | \(4/5\ (0)\) | \(2/3\ (0)\) | \(4/13\ (0)\) | \(4/53\ (0)\) |
| 2 | 3 | \(5/4\ (1)\) | \(9/8\ (1)\) | \(12/17\ (0)\) | \(4/19\ (0)\) |
| 3 | 1 | \(11/9\ (1)\) | \(13/12\ (1)\) | \(3/5\ (0)\) | \(9/55\ (0)\) |
| 3 | 2 | \(128/49\ (2)\) | \(74/31\ (2)\) | \(16/9\ (1)\) | \(304/281\ (1)\) |
| 3 | 3 | \(437/108\ (4)\) | \(211/56\ (3)\) | \(85/28\ (3)\) | \(3030/1441\ (2)\) |

I independently enumerated every input profile and every binary output vector in all 24 cases. I verified the minimum weighted column value in exact arithmetic. For \(K=3,N=3\), this includes 216 input profiles and all 512 possible output assignments.

The 24 calculations confirm the earlier theorem. I found no additional mathematical theorem arising from these particular numerical values.

### 12.4. Prior art

[2605.02319v2, Theorems 5 and 11 and Corollary 12](https://arxiv.org/html/2605.02319v2) establishes the general extremal-channel and symmetry framework for pure local DP.

[2612.28090v1, Theorem 1](https://arxiv.org/html/2612.28090v1) gives a halfspace characterization of active high sets in an optimal private testing problem.

The earlier [extremal mechanisms result](https://arxiv.org/abs/1407.1338) also establishes the importance of staircase likelihood structures.

The special tournament convex-order argument includes inconsistent pair-label outputs. I found no matching ranking-release result covering that step in the searched sources.

## 13. The clinical case and the reading record

### 13.1. Table VII of 2603.03054v2

I read the training description, privacy definitions, patient-level discussion, privacy-accounting text and Appendix B Table VII of [2603.03054v2, 7 March 2026](https://arxiv.org/html/2603.03054v2).

The training description says PPO uses prompts derived from the dialogue corpus used by the other stages. It says that both the actor and critic receive DP-SGD treatment.

The displayed composition equation is

\[
\varepsilon_{\mathrm{total}}=
\varepsilon_{\mathrm{SFT}}+
\varepsilon_{\mathrm{RM}}+
\varepsilon_{\mathrm{PPO}}.
\]

The first block of Table VII contains the following entries.

| Stage | Examples | Sampling rate | Steps | Noise multiplier | Reported \(\varepsilon\) | Reported \(\delta\) |
|---|---:|---:|---:|---:|---:|---:|
| SFT | 174,957 | \(2.2863\cdot10^{-5}\) | 131,217 | 0.5640 | 1.00 | \(10^{-5}\) |
| RM | 27,410 | \(7.2966\cdot10^{-5}\) | 41,115 | 0.7642 | 1.00 | \(10^{-5}\) |
| PPO | 25,968 | \(3.9063\cdot10^{-3}\) | 7,680 | 3.7891 | 1.00 | \(10^{-5}\) |

The block is labelled with total \(\varepsilon=1\).

Substituting the three reported stage values into the displayed addition equation gives \(3\). The two printed descriptions are arithmetically inconsistent under that equation.

Ordinary sequential composition of three \((1,10^{-5})\) guarantees gives the valid bound \((3,3\cdot10^{-5})\). Under the conditional stage hypotheses of `pipeline_touched_sharp`, the corresponding second parameter can be bounded by

\[
1-(1-10^{-5})^3=0.000029999700001.
\]

The paper also discusses composition through an RDP accountant at a fixed target \(\delta\). Per-stage converted values alone do not determine that accountant's composed result.

The paper specifies example-level adjacency by default. Its group-aware train, validation and test splitting does not establish that the three private training stages use disjoint privacy units.

I could not verify the complete stage-level dataset overlap, the actor and critic allocation inside the reported PPO number, or a full reproducible composed accountant from the table.

I did not establish an actual privacy violation or an incorrect noise calibration. The arithmetic comparison is the verifiable finding.

### 13.2. Local material read

I read both research notes in full.

I inspected the relevant sections of the following local material.

* Section 1 of the supplied Chinese audit document.
* Section 6 of `scan2_groups_auditing.md`.
* `codex_scan6_audit_check.md`, particularly the user-level transport formulation and \(k=2\) score argument.
* `codex_scan5_post_check.md`, particularly Sections 1.1 through 1.6 on ranking columns, tournaments and attainment.
* `codex_scan7_lean_audit_b1.md`, particularly the audit model, exact-bound domain and novelty discussion.
* `codex_scan7_lean_audit_b4.md`, Sections 2.1 and 2.3, for the version and modelling-choice verdict format.

I checked the relevant definitions and theorem statements in the seven named auditing files and the seven named post-training files. I inspected the GDP testing, normal CDF and Gaussian-profile declarations relevant to L2.

I read the important implementation passages of `mean_user.py`, `users3.py`, `fdp.py`, `kl_rlhf.py`, `kl_bandit_clean.py`, `units_exact.py`, `minimax.py`, and `rank_small.py`. I also inspected the recorded minimax output and the source directory inventories.

I did not reread every line of the previous reports, every Lean proof, or all the exploratory scripts and output files. I did not rerun the original authors' numerical programs.

### 13.3. External material read

The following descriptions distinguish the material I inspected from sources found through search.

| Source | Material read |
|---|---|
| [2305.08846v1](https://arxiv.org/html/2305.08846v1) | Algorithm 4, Figure 11 text, limitations and approximate-DP discussion. |
| [2410.22235v1](https://arxiv.org/html/2410.22235v1) | Theorem 9, its proof, surrounding discussion, Algorithm 3 and statements of Theorem 10 and Lemma 11. |
| [2509.08704v1](https://arxiv.org/html/2509.08704v1) | Relevant privacy and audit definitions, mechanism, decoder, complete Theorem 1 proof, and order-statistic statements. |
| [2509.08704v2](https://arxiv.org/html/2509.08704v2) | Corresponding definitions, Theorem 1, complete Appendix C-C, Assumption 1, counterexample, score quantiles, extracted-count theorem and Lemma 6 proof. |
| [2505.18407v1](https://arxiv.org/html/2505.18407v1) | Relevant model and adjacency definitions, policy equations, Theorems 1, 3 and 4, Lemma 1, Appendices B and D. |
| [2505.18407v2](https://arxiv.org/html/2505.18407v2) | Corresponding model, hypotheses, policy equations, theorems, corollaries and relevant proofs. I used the [second text rendering](https://www.alphaxiv.org/abs/2505.18407v2.md) for the complete Appendix B. |
| [2503.07199v4](https://arxiv.org/html/2503.07199v4) | Audit-efficacy scope, main theorem statements, and all-or-nothing discussion. |
| [2501.17750v1](https://arxiv.org/html/2501.17750v1) | Transmission model and Theorems 3 and 4. |
| [2606.12733v2](https://arxiv.org/html/2606.12733v2) and [v3](https://www.alphaxiv.org/abs/2606.12733v3.md) | Model, main Gaussian approximation statements, related-work discussion and scope. The v3 arXiv HTML was unavailable. |
| [2310.19733v1](https://arxiv.org/html/2310.19733v1) | Label-DP definition, boundedness assumptions, loss, Algorithm 2, Theorem 5.2, approximate-solution discussion and the density argument in Appendix D.2. |
| [2610.02716v1](https://arxiv.org/html/2610.02716v1) | Objective-perturbation setup, finite-iteration privacy theorem, diffeomorphism result and theorem inventory. |
| [2605.05905v2](https://arxiv.org/html/2605.05905v2) | Mechanism description, privacy theorem, linear objective-perturbation comparison and theorem inventory. |
| [2401.00583v1](https://arxiv.org/html/2401.00583v1) | Objective-perturbation theorem statements, Lemma 3.4 and approximate-minimum discussion. |
| [1905.02383v3](https://arxiv.org/html/1905.02383v3) | Gaussian mechanism, binary experiment comparison, profile duality, exact profile and group privacy statements. |
| [1807.01647v2](https://arxiv.org/html/1807.01647v2) | Advanced joint convexity theorem. |
| [2403.04867v3](https://arxiv.org/html/2403.04867v3) | Group-amplification coupling, Theorems 3.7 and 3.8 and their Gaussian specialization. |
| [0811.2841v3](https://arxiv.org/html/0811.2841v3) | Geometric mechanism and main optimal-remapping theorem. |
| [2611.28460v1](https://arxiv.org/html/2611.28460v1) | Problem, moment assumptions, mean-estimation upper and lower theorem statements, user-count discussion. |
| [2605.02319v2](https://arxiv.org/html/2605.02319v2) | Pure local-DP characterization, symmetry theorem, Corollary 12 and adjoining remarks. |
| [2612.28090v1](https://arxiv.org/html/2612.28090v1) | Problem definition, halfspace theorem and related algorithm statements. |
| [2603.03054v2](https://arxiv.org/html/2603.03054v2) | Data preparation, stage privacy, composition, example and patient adjacency, accounting appendix and Table VII. |
| [2608.26324v1](https://arxiv.org/html/2608.26324v1) | Relevant citation of the KL-regularized alignment paper and discussion of sensitivity. |
| [2602.06518v2](https://arxiv.org/html/2602.06518v2), [2603.12142v1](https://arxiv.org/html/2603.12142v1), [2612.30256v1](https://arxiv.org/html/2612.30256v1), [2506.16666v3](https://arxiv.org/html/2506.16666v3) | Abstracts, theorem inventories or relevant passages concerning audit scope. |
| [2502.17515v1](https://arxiv.org/html/2502.17515v1), [2606.09161v2](https://arxiv.org/html/2606.09161v2) | Problem descriptions and relevant theorem inventories. |
| [2610.27021](https://arxiv.org/abs/2610.27021), [1601.06426](https://arxiv.org/abs/1601.06426) | Abstracts. |

I also searched for independent reports of the two disputed papers, exact one-run limits, user-level Hamming distortion, private Bernoulli minimax risk, label-dependent objective perturbation, Gaussian mixture amplification and private ranking release.

I did not read all the papers in full. The table specifies the portions used.

### 13.4. Not read

* eprint.iacr.org.
* OpenReview.
* Project Euclid.
* The PDF linked from the few-run auditing internship listing.
* Google Scholar citation results.
* The authors' implementation repositories.
* Conference or journal versions where I used only the specified arXiv version.
* The complete full-text proofs of every neighbouring prior-art result.
* A complete original accounting configuration or training implementation for the clinical paper.

No PDF or downloaded paper was saved by my review scripts.

The **NOT FOUND** verdicts express the result of the searches and reading described here. They carry no guarantee of priority.

### 13.5. Independent calculation files

| File in the permitted scratch directory | Purpose |
|---|---|
| `printed.py` | Exact rational Q4 experiments and 85-digit L1 examples. |
| `lp.py` | Exact primal and dual verification for audit and user-level LPs, ranking certificates, and product-tail convolutions. |
| `interval.py` | Exact all-budget transport certificates for \(k\leq20\). |
| `risk.py` | Exact polynomial signs and root isolation for L4. |
| `curves.py` | Gaussian privacy inversion, Gaussian-mixture integration, objective inversion and symbolic risk calculations. |
| `limits.py` | Independent evaluation of critical-profile and Gaussian asymptotic formulas. |
| `flow.py` | Exploratory restricted transport calculations. |
| `page.py` | In-memory extraction of public HTML using BeautifulSoup. |

The exploratory restricted transport calculations do not constitute a proof of Q5. The verified general-form finite certificates are those in `interval.py`.

## 14. Ranking as Lean targets

The proof-length estimates are approximate. They assume reuse of the existing probability, privacy, finite-sum and Gaussian libraries. I did not compile Lean code during this review.

| Rank | Target | Importance | Collision risk | Estimated Lean lines | Complete proof in this report |
|---:|---|---|---|---:|---|
| 1 | Q1. Universal level-power inequality, full profiles and independent repetitions | Very high | Medium | 120 to 250 | Section 2.2 |
| 2 | L2. Exact randomized-label and patient curves, including the explicit joint optimizer | Very high | Low to medium | 600 to 1,200 | Section 9.2 |
| 3 | Q3. Sufficiency of all Theorem 9 inequalities for monotone scores | High | Low to medium | 500 to 950 | Section 3 |
| 4 | L3. Exact annotator GDP of the Gaussian sufficient statistic and recoverable minimizer | High | Medium | 180 to 400 | Section 10.2 |
| 5 | Q2. Finite profile infimum, positive-profile limit and critical-profile correction | High | Low | 450 to 900 | Section 4 |
| 6 | L1. Pure label-DP counterexample and sharp repaired logistic bound | High | Medium | 300 to 600 | Sections 8.4 and 8.6 |
| 7 | Q5. Exact approximate-DP user mean through a transport certificate | High | Low | 300 to 650 for the reduction and fixed cases | Sections 6.2 to 6.4 |
| 8 | L4. One-annotator minimax identity and the general geometric endpoint lower bound | Medium to high | Low to medium | 300 to 650 | Section 11 |
| 9 | L5. Optimal ranking release, including inconsistent outputs | Medium to high | Medium | 500 to 1,000 | Section 12.2 |
| 10 | Q4. Filtered counterexample satisfying the pre-filter assumption and conditional repair | Medium | Medium | 250 to 500 | Sections 5.5 and 5.7 |
| 11 | Q6. Impossibility of a universal fixed-offset threshold | Medium | Low | 300 to 600 | Section 7.2 |
| 12 | Q1. Asymptotic sharpness for ideal Gaussian audits | High | Medium | 400 to 800 beyond the basic ceiling | Section 2.4 |
| 13 | L1. Bandit counterexamples and repaired low-probability-set inequality | Medium | Medium | 300 to 550 | Sections 8.9 to 8.11 |
| 14 | L4. Exact polynomial certificates for the tabulated larger \(n\) | Medium | Low | 400 to 900 plus finite certificates | Section 11.4 |
| 15 | Q4. Unconditional common-coin counterexample | Medium | High | 80 to 180 | Section 5.4 |

The first six entries have complete mathematical statements and proofs above.

Q1 has the shortest route to a result concerning the validity of an arbitrary user-level fine-tuning audit. Its universal inequality does not require a particular attack or score distribution.

L2 supplies separate privacy guarantees for clinical text and clinician preference labels. Its joint optimizer also covers multiple changed labels. This extends the existing `full_of_label_input_gdp` and `rrLabels_exact` results to a setting where the training mechanism operates on privately randomized labels.

Q3 gives the exact small-dimensional optimization problem for an entire privacy curve. Its proof uses only finite combinatorics after the trade-off/profile correspondence.

L3 directly uses the existing exact Gaussian-mechanism result. Its equality theorem has the additional recovery hypothesis. The constrained estimator in the cited paper inherits the upper bound.

Q2 includes a necessary boundary distinction. A formal statement covering every continuous profile with the original limit would be false.

L1 has an exact four-observation witness and a general corrected theorem. The corrected theorem needs explicit control of the estimates. Its multiplier is sharp over the stated family.

For Q5, the outstanding arbitrary-dimension existence assertion is precisely the transport array of Section 6.3. The finite all-budget result through 20 bits per user and the proof of the reduction do not depend on resolving that assertion.