# codex review (lean audit b5: one-run audits against a whole privacy curve), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review; they differ from the line numbers in this repository. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Finding |
|---|---|---|
| Q1. Audit model | OK | Independent executions, a fixed input protocol and universal null validity are represented faithfully. |
| Q1. Universal power ceiling | OK | The main inequality agrees with Section 2 of the reference report. |
| Q1. Full profile ceiling | PROBLEM | The module docstring omits the domain of the infimum and the zero denominator convention. |
| Q1. Sharpness | PROBLEM | The Lean theorem is substantive. The prose needs the positive level restriction and the range of \(d\). |
| Q1. Gaussian example | OK | All three inequalities hold. Independent numerical calculations confirm them. |
| Q1. Interpretation and proof | PROBLEM | The prose overstates the consequences of the ceiling and the effect of mixing on the minimum privacy profile. |
| Q1. Prior art | OK | The partly known verdict is appropriate. The unread document is explicitly disclosed. |
| Q3. Printed Theorem 9 | OK | The formula in `theorem9Region` agrees with arXiv 2410.22235v1. |
| Q3. Modelling table | PROBLEM | Adjacency, symmetry, the guess cap and the count distribution need further qualification. |
| Q3. Exact maxima | OK | The sets describe the intended optimization problems. Both maxima are attained. |
| Q3. Finite program | PROBLEM | The profile formulation has infinitely many constraints. The trade-off formulation is finite. |
| Q3. Proof description | PROBLEM | The likelihood, reverse contributions and complementary inequality need more precise descriptions. |
| Q3. Nonmonotone scores | PROBLEM | The numerical evidence is described too generally. The limitation is genuine. |
| Q3. Comparison with Algorithm 3 | PROBLEM | The attribution is present. The numerical status and limited scope of the comparison need to be explicit. |
| Q3. Novelty | OK | The partly known verdict agrees with Section 3.6 of the reference report. |
| Q2. Finite infimum theorem | PROBLEM | The Lean theorem is correct. The module docstring omits essential domain restrictions. |
| Q2. Finite counterexample | OK | The maximum is \(29/32\). The infimum bound is \(15/16\). The gap is \(1/32\). |
| Q2. Counterexample to the limit | OK | The theorem refutes the research note for every \(1/2<c<1\). The source of the claim is identified correctly. |
| Q2. Corrected limit | OK | The theorem covers \(r=m\), including the supremum over mechanisms and auditors. |
| Q2. Profile terminology | PROBLEM | The proof description confuses a privacy budget with the minimum privacy profile. |
| Q2. Gaussian example | OK | All three rational bounds are verified in Lean and agree with independent calculations. |
| Q2. Results from the reference report | PROBLEM | The asymptotic assumptions and the integer threshold convention need clarification. |
| Q2. Prior art and the word “naive” | OK | The attribution is confirmed in Section 2 of arXiv 2410.22235v1. The rejection rule needs to be specified. |
| All three files. Axioms and compilation | OK | All three files pass individual Lean checks. All 46 axiom checks use only the standard three axioms. |

## 1. Verification record

I used `reviews/codex_scan8_audit_check.md`, Sections 2, 3 and 4, as the mathematical reference. I also inspected the relevant declarations in `DPLean/Auditing/OneRun.lean` and the original research note `scan8_audit_approx_exact.md`.

I checked each of the three requested files individually with the specified Lean options. All three checks finished successfully.

I imported the three modules together in `scratch/night8/codex_l8_b5/Checks.lean`. I ran 46 `#print axioms` commands, including every main theorem named in the module docstrings.

Every result reported exactly the following dependencies.

```lean
[propext, Classical.choice, Quot.sound]
```

There were no additional axioms, `sorryAx` dependencies or native evaluation axioms.

I also checked five supplementary statements in `scratch/night8/codex_l8_b5/Scope.lean`. These include the numerical factor 19, the empty infimum, a feasible vector for a nonmonotone objective, nonemptiness of `auditPowers`, and finite attainment using the two audit modules together.

I made no changes outside the permitted scratch directory. I did not run `lake build`.

## 2. PowerCeiling.lean

### 2.1. The audit model

**Verdict: OK.**

File `DPLean/Auditing/PowerCeiling.lean`, lines 79 to 114 and 179 to 229.

The structure `Audit` has the correct components.

| Component | Lean representation | Assessment |
|---|---|---|
| Random audit state | `law`, `isProb` | A probability distribution fixed before execution. |
| Inputs | `input`, `measurable_input` | An arbitrary measurable joint input protocol. |
| Independent executions | `Measure.pi` in `Audit.rejectProb` | Conditional independence given the audit state. |
| Randomized test | `reject`, `measurable_reject` | An arbitrary measurable rejection probability. |
| Probability range | `ℝ≥0∞`, `reject_le_one` | Values between zero and one. |
| Universal validity | `Audit.ValidAt` | Every Markov kernel satisfying the specified DP guarantee. |
| Full profile validity | `Audit.ValidOn` | Every Markov kernel satisfying all specified budgets simultaneously. |

The execution law is

\[
\int_\Theta
\int_{\Omega^R}
A(\theta,y)
\prod_{i=1}^R M(x_i(\theta))(dy_i)
\,dP(\theta).
\]

This is the experiment in Section 2.1 of the reference report.

The inputs may be identical, independent, or correlated through the audit state. The outputs are independent conditional on that state. Reusing random secret inputs can create unconditional dependence between outputs.

The model excludes inputs chosen from earlier outputs. Lines 55 to 57 disclose the adaptive limitation.

`Audit.ValidAt` quantifies over all kernels on the fixed input and output spaces, with the fixed adjacency relation. Its hypothesis is the intended universal level condition. It assumes no power bound against the alternative.

The null class is inhabited in every ordinary instance. An input-independent kernel satisfies the DP requirement for nonnegative \(\varepsilon_0\). The proof constructs such a law from `M s₀` at lines 200 to 204.

**Proposed replacement for lines 11 to 15**

> Fix the input space, output space, adjacency relation and distribution of the audit state. The state determines all \(R\) inputs before execution. Conditional on the state, the mechanism runs independently at these inputs. The auditor may use any measurable randomized test of the state and the outputs. The test has level \(\alpha\) if its rejection probability is at most \(\alpha\) for every Markov kernel on these spaces satisfying the stated privacy guarantee.

### 2.2. The main inequalities

**Verdict: OK.**

Lines 129 to 141 prove that `profile` is the smallest admissible privacy slack at the specified parameter.

Lines 197 to 229 prove

\[
P_M(\mathrm{reject})
\leq
\min\left\{
1,\alpha\max\left(1,
\frac{\delta_M(\varepsilon_0)}{\delta_0}\right)^R
\right\}.
\]

The hypotheses are exactly the substantive ones expected from Section 2.1.

* \(\varepsilon_0\geq0\).
* \(\delta_0>0\).
* The audit is universally valid.
* \(M\) is a Markov kernel.

The theorem also accepts \(R=0\). This harmless extension does not weaken the stated result for \(R\geq1\).

Lines 254 to 257 give the uncapped one-run inequality.

Lines 261 to 269 prove the necessary ratio condition for any lower bound \(\beta\) on power with \(\beta>\alpha\).

Lines 336 to 358 give the finite-secret specialization. Here `secret_power_le` uses any certified upper budget \(\delta\) for \(M\). It does not require computing the minimum profile.

There is a degenerate branch at lines 343 to 344 for an empty secret-vector type. The average then evaluates to zero in Lean. The ordinary audit model with a nonempty alphabet is unaffected.

**Proposed replacement for line 27**

> `secret_power_le` gives the one-run bound for uniformly distributed independent secrets over a finite nonempty alphabet. It applies to any measurable rejection event depending on the secret vector and the output, using any certified privacy budget \(\delta\) for the alternative.

### 2.3. The full profile and the mixture

**Verdict: PROBLEM in the prose.**

Lines 24 to 25, 43 to 46, 150 to 162 and 231 to 250.

The definition of `profileFactor` is correct. It takes the infimum over nonnegative \(\varepsilon\) where the alternative profile is strictly positive.

This restriction matters when both profiles vanish at the same parameter. It also matters for a perfectly private mechanism.

The empty infimum in the extended nonnegative reals gives the factor one after taking the minimum.

The proof description at line 44 says that the mixture multiplies \(\delta\) by `lam`. The precise conclusion is

\[
\delta_{\mathrm{mix}}(\varepsilon)
\leq \lambda\delta_M(\varepsilon).
\]

The minimum profile can decrease by more than this amount. The input-independent component contributes a nonpositive term to the hockey-stick difference when \(\varepsilon\geq0\).

**Proposed replacement for lines 24 to 25**

> For a null profile \(d_0\) on \([0,\infty)\), define \(\lambda=\min\{1,\inf_{\varepsilon\geq0:\,\delta_M(\varepsilon)>0}d_0(\varepsilon)/\delta_M(\varepsilon)\}\). An empty infimum gives \(\lambda=1\). If \(\lambda>0\), the power is at most \(\min\{1,\alpha/\lambda^R\}\).

**Proposed replacement for lines 43 to 46**

> Set \(\lambda=1/\max\{1,\delta_M(\varepsilon_0)/\delta_0\}\). Independently on each execution, use \(M\) with probability \(\lambda\) and otherwise sample from a fixed input-independent probability law on the same output space. The mixture satisfies \(\delta_{\mathrm{mix}}(\varepsilon)\leq\lambda\delta_M(\varepsilon)\) for every \(\varepsilon\geq0\). Universal validity therefore gives \(\lambda^R P_M(\mathrm{reject})\leq\alpha\).

### 2.4. Sharpness

**Verdict: The theorem is genuine. The module description needs qualification.**

Lines 31 to 32 and 636 to 748.

The theorem `oneRun_factor_sharp` states that for every real number

\[
c<\alpha d/\delta_0
\]

there exist a finite input space, a mechanism, and a universally valid one-run audit with power greater than \(c\).

The mechanism has exact minimum profile \(d\) at \(\varepsilon_0\). This equality is proved by `revealKernel_profile` at lines 655 to 666.

The mechanism reveals a uniform secret from \(n+2\) values with probability \(d\). Otherwise it emits an erasure symbol.

The null success probability is bounded by

\[
b_n=
\frac{e^{\varepsilon_0}+(n+1)\delta_0}
{e^{\varepsilon_0}+n+1}.
\]

The audit rejects a successful revelation with probability \(\alpha/b_n\).

The resulting power is

\[
d\frac{\alpha}{b_n}
\longrightarrow
\frac{\alpha d}{\delta_0}.
\]

The proof establishes universal null validity separately at lines 739 to 742. It establishes the alternative power at lines 743 to 748.

There is no circular sharpness hypothesis.

Three qualifications are needed.

1. The theorem assumes \(0<\delta_0\leq d\leq1\).
2. The input and output spaces both vary with \(n\).
3. When \(\alpha=0\), the quantified threshold must satisfy \(c<0\). This case gives no information about the smallest multiplicative factor.

For positive \(\alpha\), the result establishes optimality as a uniform supremum. It makes no assertion of finite attainment.

There is no explicit `IsLUB` declaration. The quantified approximation statement and the universal upper bound together establish the least upper bound.

**Proposed replacement for lines 31 to 32**

> For \(\varepsilon_0\geq0\) and \(0<\alpha\leq\delta_0\leq d\leq1\), the supremum of one-run power over finite input and output spaces, mechanisms with \(\delta_M(\varepsilon_0)=d\), and universally valid audits is \(\alpha d/\delta_0\). The construction approaches this value as the alphabet grows. Finite attainment is not asserted.

The same positive level qualification belongs in the declaration comment at lines 705 to 708 when discussing the optimal multiplier.

### 2.5. Gaussian calculations

**Verdict: OK.**

Lines 28 to 30, 541 to 596 and 613 to 630.

I independently evaluated

\[
G_1(\varepsilon)
=
\Phi(1/2-\varepsilon)
-e^\varepsilon\Phi(-1/2-\varepsilon).
\]

I used 70-digit arithmetic. I also checked the values by directly integrating the positive difference between the two Gaussian densities.

For \(\alpha=1/20\) and \(\delta_0=10^{-5}\), the results are as follows.

| \(\varepsilon_0\) | \(G_1(\varepsilon_0)\), numerical | Ceiling from the exact profile, numerical | Lean conclusion |
|---|---:|---:|---|
| 4 | 0.0000471224120079312 | 0.235612060039656 | \(\leq1/4\) |
| 3.7 | 0.000147338365556415 | 0.736691827782075 | \(\leq4/5\) |
| 4.3 | 0.0000138799227884371 | 0.0693996139421853 | \(G_1(4.3)>10^{-5}\) |

The rational inequalities used by Lean are correct.

\[
\frac{1}{20}\cdot5=\frac14,
\qquad
\frac{1}{20}\cdot16=\frac45.
\]

`gaussBit_not_dp` concerns the concrete Gaussian pair with output laws \(N(0,1)\) and \(N(1,1)\), under adjacency between the two Boolean inputs.

`gaussBit_gdp` and `gaussBit_profile` establish the GDP guarantee and exact profile of this mechanism. The counterexample therefore has the required privacy properties.

The decimal parameters \(3.7\) and \(4.3\) are represented exactly as \(37/10\) and \(43/10\).

**Proposed replacement for lines 28 to 30**

> For a one-run audit of level \(1/20\) with \(\delta_0=10^{-5}\), every 1-GDP mechanism has rejection probability at most \(1/4\) when testing \(\varepsilon_0=4\), and at most \(4/5\) when testing \(\varepsilon_0=3.7\). The Gaussian mechanism with output laws \(N(0,1)\) and \(N(1,1)\) violates \((4.3,10^{-5})\)-DP.

### 2.6. Interpretation of the ceiling

**Verdict: PROBLEM.**

Lines 36 to 39 and 51.

The numerical condition is correct.

\[
0.95/0.05=19.
\]

The module contains the general theorem `Audit.ratio_ge_of_power`. The specialization to 19 is an exact arithmetic consequence. It has no separate named theorem in the module.

I verified this specialization in Lean at `Scope.lean`, lines 11 to 20.

The phrase about the only ways to remove the gap is stronger than the mathematical result. The theorem gives a necessary condition under fixed assumptions. It provides no exhaustive classification of changes that can improve an audit.

Line 51 also conflates an observed statistic and a rejection probability. A single execution produces an outcome. Its rejection probability is a property of the experiment.

**Proposed replacement for lines 36 to 39**

> At level \(0.05\), a universally valid one-run audit needs \(\delta_M(\varepsilon_0)\geq19\delta_0\) to achieve power at least \(0.95\). This necessary condition holds for every choice of canaries, attack and test statistic within the stated model. It explains one possible source of a gap between an audit result and a proved privacy guarantee.

**Proposed replacement for line 51**

> The ceiling bounds rejection probability over repeated realizations of the experiment. A particular realization can still reject the hypothesis or produce a large reported privacy estimate.

### 2.7. Earlier work

**Verdict: OK, with two qualifications for publication.**

Lines 59 to 67. Reference report lines 271 to 287.

I confirmed the common-randomness construction in [2305.08846v1, Algorithm 4 and Section 7](https://arxiv.org/html/2305.08846v1#alg4).

The algorithm samples a shared Bernoulli variable. It uses different randomized-response accuracies in its two branches. Its returned value is the guess vector. The displayed algorithm keeps the branch coin private.

The relevant parameter condition is \(0<m\delta\leq r\beta\). The improved branch uses the quantity \(m\delta/(r\beta)\). Here \(\beta\) denotes the branch probability and the confidence error in that discussion. This use differs from the desired power denoted by \(\beta\) in `Audit.ratio_ge_of_power`.

The following precedents agree with the reference report.

* [2503.07199v4, Definition B.5 and Proposition B.6](https://arxiv.org/html/2503.07199v4) study audit efficacy for an all-or-nothing mechanism.
* [2501.17750v1, Theorem 4](https://arxiv.org/html/2501.17750v1) gives a bit-transmission audit principle with an independence hypothesis on error indicators.
* [2606.12733v2, Theorem 1](https://arxiv.org/html/2606.12733v2) gives a distributional approximation. The [v3 abstract](https://arxiv.org/abs/2606.12733) confirms the Gaussian approximation setting. The full v3 HTML was unavailable. The v3 theorem number rests on the earlier reference report, lines 283 and 3339.

The partly known verdict is justified. I found no basis in these sources for claiming priority over every earlier audit result.

The docstring **already says that the Few-run document was not read**, at lines 66 to 67. I independently confirmed the title in the [Master IASD internship listing](https://www.masteriasd.eu/en/stages-propositions/). The listing establishes the existence of an advertised internship topic. It does not establish publication of a research paper.

**Proposed replacement for lines 61 to 63**

> The result is partly known. Steinke, Nasr and Jagielski give a shared-randomness construction in Algorithm 4 of arXiv 2305.08846v1. Under \(0<m\delta\leq r\beta\), their construction exhibits the amplification factor \(m/(r\beta)\) on the privacy slack. We did not find the universal test-function inequality or the \(R\)-run ceiling there.

**Proposed replacement for lines 65 to 67**

> ArXiv 2606.12733 studies Gaussian approximations for white-box canary observations. We did not find a universal power ceiling there. A Master IASD internship listing links a document titled *Few-run privacy auditing: trading off computational cost and tightness*. We did not read the linked document, so its possible overlap with the \(R\)-run theorem remains unresolved.

## 3. TradeoffAuditExact.lean

### 3.1. Comparison with the printed Theorem 9

**Verdict: The formula is correct. The modelling table is incomplete.**

File `DPLean/Auditing/TradeoffAuditExact.lean`, lines 6 to 23, 40 to 53 and 842 to 868.

I read [arXiv 2410.22235v1](https://arxiv.org/html/2410.22235v1), including Definitions 1, 2 and 8, Remark 4, Theorem 9, Algorithm 3, Theorem 10 and the relevant appendix proofs.

The [submission record](https://arxiv.org/abs/2410.22235) gives 29 October 2024. It lists one version.

The printed Theorem 9 gives the family

\[
\sum_{i\in T}\frac{i}{m}p_i
\leq
\bar f\left(
\frac1{k-1}
\sum_{i\in T}
\frac{c'-i+1}{m}p_{i-1}
\right).
\]

The Lean definition is

\[
\sum_{i\in T}\frac{i}{m}a_i
\leq
1-f\left(
\sum_{i\in T}
\frac{r-i+1}{m(K-1)}a_{i-1}
\right).
\]

These expressions agree exactly.

The translation of the indices is correct. In particular, \(T\subseteq\{1,\ldots,r\}\), and the argument of \(f\) includes \(a_0\) when \(1\in T\).

The Lean definition additionally includes nonnegativity, normalization and zero mass above \(r\). These are the probability-law constraints implicit in the printed statement.

There are three important modelling qualifications.

**Adjacency.** Definition 1 of the paper uses the notation \(|S\mathbin{\Delta}S'|=1\). The guessing game is formulated on \([k]^m\). The proof of Lemma 11 compares the cases \(u_1=i\) and \(u_1=j\) with the other coordinates fixed.

The Lean model uses arbitrary replacement of one secret. This agrees with the coordinate comparison used in the guessing-game argument. An application to a training dataset requires the corresponding privacy guarantee for that replacement.

For binary membership canaries, changing one bit can represent adding or removing one example. For the reconstruction game, changing a selected example can require replacing one record.

**Symmetry.** Remark 4 in the paper explicitly lists convexity, monotonicity, the range and the inequality \(f(x)\leq1-x\). It does not explicitly include the symmetry assumption used by `SymTradeoff`.

The Lean exactness theorem assumes continuity and symmetry in addition to the other conditions. The reference report also makes these assumptions.

**Guess cap.** Theorem 9 imposes the cap for every possible output of the mechanism. The Lean optimization sets impose the cap almost surely under each secret-vector law. The exceptional outputs can be assigned an abstaining guess vector without changing any audit probability.

### 3.2. Proposed replacement for the modelling table

Lines 42 to 53.

| Lean model | Correspondence with arXiv 2410.22235v1 |
|---|---|
| \(m\geq1\) | Number of secret coordinates. |
| \(K\geq2\) | Alphabet size \(k\). |
| \(1\leq r\leq m\) | Fixed guess cap \(c'\) in Theorem 9. |
| Uniform independent secrets | Uniform input on \([k]^m\), as assumed in Theorem 9. |
| Replacement of one secret | Coordinate comparison used in the guessing-game proof. |
| `Option κ` | An alphabet symbol or the abstention symbol. |
| Measurable guess vector | A guessing adversary observing the mechanism output. |
| At most \(r\) guesses almost surely for every input | The paper imposes its cap for every output. Null outputs may be reassigned to abstention. |
| \(a_j=P(W=j)\), \(0\leq j\leq r\) | The printed probabilities \(p_j\), including \(p_0\). |
| \(T\subseteq\{1,\ldots,r\}\) | Every subset of \([c']\). |
| \(1-f(x)\) | The paper's \(\bar f(x)\). |
| Continuous, convex, nonincreasing \(f\) with \(0\leq f(x)\leq1-x\) | The trade-off function conditions used here. |
| \(f=f^{-1}\) with the generalized inverse | An additional explicit hypothesis of the Lean exactness theorem. |

**Proposed sentence following the table**

> We interpret adjacency in the guessing game as replacement of one secret. The printed inequalities remain valid in this model. For continuous symmetric trade-off functions, we prove that the complete family determines the optimal tail and every optimal nondecreasing expected score.

There is no counterexample to a printed inequality in this module. The publication wording about failure of a printed inequality is unnecessary here.

### 3.3. The auditor class and the optimization sets

**Verdict: OK.**

Lines 110 to 131, 370 to 374, 452 to 457, 753 to 794 and 1115 to 1151.

`audit_fdp_isGreatest` covers the following optimization problem.

* Any finite secret alphabet of cardinality \(K\geq2\).
* Any finite set of \(m\) coordinates.
* A fixed cap satisfying \(1\leq r\leq m\).
* Uniform independent secrets.
* Any family of probability laws satisfying `SecretFDP f`.
* A measurable map from the output to guesses and abstentions.
* At most \(r\) guesses almost surely under every input law.
* Any nondecreasing score \(h:\mathbb N\to\mathbb R\).

The auditor is represented by a deterministic measurable map of the output. Independent auditor randomness can be included in an enlarged mechanism output. This gives the ordinary randomized interpretation of the optimization problem.

The theorem concerns scores of the number of correct guesses. It makes no claim about arbitrary rejection functions of the complete transcript.

The `Monotone h` requirement has real mathematical content. Scores specified only on \(\{0,\ldots,r\}\) can be extended constantly beyond \(r\).

The following declarations have the intended sets.

| Declaration | Lines | Assessment |
|---|---|---|
| `exists_isGreatest_program` | 211 to 216 | All objective values of feasible probability vectors. Arbitrary real score. |
| `audit_curve_isGreatest` | 753 to 776 | The same greatest value for the profile program and the mechanism-auditor problem. |
| `audit_curve_tail_isGreatest` | 780 to 794 | The tail objective and the corresponding audit probability. |
| `pair_program_isGreatest` | 819 to 837 | The one-pair program with greatest value `min 1 (auditBound ...)`. |
| `audit_fdp_isGreatest` | 1118 to 1133 | The Theorem 9 program and the symmetric \(f\)-DP mechanism-auditor problem. |
| `audit_fdp_tail_isGreatest` | 1137 to 1151 | The corresponding tail maxima. |

The program variables are functions `ℕ → ℝ`. The constraint requiring zero mass above \(r\) makes them equivalent to vectors of length \(r+1\).

The sets of mechanisms quantify over output spaces in `Type (max u₁ u₂)`. The finite guess-vector construction belongs to this universe. Postprocessing to the finite guess space also removes any mathematical dependence on a larger output universe.

`auditRegion_nonempty`, lines 187 to 208, supplies the binomial distribution from uniform guesses. Its probability of a correct guess is \(1/K\).

`isCompact_auditRegion`, lines 166 to 185, proves compactness. `exists_isGreatest_program` then obtains an attained maximum.

`audit_curve_attained`, lines 713 to 724, constructs a probability mechanism with the required privacy guarantee. The proof of `audit_curve_isGreatest` uses that mechanism to establish membership of the maximum in the second set.

The \(f\)-DP results transfer these witnesses through proved equivalences.

The local `IsLeast` at line 878 is also correct. The set is

\[
\{t\in[0,1]:1-t\leq x\}.
\]

For \(x\in[0,1]\), its least element is \(1-x\).

`tradeoffInv` and `tradeoffProfile` have nonempty indexing sets under `SymTradeoff`. In particular, \(f(1)=0\).

There is no `IsLUB` declaration.

### 3.4. Necessity, sufficiency and the finite program

**Verdict: PROBLEM in the prose.**

Lines 21 to 38 and 72 to 77.

`auditRegion` has finitely many free variables and a constraint for every real \(\varepsilon\geq0\).

`theorem9Region` has finitely many free variables and \(2^r\) subset constraints, including the empty subset. Its constraints can involve a nonlinear trade-off function.

This distinction matters for computation. For an arbitrary profile, a finite grid relaxes the original problem.

`auditLaw_mem_auditRegion` requires exactly \(r\) guesses at every output. `audit_curve_upper` permits at most \(r\) guesses almost surely. It produces one feasible vector that dominates the actual score for every nondecreasing score simultaneously.

The distinction is faithfully disclosed at lines 74 to 75.

The sufficiency theorem has the complementary quantifier order. For each feasible vector, there exists a single mechanism that dominates that vector for every nondecreasing score.

No attainment or realization hypothesis is assumed in the main exactness theorems.

**Proposed replacement for lines 21 to 23**

> The profile formulation has \(r+1\) probability variables and one constraint for each \(\varepsilon\geq0\). For a continuous symmetric trade-off function, an equivalent formulation uses the finitely many subset inequalities of Theorem 9.

**Proposed replacement for lines 33 to 38**

> For every nondecreasing score, the profile program and the audit optimization problem have the same attained maximum. For continuous symmetric \(f\), the finite program consisting of all subset inequalities of Theorem 9 gives this maximum. For a single pair with \(\varepsilon,\delta\geq0\) and \(1\leq v\leq r\leq m\), the optimal tail equals the closed form in `oneRun_audit_attained`.

### 3.5. Proof description

**Verdict: PROBLEM.**

Lines 30 and 60 to 68.

There are three separate issues.

#### Likelihood and normalization

For

\[
w_j=\binom rj(K-1)^{r-j},
\]

the quantity \(a_j/w_j\) is the probability of an individual pattern conditional on the selected subset.

The unconditional probability of a complete guess vector with \(j\) correct guesses is

\[
\frac{a_j}{\binom mr w_j}.
\]

The proof at lines 510 to 543 includes this normalization.

The likelihood ratio in the implementation is

\[
L_j=\frac{a_j}{P(\operatorname{Bin}(r,1/K)=j)}
=K^r\frac{a_j}{w_j}.
\]

The required property is nondecreasing likelihood. Equality between adjacent likelihoods is allowed and essential to the pooling argument.

#### Reverse contributions

Lines 581 to 605 use monotonicity to eliminate the reverse positive-part contribution for an ordered pair.

The sentence about reverse privacy loss being free is too broad. The mechanism still satisfies DP in both directions. The contribution that vanishes is the particular term

\[
[x_j-E x_{j+1}]_+.
\]

#### Complementary inequality

Lines 1040 to 1042 define the two arguments \(X\) and \(Y\) of

\[
Y\leq1-f(X).
\]

The proof establishes \(X+Y\leq1\). The two displayed sides of the inequality are \(Y\) and \(1-f(X)\). Their sum need not be at most one.

For example, take \(f=0\), \(r=m\), and \(a_r=1\). For \(T=\{r\}\), both displayed sides equal one.

The exact algebra used at lines 1103 to 1111 is

\[
(1-X)-E(1-Y)-(Y-EX)
=(1-E)(1-X-Y)\leq0.
\]

**Proposed replacement for line 30**

> Every feasible vector admits a dominating feasible vector with nondecreasing \(a_j/w_j\).

**Proposed replacement for lines 60 to 65**

> Let \(w_j=\binom rj(K-1)^{r-j}\). If \(a_j/w_j>a_{j+1}/w_{j+1}\), transfer mass from \(j\) to \(j+1\) until these two ratios agree. Every profile constraint remains satisfied, and every upper tail weakly increases. Compactness gives a dominating feasible vector with maximum mean. Its ratios are nondecreasing. Choose a uniform subset of \(r\) coordinates. Conditional on that subset, assign probability \(a_j/w_j\) to each pattern with \(j\) correct guesses. Monotonicity makes every reverse positive-part contribution vanish.

**Proposed replacement for lines 67 to 68**

> Supporting lines and symmetry give the profile representation of \(1-f\), including slopes below one. In each subset constraint \(Y\leq1-f(X)\), the probability arguments satisfy \(X+Y\leq1\). This makes the complementary profile inequality a consequence of the forward inequality.

### 3.6. Nonmonotone scores

**Verdict: PROBLEM in the evidence description.**

Lines 72 to 75.

I reran `scratch/night8/q3_theorem9/realise.py`.

The script compares the forward region with linear programs over complete mechanisms. It samples 12 score vectors for each combination of parameters and profile constraints.

It tests \(r=1,2,3\). It provides no numerical verification for all \(r\geq2\).

Some reproduced differences between the forward-region optimum and the at-most-\(r\) optimum are below.

| \(m\) | \(r\) | \(K\) | Largest observed gap, numerical |
|---:|---:|---:|---:|
| 2 | 2 | 2 | 0.2069 |
| 3 | 2 | 2 | 0.2175 |
| 2 | 2 | 3 | 0.1297 |
| 3 | 3 | 2 | 0.2880 |

The numerical limitation is genuine. I also obtained a direct mathematical check for one instance.

Take perfect privacy \(f(x)=1-x\), \(m=r=K=2\), and the score \(h(j)=\mathbf1_{\{j=1\}}\).

The vector

\[
(a_0,a_1,a_2)=(1/3,2/3,0)
\]

satisfies every subset inequality. I checked its membership in `theorem9Region` in Lean at `Scope.lean`, lines 22 to 36.

Perfect privacy forces the output law to be independent of the secrets. Conditional on making \(g\) guesses, the number correct has distribution \(\operatorname{Bin}(g,1/2)\).

For \(g=0,1,2\), the probability of exactly one correct guess is respectively \(0,1/2,1/2\).

Every actual auditor therefore has expected score at most \(1/2\). The feasible vector gives \(2/3\).

This argument establishes a gap of at least \(1/6\) in this instance. The argument about all actual auditors is an independent mathematical calculation outside the reviewed Lean modules.

**Proposed replacement for lines 72 to 73**

> The exactness theorem covers nondecreasing scores. Numerical linear programs found feasible count vectors giving larger values than any mechanism for some nonmonotone scores in tested instances with \(r=2\) and \(r=3\). These numerical comparisons are outside the Lean development.

### 3.7. Comparison with Algorithm 3

**Verdict: PROBLEM.**

Lines 79 to 80.

The attribution to the research note is present. The statement about the size of the gain is still too general.

The underlying note, `scan8_audit_approx_exact.md`, lines 97 to 116, contains numerical comparisons. Its discussion of a large audit relies on an earlier calculation that the note explicitly says was not repeated.

The reference report, lines 516 to 518, classifies the Gaussian comparisons as numerical observations. It also explains why a finite grid alone cannot certify a feasible mechanism for the entire profile.

The paper presents Algorithm 3 as a numerical decision procedure. Theorem 10 establishes an upper-bound guarantee. The Lean module proves no comparison of the gain as a function of audit size. [2410.22235v1, Section 3.1](https://arxiv.org/html/2410.22235v1#S3.SS1)

**Proposed replacement for lines 79 to 80**

> Our research note reports numerical comparisons with Algorithm 3 of arXiv 2410.22235v1. It records a small gain in one large audit and larger gains in some smaller examples or at lower thresholds. These observations have no general guarantee and are outside the Lean development.

### 3.8. Novelty and prior art

**Verdict: OK.**

Lines 82 to 92. Reference report lines 506 to 518.

The distinction between the published necessary inequalities and the new sufficiency result is accurate.

* Mahloujifar, Melis and Chaudhuri give the necessary inequalities in [Theorem 9](https://arxiv.org/html/2410.22235v1#S3).
* Steinke, Nasr and Jagielski provide the earlier one-run audit framework in [2305.08846v1](https://arxiv.org/html/2305.08846v1).
* Dong, Roth and Su establish the symmetric privacy-profile duality in [1905.02383v3, Proposition 2.12](https://arxiv.org/html/1905.02383v3#S2.Thmtheorem12).

The earlier local scan already contained the program with both directional contributions. The distinct contribution identified by the reference report is the sufficiency of the forward family for monotone objectives.

The Lean proof supplies an alternative pooling argument through compactness and a maximal mean.

**Proposed publication wording for lines 84 to 92**

> The result is partly known. Mahloujifar, Melis and Chaudhuri established the necessary subset inequalities in Theorem 9 of arXiv 2410.22235v1. Steinke, Nasr and Jagielski developed the earlier one-run audit. Dong, Roth and Su established the symmetric trade-off and privacy-profile duality. Our earlier research note contained the program with both directional contributions. We did not find an earlier proof that the forward subset inequalities alone determine every optimal nondecreasing expected score.

## 4. ProfileInfimum.lean

### 4.1. The finite theorem

**Verdict: PROBLEM in the module description.**

File `DPLean/Auditing/ProfileInfimum.lean`, lines 8 to 19 and 285 to 312.

`profile_audit_upper` proves the intended pointwise intersection argument. Its hypotheses include

* `S.Nonempty`.
* \(K\geq2\).
* Probability laws for every secret vector.
* The simultaneous privacy constraints.
* A measurable guess vector.
* At most \(r\) guesses almost surely for every input.
* \(1\leq v\leq r\leq m\).

The nonempty set hypothesis is necessary. In Lean,

\[
\operatorname{profileBound}(m,r,K,v,\varnothing,\delta)=0.
\]

I verified this at `Scope.lean`, lines 8 to 9.

An empty set of privacy constraints permits mechanisms with positive audit power.

There is a second domain qualification. The upper theorem permits arbitrary real \(\varepsilon\) whenever the privacy hypotheses hold. The exact one-pair attainment theorem in `OneRun.lean`, lines 1083 to 1088, assumes \(\varepsilon,\delta\geq0\).

The word “exact” therefore needs the usual nonnegative privacy parameters.

For example, take \(m=r=K=v=2\), \(e^\varepsilon=1/2\), and \(\delta=1/2\). Applying the event inequality to complements in both directions gives pure \(\log 2\)-DP. The exact maximum is \(4/9\). The displayed single-pair expression at the negative parameter gives \(5/9\).

This distinction concerns the unrestricted real domain in Lean. The intended privacy profile setting uses nonnegative parameters.

Finally, the infimum need not be attained by any single \(\varepsilon\). Take \(S=(0,\infty)\), zero privacy slack and one binary guess. The infimum is \(1/2\), approached as \(\varepsilon\) decreases to zero.

**Proposed replacement for lines 8 to 14**

> Let \(K\geq2\), \(1\leq v\leq r\leq m\), and let \(S\) be a nonempty subset of \([0,\infty)\). The mechanism satisfies \((\varepsilon,\delta(\varepsilon))\)-DP for replacement of one secret at every \(\varepsilon\in S\), with nonnegative budgets. For each individual pair, the exact maximum tail probability is \(\min\{1,\mathrm{auditBound}(m,r,K,v,\varepsilon,\delta(\varepsilon))\}\). The quantity `profileBound` is the infimum of these values. For binary secrets, `auditPowers` collects the probabilities attained by all mechanisms and measurable auditors satisfying the stated constraints.

**Proposed replacement for lines 18 to 19**

> For a fixed threshold \(v\), every individual privacy budget bounds the probability of the same event. Taking the infimum preserves this bound without a multiple-testing correction. The result requires no continuity or monotonicity of the budget function.

### 4.2. The set `auditPowers`

**Verdict: OK.**

Lines 344 to 355.

The set quantifies over

\[
\Omega,\quad \mathcal F_\Omega,\quad M,\quad G.
\]

It requires a probability distribution \(M(u)\) for every binary secret vector \(u\). The same mechanism satisfies the whole privacy profile. The same auditor is used for every \(\varepsilon\).

This quantifier order is essential. Allowing a different mechanism for every budget would change the optimization problem.

The output universe is `Type`. The finite witness constructions are contained in it.

For nonnegative budgets on \([0,\infty)\), the set is nonempty for every \(m,r,v\). An input-independent mechanism with an always-abstaining auditor supplies a witness.

I verified this in Lean at `Scope.lean`, lines 38 to 47.

Every member lies in \([0,1]\).

The relevant maximum statements are correct.

| Declaration | Lines | Witness or justification |
|---|---|---|
| `rr_isGreatest` | 414 to 435 | Pure-DP attainment, followed by the full randomized-response budget guarantee. |
| `claimedLimit_fails` | 453 to 472 | `rr_isGreatest` for every \(m\geq1\) at the specified threshold. |
| `half_isGreatest` | 631 to 638 | `halfMech` and `guessAll`. |
| `profileBound_not_exact` | 676 to 679 | The same attained maximum and the independently established infimum. |

There is no explicit `IsLUB` or `IsLeast` statement in this file.

### 4.3. The finite counterexample

**Verdict: OK.**

Lines 20 to 22, 477 to 554 and 557 to 679.

Write \(E=e^\varepsilon\). The profile is

\[
d(E)=\frac{(3-E)_+}{8}.
\]

This follows directly from the definition

```lean
halfProfile ε = rrAuditProfile (3 / 4) ε / 2
```

The mechanism gives each guess pattern the following mass.

| Correct guesses | Number of patterns | Mass per pattern | Total mass |
|---:|---:|---:|---:|
| 0 | 1 | \(3/32\) | \(3/32\) |
| 1 | 2 | \(9/32\) | \(18/32\) |
| 2 | 1 | \(11/32\) | \(11/32\) |

The total is one. The probability of at least one correct guess is

\[
\frac{18+11}{32}=\frac{29}{32}.
\]

I independently enumerated the four inputs, four output patterns and ordered adjacent inputs.

The exact minimum slack of this mechanism is

\[
\delta_M(E)
=
\frac{(9-3E)_++(11-9E)_+}{32}.
\]

It satisfies \(\delta_M(E)\leq d(E)\) for \(E\geq1\).

The two essential budgets are

\[
d(1)=\frac14,\qquad d(3)=0.
\]

For a completed two-guess auditor, write \(a_j=P(W=j)\). The corresponding constraints give

\[
a_1\leq6a_0,
\qquad
a_2\leq a_0+\frac14.
\]

Consequently,

\[
1=a_0+a_1+a_2\leq8a_0+\frac14,
\]

and therefore \(a_0\geq3/32\). This reproduces the maximum \(29/32\).

The one-pair expression at lines 640 to 650 simplifies to

\[
A(E)=
\frac{(E+2)(E+d(E))}{(E+1)^2}.
\]

For \(1\leq E\leq3\),

\[
A(E)-\frac{15}{16}
=
\frac{(E-1)(3-E)}{16(E+1)^2}\geq0.
\]

For \(E\geq3\),

\[
A(E)=1-\frac1{(E+1)^2}\geq\frac{15}{16}.
\]

Equality occurs at both \(E=1\) and \(E=3\).

Thus

\[
\inf_E A(E)=\frac{15}{16},
\qquad
\frac{15}{16}-\frac{29}{32}=\frac1{32}.
\]

All three numbers are Lean theorem conclusions.

### 4.4. The counterexample to the research note

**Verdict: OK.**

Lines 23 to 29 and 357 to 472.

The module correctly identifies the source of the disputed formula. Lines 25 to 26 explicitly state that it comes from the project's own research note.

The original claim appears in `scan8_audit_approx_exact.md`, lines 130 to 135. Section 4.2 of the reference report refutes it using \(c=3/4\).

The Lean result generalizes the counterexample to every \(1/2<c<1\).

The definition `rrAuditProfile` is

\[
d_c(\varepsilon)=
\max\{0,c-e^\varepsilon(1-c)\}.
\]

Put \(C=c/(1-c)\). For \(1\leq E<C\),

\[
\frac{d_c(\log E)}{c-E(1-c)}=1.
\]

The interval is nonempty because \(C>1\). The denominator is strictly positive throughout it. There is no division by zero in the computation of `claimedLimit`.

Therefore

\[
V(1,c)=1.
\]

At the endpoint \(E=C\), the profile requires pure DP. The finite optimum and the infimum bound both equal

\[
P\!\left[\operatorname{Bin}(m,c)\geq\lceil cm\rceil\right].
\]

The applied central limit argument is valid. The rounded threshold differs from the mean by less than one. Its standardized displacement tends to zero.

The limit is \(1/2\).

I reproduced the following numerical values for \(c=3/4\).

| \(m\) | Binomial tail, numerical |
|---:|---:|
| 100 | 0.553470823848 |
| 1,000 | 0.516986545909 |
| 10,000 | 0.505374079752 |
| 1,000,000 | 0.500537435070 |

These agree with the reference report.

The theorem establishes the claimed discrepancy without additional assumptions about optimizing mechanisms.

**Proposed publication wording for lines 23 to 29**

> Our unpublished research note proposed a limit formula for every continuous privacy profile. For the randomized-response profile of accuracy \(c\), with \(1/2<c<1\), \(r=m\) and \(v=\lceil cm\rceil\), the proposed formula gives one. The attained maximum and the infimum bound coincide for every \(m\geq1\) and converge to \(1/2\). This refutes the formula in our research note.

### 4.5. The meaning of a privacy profile

**Verdict: PROBLEM.**

Lines 11 to 14, 37 to 39 and 383 to 386.

`ProfileSecretDP` specifies simultaneous upper budgets. It does not require equality with the minimum privacy slack.

The distinction is visible in the finite counterexample itself. At \(E=2\),

\[
\delta_{\texttt{halfMech}}(2)=\frac3{32},
\qquad
d(2)=\frac18.
\]

The mechanism satisfies the required profile and has strictly smaller minimum slack at this parameter.

Likewise, `pure_profile` shows that pure DP at the critical parameter implies every randomized-response privacy budget. An input-independent mechanism satisfies the same pure-DP guarantee and has minimum profile zero everywhere on \([0,\infty)\).

The wording “has the profile of randomized response” can therefore be read too strongly. This is particularly important because `PowerCeiling.lean` uses `profile` for the minimum slack.

**Proposed replacement for lines 37 to 39**

> Every mechanism satisfying pure \(\varepsilon_0\)-DP with \(e^{\varepsilon_0}=c/(1-c)\) satisfies the randomized-response privacy budgets \(d_c(\varepsilon)=\max\{0,c-e^\varepsilon(1-c)\}\) for every \(\varepsilon\geq0\). Conversely, the budget at \(\varepsilon_0\) is zero. The exact maximum is therefore the binomial tail \(P[\operatorname{Bin}(m,c)\geq\lceil cm\rceil]\), which converges to \(1/2\).

**Proposed replacement for the declaration comment at line 383**

> Pure DP at the randomized-response parameter implies all the corresponding randomized-response privacy budgets for \(\varepsilon\geq0\).

### 4.6. The corrected limit

**Verdict: OK.**

Lines 30 to 32 and 774 to 1034.

The theorem `profile_limit_of_pos` assumes

\[
\frac12<c<1,
\qquad
\frac{v_m}{m}\longrightarrow c.
\]

It requires the budget function to be nonnegative and nonincreasing on \([0,\infty)\), continuous at

\[
\varepsilon_*=\log\frac{c}{1-c},
\]

and strictly positive there.

The Lean conclusion is the joint convergence

\[
\begin{aligned}
\operatorname{profileBound}(m,m,2,v_m)
&\longrightarrow V(1,c),\\
\sup\operatorname{auditPowers}(m,m,v_m)
&\longrightarrow V(1,c).
\end{aligned}
\]

Both occurrences of the guess cap are exactly \(m\).

The proof establishes the eventual threshold range at lines 995 to 1000. The hypothesis \(v_m/m\to c\in(1/2,1)\) is sufficient.

The upper bound uses a fixed \(E<C\), a binomial concentration bound and a geometric-series estimate.

The lower bound explicitly constructs a mixture. Lines 849 to 896 use an attaining pure-DP mechanism and an output with no guesses. Lines 899 to 955 prove existence of a suitable accuracy \(c'>c\).

The hypotheses of `exists_accuracy` include an inequality involving \(V\). The main theorem derives it from the definition of the infimum at lines 989 to 993. It is not assumed in the final statement.

The `sSup` computation is substantive. The set is bounded above by one. The lower proof supplies actual members approaching the desired value.

The statement requires only continuity at the critical point. The reference report uses global continuity for its general-ratio theorem.

**Proposed replacement for lines 30 to 32**

> For binary secrets with \(r=m\), assume \(v_m/m\to c\in(1/2,1)\). Let the privacy budgets be nonnegative and nonincreasing on \([0,\infty)\), continuous at \(\log(c/(1-c))\), and strictly positive there. The infimum bound and the supremum of attainable tail probabilities both converge to \(V(1,c)\).

### 4.7. Finite attainment across the two modules

**Verdict: The limitation is correct for this individual theorem. The combined library gives a stronger result.**

Lines 31 to 32 and 45 to 49.

`profile_limit_of_pos` states a result about `sSup`. It contains no finite attainment conclusion.

However, `audit_curve_tail_isGreatest` in `TradeoffAuditExact.lean` applies directly to the binary `auditPowers` set.

I verified the following statement in the combined environment at `Scope.lean`, lines 49 to 53.

```lean
example {m r : ℕ} (v : ℕ) (hr : r ≤ m)
    (d : ℝ → ℝ) (hd : ∀ e, 0 ≤ e → 0 ≤ d e) :
    ∃ x, IsGreatest (auditPowers m r v (Set.Ici 0) d) x
```

The existing definitions agree directly. No additional existence assumption is required.

This matters for a public document combining the three files.

**Proposed replacement for lines 45 to 49**

> The limit theorem in this file is restricted to \(r=m\) and is stated using the supremum of the attainable probabilities. Finite attainment for nonnegative budgets on \([0,\infty)\) follows separately from `audit_curve_tail_isGreatest` in `TradeoffAuditExact.lean`. Section 4.3 of the reference report proves the general asymptotic result for \(r/m\to\rho>0\) under its stated continuity assumptions.

### 4.8. Gaussian numbers

**Verdict: OK.**

Lines 33 to 35 and 684 to 769.

For \(m=r=v=K=2\), the uncapped one-pair expression simplifies to

\[
A(\varepsilon)
=
G_1(\varepsilon)
+
(1-G_1(\varepsilon))
\left(\frac{e^\varepsilon}{1+e^\varepsilon}\right)^2.
\]

The following are independent numerical evaluations.

| \(\varepsilon\) | \(G_1(\varepsilon)\), numerical | \(A(\varepsilon)\), numerical |
|---|---:|---:|
| 0 | 0.382924922548 | 0.537193691911 |
| \(\log3\) | 0.109855563444 | 0.610561809007 |
| 2 | 0.020923635821 | 0.780494498648 |

The Lean estimates follow from exact rational inequalities.

At zero,

\[
G_1(0)\leq\frac25,
\]

so

\[
A(0)
\leq
\frac25+\frac35\cdot\frac14
=\frac{11}{20}.
\]

For every \(\varepsilon\geq\log3\),

\[
A(\varepsilon)\geq
\left(\frac34\right)^2
=\frac9{16}.
\]

At \(\varepsilon=2\), the inequality \(e^2\geq7\) gives

\[
A(2)\geq\left(\frac78\right)^2
=\frac{49}{64}.
\]

The exact margins are

\[
\frac9{16}-\frac{11}{20}=\frac1{80},
\]

and

\[
\frac{49}{64}-\frac{11}{20}
=\frac{69}{320}>\frac15.
\]

The two lower bounds \(9/16\) and \(49/64\) occur inside the Lean proof at lines 753 to 761. The exported theorem states the resulting comparison margins.

An independent numerical stationary-point calculation gives approximately

\[
\varepsilon=0.275976128861,
\qquad
A(\varepsilon)=0.526407052248.
\]

This additional calculation is numerical. The module claims the certified upper bound \(11/20\).

`gdp_two_power_le` proves that upper bound for every applicable 1-GDP mechanism and measurable auditor.

**Proposed replacement for lines 33 to 35**

> For the Gaussian profile with \(\mu=1\) and \(m=r=v=2\), `gauss_profileBound_two` proves that the infimum bound is at most \(11/20\). Its proof bounds every single-pair value with \(\varepsilon\geq\log3\) below by \(9/16\), and the value at \(\varepsilon=2\) below by \(49/64\). The resulting gaps from the infimum are at least \(1/80\) and strictly greater than \(1/5\), respectively. Every 1-GDP mechanism in this model has probability at most \(11/20\) of two correct guesses.

### 4.9. Results proved in the reference report

**Verdict: PROBLEM in the statement of scope.**

Lines 45 to 53.

The references to Sections 4.3 through 4.6 are accurate. The assumptions should accompany the reported results.

Section 4.4 uses the same profile and asymptotic assumptions as Section 4.3, with zero slack at the critical point.

Its conclusion is

\[
P_m-
V(\rho,c)\,
P[\operatorname{Bin}(r,c)\geq v]
\longrightarrow0.
\]

The continuity and monotonicity assumptions are important context.

For the example in Section 4.5,

\[
c=\frac34,\qquad
\rho=1,\qquad
d(E)=\frac{(3-E)_+}{8}.
\]

For \(1\leq E<3\),

\[
\frac{d(E)}{3/4-E/4}=\frac12.
\]

Thus \(V=1/2\). The binomial tail at the mean tends to \(1/2\), giving the limiting maximum

\[
\frac12\cdot\frac12=\frac14.
\]

The threshold \(3m/4\) is an integer when \(m\) is divisible by four. The report's argument can also be expressed with an integer rounding convention.

The strict inequality for the lower limit of the infimum bound is proved mathematically in the reference report, lines 790 to 808.

The value \(1/4\) and this strict separation are outside the three reviewed Lean files. The docstring already labels them as results from the report.

For every \(\mu>0\), the Gaussian density ratio is unbounded. At any finite privacy parameter, a region of strictly positive probability has likelihood ratio greater than \(e^\varepsilon\). Its hockey-stick divergence is strictly positive. This confirms the mathematical assertion in Section 4.6.

**Proposed replacement for lines 49 to 53**

> Section 4.3 of the reference report proves the general limit for \(r/m\to\rho>0\) and \(v/r\to c\in(1/2,1)\), assuming a continuous, nonnegative, nonincreasing privacy profile that is positive at the critical point. Under the same assumptions with zero privacy slack at that point, Section 4.4 proves that the optimal probability differs from \(V(\rho,c)P[\operatorname{Bin}(r,c)\geq v]\) by a quantity tending to zero. Section 4.5 considers \(d(E)=(3-E)_+/8\), \(r=m\), and \(v=3m/4\) along multiples of four. The optimal probability tends to \(1/4\), while the lower limit of the infimum bound is strictly greater than \(1/4\). Section 4.6 verifies positivity at every finite critical point for Gaussian profiles with \(\mu>0\). These asymptotic extensions are proved in the report and remain outside this file.

### 4.10. The word “naive” and prior art

**Verdict: The attribution is confirmed. The wording needs greater precision.**

Lines 55 to 59.

I confirmed the passage in [arXiv 2410.22235v1, Section 2, “Auditing \(f\)-DP vs DP”](https://arxiv.org/html/2410.22235v1#S2).

The paper explicitly calls the approach “naive”. The procedure under discussion performs approximate-DP audits along the curve and rejects whenever any individual audit fails.

The authors discuss two issues. One concerns the looseness of using individual privacy budgets. The other concerns repeated testing and the dependence of the separate audit decisions.

`profile_audit_upper` concerns a fixed event \(W\geq v\). Every bound applies to its same probability. The infimum argument therefore requires no union bound over distinct rejection events.

The reference report classifies the finite infimum result as *follows easily*. That is the appropriate novelty description.

The response-profile counterexample and the positive critical-point correction have the *not found* verdict in the reference report. That wording describes the result of the search. It supports a qualified novelty statement.

**Proposed replacement for lines 55 to 59**

> The one-run audit follows the framework of Steinke, Nasr and Jagielski. Mahloujifar, Melis and Chaudhuri discuss pointwise approximate-DP audits along a privacy curve in Section 2 of arXiv 2410.22235v1. They call the procedure that rejects whenever any individual audit fails a naive approach. For a fixed threshold, taking the infimum of the bounds on the same tail event follows directly from `oneRun_audit_upper`. We did not find an earlier source for the randomized-response counterexample to our research note or for the corrected limit under positivity at the critical point. The closest works identified in our review were arXiv 2410.22235 and arXiv 2503.07199.

## 5. Numerical and publication status

| File and lines | Quantity | Verification status |
|---|---|---|
| `PowerCeiling.lean` 28 to 30 | \(10^{-5},1/20,4,3.7,4.3\) | Exact Lean parameters. |
| `PowerCeiling.lean` 28 to 30 | \(1/4,4/5\), Gaussian violation | Explicit Lean theorem conclusions. |
| `PowerCeiling.lean` 36 to 37 | \(0.05,0.95,19\) | Exact specialization of the ratio theorem. Verified separately in scratch Lean. |
| `PowerCeiling.lean` 56 to 57 | Ideal Gaussian sharpness for every \(0<\alpha<1\) and \(R\) runs | Mathematical result in the reference report. Explicitly excluded from the module. |
| `PowerCeiling.lean` 61 to 63 | \(m/(r\beta)\) | Published construction. Verified against Algorithm 4. |
| `TradeoffAuditExact.lean` 21 to 23 | Profile constraint and coefficients | Exact Lean definition and proved subset equivalence. |
| `TradeoffAuditExact.lean` 42 to 43 | Theorem 9 coefficients and index ranges | Verified against the published HTML. |
| `TradeoffAuditExact.lean` 60 to 65 | \(\binom rj(K-1)^{r-j}\) | Correct combinatorial count. Conditional normalization needs clarification. |
| `TradeoffAuditExact.lean` 72 to 73 | Nonmonotone gaps for \(r\geq2\) | Numerical evidence covers tested caps 2 and 3. The general range is overstated. |
| `TradeoffAuditExact.lean` 79 to 80 | Small gain for large audits | Numerical observation from the research note. **Insufficiently labelled.** |
| `ProfileInfimum.lean` 20 to 22 | \(m=r=2,v=1,29/32,15/16,1/32\) | Explicit Lean results. |
| `ProfileInfimum.lean` 23 to 29 | \(1/2<c<1\), limiting values \(1/2\) and \(1\) | Explicit Lean results. |
| `ProfileInfimum.lean` 30 to 32 | \(r=m,\rho=1\) | Exact scope of the Lean theorem. |
| `ProfileInfimum.lean` 33 to 35 | \(11/20\) | Explicit Lean result. |
| `ProfileInfimum.lean` 33 to 35 | \(9/16,49/64,\log3,2\) | Verified inside the Lean proof. |
| `ProfileInfimum.lean` 49 to 53 | General \(\rho\), zero critical slack, \(3m/4\), limiting \(1/4\), strict separation | Mathematical results from the reference report. Already identified as outside this file. |
| `ProfileInfimum.lean` 53 | Gaussian positivity for every \(\mu>0\) | Mathematical result from the reference report. Already identified as outside this file. |
| `ProfileInfimum.lean` 55 to 59 | 29 October 2024 | Confirmed by the arXiv submission record. |
| All three files | 24 December 2026 | Consistent with the stated review cutoff. |

## 6. Published inequality claims

None of the three reviewed modules establishes a failure of an inequality printed in a published paper.

Q1 proves a universal power ceiling. Its Gaussian examples concern testing power and the privacy of a concrete Gaussian mechanism.

Q3 preserves the necessary inequalities of Theorem 9. It adds an exact optimization result for a specified class of trade-off functions and objectives.

Q2 refutes the continuous-profile limit proposed in the project's own research note. The finite pointwise bounds remain valid. The randomized-response example even attains their infimum at every positive sample size.

The publication wording applicable to the disputed formula is therefore:

> The limit formula proposed in our unpublished research note fails for these parameters. The finite privacy-profile bound remains valid, and the randomized-response example attains it for every positive number of canaries.