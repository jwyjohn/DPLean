# codex review (lean audit c2: one annotator, user-level audits), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review; they differ from the line numbers in this repository. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Finding |
|---|---|---|
| L4. Privacy model and risk | OK | Whole-vector replacement. Arbitrary real-valued estimates. Infinite risks are included. |
| L4. One-annotator minimax theorem | OK | Exact range, value and attainment agree with Section 11.1. |
| L4. General endpoint theorem | OK | Both sufficient conditions agree with Sections 11.2 and 11.5. |
| L4. Interpretation and proof description | PROBLEM | The interpretation omits the number of annotators. The proof description identifies the wrong second moment. |
| L4. Prior art | PROBLEM | Partly known. The docstring misses a close classical precedent for the one-label calculation. |
| L5. Privacy, loss and optimization domain | OK | Every ranking profile is adjacent to every other profile. Inconsistent outputs are included. |
| L5. Product formula and exact value | OK | The Mahonian formula is correct. The minimum is \(13/12\). |
| L5. Mechanism and proof description | PROBLEM | Attainment requires a minimizing radius. The column argument needs normalization and a zero-column case. |
| L5. Prior art | PROBLEM | Partly known. The ranking-specific precedents and the scope of the staircase result need clearer treatment. |
| Q5. Optimization domain and attainment | OK | All measurable auditors are covered. The universe restriction is harmless. |
| Q5. Transport and exact upper bounds | OK | The certificate agrees with Section 6.3. Both unconditional results discharge the certificate hypothesis. |
| Q5. Numerical claims | OK | The threshold and \(22/15\) are correct. All 288 external certificate checks passed again. |
| Q5. Scope and prior art | PROBLEM | The explicit formulas need their budget ranges. The conjecture and prior-art wording need qualification. |
| Q6. Fixed-offset impossibility | OK | The integer quantifier is genuine. The proof handles negative offsets correctly. |
| Q6. Two-user optimum | OK | The unrestricted optimum is \(63/202\). The best identical threshold product gives \(27/100\). |
| Q6. Observer and offset descriptions | PROBLEM | The module docstring omits the postprocessing argument. The offset corollary takes a natural number. |
| Q6. Numerical and historical wording | PROBLEM | The finite numerical checks need thresholds and labels. The precise attribution of the internal conjecture is unsupported by the available note. |
| Published counterexamples | OK | None of these four modules disputes a printed inequality or guarantee. |
| Lean axioms | OK | All 64 primary checks and five additional checks passed. Only the three standard axioms appeared. |

## 1. Verification record

I used the four specified sections of `reviews/codex_scan8_audit_check.md` as the mathematical reference.

I imported the four built modules together with both automatic implicit argument options disabled. I also checked additional statements in scratch Lean files.

Every `#print axioms` check returned exactly

```lean
[propext, Classical.choice, Quot.sound]
```

There was no `sorryAx` or additional project axiom.

| Module | Primary axiom checks |
|---|---:|
| `AnnotatorMinimax.lean` | 15 |
| `RankingRelease.lean` | 14 |
| `UserLevelApproxMean.lean` | 17 |
| `ThreeCanaries.lean` | 18 |

The five additional checks covered two scratch postprocessing theorems, `manyUsersTwo_tail_isGreatest`, `twoUserMax_three_five` and `twoUserAudit_tail_le`.

I independently checked exact arithmetic, finite enumeration, probability generating functions and convolution. I reran the external transport certificate program.

I did not run `lake build`. All files I created are under the authorized scratch directory. The four audited files are unchanged.

The literature search was repeated on 24 December 2026. I used HTML pages and abstracts. Where versioned HTML was unavailable through the web service, I also checked the existing HTML reading record from the previous audit. The novelty verdicts below are search findings.

## 2. L4. `DPLean/PostTraining/AnnotatorMinimax.lean`

### 2.1. Privacy model

**Lines 324–347. OK.**

The data type is

```lean
Fin n → Fin m → Bool
```

An entire record has type `Fin m → Bool`.

`DPLean/Core/Grouping.lean`, lines 40, 80–81 and 116, gives the following adjacency condition after unfolding the definitions.

\[
\exists u,\quad \forall i\ne u,\quad y_i=y'_i.
\]

There is no restriction on the replacement vector at \(u\).

I proved this equivalence separately in Lean.

For \(n=1\), every pair of vectors is adjacent. `replaceAnnotatorDP_one_iff` gives precisely the measurable-event inequality with factor \(e^\varepsilon\). Both directions are covered by the ordered quantifiers.

`labelLaw`, lines 327–328, uses a product of independent Bernoulli masks. `DPLean/Core/Sampling.lean`, lines 59–62, confirms the inner product measure. All \(nm\) labels have the same parameter \(p\).

### 2.2. Risk and optimization domain

**Lines 350–363. OK.**

`sqRisk` is the iterated nonnegative integral

\[
\int\int(x-p)^2\,M(y)(dx)\,\mathbb P_p(dy).
\]

`worstRisk` takes the supremum over the closed interval \([0,1]\).

`privateRisks` contains the worst risks of precisely those maps satisfying both conditions below.

* Every input produces a probability measure on \(\mathbb R\).
* The map satisfies `ReplaceAnnotatorDP`.

The finite input space has the discrete measurable structure. Every such map defines a Markov kernel.

There is no finite-support assumption, integrability assumption, bounded-output assumption or unbiasedness assumption.

The extended nonnegative real codomain preserves infinite squared risks. A constant estimator supplies a member of the set for every nonnegative budget.

The `IsLeast` theorems establish membership and the lower bound separately. Neither relies on the infimum of an empty set.

### 2.3. One annotator

**Lines 1124–1214. OK.**

`one_annotator_isLeast`, lines 1197–1203, has exactly the hypotheses

\[
m\ge1,\qquad
0\le\varepsilon\le\log(3+2\sqrt2).
\]

The value is

\[
\frac{1}{4\cosh^2(\varepsilon/2)}
=\frac{E}{(1+E)^2},
\qquad E=e^\varepsilon.
\]

This agrees with Section 11.1, lines 2705–2789 of the reference report.

The mechanism in `geomMech_one_eq_rr`, lines 1176–1178, releases the randomized bit after mapping it to one of two real numbers,

\[
\frac1{1+E},\qquad \frac E{1+E}.
\]

I recomputed the squared risk. Writing \(c=\tanh(\varepsilon/2)\), it is

\[
R(p)=\frac{c^2}{4}
 +(1-2c^2)(p-\tfrac12)^2.
\]

The endpoint condition is \(2c^2\le1\). Its exact cutoff is

\[
\log(3+2\sqrt2)
=1.762747174039086\ldots
\]

At equality, the risk is constant and equals \(1/8\). At zero privacy budget, the minimax value is \(1/4\).

`one_annotator_lower` also covers \(m=0\). The attainment theorem requires an element of `Fin m`, so its meaningful domain is \(m\ge1\).

**Lines 1219–1247. OK.**

`one_annotator_above_range` concerns `geomMech 1 m ε k` alone.

Its proof evaluates the risk at \(p=1/2\), where it equals \(c^2/4\). This exceeds the endpoint bound above the cutoff.

The theorem leaves open whether a different mechanism attains the endpoint bound there. Lines 32–33 and 66–67 correctly preserve that distinction.

### 2.4. General number of annotators

**Lines 288–291, 492–519 and 1074–1121. OK.**

Putting \(r=e^{-\varepsilon}\), the Lean expression is exactly

\[
B_n=\frac1{1+r}
\left(
\frac{r^n}{1+r^n}
+\frac{1-r}{2}
\sum_{j=1}^{n-1}
\frac{r^n}{r^j+r^{n-j}}
\right).
\]

This agrees with Section 11.2.

The lower bound requires \(n\ge1\), \(\varepsilon\ge0\), probability measures and privacy. It places no condition on \(m\).

The proof constructs a path of deterministic datasets. It obtains the density inequalities using group privacy. The densities are Radon–Nikodym derivatives with respect to the initial output law, at lines 423–443.

The dual certificate is proved internally. It is absent from the public theorem's hypotheses.

For attainment, the conditions are exactly

\[
c=\tanh(n\varepsilon/2),\qquad b=\tanh(\varepsilon/2),
\]

\[
2c^2\le1,\qquad c^2+ncb\le1.
\]

These agree with Section 11.5.

The minimizing mechanism reads one fixed label position from each annotator. It then applies the clipped geometric mechanism to the count. The released value is the posterior mean for the equal prior on the two endpoint parameters.

At \(\varepsilon=0\), the clipped kernel is defined directly. Its endpoint masses are \(1/2\), and its interior masses vanish.

The two conditions are sufficient. The file makes no sharp-cutoff claim for general \(n\).

### 2.5. Prose problems and replacements

**Lines 26–27. Missing domain and remapping.**

The bare phrase “randomized response” can suggest releasing the bit itself. That would give a different squared risk.

Replacement:

> For every \(m\ge1\) and \(0\le\varepsilon\le\log(3+2\sqrt2)\), randomized response on one label attains the bound after mapping the reported bits \(0\) and \(1\) to \(1/(1+e^\varepsilon)\) and \(e^\varepsilon/(1+e^\varepsilon)\), respectively.

**Lines 39–42. Incomplete domain and unspecified prior.**

Replacement:

> Let \(n,m\ge1\), \(\varepsilon\ge0\), \(c=\tanh(n\varepsilon/2)\) and \(b=\tanh(\varepsilon/2)\). If \(2c^2\le1\) and \(c^2+ncb\le1\), the exact minimax risk is \(B_n\). The attaining mechanism applies the clipped geometric kernel to the count of one label from each annotator and releases the posterior mean under the equal prior on \(p=0\) and \(p=1\).

**Lines 46–47. Overgeneralization.**

The sentence can be read as applying to an arbitrary number of annotators. That reading is false.

There is a simple counterexample outside Lean. Take \(n=100\) and \(\varepsilon=1\).

With one label per annotator, even the nonprivate minimax risk is \(1/484\). The estimator \((X+5)/110\) has this constant risk and is Bayes under the \(\mathrm{Beta}(5,5)\) prior.

With two labels per annotator, release the average of all 200 labels with independent Laplace noise of scale \(1/100\). Its whole-annotator sensitivity is \(1/100\). Its worst squared risk is

\[
\frac1{800}+\frac2{100^2}
=\frac{29}{20000}<\frac1{484}.
\]

Thus the number of annotators matters.

The decimal `1.76` is an unlabelled numerical truncation. It is a valid sufficient bound for one annotator.

Replacement:

> For one annotator, every \(m\ge1\), and \(0\le\varepsilon\le\log(3+2\sqrt2)\), additional independent labels from that annotator do not reduce the minimax mean squared error over \(p\in[0,1]\).

**Lines 51–55. Density qualification.**

The proof uses almost-everywhere inequalities.

Replacement:

> Take densities of the path's output laws with respect to its initial law. Group privacy gives the required density inequalities almost everywhere. A fixed linear combination of these densities is then bounded above almost everywhere by the sum of the two endpoint squared-loss densities.

**Lines 59–62. Incorrect second moment.**

`cent`, lines 691–692, is \(2\widehat p-1\).

`geomMean_sq_le`, lines 744–753, controls its second moment.

The raw second moment of \(\widehat p\) need not agree at the two endpoints. For \(n=1\) and \(E=3\), I obtain \(3/16\) and \(7/16\).

The polynomial argument also splits at \(p=1/2\), lines 906–935.

Replacement:

> Write \(Z=2\widehat p-1\). The conditional mean of \(Z\) changes by at most \(2cb\) when the count changes by one. The conditional second moment of \(Z\) is maximal at both endpoint counts. On each side of \(p=1/2\), these bounds give a quadratic upper bound on the risk that is at most the endpoint risk.

**Lines 70–71. Excessive statement about fixed parameters.**

The proof includes a fixed-parameter risk identity at lines 1238–1241.

Replacement:

> The minimax results concern pure DP, independent labels with one common parameter, and worst-case squared risk over \(p\in[0,1]\). Pointwise optimality and approximate DP are outside their scope.

### 2.6. Prior art

**Lines 75–83. PROBLEM. Verdict: partly known.**

The geometric mechanism attribution is correct. [Ghosh, Roughgarden and Sundararajan, arXiv 0811.2841v3, Theorem 3.1](https://arxiv.org/abs/0811.2841) establishes optimal remapping for count queries, under its specified prior, loss and mechanism model. The printed theorem optimizes over oblivious mechanisms with count-valued responses.

The endpoint experiment is closely related. The present treatment additionally covers arbitrary real-valued estimates.

The cited [user-level private RLHF paper](https://arxiv.org/html/2502.17515v1) concerns estimation rates. In [arXiv 2611.28460v1](https://arxiv.org/abs/2611.28460), Theorems 3.1 and 3.5 are the norm-moment mean-estimation upper and lower bounds. The current wording groups these theorem numbers too broadly with stochastic convex optimization.

There are two closer precedents.

* [Nam, Park and Lee, arXiv 2605.02319v2, Corollary 6](https://arxiv.org/html/2605.02319) explicitly gives the maximality of binary randomized response, up to equivalence. It cites earlier binary-channel results.
* [Marchand, Perron and Gueye, Sankhyā 67, 526–537, 2005](https://dms.umontreal.ca/en/departmental-directory/professors/portrait/perronf) studied minimax estimation of a binomial proportion restricted to a symmetric interval. The [available HTML abstract](https://umontreal.academia.edu/FrancoisPerron) identifies squared loss and the equal endpoint prior. I verified the bibliographic record and abstract. I could not verify the exact one-observation theorem statement in full-text HTML.

The connection to the latter work is particularly close. The randomized response observation has parameter

\[
q=\frac{1-c}{2}+cp,
\qquad
q\in\left[\frac{1-c}{2},\frac{1+c}{2}\right].
\]

For \(c>0\), estimating \(p\) is an affine rescaling of this restricted binomial problem. The one-observation calculation follows easily from the endpoint-prior argument.

[Acharya, Liu and Sun](https://arxiv.org/abs/2211.03757) also study distribution estimation with several samples protected together under user-level local DP. Their results concern rates and phase transitions.

I did not find an earlier statement of the exact all-\(m\) equality with the same cutoff and observation model. I also did not find the exact general sufficient interval in Section 11.5.

Replacement for lines 75–83:

> The result is partly known. Ghosh, Roughgarden and Sundararajan established the optimal-remapping principle for geometric count mechanisms. Binary randomized response is a maximal private channel, as recalled by Nam, Park and Lee in Corollary 6. The one-label calculation is closely related to the classical restricted-binomial minimax problem studied by Marchand, Perron and Gueye. Earlier work on user-level private estimation and RLHF gives rate guarantees. We did not find the exact equality for every number of labels per annotator, or the stated sufficient interval for arbitrary \(n\), in the sources we examined.

## 3. L5. `DPLean/PostTraining/RankingRelease.lean`

### 3.1. Definitions and optimization domain

**Lines 221–273 and 602–611. OK.**

`RankProfile K` contains a permutation of the alternatives at each prompt.

`RankPair K` indexes each unordered pair exactly once. The smaller alternative index is placed first.

`PairLabels K` is the full Boolean function space on those pairs. No transitivity condition occurs.

`wrongLabels` counts disagreements. `rankDist` applies that loss to the labels of another ranking. It is the sum of the ordinary Kendall inversion distances across prompts.

`RankDP` uses the constantly true relation. Every two profiles are neighbours, even when all prompts differ.

The set in `rankWorstLoss_isLeast` quantifies over every probability-valued mechanism on this input and output space satisfying privacy. It contains the ball mechanism by lines 605–609.

The expected losses are finite because the output space is finite and the loss is bounded by \(J\).

The lower bound in `rankOptLoss_le_mean`, lines 526–541, applies to the uniform prior. The worst-case lower bound follows at lines 544–549.

There is no implicit restriction to mechanisms supported on rankings.

### 3.2. Convex order and attainment

**Lines 75–133, 189–204, 417–442 and 481–516. OK.**

The tournament argument is present in Lean.

`DConv` requires nondecreasing first differences. It is sufficient for the relevant convex functions restricted to the nonnegative integers.

`sum_tourCost_le` establishes the one-prompt comparison. `sum_wrongLabels_le` extends it across prompts.

The proof conditions on the first alternative. Section 12.2 of the reference report conditions on the last alternative. Both arguments are valid with their corresponding degree conventions.

`rankOptLoss_mul_sum_le` accepts arbitrary nonnegative column weights satisfying the likelihood-ratio condition. It also covers the identically zero column.

For every radius, the ball mechanism is private and its expected loss is independent of the input. A minimizing radius exists by finite minimization at lines 595–598.

### 3.3. Edge cases and product formula

**Lines 242–255, 353–403. OK.**

For \(K_i=0\), there is one empty permutation and no pair. For \(K_i=1\), there is one permutation and no pair.

Both contribute the factor one to the generating function.

The empty prompt type also causes no difficulty. Its profile space and label space are singletons.

If every \(K_i\le1\), then

\[
J=0,\quad A_0=1,\quad L(E)=0
\]

for the intended budgets. I proved the zero-loss case separately in Lean.

`sum_rankCount_pow` states the identity over every commutative semiring. Its inner indexing starts at zero, giving exactly

\[
\sum_{j=0}^{J}A_jq^j
=\prod_i\prod_{\ell=1}^{K_i}
(1+q+\cdots+q^{\ell-1}).
\]

The center-independence claim follows from `rankDist_mul_right` and `card_rankDist`.

### 3.4. Exact example

**Lines 620–662. OK.**

For three alternatives,

\[
(1+q)(1+q+q^2)=1+2q+2q^2+q^3.
\]

Thus \(A=(1,2,2,1)\) and \(J=3\).

I enumerated all six input permutations and all eight possible label vectors.

| Radius | Ranking-output weighted loss | Cyclic-output weighted loss |
|---:|---:|---:|
| 0 | \(9/8\) | \(3/2\) |
| 1 | \(13/12\) | \(5/4\) |
| 2 | \(21/16\) | \(3/2\) |
| 3 | \(3/2\) | \(3/2\) |

At radius one, a consistent output gives

\[
\frac{3\cdot2+4+3}{3(1+2)+2+1}
=\frac{13}{12}.
\]

Both cyclic label vectors have loss counts \((0,3,3,0)\). Neither improves the minimum.

The docstring's numerical example is a Lean theorem.

### 3.5. Prose problems and replacements

**Line 4. The title omits expectation and worst-case optimization.**

Replacement:

> Release of rankings by one annotator under pure DP: the exact minimum worst-case expected number of wrong pair labels.

**Lines 23–25. The radius must be specified.**

The example already demonstrates that different radii give different losses.

Replacement:

> A ball mechanism with a radius minimizing `rankBallLoss` attains the optimum. It releases the pair labels of a ranking profile. Its weights are \(E\) inside the chosen Kendall ball and one outside. Every radius gives an \(\varepsilon\)-DP mechanism with input-independent expected loss.

**Lines 33–35. The column argument needs normalization.**

Replacement:

> Fix an output \(y\). A column with zero probability at one input vanishes at every input. For any other column, divide by its smallest entry to obtain weights in \([1,E]\). The weighted mean loss is minimized by assigning weight \(E\) below an optimal loss threshold and one above it, with arbitrary admissible weights at ties.

**Lines 37–39. The tournament score is ambiguous.**

Replacement:

> Condition on the alternative \(v\) placed first by the uniform ranking. Its contribution is the number of alternatives that the released labels place before \(v\). The vector of these contributions is majorized by \((0,1,\ldots,K-1)\).

The application description at lines 29–31 is supported by the [reward-model training procedure in arXiv 2203.02155](https://arxiv.org/html/2203.02155). That procedure collects rankings and uses all within-prompt pair comparisons.

### 3.6. Prior art

**Lines 45–49. PROBLEM. Verdict: partly known.**

The cited mathematical framework is relevant.

* [Kairouz, Oh and Viswanath, arXiv 1407.1338](https://arxiv.org/abs/1407.1338), establish staircase mechanisms for a broad class of local-privacy utility problems.
* [Nam, Park and Lee, arXiv 2605.02319v2](https://arxiv.org/html/2605.02319), Theorems 5 and 11, characterize maximal channels and their symmetry reduction. Corollary 12 gives a single-orbit optimum under its transitivity and risk hypotheses.
* [Ravi, arXiv 2612.28090v1](https://arxiv.org/html/2612.28090v1), Theorem 1, gives a halfspace condition for active high sets in its private hypothesis-testing problem. The statement permits ties and includes dual prices.

The Kendall-ball kernel is a staircase mechanism. Its two likelihood levels are established prior structure.

The restriction to ranking outputs also has a short derivation from symmetry and threshold weighting. The additional mathematical content is the comparison against arbitrary tournament outputs.

The renewed search identified two relevant ranking-specific precedents.

[Ranking Differential Privacy](https://arxiv.org/abs/2301.00841) connects ranking privacy with the Mallows model and develops a synthetic ranking mechanism.

[Rank-Aware Differentially Private Release of Listwise Preferences for LLM Alignment, v3](https://arxiv.org/html/2610.37682), dated 18 December 2026, studies a rank-aware exponential mechanism. Definition 4.1 uses item relocation. Its principal mechanism releases a fixed-size binary partition. Appendix A also discusses stronger adjacency models.

I did not find the same minimax theorem for arbitrary whole-profile replacement with inconsistent pair-label outputs. I also did not find an earlier ranking-release theorem establishing the required tournament convex-order comparison.

Replacement for lines 45–49:

> The result is partly known. Staircase mechanisms and symmetry reductions for local DP were developed by Kairouz, Oh and Viswanath and by Nam, Park and Lee. Ravi established a related halfspace condition for optimal private hypothesis testing. Xu, Sun and Cheng studied Mallows-type private rankings. Chen and coauthors studied private listwise preference release under item relocation. The ball construction follows easily from threshold weighting and symmetry when outputs are rankings. We did not find an earlier result establishing the same optimum over arbitrary, possibly inconsistent pair labels.

## 4. Q5. `DPLean/Auditing/UserLevelApproxMean.lean`

### 4.1. Mechanisms and auditors

**Lines 455–471. OK.**

`userMeanValues` quantifies over

* an outcome type \(\Omega\) in the universe of the user type;
* an arbitrary measurable structure on \(\Omega\);
* a probability-valued mechanism for every secret configuration;
* a user-level approximately private mechanism;
* a guessing function with measurable fibers.

`UserSecretADP`, in `UserLevelApprox.lean`, lines 72–73, quantifies over every replacement vector and every measurable event. The additive allowance is \(\delta\) per event.

`auditMean`, in `UserLevel.lean`, lines 50–52, averages over all secret configurations with equal probability. It computes the expectation of the total number of correct bit guesses. It does not divide by the number of users or bits.

The deterministic guessing function is sufficient. Randomized guesses can be included in the observation experiment through independent randomness and postprocessing.

The universe restriction is harmless. I proved in scratch Lean that an arbitrary outcome space in an independent universe, with a measurable auditor, produces a value in `userMeanValues`. The proof maps the output measure through the guessing function.

The upper-bound theorems already accept independently quantified outcome universes.

The set is nonempty. `userAudit_mean_attained_adp`, lines 378–451, explicitly constructs a product of independent mixture channels.

The construction uses an independent reveal decision for each user. The privacy argument accounts for the total exceptional mass on an event. It does not charge \(\delta\) separately for each guess.

### 4.2. Transport certificate

**Lines 81–91, 115–179 and 203–238. OK.**

Let \(h=k-\mu\), \(g=k-h=\mu\).

The components of `IsMeanTransport` are exactly those of Section 6.3.

| Lean field | Mathematical condition |
|---|---|
| `nonneg` | \(\pi(A,B)\ge0\) |
| `row` | \(\sum_B\pi(A,B)=(h-\lvert A\rvert)_+\) |
| `col` | \(\sum_A\pi(A,B)=(g-\lvert B\rvert)_+/E\) |
| `cap` | \(\pi(A,B)\le\pi(\varnothing,A\triangle B)\) |

The destination index \(B\) represents correct positions. The destination error pattern is \(B^c\).

Lines 122–146 correctly implement the displacement \(D^c\) for \(D=A\triangle B\).

The proof applies the privacy inequality to a bounded nonnegative test function. Summing gives

\[
h-\mathbb E|A|\le\delta h,
\]

and consequently

\[
\mathbb E C_1\le\delta k+(1-\delta)\mu.
\]

`isGreatest_userMean_of_transport`, lines 463–471, contains the substantial hypothesis that a transport exists. The docstring correctly identifies this as conditional.

`userAudit_mean_le_of_oneUser`, lines 264–318, is a genuine reduction. Its hypothesis concerns mechanisms that release one user's guesses. The proof obtains those mechanisms by conditioning on the remaining inputs and postprocessing.

### 4.3. Exact maximum and threshold

**Lines 494–564 and 744–778. OK.**

The two unconditional `IsGreatest` theorems require

\[
\varepsilon\ge0,\qquad 0\le\delta\le1.
\]

Their additional hypotheses are respectively

\[
1\le k\le4
\]

and

\[
k\ge1,\qquad
E\ge(k-2)2^{k-1}+1.
\]

Neither has an unresolved transport assumption.

The threshold follows by evaluating the pure mean balance equation at \(k-1\). The positive contribution above \(k-1\) is one. The negative contribution is

\[
\sum_{j=0}^k\binom kj(k-1-j)_+
=(k-2)2^{k-1}+1.
\]

The subtraction \(k-2\) takes place in \(\mathbb R\).

| \(k\) | Minimum \(E\) in the large-budget theorem |
|---:|---:|
| 1 | 0 |
| 2 | 1 |
| 3 | 5 |
| 4 | 17 |
| 5 | 49 |

The first two conditions are automatic for \(E\ge1\).

The named unconditional theorems require positive \(k\). I separately proved in Lean that \(k=0\) gives greatest value zero. An empty user type also gives zero.

### 4.4. Explicit values

**Lines 721–741 and 783–798. OK.**

I recomputed the pure means from the threshold sums.

| \(k\) | Pure mean | Range |
|---:|---|---|
| 1 | \(E/(1+E)\) | All \(E\ge1\) |
| 2 | \(2(1+E)/(3+E)\) | All \(E\ge1\) |
| 3 | \(3(1+3E)/(4(1+E))\) | \(1\le E\le5\) |
| 4 | \(16(1+E)/(11+5E)\) | \(1\le E\le17\) |

The third formula is `GridMean.lean`, lines 820–821.

At \(k=2\), \(E=3\) and \(\delta=1/5\),

\[
\mu_2=\frac43,
\]

\[
2\delta+(1-\delta)\mu_2
=\frac25+\frac45\cdot\frac43
=\frac{22}{15}.
\]

`userMeanADP_example` proves the per-user numerical identity. The corresponding maximum follows from `isGreatest_userMean_of_le_four`.

The example uses a large illustrative value of \(\delta\). It carries no claim about practical privacy budgets.

### 4.5. External certificates

**Lines 27–29. The mathematical evidence is correct.**

I reran `scratch/night8/codex_s8_audit/interval.py`.

All 288 distinct endpoint systems for \(k=3,\ldots,20\) passed.

I checked the certificate construction against Section 6.4, lines 1304–1384 of the reference report. The program uses numerical optimization to identify a support. It then solves the reduced equations exactly and verifies nonnegativity, marginal equalities and capacity inequalities with rational arithmetic.

The interpolation argument extends those checks to every \(E\ge1\).

The resulting proof through \(k=20\) is computer-assisted and external to Lean. The docstring already discloses this.

The arbitrary-\(k\) transport existence statement remains unresolved.

### 4.6. Prose problems and replacements

**Lines 7–9 and 456. Observer precision.**

Replacement:

> All \(Uk\) secret bits are independent and uniform. The auditor observes one mechanism output and uses a measurable guessing rule for all bits. The optimization ranges over probability-valued mechanisms and measurable auditors. The Lean set uses outcome spaces in the universe of the user type. Mapping observations to guesses preserves the objective and removes any dependence on that universe restriction.

**Line 25. Missing ranges for the explicit formulas.**

Replacement:

> The one-bit and two-bit formulas hold for every \(E\ge1\). The displayed pure-DP formulas `gridUserMean_three` and `gridUserMean_four` apply for \(E\le5\) and \(E\le17\), respectively.

**Lines 27–29. Distinguish the conjecture from the external proof.**

The existing wording can suggest that every parameter outside the two Lean ranges remains mathematically unresolved.

The pure case is already established for arbitrary \(k\). The case \(\delta=1\) is immediate. At \(\varepsilon=0\), the individual binary testing bound also establishes the formula for every \(k\).

Replacement:

> For \(k\ge5\) below the stated large-budget threshold, this file gives a conditional upper bound through the transport certificate. Exact finite certificates outside Lean establish the formula for every \(k\le20\) and every budget. The extension to arbitrary \(k\) and budgets remains conjectural. The pure-DP case is already established for every \(k\).

**Lines 33–36. The expectation notation is ambiguous.**

The symbol \(E\) was defined as \(e^\varepsilon\). The expression `E|A|` can therefore be read as multiplication.

The positive-mass statement applies to source rows alone.

Replacement:

> Let \(A\) be the error set and \(B\) the destination set of correct positions. For \(D=A\triangle B\), flip the secret bits outside \(D\) and apply the DP inequality to the test function \(A\mapsto\pi(A,A\triangle D)\), bounded by \(\pi(\varnothing,D)\). Summing gives \(\mathbb E[|A|]\ge(1-\delta)(k-\mu)\). When \(k-\mu\le1\), only the empty source row can have positive mass.

### 4.7. Prior art

**Lines 42–45. PROBLEM. Verdict: the general formula was not found. Several special cases are known.**

The description of [arXiv 2606.09161v2](https://arxiv.org/abs/2606.09161v2) needs a narrower qualification. Its main characterization concerns \((0,\delta)\)-LDP with input alphabet sizes two and three and arbitrary output alphabet size. It also identifies additional extreme mechanisms for larger alphabets.

[ArXiv 2605.02319v2](https://arxiv.org/html/2605.02319) supplies the general pure-LDP structural results.

The one-bit formula follows easily from binary approximate-DP testing. In particular, its success probability is

\[
\frac{E+\delta}{1+E}.
\]

The earlier internal note `scan6_audit_approx.md`, lines 102–109, already gives the two-bit monotone-score result. Taking the normalized score \(h=(0,1/2,1)\) recovers the two-bit mean formula.

`GridMean.lean`, lines 441–444 and 726–730, establishes the general pure case.

The renewed search found related privacy-distortion work, including [Privacy-Utility Trade-Off](https://arxiv.org/abs/2204.12057), and the one-run guessing inequalities in [arXiv 2410.22235v1, Theorem 9](https://arxiv.org/html/2410.22235v1). I did not find the general approximate-DP mean formula for uniform binary vectors with whole-user replacement and bitwise accuracy.

Replacement:

> The pure-DP mean is established in `GridMean`. The one-bit formula follows easily from binary private testing, and an earlier internal argument covers two bits. Rawat and coauthors characterize extreme points of \((0,\delta)\)-LDP channels for input alphabet sizes two and three. Nam, Park and Lee give structural and symmetry results for pure local DP. We did not find a published closed form covering the present approximate-DP mean theorem for uniform binary vectors under whole-user replacement.

## 5. Q6. `DPLean/Auditing/ThreeCanaries.lean`

### 5.1. Product mechanism and observer

**Lines 58–77, 190–233 and 439–446. OK.**

`thrChannel` assigns weight \(E\) to every guess with at least \(t\) correct positions. All other guesses have weight one.

`thrMech` takes the product across users. In the privacy proof, all unchanged-user factors cancel. The remaining likelihood ratio is at most \(E\).

`thrMech_tail` proves the tail equality for every \(k,t,U,v\).

`auditTailValues` contains precisely the success probabilities of private probability-valued mechanisms whose outputs are complete guess vectors. The auditor is `id`.

This is enough for `not_isGreatest_allCorrect`. Both compared products belong to that set. The strict comparison supplies a genuine feasible competitor.

It is also enough for the positive greatest-value claim.

For an arbitrary measurable observation \(M\) and guessing rule \(G\), define

\[
N(s)=G_\#M(s).
\]

For every guess event \(A\),

\[
N(s)(A)=M(s)(G^{-1}(A)).
\]

Consequently, \(N\) satisfies the same privacy guarantee and has exactly the same tail probability.

I proved this statement separately in Lean for arbitrary outcome universes.

`TwoUsersExact.lean`, lines 403–406, already proves the upper bound for arbitrary measurable observations and guessing functions. Lines 529–537 explicitly describe the relationship to the restricted set.

The module docstring omits that explanation.

### 5.2. Fixed offsets

**Lines 336–337 and 449–466. OK.**

The comparison theorem assumes exactly

\[
U\ge50000,\qquad 2U\le v,\qquad100v\le201U.
\]

The last condition is equivalent to \(v\le2.01U\).

The interval contains valid success thresholds and is nonempty.

The offset corollary at lines 455–457 takes

```lean
(C : ℕ)
```

and requires

\[
U\ge50000,\qquad U\ge100C.
\]

The impossibility theorem at lines 461–466 takes

```lean
C : ℤ
```

Its witness is

\[
D=\max(C,0),\qquad
U=50000+100D,\qquad
v=2U+D.
\]

For \(C\ge0\), this is the witness stated in the question.

For \(C<0\), it gives \(U=50000\) and \(v=100000\). This satisfies \(v\ge2U+C\).

In both cases,

\[
100(v-2U)\le U,
\]

so the strict comparison applies.

The result excludes every integer offset at the single budget \(E=3\). The proof also establishes failure on a linearly growing interval of offsets.

The two-bit precedent is correct. `ManyUsersTwo.lean`, lines 1018–1022, 1034–1041 and 1138–1148, establishes the corresponding optimum for \(v\ge U+2\).

### 5.3. Generating functions and large-user comparison

**Lines 307–316 and 336–436. OK.**

With \(k=3\) and \(E=3\), the unnormalized weight vectors are

\[
(1,3,9,3),\qquad(1,3,3,3).
\]

Their sums are 16 and 10. Therefore

\[
P(z)=\frac{1+3z+9z^2+3z^3}{16},
\]

\[
Q(z)=\frac{1+3z+3z^2+3z^3}{10}.
\]

Both identities are Lean theorems.

I independently checked

\[
zP'(z)-2P(z)=\frac{3z^3-3z-2}{16},
\]

\[
zQ'(z)-2Q(z)=\frac{3z^3-3z-2}{10}.
\]

The positive common root is numerically

\[
z=1.24001180971763\ldots
\]

At that root,

\[
P(z)-Q(z)=\frac3{80}(7z^2-6z-3)>0.
\]

The common-root calculation is valid mathematical motivation outside Lean.

The Lean proof instead uses the rational points

\[
w=\frac{253}{200},\qquad
x=\frac{51}{40},\qquad
y=\frac{257}{200}.
\]

All lie above the common root.

It takes

\[
v'=2U+\lfloor U/50\rfloor.
\]

I checked the rational inequalities used in the three estimates, including the rounding allowance in the second estimate.

| Contribution relative to \(P(x)^U\) | Proven upper bound |
|---|---:|
| Counts below \(v\) | \(45/100\) |
| Counts above \(v'\) | \(52/100\) |
| All-correct comparison term | \(1/100\) |
| Sum | \(98/100\) |

The strict inequality follows. The constant 50000 is sufficient for these estimates. Necessity is unproved.

**Practical scale.** The large-user theorem concerns a very small tail probability. Using \(x=5/4\), even the threshold-two product satisfies

\[
\Pr[S_U\ge2U]
\le\left(\frac{1579}{1600}\right)^U.
\]

At \(U=50000\), this is below \(10^{-286}\). This independent calculation is outside Lean. The small-user witnesses establish failure at much less extreme parameters.

### 5.4. A correction to the reference argument

**`reviews/codex_scan8_audit_check.md`, line 1483. PROBLEM.**

The quadratic used there has value

\[
7(6/5)^2-6(6/5)-3=-3/25.
\]

The claimed positivity at \(6/5\) does not hold.

At \(31/25\), the cubic and quadratic have values

\[
3(31/25)^3-3(31/25)-2=-2/15625,
\]

\[
7(31/25)^2-6(31/25)-3=202/625.
\]

Both functions are increasing in the relevant interval.

Replacement:

> The positive root satisfies \(z>31/25\), since \(3(31/25)^3-3(31/25)-2=-2/15625\). The quadratic \(7z^2-6z-3\) is increasing there and has value \(202/625>0\) at \(31/25\).

This correction preserves the reference theorem. The Lean proof uses independent rational estimates.

### 5.5. Exact two-user optimum

**Lines 471–503. OK.**

I recomputed all five threshold-product values and all five candidates in `twoUserMax`.

| \(t\) | Identical threshold product | `twoUserVal` |
|---:|---:|---:|
| 0 | \(7/64\) | \(7/26\) |
| 1 | \(63/484\) | \(63/232\) |
| 2 | \(63/256\) | \(63/202\) |
| 3 | \(27/100\) | \(27/100\) |
| 4 | \(7/64\) | \(7/26\) |

The optimal unrestricted candidate has seven successful guess configurations of weight nine. Its normalization is

\[
7\cdot9+41\cdot3+16=202.
\]

The resulting value is

\[
\frac{63}{202}=0.3118811881\ldots
\]

The best identical threshold product gives \(27/100\).

`sup_thrTail_two_users_five` optimizes over `range 5`. Every larger threshold gives the same uniform channel as threshold four. I proved the upper bound for every natural threshold separately in Lean.

The relative improvement is approximately \(15.51\%\), agreeing with Section 7.1.

The numerical optimum also follows immediately from the earlier `GridTwoThree.lean`, lines 90 and 776–789, which gives

\[
\frac{7E^2}{7E^2+41E+16}.
\]

I checked this specialization separately in Lean.

### 5.6. Four users and external numerical checks

**Lines 506–515. OK.**

Exact convolution gives

\[
\Pr_3[S_4\ge9]=\frac{2619}{10000},
\]

\[
\Pr_2[S_4\ge9]=\frac{17523}{65536}.
\]

The second is larger. Both values and their comparison are Lean theorems.

**Lines 41–42. PROBLEM.**

I independently repeated the external computations using integer convolution.

| \(U\) | Integer thresholds checked | Minimum numerical ratio \(\Pr_2/\Pr_3\) |
|---:|---|---:|
| 100 | 200 through 201 | 2.630307 |
| 1000 | 2000 through 2010 | 3617.494507 |

Every comparison was checked exactly. The displayed ratios are rounded.

The values 100 and 1000 are external computational examples. The existing wording identifies a script but leaves the tested thresholds unspecified.

Replacement:

> The sufficient bound \(U\ge50000\) comes from explicit rational estimates. Separate exact numerical convolution outside Lean confirms the same strict comparison at every integer threshold from 200 through 201 for \(U=100\), and from 2000 through 2010 for \(U=1000\). We have not determined the smallest sufficient number of users.

### 5.7. Other prose problems and replacements

**Lines 6–10 and 28–29. Missing observer explanation.**

Replacement:

> The auditor observes one private output and makes a measurable guess for every bit. The set `auditTailValues` uses mechanisms that release the guesses directly. Mapping any private observation through the guessing rule preserves privacy and the success probability. Thus this restriction preserves the optimum.

**Lines 12–15. Internal attribution.**

The docstring correctly identifies the issue as internal and explicitly excludes a published-paper attribution.

The precise historical claim needs care. The available internal note `scan8_audit_approx_exact.md`, lines 16 and 175–188, records evidence against a simple fixed-offset rule. I did not locate a separate note affirmatively stating the universal rule as a conjecture.

Replacement:

> We consider the internal conjecture that, for three canaries per user, some fixed integer \(C\) makes the all-correct product optimal for every \(U\) and every \(v\ge2U+C\). This question arose in the project's internal research notes. The conjecture fails at \(e^\varepsilon=3\). No claim of a published paper is challenged here.

**Lines 19–20. Privacy-unit wording.**

Replacement:

> For every \(k,t,U\) and \(\varepsilon\ge0\), the product mechanism satisfies pure \(\varepsilon\)-DP under replacement of the entire bit vector of any one user. Its probability of at least \(v\) correct guesses is `thrTail ε k t U v`.

**Lines 25–27. Natural and integer offsets.**

Replacement:

> For every nonnegative integer \(C\), threshold two strictly improves on threshold three at \(v=2U+C\) whenever \(U\ge\max(50000,100C)\). For an arbitrary integer \(C\), put \(D=\max(C,0)\). The witness \(U=50000+100D,\ v=2U+D\) disproves universal optimality above \(2U+C\).

**Lines 36–39. Mathematical motivation outside Lean.**

Replacement:

> The choice of rational evaluation points is motivated by the common positive solution of \(3z^3=2+3z\), where both tilted means equal two and \(P(z)>Q(z)\). This motivation is outside Lean. The formal proof evaluates the generating functions at \(253/200,\ 51/40,\ 257/200\) and uses \(v'=2U+\lfloor U/50\rfloor\).

### 5.8. Prior art

**Lines 44–49. Verdict: the fixed-offset impossibility was not found. The two-user value is an existing specialization.**

The renewed search covered one-run auditing, grouped secrets, several canaries per user, optimal guessing probabilities and locally private channels.

[Steinke, Nasr and Jagielski](https://arxiv.org/abs/2305.08846) establish the one-training-run auditing framework. Their inclusion-bit model motivates the setting.

[Mahloujifar, Melis and Chaudhuri](https://arxiv.org/html/2410.22235v1) give guessing inequalities for an alphabet of independent secrets. Their principal statistic counts correctly guessed secrets.

The present statistic counts individual correct bits inside jointly protected user vectors. That distinction matters for the product comparison.

The closest local precedents are `ManyUsersTwo.lean`, `TwoUsersExact.lean` and `GridTwoThree.lean`.

I did not find a published result ruling out every fixed offset for the three-canary all-correct product. The exact two-user number follows easily from the earlier local theorem.

Replacement:

> The one-run audit framework originates with Steinke, Nasr and Jagielski. Earlier work in this library establishes the two-canary product theorem and an exact two-user optimization theorem. The value \(63/202\) follows easily by specializing the existing three-canary, two-user formula at \(e^\varepsilon=3\). We did not find an earlier published result excluding every fixed offset \(C\) for the three-canary all-correct product. The generating-function estimates use standard Chernoff bounds.

## 6. Published-paper claims and numerical status

None of the four module docstrings asserts that an inequality or privacy guarantee printed in a published paper fails.

There is consequently no printed expression to compare against a Lean counterexample, no interpretation-dependent published verdict, and no missing modelling-choice table for such a verdict.

The scope qualifications in L4 and the internal conjecture in Q6 concern mathematical models defined within the project. The cited published guarantees remain unaffected.

The numerical statements requiring explicit publication labels are as follows.

| File and lines | Quantity | Status |
|---|---|---|
| `AnnotatorMinimax.lean` 47 | \(1.76\) | Unlabelled numerical truncation. The exact cutoff is a Lean theorem. |
| `UserLevelApproxMean.lean` 28–29 | \(k\le20\) | Explicitly identified as external exact certification. Independently reproduced. |
| `ThreeCanaries.lean` 36–38 | Common tilted mean \(2\), cubic root and \(P>Q\) at that root | Exact mathematical calculation outside Lean. The module needs to identify its motivational role. |
| `ThreeCanaries.lean` 41–42 | \(U=100,1000\) | External exact numerical checks. The tested threshold intervals and numerical status need explicit wording. |

All other mathematical values, thresholds and generating-function coefficients in the four module docstrings are supported by the audited Lean declarations, their proofs, or the identified earlier library theorems.