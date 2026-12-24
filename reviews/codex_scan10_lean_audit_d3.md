# codex review (lean audit d3: secret sketch, averaged notes, many questions about one secret), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Finding |
|---|---|---|
| F1. Adaptive mechanism and guessing model | OK | The definitions represent finite adaptive private channels and one randomized final guess. |
| F1. Error floors in Theorem 1 | PROBLEM | The paper imposes conditional floors at every reached history. Lean assumes their unconditional consequences. The distinction needs explicit wording. |
| F1. Exact recursion and attainment | OK | The upper bound and the attaining mechanism are both proved. |
| F1. Probability interpretation | PROBLEM | `successSet` accepts arbitrary real weights. Its interpretation as probabilities requires `IsLaw π`. |
| F1. Two-turn formula | OK | The formula, attainment, small cases and budget ordering are correct. |
| F1. Pairwise curve and strict gap | OK | The curve-only optimization has the intended meaning. The strict gap is substantive. |
| F1. Equal-budget limitation | PROBLEM | The file proves the general gap under equal budgets. Equality of budgets is not necessary for a gap in every individual example. |
| F1. Five-turn certificate | OK | Independent LP gives 0.3944784490097086. The kernel checks the certificate using standard axioms only. |
| F1. Prior art | OK | The recursion and two-turn formula follow easily from earlier results. I found no earlier matching general strict-gap theorem. |
| P1. Printed formula and theorem number | OK | Equation (5) and the privacy Theorem 4.1 in Section 4.1 are transcribed correctly. |
| P1. Algorithm and modelling table | PROBLEM | The table needs the optimizer, initialization, client visibility and sampling independence qualifications. |
| P1. Failure for arbitrary constants | OK | The one-client construction satisfies the printed budget condition and noise inequality. |
| P1. Large-sketch theorem | PROBLEM | The prose includes zero and unrestricted parameters for which the printed calibration is undefined or the equality hypothesis can be impossible. |
| P1. BERT experimental claim | PROBLEM | The experimental privacy pair fails for worst-case GD losses. Applicability of the existential-constant theorem at those parameters is unestablished. |
| P1. BERT numerical certificate | OK | The finite-sketch event gap is approximately 0.00305686. Lean proves more than 0.0023. |
| P1. Corrected mechanism | OK | The second clipping operation gives the stated GDP guarantee. Replacement adjacency requires the factor two. |
| P1. Earlier work | PROBLEM | The Pith description is substantially accurate. A 2022 paper already gives the projected-vector clipping construction. |
| O3. Exact integer sensitivity | OK | The integer formula, witnesses, upper limits and divisibility condition are correct. |
| O3. Clipping and zero-out claims | OK | Both orders of clipping and the surviving-note restrictions are represented faithfully. |
| O3. Fixed divisor and repeated selection | OK | The sets distinguish a raw-count promise from selection that runs again. Both sharp constants are proved. |
| O3. Scope and GDP prose | PROBLEM | Several sentences omit positivity, finiteness and upper-limit adjacency assumptions. |
| O2c. Patient sampling | PROBLEM | The theorem matches the earlier review. The overview omits the unit norm bound and the full-transcript observation model. |
| O3. Numerical examples | OK | Independent enumeration and Gaussian calculations reproduce the values. |
| O3. Earlier work | PROBLEM | The additions need their own qualified verdicts. Earlier work contains the prefix replacement argument. |
| Lean verification | OK | All three files passed. All 82 axiom inspections used only standard axioms. |

## 1. Lean verification

I checked copies of all three files with `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false`. I ran one Lean process at a time. All checks completed successfully.

I compared each source file with the corresponding portion of its checked copy. All three comparisons passed.

I changed no project source file. All audit files are confined to the authorized scratch directory.

| File | `#print axioms` checks | Result |
|---|---:|---|
| `MultiTurnSecret.lean` | 29 | Standard axioms only |
| `SecretSketch.lean` | 20 | Standard axioms only |
| `AveragedNotes.lean` | 33 | Standard axioms only |

The standard axioms appearing in the results were `propext`, `Classical.choice` and `Quot.sound`.

The private certificate lemmas `certOK_eq` and `root_value` depend only on `propext`. In particular, the checked numerical certificate introduces no compiler evaluation axiom.

I found no `sorry`, `admit`, additional axiom declaration or `native_decide` in these files.

The inspected declarations include every public `IsGreatest` and `IsLUB` result discussed below. There is no separate `IsLeast` statement in the three files.

## 2. F1. `DPLean/Extraction/MultiTurnSecret.lean`

### 2.1. Published model and Theorem 1

I checked [arXiv 2612.07555v2](https://arxiv.org/html/2612.07555v2), including Sections 3, 4 and 5.2 and Appendix A.3. The [version history](https://arxiv.org/abs/2612.07555v2) confirms 9 December 2026.

The earlier reference is `reviews/codex_scan9_fresh_check.md`, lines 19 to 106.

| Object | Lean lines | Assessment |
|---|---:|---|
| `IsAdaptiveDP` | 117 to 121 | Correct. Each conditional channel is a probability law. Every ordered pair of secrets is compared. |
| `transcriptProb` | 123 to 125 | Correct product of chronological conditional probabilities. |
| `successProb` | 127 to 129 | Correct expected probability of one successful randomized guess. |
| `successSet` | 131 to 134 | Correct optimization over finite output alphabets, channels and guessing rules, subject to the prior qualification below. |
| `bayesSuccess` | 1770 to 1773 | Correct sum of the largest joint probability at each transcript. |
| `amplify` | 1775 to 1776 | Exactly the odds-growth function in Equation (5) of the prompt paper. |
| `printed_theorem_one` | 1962 to 1977 | Correct total-budget and suffix-budget inequalities. |
| `printed_bound_example` | 2194 to 2225 | Correct release numbering, floors and numerical comparisons. |

The paper uses a fixed secret and a common output space. The observer knows the prior and the mechanism. The external model's responses carry no additional secret information conditional on the released prompts. The Lean model represents this observer correctly.

The finite alphabet restriction is explicit. A mechanism may choose its own finite alphabet. It remains fixed across that mechanism's histories.

The requirement imposed by `IsAdaptiveDP` at unreachable histories causes no loss here. The all-pairs finite likelihood-ratio condition gives common support along every reachable prefix. A channel on an unreachable prefix can be completed with a secret-independent law.

**The error-floor distinction matters.**

Equation (4) in the paper requires

\[
\mathbb E[1-\max_i\pi_{j+1}(i)\mid O_{<j}=h]\ge d_j
\]

at every reached history \(h\).

The Lean hypothesis at line 1966 is

\[
\operatorname{bayesSuccess}(j,\pi,P)\le 1-d_j.
\]

The first condition implies the second by averaging. The converse can fail.

Consequently, the Lean theorem establishes the paper's conclusion under a weaker floor hypothesis. This is mathematically sufficient. Lean does not formalize the conditional floor and the averaging implication as separate statements.

The suffix indexing is correct. After release \(j\), the remaining zero-based budget indices are \(j,\ldots,T-1\).

**Replacement for lines 12 and 28**

> Theorem 1 is valid in this finite model. The paper requires a conditional Bayes-error floor at every reached history. Averaging that condition gives the hypothesis of `printed_theorem_one`, which proves the same conclusion under the resulting unconditional floors.

**Replacement for lines 31 to 35**

> Each mechanism has a fixed finite output alphabet shared by all secrets. Pure differential privacy gives common support on reachable histories. Channels on unreachable histories can be completed with a secret-independent law. This completion argument is outside Lean.

### 2.2. Exact recursion and the optimization set

Lines 139 to 151 define the intended staircase vectors, feasible weights and recursive value.

The normalization condition is imposed separately for every secret. Nonnegativity is explicit. The feasible set is nonempty. The weight on the empty subset alone can be one. Compactness and attainment are established at lines 218 onward.

The decisive results are at lines 314, 358, 410, 429 and 466 to 477.

The proof establishes both directions independently.

* `successProb_le` bounds every admissible mechanism and guessing rule.
* `exists_successProb_eq` constructs a mechanism with outputs in `Finset I`.
* `isGreatest_optValue` combines membership with the upper bound.

The definition of `successSet` quantifies over output types in the secret type's universe. This does not limit the finite distributions represented. Every finite alphabet can be relabelled by a finite type in that universe. The upper-bound theorem separately permits arbitrary output universes.

There is no optimality assumption hidden in the main theorem.

**One qualification concerns the prior.**

The generic recursion accepts arbitrary \(\pi:I\to\mathbb R\). The main maximum theorem has no `IsLaw π` hypothesis.

I verified the following additional statement in the scratch copy. With one secret, zero turns and weight two, `successSet` has greatest element two.

This is a legitimate property of the homogeneous extension. It shows why an unconditional description of every element as a probability is inaccurate.

The uniform examples have normalized priors. `printed_theorem_one` explicitly requires `IsLaw π`. Those results are unaffected.

**Replacement for lines 35 and 39**

> For a probability law `π`, `successSet E T π` contains the success probabilities of all admissible finite adaptive mechanisms and final guessing rules. The recursion is defined more generally for real weight vectors. The maximum theorem assumes a nonempty finite secret space and likelihood-ratio limits at least one.

### 2.3. Two turns

Lines 594 to 602 and 634 to 724 establish

\[
W_2(K,a,b)=
\max_{1\le m\le K}
\frac{mab}{(b+m-1)(K+m(a-1))}.
\]

The assumptions are \(K\ge1\) and \(a,b\ge1\).

The upper bound uses the posterior mass of a subset of size \(m\). The lower bound uses cyclic shifts of a subset and randomized response on the resulting candidates.

The private lemma `twoTurn_sup`, lines 2068 to 2072, assumes that a specified \(m\) maximizes the finite expression. The public general theorem already establishes the maximum formula. The specializations discharge the finite comparisons.

`twoTurn_le_succ_iff`, lines 2074 to 2077, assumes **strictly** \(a,b>1\). Its comparison is

\[
m(m+1)(a-1)\le K(b-1).
\]

The closed formulas remain valid at the endpoint \(a=b=1\).

I independently solved the channel optimization for the following cases.

| \(K\) | First limit | Second limit | Maximum |
|---:|---:|---:|---:|
| 3 | 2 | 2 | \(8/15\) |
| 4 | 2 | 2 | \(4/9\) |
| 5 | 2 | 3 | \(9/20\) |
| 5 | 3 | 2 | \(4/9\) |

These agree with lines 2093 to 2166. The order effect is genuine.

**Replacement for lines 44 to 47**

> For \(K\ge1\) equally likely secrets and likelihood-ratio limits \(a,b\ge1\), `isGreatest_twoTurn` gives the displayed maximum. When \(a,b>1\), `twoTurn_le_succ_iff` determines when increasing the candidate count by one improves or preserves the value.

### 2.4. The pairwise curve and strictness

The definitions at lines 1396 to 1407 agree with the binary randomized-response testing region.

`test_le_pairCurve`, lines 1497 to 1500, permits randomized tests with values in \([0,1]\). It applies to every admissible adaptive mechanism.

`pairCurve_attained`, lines 1663 to 1667, supplies a test between the two binomial count laws with the desired size and power.

The caveat at lines 83 to 84 is accurate. There is no separate construction there of the independent randomized responses as an `IsAdaptiveDP` mechanism.

The count is most clearly described as the number of reports equal to a specified binary label. Its two laws have success parameters \(p\) and \(1-p\). An observer can compute that count without knowing the true secret.

**Replacement for lines 83 to 84**

> `pairCurve_attained` constructs randomized tests of the number of reports equal to a fixed binary label. It uses the two binomial laws induced by independent binary randomized response. The file does not separately instantiate those responses as an `IsAdaptiveDP` mechanism.

#### Is `isGreatest_pairBound` the right statement?

**Yes, for the uniform prior and the final pairwise curve alone.**

Lines 1723 to 1726 quantify over all channels

\[
P:\operatorname{Fin}K\longrightarrow
\operatorname{Finset}(\operatorname{Fin}K)\longrightarrow\mathbb R.
\]

The conditions require normalized rows, output sets of size at most one almost surely, and `CurveLE` for every ordered pair.

`DPLean/Extraction/Basic.lean`, lines 35 to 43, defines the curve constraint over all events and the hit probability.

`DPLean/Extraction/Maximum.lean`, lines 169 to 184, supplies the exact uniform feasibility characterization and an attaining channel.

A final randomized guess can be absorbed into the channel by post-processing. The empty output permits abstention. Filling an empty output with an arbitrary guess preserves the curve constraint and cannot decrease success.

Thus the maximum coincides with the best bound obtainable solely from the final pairwise testing constraints. There is no requirement that this channel decompose into \(T\) private releases. That distinction is essential to the result.

The curve-only maximum satisfies

\[
a\le \operatorname{pairCurve}
\left(\frac{1-a}{K-1}\right).
\]

The proof of `strict_gap`, lines 1761 to 1766, establishes

\[
W_T<\operatorname{pairBound}
\le\frac{e^{T\varepsilon}}{K-1+e^{T\varepsilon}}.
\]

The second comparison is non-strict. The file correctly gives a separate strict numerical example.

The central contradiction at lines 1044 to 1108 uses three distinct secrets and two remaining release levels. The endpoint argument at lines 1110 onward uses normalization of the continuation channel. Neither argument assumes the desired strictness.

The proof description at lines 62 to 66 needs slightly more precise quantifiers.

**Replacement for lines 48 to 51**

> For a uniform prior, `pairBound` is the largest success probability among all final decision channels satisfying the pairwise testing curve. These channels need not admit a decomposition into the prescribed private turns. For \(K\ge3\), \(T\ge2\) and a common positive budget, `strict_gap` proves that the adaptive maximum is strictly smaller.

**Replacement for lines 62 to 66**

> An optimal mechanism can be chosen with staircase columns. Equality in the curve bound would force equality for every ordered pair at a common supporting threshold \(e^{d\varepsilon}\), with \(d\in\{-T,-T+2,\ldots,T\}\). At an interior threshold, a positive first-turn column gives equal probabilities to two of three secrets. The equality conditions then require the next positive column to distinguish all three probabilities. A staircase column has only two possible entries. The upper endpoint contradicts the continuation row sums.

#### Equal budgets

Line 82 says the strict gap needs equal budgets. The theorem assumes equal budgets. Necessity is a separate question.

There is already a simple unequal-budget check. For \(K=5\) and limits \(2,3\), the four binary likelihood ratios are \(6,3/2,2/3,1/6\). Evaluating the corresponding supporting inequalities gives the curve bound \(6/11\). The two-turn optimum is \(9/20\).

Therefore an unequal-budget gap exists in this example. This observation is outside Lean. The heterogeneous binary composition precedent is [The Complexity of Computing the Optimal Composition of Differential Privacy](https://arxiv.org/html/1507.03113v2), Theorem 1.5.

**Replacement for line 82**

> The general strict-gap theorem assumes equal positive budgets. This file does not establish the corresponding general result for unequal budgets.

### 2.5. The five-turn example

The printed example in [Section 5.2](https://arxiv.org/html/2612.07555v2#S5.SS2) uses precisely the following parameters.

| Parameter | Value |
|---|---:|
| Secret count | 5 |
| Releases | 5 |
| Budget per release | 0.5 |
| Initial success | 0.2 |
| Bayes-error floors after releases 1 through 4 | 0.58 |
| Bayes-error floor after release 5 | 0.2 |

These are the worked example's zero-one error floors. Section 6.4 separately discusses semantic distortion and experimental mechanisms.

I used an independent recursive linear program with all 32 subset columns at every state. I retained the full five-dimensional weight vector and used permutation symmetry to cache equivalent subproblems.

I computed the curve bound independently by intersecting the binary likelihood-ratio ROC segments with the uniform guessing constraint.

| Quantity | Independent value | Lean status |
|---|---:|---|
| \(e^{1/2}\) | 1.6487212707001282 | Rational enclosure proved |
| Adaptive maximum | 0.3944784490097086 | Enclosure proved |
| Minimum Bayes error | 0.6055215509902914 | Numerical consequence |
| Pairwise curve bound | 0.4759395865748474 | Numerical evaluation |
| Total-budget bound | 0.7528193114291689 | Numerical evaluation |
| Release 1 floor term | 0.8425369389185814 | Greater than 0.544 proved |
| Release 2 floor term | 0.7644487740848599 | Greater than 0.544 proved |
| Release 3 floor term | 0.6631194241641880 | Greater than 0.544 proved |
| Release 4 floor term | 0.5441910450654801 | Greater than 0.544 proved |
| Release 5 floor term | 0.8 | Greater than 0.544 proved |

The printed example's rounded error values 0.247 and 0.456 are consistent with these calculations.

The two rational substitution points give independent LP values of 0.3944784300457741 and 0.3944784568688290. They support the Lean enclosure.

The main theorem at lines 2822 to 2829 proves

\[
0.39447843\le W_5\le0.39447848.
\]

The inequalities are inclusive.

#### Certificate

Lines 2232 to 2285 define the dual table and the kernel checks.

I added scratch-only kernel checks of the table length and the sum of the numbers of column inequalities. Both passed.

| Certificate statistic | Verified value |
|---|---:|
| Dual states | 41 |
| Column inequalities | 377 |
| Root integer value | 197239240 |
| Certificate scale | 100000000 |
| Lower-bound policy states with at least two turns left | 7 |

The upper-bound table uses the likelihood-ratio limit \(16487213/10^7\). The lower bound uses \(16487212/10^7\). Their ordering around \(e^{1/2}\) is proved at lines 2522 onward and 2807 to 2812.

The seven lower-bound states correspond to the seven explicit applications of `low_step` at lines 2742 to 2799.

The original file verifies the inequalities. It does not separately state the counts 41, 377 and seven as numerical theorems. These are verified structural counts.

#### Floors of the attaining policy

I independently reconstructed the attaining policy in `reviews/codex_scan9_fresh_check.md`, lines 1156 to 1207. I enumerated its reachable posterior states, including inactive secrets.

| Release | Largest conditional expected success | Required maximum |
|---:|---:|---:|
| 1 | 0.261808069 | 0.42 |
| 2 | 0.261808069 | 0.42 |
| 3 | 0.401115895 | 0.42 |
| 4 | 0.413108696 | 0.42 |
| 5 | 0.537149193 | 0.80 |

The policy gives final success 0.3944784490097086. All five conditional floors hold.

The distinction at lines 79 to 81 is correct. Lean's maximum is over the unrestricted per-turn DP class. The earlier review separately establishes attainment subject to these particular conditional floors.

**Replacement for lines 16 to 18 and 79 to 81**

> For the parameters of the worked example, Lean proves \(0.39447843\le W_5\le0.39447848\) over all mechanisms satisfying the per-turn privacy constraints. The earlier mathematical verification also gives an attaining mechanism satisfying the conditional error floors 0.58 after releases 1 through 4 and 0.2 after release 5. That additional attainment result is outside Lean.

**Replacement for lines 86 to 87**

> Numerical evaluations give an adaptive maximum of approximately 0.394478449, a pairwise curve bound of 0.47594, a total-budget bound of 0.75282 and a smallest floor term of 0.54419.

### 2.6. Prior art

I repeated the search on 24 December 2026. I included adaptive quantitative information flow, min-entropy leakage, generalized gain functions, Bayes capacity, composed private channels and multiple-hypothesis testing.

The classifications in `reviews/codex_scan9_fresh_check.md`, lines 1286 to 1353, remain defensible.

| Result | Prior-art verdict |
|---|---|
| Printed Theorem 1 | Known in the cited paper. |
| General recursion | Follows easily from the Bellman equation and the staircase LP. |
| Binary optimum | Known from exact binary composition. |
| Two-turn formula | Follows easily from the one-turn arbitrary-prior optimum and the subset-mass bound. |
| Pairwise curve upper bound | Known. |
| General strict gap | I did not find an earlier matching theorem. |
| Certified five-turn optimum | I did not find an earlier matching calculation. |

The principal precedents are as follows.

* Boreale and Pampaloni, [Corollary 12](https://arxiv.org/html/1507.05766v2), give the adaptive Bellman equation.
* Kairouz, Oh and Viswanath, [Theorems 2 and 4](https://arxiv.org/html/1407.1338v3), give the staircase reduction and its linear program.
* Ghazi et al., [Theorem 3](https://arxiv.org/html/2102.06062v2), solve the one-turn arbitrary-prior guessing problem.
* Kairouz, Oh and Viswanath, [Theorem 3.3](https://arxiv.org/html/1311.0776v4), establish the binary composition region.
* Mahloujifar, Melis and Chaudhuri, [Lemma 11](https://arxiv.org/html/2410.22235v1), give the guessing upper bound from a testing curve.

The shared-input results in [On the Compositionality of Quantitative Information Flow](https://arxiv.org/html/1611.00455v4) concern composition of specified channels. The more recent [Composition Theorems for \(f\)-Differential Privacy](https://arxiv.org/html/2512.21358) develops binary channel composition. [Beyond Epsilon](https://arxiv.org/html/2605.26465) studies Bayes capacities of local protocols and identifies adaptive composition as an open direction. [Structure and Complexity of Optimal Locally Private Channels for M-ary Hypothesis Testing](https://arxiv.org/html/2612.28090v1) explicitly studies a single report.

I found no result in those sources establishing the simultaneous strict inequality proved here.

The distinction between the known pairwise upper bound and the exact curve-only maximum deserves explicit wording.

**Replacement for lines 93 to 102**

> The adaptive recursion follows easily from the Bellman equation of Boreale and Pampaloni and the staircase optimization theorem of Kairouz, Oh and Viswanath. The two-turn formula follows easily from the one-turn arbitrary-prior result of Ghazi et al. and a subset-mass inequality. The binary composition region is known from Kairouz, Oh and Viswanath. The pairwise guessing upper bound appears in Lemma 11 of Mahloujifar, Melis and Chaudhuri. Our curve-only attainment statement uses `Extraction.replace_uniform_iff`. We did not find an earlier proof of the general strict gap or an earlier certified evaluation of the five-turn example.

## 3. P1. `DPLean/Noise/SecretSketch.lean`

### 3.1. Published theorem and Algorithm 2

I checked the HTML of [Sketched Gaussian Mechanism for Private Federated Learning, arXiv 2509.08195v1](https://arxiv.org/html/2509.08195v1). The [version history](https://arxiv.org/abs/2509.08195) lists v1, submitted 9 September 2025.

The earlier reference is `reviews/codex_scan9_peft_check.md`, especially lines 46 to 147, 393 to 490, 2134 onward and 2294 onward.

The privacy theorem is Theorem 4.1 in Section 4.1. The HTML also numbers the optimization theorem in Section 4.2 as Theorem 4.1.

The privacy theorem's displayed calibration is

\[
\sigma_g^2\ge
\frac{c_4q\tau^2\sqrt T\log(2qT/\delta_p)}
{\sqrt b\,\epsilon_p},
\qquad
\epsilon_p\le c_3q\sqrt T.
\]

The formula concerns **variance**. The corresponding standard deviation scales as \(b^{-1/4}\) when the other parameters are fixed.

| Object | Lean lines | Assessment |
|---|---:|---|
| `FedLoss` | 301 to 302 | Continuously differentiable client loss. Additional restriction. |
| `fedLocalRun` | 304 to 307 | Full-batch deterministic local gradient descent. |
| `fedUpdate` | 309 to 312 | Correct displacement, learning-rate division and clipping order. |
| `sketchDrawLaw` | 318 to 322 | Uniform fixed-size sampling, independent Gaussian arrays and independent sampling. |
| `fedSketch`, `fedDesketch` | 324 to 330 | Correct matrix and transpose operations. |
| `fedRound` | 332 to 337 | Correct GD specialization, including both learning rates and division by \(N\). |
| `fedSGM` | 344 to 350 | Correct law of the final GD model under the stated initialization and independence conventions. |
| `FedClientAdj` | 352 to 353 | Fixed-roster replacement of one client's loss. |
| `printedBudget` | 1152 to 1153 | Exact. |
| `printedNoiseVar` | 1155 to 1157 | Exact. |
| `FedSGMPrivacyClaim` | 1159 to 1166 | Correct restricted formalization of the proposed uniform guarantee. |

Algorithm 2 uses the same \(R_t\) to sketch and reconstruct. Appendix C, Algorithm 3, gives the GD update represented by `fedRound`.

The formalization uses an entire client loss in place of the client's empirical dataset. The counterexample can be realized with a common per-example loss having a data-dependent linear coefficient. Give every example of a particular client the same coefficient. Every minibatch then produces the same gradient as full-batch evaluation.

The assumptions on losses introduced in Section 4.2 belong to the convergence analysis. The privacy theorem does not impose those convergence assumptions.

The additional `C¹` restriction and \(0<\delta<1\) restriction are harmless for the counterexample. The same applies to positive learning rates, positive dimensions and positive iteration counts.

`FedClientAdj` permits the two inputs to agree completely when there is at least one client. The theorem requires \(1\le N\le C\), so the roster is nonempty. Allowing equal inputs adds no problematic privacy comparison.

### 3.2. Modelling choices that need explicit disclosure

Lines 87 to 102 omit several choices from the earlier review's table.

| Choice | Publication assessment |
|---|---|
| Changing every example of one fixed client | Supported by the introductory client-level description. |
| Keeping the client roster fixed | Natural reading of Algorithm 2. |
| Removing a client and redrawing from \(C-1\) clients | Unspecified in the paper. |
| Setting the changed client's gradient to zero on one input | Permitted by a constant loss. |
| Full-batch gradients | Additional restriction realized by identical examples. |
| Independent uniform subsets across rounds | Natural interpretation of fresh uniform sampling. Explicit in Lean. |
| Common sketch per round | Matches Algorithm 2. |
| Independent client noise | Matches the covariance used in the analysis. |
| Matrix entry variance \(1/b\) | Matches the covariance calculations. |
| Matrix entry variance \(1/\sqrt b\) | Literal variance reading of Definition 3.1. |
| GD global optimizer | Explicitly supported by Appendix C. |
| Fixed known initial model | Additional convention. Algorithm 2 describes random initialization. |
| Known tested initial coordinate | Sufficient for the event proof. Other coordinates may be random. |
| Clients can compute the reconstructed aggregate | Explicitly supported by Algorithm 2. |
| Server knows the matrix | Unspecified. |
| Outside observer sees only the final model | Matches the stated output. |
| Exact experimental initialization and checkpoint | Unverified. |
| Access to \(R_t\) inside Algorithm 1's `OPT` | Unspecified by its displayed interface. |

The two variance readings are alternative interpretations of an inconsistency in the notation. They should not both be described as literal matches to the same probability law.

The fixed initialization matters because `modelEvent`, line 1002, uses \(\theta_{0,j}-\theta_{T,j}\). Lean proves a result for every fixed initial model. A random initialization hidden from the observer would generally require another argument.

The counterexample remains available under a permissible randomized initialization with a fixed tested coordinate.

**Replacement for lines 11 to 23**

> Failure of the printed sketch-size variance scaling for the final GD model of Fed-SGM.
>
> We study the privacy Theorem 4.1 in Section 4.1 of arXiv 2509.08195v1. We use fixed-roster client replacement, the GD global optimizer of Appendix C and a known initial model. The observer receives only the final model. The sketch matrices, client selections and Gaussian noise remain hidden. For every choice of positive constants, we exhibit parameters satisfying Equation (5) and the printed budget condition for which the differential privacy inequality as printed fails. The construction uses one client, one round and a sufficiently large sketch dimension. These parameters are far from the experimental regime.

**Replacement for lines 31 to 36**

> We represent each client by a continuously differentiable empirical loss and use deterministic full-batch local gradients. The counterexample is realized by identical examples within each client, so minibatch gradients coincide with these gradients. Each round independently samples \(N\) clients uniformly without replacement. Algorithm 2 averages their transmitted sketches and broadcasts the average. The GD update applies the transpose of the same sketch matrix to that average.

**Replacement for the relevant rows at lines 87 to 102**

> The initial model is fixed and known in Lean. Algorithm 2 specifies random initialization without prescribing its law. The counterexample needs only a known initial value of the tested coordinate. The experimental initialization has not been verified.
>
> The global optimizer is GD as specified in Appendix C. Section 5 also reports Adam experiments. Clients can reconstruct the aggregate using the sketch matrix. The paper does not specify whether the server knows the matrix.
>
> We treat \(1/b\) as the entry variance used in the covariance calculations. We separately treat \(1/\sqrt b\) as the literal variance interpretation of Definition 3.1.

### 3.3. Scalar result and failure for arbitrary constants

Lines 820 to 938 establish the two scalar laws. Lines 1102 to 1108 identify them with the matrix mechanism for entry variance \(1/b\).

The moments are

\[
EU=1,\quad \operatorname{Var}(U)=2/b,\quad
EV=0,\quad \operatorname{Var}(V)=s^2,\quad
\operatorname{Cov}(U,V)=0.
\]

The Chebyshev argument gives

\[
H_\varepsilon(U+V,V)
\ge1-\frac8b-4(1+e^\varepsilon)s^2.
\]

At \(b=100,\ s^2=0.01,\ \varepsilon=1\), this lower bound is approximately 0.771268727. The stated conclusion exceeding \(3/4\) is correct.

The factor eight comes from the variance \(2/b\) and the squared half-signal threshold. The coefficient four on each noise term follows from the same threshold.

**Replacement for lines 40 to 44**

> For \(b\ge1\), let \(X_i,Z_i\) be \(2b\) independent standard normal variables. The displayed scalar laws arise from one reconstructed coordinate when the sketch entries have variance \(1/b\) and the independent noise coordinates have variance \(s^2\).

The all-constants counterexample is genuine.

At lines 1175 to 1182 and 1217 to 1232, the construction chooses

\[
C=N=T=\tau=1,\qquad
\varepsilon=\min(1,c_3/2),\qquad
\delta=1/4.
\]

Hence \(q=1\), and the budget condition holds for every \(c_3>0\).

The variance at equality in Equation (5) becomes

\[
\sigma^2=\frac{c_4\log 8}{\sqrt b\,\varepsilon}.
\]

Writing \(K_0=c_4\log8/\varepsilon\), the requirement

\[
b\ge\max(100,10000K_0^2)
\]

ensures \(\sigma^2\le1/100\).

Lines 1236 to 1253 construct the integer \(b\) and the nonnegative noise scale. The noise equality is actually satisfied. The proof does not depend on an empty set of possible noise values.

The proof of the existential-constant negation uses dimension one. The stronger explicit theorem permits arbitrary positive dimension. In particular, the construction can also use \(d>b\).

The two specializations at lines 1256 and 1261 establish the result for both variance interpretations.

**What stays valid.** This result addresses a uniform privacy calibration. It leaves the reported training accuracies and the separate optimization statement untouched. It does not establish leakage from a particular trained checkpoint.

### 3.4. The many-round result and a parameter-domain problem

Lines 1024 to 1086 give an event bound for arbitrary positive \(v\), followed by a weaker expression for \(v\ge1/b\).

The stated gap is correct.

\[
1-(1-q)^T-\frac{8Tq}{b}
-\frac{4TN(1+e^\varepsilon)\sigma^2}{\tau^2}.
\]

The event proof uses the normalized coordinate of the final GD displacement. The probability that the changed client participates at least once is \(1-(1-q)^T\).

There is a problem with lines 51 to 52 and the local documentation at lines 1270 to 1272.

`fedSGM_eventually_fails` accepts \(\delta=0\). It also lacks positivity assumptions on \(\varepsilon\) and \(c_4\).

Lean defines division by zero and `Real.log 0` by total operations. At \(\delta=0\), the encoded `printedNoiseVar` evaluates to zero. The printed logarithmic expression has no such interpretation.

For some negative parameter choices, the required equality between a nonnegative squared noise scale and `printedNoiseVar` is impossible. The implication then holds vacuously.

This does not affect the positive-parameter counterexample or the all-constants negation.

**Replacement for lines 49 to 52 and 1270 to 1272**

> Fix \(1\le N\le C\), \(T\ge1\), \(\tau>0\), \(\varepsilon>0\), \(c_4>0\) and \(0<\delta<1-(1-N/C)^T\). For every sufficiently large \(b\), choosing the variance equal to Equation (5) gives a final GD model that violates \((\varepsilon,\delta)\)-DP on a fixed-roster replacement pair, for either stated variance convention. This asymptotic statement concerns the calibration itself. Application to Theorem 4.1 additionally requires its budget condition.

### 3.5. BERT parameters and optimizer

The paper's [Section 5](https://arxiv.org/html/2509.08195v1#S5) reports **GD and Adam** as global optimizers. Figure 2 includes both for BERT. The figure labels are `sgd` and `adam`.

AMSGrad appears in the optimization analysis. The experimental Adam branch is distinct from that analysis.

| Parameter | Published value | Formalization |
|---|---:|---|
| Clients \(C\) | 625 | 625 |
| Selected clients \(N\) | 4 | 4 |
| Local steps \(K\) | 18 | Every \(K\ge1\) |
| Local minibatch size | 64 | Identical-example reduction |
| Rounds \(T\) | 200 | 200 |
| Sketch dimension \(b\) | 200000 | 200000 |
| Clipping radius | 1 | 1 |
| Noise standard deviation | Approximately 0.1071 | Exactly \(1071/10000\) |
| Privacy budget | Approximately 1.44 | Exactly \(36/25\) |
| Target \(\delta\) | \(10^{-5}\) | Covered by the proved range |

`fedSGM_bert_gap`, lines 2239 to 2247, and `fedSGM_bert_fails`, lines 2250 to 2259, concern only the final GD model.

The argument applies to every fixed initial model, every positive learning-rate pair, every positive local step count and every positive dimension.

There is no corresponding Lean result for Adam or AMSGrad.

#### Does the experiment satisfy the theorem's budget condition?

The numerical condition is

\[
q=\frac4{625}=0.0064,\qquad
q\sqrt{200}=0.09050966799.
\]

Therefore

\[
1.44\le c_3q\sqrt{200}
\iff c_3\ge15.90990258.
\]

For \(c_3=1\), the condition fails by a factor of approximately 15.91. The same holds for smaller positive constants.

The noise inequality gives another restriction.

\[
0.1071^2=0.01147041,
\]

and the right-hand side of Equation (5) is approximately

\[
0.00175020582022\,c_4.
\]

Thus the printed scale satisfies that inequality only when

\[
c_4\le6.55374920.
\]

The paper does not specify constants establishing both conditions. Section 5 describes a numerical RDP optimization for the experimental noise scales.

Accordingly, the sentence at line 25 claiming that the printed theorem fails for these parameters also is too strong. The experimental pair is an independent claim that can be tested directly.

**Replacement for lines 23 to 25**

> For the reported BERT settings \(C=625\), \(N=4\), \(K=18\), \(T=200\), \(b=200000\) and \(\tau=1\), we take the displayed noise scale 0.1071 as exact. The privacy pair printed with this experiment does not hold for worst-case client losses under the GD global optimizer. The paper also reports Adam experiments, which this result does not cover.

**Replacement for lines 53 to 55**

> With entry variance \(1/b\), one event of the final GD model has a privacy deficit exceeding 0.0023 at \(\varepsilon=1.44\). This excludes every \(0\le\delta\le0.0023\), including the reported \(10^{-5}\). Under the alternative entry variance \(1/\sqrt b\), another final-model event has deficit exceeding \(1/4\).

**Replacement for the BERT rows at lines 77 to 79**

> BERT parameters, final GD model. The reported experimental privacy pair fails for admissible worst-case client losses. Lean verifies this statement.
>
> BERT parameters, all reconstructed updates. The earlier review establishes a violation under this additional observation convention.
>
> BERT parameters, final Adam or AMSGrad model. No corresponding violation has been established here.

### 3.6. Independent BERT calculation

I independently evaluated the event at threshold \(t=8.64\).

Let

\[
S_i\sim\chi^2_b/b,\qquad
I_i\sim\operatorname{Bernoulli}(4/625).
\]

For the changed and reference inputs, the normalized coordinate has laws

\[
X_1=\sum_i I_iS_i+
0.2142\sqrt{\sum_i S_i}\,Z,
\qquad
X_0=0.2142\sqrt{\sum_i S_i}\,Z.
\]

The coefficient is \(\sqrt4\,0.1071=0.2142\).

I evaluated these distributions by numerical inversion of their characteristic functions. For the changed input, the one-round characteristic function is

\[
(1-q)\left(1+\frac{N\sigma^2u^2}{b}\right)^{-b/2}
+
q\left(1+\frac{N\sigma^2u^2-2iu}{b}\right)^{-b/2}.
\]

The 200-round characteristic function is its 200th power. The reference law uses \(q=0\) in this expression.

| Quantity | Independent numerical value |
|---|---:|
| \(P_1(X_1>8.64)\) | 0.01221965421046 |
| \(P_0(X_0>8.64)\) | 0.00217092058934 |
| Finite-sketch deficit | 0.00305685876000 |
| Deficit with every \(S_i=1\) | 0.00305679150282 |
| Constant-norm calculation retaining participation counts 0 through 6 | 0.00294841596621 |
| Taylor lower-bound calculation using the earlier review | 0.00294839971874 |
| Lean-certified lower bound | 0.0023 |

The earlier report's lower bound exceeding 0.00294 is supported.

The proof at lines 1849 to 1865 and 2145 onward uses the sum of three Chernoff bounds. I obtained approximately

\[
4.12230751\times10^{-7}<10^{-6}.
\]

The seven lower-tail values in `bertLow`, lines 2101 to 2109, are conservative. The corresponding independent evaluations are approximately

\[
0.00214665,\ 0.00567314,\ 0.01362453,\
0.02978160,\ 0.05936870,\ 0.10819637,\ 0.18081619.
\]

The reference tail is approximately 0.00219535, below the certified 0.002197.

The final rational arithmetic gives

\[
0.01159(1-10^{-6})
-4.2207(0.002197+10^{-6})
=0.00231288981.
\]

This exceeds 0.0023.

For entry variance \(1/\sqrt b\), the stronger event bound gives approximately 0.29456127. The stated lower bound \(1/4\) is safe.

Two prose points need attention.

First, the event threshold is expressed in normalized units. The actual model-coordinate threshold at lines 2242 and 2244 is \(8.64\eta_g\eta_l/4\).

Second, 0.00305 at line 105 is a truncation. The usual five-decimal rounding is 0.00306.

**Replacement for lines 64 to 67 and 2236 to 2238**

> For the BERT settings, the tested event is \((\theta_{0,j}-\theta_{T,j})/(\eta_g\eta_l/4)>8.64\). Conditional on the matrices and selected clients, this statistic is Gaussian. The proof bounds the changed-input probability using participation counts zero through six. It also bounds the reference-input tail and the probability of exceptional sketch norms.

**Replacement for lines 104 to 108**

> Lean proves a lower bound for one event of the final GD model. The earlier mathematical certificate gives a deficit exceeding 0.00294 at the same threshold. Numerical evaluation with all squared sketch-column norms fixed at one gives approximately 0.00305679. The smallest valid \(\delta\) for the complete final-model distribution remains undetermined. The result concerns worst-case client losses.

### 3.7. The Section 3 verdict table

I checked the additional claims at lines 80 to 82 against the paper and `reviews/codex_scan9_peft_check.md`, lines 492 to 682.

These claims are outside the present Lean formalization.

**Lemmas 3.2 and 3.4.** The unrestricted finite RDP upper bound fails. The report's example uses \(m=10,\tau=1,b=1,\sigma_g^2=200\). The variance ratio is \(2081/2100\).

At order 100, the actual divergence is approximately 0.00728533. The printed upper bound is approximately 0.00252525. At order 120, the divergence is infinite.

The earlier review's separate approximate-DP example uses \(\delta=e^{-10000}\). This is far from practical privacy parameters.

**Theorems 3.1 and 3.2.** The report's hidden-sketch constructions use a growing budget and an optimizer capable of retaining sketch energy. Algorithm 1 leaves the optimizer unspecified. The constructions exploit that freedom.

For Theorem 3.2 the budget grows proportionally to \(\sqrt T\). For Theorem 3.1 it grows proportionally to \(T\). These asymptotic regimes are far from ordinary fixed-budget training.

The published marginal covariance calculation for entry variance \(1/b\) remains valid for a fixed statistic. The centered-Gaussian divergence formula remains valid on its finite-integral domain. The standard RDP conversion remains valid.

The numerical restrictions and the unrestricted optimizer must accompany the verdicts.

**Replacement for lines 80 to 82**

> The earlier review gives counterexamples to the unrestricted statements of Theorems 3.1 and 3.2 under the printed growing-budget ranges and an optimizer that retains information about the hidden sketches. These constructions use asymptotic parameters far from ordinary fixed-budget training. The review also gives finite-order counterexamples to the RDP inequalities in Lemmas 3.2 and 3.4. These results are outside this Lean file. The marginal Gaussian law and the Gaussian divergence formula on its finite-integral domain remain valid.

The qualification concerning the NeurIPS version is appropriate. The cited arXiv statements are the audited version. I have no basis for extending these verdicts to an independently revised proceedings text.

### 3.8. Corrected mechanism

Lines 1423 to 1429, 1501 to 1511 and 1513 to 1556 represent the intended correction.

Each selected client contributes

\[
\operatorname{clip}_\tau(Rg_c)+z_c.
\]

The original clipping of the local update is retained. The additional clipping operates in sketch space.

For a fixed history, selection and matrix, replacement of one client can move the clipped sum by at most \(2\tau\). The sum of the independent noises has covariance \(N\sigma^2I_b\).

The resulting per-round GDP parameter is

\[
\frac{2\tau}{\sqrt N\,\sigma}.
\]

Adaptive composition gives

\[
\mu=\frac{2\tau\sqrt T}{\sqrt N\,\sigma}.
\]

`clipSketch_run_gdp` assumes a uniform bound \(\Delta\) on the changed contribution. That hypothesis contains the sensitivity calculation in the general theorem. `fedSGMClipped_gdp` discharges it using clipping and the actual client adjacency.

The factor two is necessary for the uniform replacement sensitivity. Two opposite clipped vectors can be separated by \(2\tau\). Linear losses with opposite signs realize the required update directions. The factor \(\tau\) alone applies to comparison against a zero contribution.

The final-model theorem is an upper privacy guarantee. It establishes no general optimality of that GDP parameter for the hidden final-model observer.

The general theorem permits a measurable state containing all public matrices, selected sets, noisy sums and derived models. The file does not separately instantiate that transcript state. Individual unaggregated client messages fall outside this guarantee.

**Replacement for lines 56 to 58**

> With \(\sigma>0\), clipping each sketched update to radius \(\tau\) before adding noise gives the final GD model a GDP guarantee of \(2\tau\sqrt T/(\sqrt N\,\sigma)\) under fixed-roster replacement. The general state theorem also permits retaining the selected sets, matrices and noisy aggregate sums in the released state. Individual client messages are outside this guarantee.

### 3.9. Public machine review and prior art

The [Pith page](https://pith.science/paper/2509.08195) identifies a machine review dated 4 August 2026. It explicitly labels the review as having received no human review on that platform.

The description at lines 110 to 113 accurately identifies its main observations.

* Conditional on a known matrix, the sketch has a Gaussian mean shift.
* The page questions the application of the marginal accounting to clients who know the matrix.
* It proposes a one-round diagnostic with \(d=1000,b=100,N=1,\tau=1\).
* It questions the experimental accounting.

The page does not provide the evaluated hidden-matrix final-model event, the all-constants construction or the finite-\(b\) BERT certificate.

The phrase “no person reviewed it” needs a narrower attribution. The page's statement is about the review process recorded by Pith.

The related-paper descriptions at lines 114 to 117 are supported.

* [LoRA and Privacy, Theorem 5](https://arxiv.org/html/2601.21719v1) conditions on a Wishart projection in a mechanism with a different order of operations.
* [The Fast Mixing Mechanism, Section 2.3](https://arxiv.org/html/2605.30600v1) discusses Gaussian sketch privacy.
* [LoRA Provides Differential Privacy by Design, Section 3](https://arxiv.org/html/2409.17538v9) discusses the vector SGM mechanism.
* [The Gaussian Mixing Mechanism, Lemma 2](https://arxiv.org/html/2505.24603v2) states the Gaussian covariance divergence formula with its positivity restriction.

**An additional precedent is important.**

Chen, Choquette-Choo, Kairouz and Suresh, [The Fundamental Price of Secure Aggregation in Differentially Private Federated Learning](https://arxiv.org/html/2203.03761), Section 5, already describe a public random projection followed by clipping the projected client vectors, Gaussian perturbation of the aggregate and reconstruction with the transpose. Lemma 5.1 analyzes the central Gaussian construction. Algorithm 2 gives a distributed discrete Gaussian variant.

The projection distribution, clipping radius and accounting differ from this Lean file. The core correction is already present in that work.

The GDP analysis follows easily from the Gaussian mechanism and adaptive composition in [Gaussian Differential Privacy, Theorem 2.7 and Corollary 3.3](https://arxiv.org/html/1905.02383).

I found no matching earlier public proof of the hidden-matrix final-GD counterexample for arbitrary constants or the certified experimental parameter violation.

**Replacement for lines 110 to 118**

> The privacy concern is partly known. A machine-generated Pith review dated 4 August 2026 identifies the conditional Gaussian shift available to clients who know the sketch matrix. Pith labels that review as unreviewed by a person. The page proposes a one-round diagnostic and questions the experimental accounting. We did not find there a counterexample using only the final model with hidden matrices or an evaluated finite-sketch certificate for the reported BERT settings.
>
> Clipping projected client vectors before adding noise has a precedent in Chen et al. (2022), Section 5 and Lemma 5.1. The GDP guarantee follows easily from Gaussian sensitivity and adaptive composition. To our knowledge, the all-constants final-GD counterexample and the finite-sketch BERT certificate have not previously been established in this form.

## 4. O3. `DPLean/Sampling/AveragedNotes.lean`

### 4.1. Dataset model and adjacency

The earlier references are `reviews/codex_scan9_units_check.md`, lines 865 to 1085 and 1511 to 1560.

Lines 293 to 326 represent a dataset as a list of notes. Each note has a patient identifier, clinician identifier and vector. Repeated equal entries remain possible.

`avnRemove` deletes every note of the specified clinician. `avnZeroOut` retains note membership and counts while replacing that clinician's vectors by zero.

`avnChanges`, lines 331 to 333, is precisely

\[
\left\{\|Q(D)-Q(R_cD)\|:
\exists c,D,\ H(c,D)\right\}.
\]

The predicate \(H\) is imposed on the original dataset. This is correct for removal. The norm also gives the reverse change for addition.

The patient type has a `Fintype` instance. The clinician type requires decidable equality and nontriviality for the general attainment constructions. The vector space has a nonzero vector.

The docstring's statement about every patient set needs the finiteness qualification. The equality and harmonic statements also require \(C>0\).

**Replacement for lines 12 to 18**

> A dataset is a finite list of notes. The patient identifiers form a finite set. We assume a nonzero real normed vector space and at least two clinician identifiers. For exact counts, the protected clinician has \(s\) notes involving \(m\) patients, where \(1\le m\le s\) and at least \(m\) patient identifiers are available. The sensitivity formulas hold for \(C\ge0\). Statements characterizing equality of the scaled bounds assume \(C>0\).

The sentence at line 20 is accurate. This file does not claim that a published privacy guarantee fails. Its literature references concern related mechanisms and sensitivity arguments.

### 4.2. Audit of the maximum sets

| Theorem | Lines | Actual domain and maximum |
|---|---:|---|
| `avnClipMean_remove_isGreatest` | 813 to 839 | Exactly \(s,m\). Arbitrary raw vectors. Maximum \(2mC\). |
| `avnMeanClip_counts_isGreatest` | 842 onward | Fixed clinician and complete patient count function. Maximum \(C\sum_i2j_i/(j_i+1)\). |
| `avnMeanClip_remove_isGreatest` | 885 to 889 | Exactly \(s,m\). Maximum `avnValue m s * C`. |
| `avnMeanClip_remove_atMost_isGreatest` | 893 to 909 | Upper limits on both counts. Same formula, including \(s<m\). |
| `avnMeanClip_two_three` | 923 to 929 | Exactly three notes and two patients. Maximum \(7/3\) at \(C=1\). |
| `avnMeanClip_zeroOut_isGreatest` | 950 onward | Exactly \(s,m\), fixed original denominators. Maximum \(mC\). |
| `avnMeanClip_zeroOut_isGreatest_of_rest` | 970 to 973 | Every affected patient has another clinician's note. Maximum `avnValue m s / 2 * C`. |
| `avnClipMean_remove_isGreatest_of_rest` | 1000 to 1003 | No affected patient has a surviving note. Maximum \(mC\). |
| `avnClipMean_zeroOut_isGreatest` | 1023 to 1049 | Unbounded raw notes, unchanged denominators. Maximum \(2mC\). |
| `avnFixed_clinician_isGreatest` | 1067 to 1070 | Exactly \(s,m\), raw cap \(r\), \(s\le mr\). Maximum \(sC/r\). |
| `avnFixed_patient_isGreatest` | 1092 to 1094 | Delete every note of one patient under the raw cap. Maximum \(C\). |
| `avnFixed_note_isGreatest` | 1131 to 1133 | Delete one list occurrence under the raw cap. Maximum \(C/r\). |
| `avnSelected_isGreatest` | 1161 to 1163 | Exactly \(s,m\), unrestricted original list length, first \(r\) notes selected again. Maximum \(2sC/r\) when \(s\le mr\). |
| `avnSelected_one` | 1184 to 1185 | \(r=s=m=1\). Maximum \(2C\). |

All these sets have actual witnesses. I found no maximum proved through an empty admissible class.

The two declarations named `of_rest` use different survivor predicates. The docstring describes both correctly.

### 4.3. Exact integer formula

For a patient with \(j\ge1\) removed notes and \(k\ge1\) surviving notes, the change is

\[
\frac{j}{j+k}\|u-v\|
\le\frac{2jC}{j+1}.
\]

Here \(u\) and \(v\) are the means of the removed and surviving clipped notes.

When \(k=0\), the change is at most \(C\). This is no larger than \(2jC/(j+1)\).

One surviving note of value \(-Ce\) and \(j\) removed notes of value \(Ce\), for a common unit vector \(e\), attain the bound. The changes can be made parallel across patients.

Lines 125 to 130 define the correct integer objective. Lines 137 to 175 prove the exact secant-gap identity.

With \(a=\lfloor s/m\rfloor\) and \(b=s-ma\), the maximum is

\[
C\left((m-b)\frac{2a}{a+1}
+b\frac{2(a+1)}{a+2}\right).
\]

The harmonic gap at lines 235 to 237 is

\[
\frac{2b(m-b)C}{(a+1)(a+2)(m+s)}.
\]

It vanishes precisely when \(m\mid s\), provided \(C>0\).

The equality theorem at lines 934 to 943 correctly gives balanced counts as a necessary condition for a dataset to attain the maximum. Balanced counts alone do not force arbitrary note vectors to attain it.

The upper-limit result is slightly stronger than the opening setting suggests. It permits \(s<m\), including \(s=0\). The exact value then reduces to \(sC\). The proof constructs an empty dataset for zero and uses \(s\) distinct patients in the remaining cases.

**Replacement for lines 33 to 40**

> The displayed formula gives the maximum for exact counts \(1\le m\le s\). It also gives the maximum under public upper limits \(m\ge1\) and \(s\ge0\), with value \(sC\) when \(s<m\). For \(C>0\) and exact counts, the harmonic upper bound is attainable exactly when \(m\) divides \(s\). Every attaining dataset has balanced positive counts. The arithmetic sum is maximal precisely for those balanced counts.

**Replacement for lines 71 to 74**

> For \(j\ge1\) removed notes and \(k\ge1\) surviving notes, the change is at most \(2jC/(j+k)\). With no surviving notes it is at most \(C\). A single surviving note in the opposite direction attains \(2jC/(j+1)\). The secant inequality then gives the exact integer maximum.

### 4.4. Clipping only the mean and zero-out

The removal witness at lines 819 to 820 uses \(j\) raw notes of value \((j+2)Ce/j\) and one surviving note of value \(-Ce\). The original mean is \(Ce\). The new mean is \(-Ce\).

The zero-out witness at lines 1029 to 1046 uses removed notes of value \(2(j+1)Ce/j\) and one survivor of value \(-(j+1)Ce\). The means before and after zeroing are again \(Ce\) and \(-Ce\).

This establishes \(2mC\) for both relations when clipping only the mean.

These witnesses rely on the absence of a raw norm bound. The module explicitly states that assumption.

For clipping before averaging, surviving notes under zero-out contribute the common denominator. The sharp per-patient change becomes

\[
\frac{jC}{j+1}.
\]

The exact balanced sum is half the removal value.

The earlier report at lines 1033 to 1045 already contains this per-patient upper bound. The new theorem adds aggregate optimization and attainment. Its survivor condition requires another note, whose vector may be zero.

**Replacement for lines 41 to 42**

> Under zero-out with clipped notes, the exact maximum is \(mC\). Requiring at least one surviving note from another clinician at every affected patient reduces the exact maximum to \(C\,\operatorname{avnValue}(m,s)/2\). A surviving note may have zero vector.

### 4.5. Fixed divisor and repeated selection

The distinction at lines 46 to 51 is supported by the definitions.

`avnFixed`, lines 354 to 355, sums all clipped notes and divides by \(r\). `AvnCap`, line 1058, constrains the original patient counts.

The raw cap is necessary for the patient-level maximum and the feasibility interpretation of the exact clinician counts. The clinician upper bound itself follows directly from linearity and clipping, as shown at lines 622 to 631.

The fixed-divisor clinician witness places all \(s\) removed notes in the same direction. The condition \(s\le mr\) ensures that they can be distributed over exactly \(m\) affected patients under the cap.

`avnSelected`, lines 357 to 360, applies `List.take r` after filtering the notes of each patient. Removal preserves the order of surviving entries. A removed selected entry can allow at most one new entry to enter the prefix.

The upper bound at lines 634 to 680 follows from this replacement count.

At lines 1165 to 1178, the witness places the protected entries in the prefix and supplies \(r\) opposite surviving entries for each patient. Removing the protected entries changes the selected sum by \(2jC\) for that patient.

The theorem includes no `AvnCap` hypothesis. This is correct.

**Replacement for lines 46 to 51**

> Let \(r\ge1\) be a public divisor. Under the promise that every patient has at most \(r\) notes, the sharp sensitivities for removing one note, one patient and one clinician are \(C/r\), \(C\) and \(sC/r\), respectively. The clinician statement assumes \(1\le m\le s\le mr\). Without the raw-count promise, selecting the first \(r\) notes in list order again after removal gives the sharp clinician sensitivity \(2sC/r\) over the same count range.

### 4.6. Gaussian GDP statements

Lines 1193 to 1195 define `AvnAdj` using **upper limits** and allowing both addition and removal.

The Gaussian theorems at lines 1228 to 1250 use that adjacency.

They require a nonzero finite-dimensional real inner-product space, \(C>0\) and \(\sigma>0\).

The first theorem requires \(m,s\ge1\). The second requires \(1\le m\le s\). Both require enough patient identifiers.

The proofs invoke `DPLean/Core/GaussianTight.lean`, lines 264 to 277. That theorem requires a positive sensitivity bound and an adjacent pair attaining it. Both applications construct the required pair from the proved maximum results.

The sensitivity attainment hypothesis is therefore discharged. The GDP conclusions are genuine equivalences.

**Replacement for lines 43 to 44**

> For one isotropic Gaussian release in a nonzero finite-dimensional real inner-product space, assume \(C,\sigma>0\). Under clinician addition or removal with public upper limits \(s,m\), clipping each note before averaging gives \(\mu\)-GDP exactly when \(C\,\operatorname{avnValue}(m,s)/\sigma\le\mu\), for \(s,m\ge1\). Clipping only the mean gives \(\mu\)-GDP exactly when \(2mC/\sigma\le\mu\), for \(1\le m\le s\).

### 4.7. O2c. Patient sampling with clinician protection

The relevant reference is `reviews/codex_scan9_units_check.md`, lines 325 to 365, 400 to 536, 660 to 716 and 1562 to 1627.

The Lean result agrees with row O2c.

| Model component | Lean lines | Assessment |
|---|---:|---|
| Independent patient sampling | 1410 to 1417, 1470 to 1472 | Correct Bernoulli product law within and across steps. |
| Adaptive contribution rule | 1463 to 1466 | Measurable function of previous noisy sums and note identity. |
| Observed output | 1470 to 1472 | Complete sequence of noisy sums. |
| Hidden sampling coins | 1472 | Integrated out through `Measure.bind`. |
| Protected clinician removal | 1522 to 1525 | Every note bearing that clinician label is deleted. |
| Contribution bound | 1570 to 1571 | Norm at most one for every note and history. |
| Incidence restriction | 1568 to 1569 | At most one note for each patient and clinician pair. |
| Clinician count | 1572 to 1573 | At most \(s\) notes. |
| Two divergence sets | 1578 to 1588 | Separate directions over all admissible instances. |
| Lower-bound family | 1631 to 1649 | Explicit datasets with \(s\) patients and \(M+1\) clinicians. |
| Exact supremum | 1700 to 1709 | Two `IsLUB` statements with the same value. |

The formula is

\[
\mathbb E\left[
g_\varepsilon\left(
\frac{\sqrt{\sum_{t=1}^T K_t^2}}{\sigma}
\right)
\right],
\qquad K_t\overset{\rm iid}{\sim}\operatorname{Bin}(s,q).
\]

The assumptions are \(0\le q\le1\), \(\sigma>0\) and \(\varepsilon\ge0\). The formalization also permits zero notes or zero steps. These give the expected zero divergence.

The two sets quantify over note index types, finite patient rosters, clinician identifiers, datasets, adaptive measurable contribution rules and protected clinicians. The vector space is fixed for each theorem instance.

The datasets themselves are finite. There is no uniform bound on the number of other clinicians contributing to an affected patient. The supremum is taken over arbitrarily large finite instances.

The same contribution function serves both inputs. This prevents the surviving notes from changing their contribution rule merely because another clinician was removed.

The upper-bound theorem `patientNoteRun_le` is stronger than the set definition in one respect. It needs the unit norm and incidence restrictions only for the protected clinician. The `IsLUB` sets impose them on every note and clinician pair, consistently with the earlier report.

The two sets are nonempty. The lower-bound construction explicitly realizes admissible instances for every natural \(M\). Empty datasets also provide zero divergence.

There is no hypothesis assuming the optimal divergence.

#### Missing norm and observation assumptions

Lines 56 to 63 omit the bound \(\|x\|\le1\). This is essential. Rescaling the protected notes would change the Gaussian shift and the supremum.

The overview also needs to specify that the observer sees all \(T\) noisy sums. A final iterate alone defines a different optimization problem.

The original list model and the sampling model use different dataset representations. The latter uses a finite set of note identifiers with explicit ownership maps.

**Replacement for lines 56 to 63**

> The sampling result concerns a separate query. Each step releases the sum of the contributions of all notes belonging to independently sampled patients, plus independent \(N(0,\sigma^2I)\) noise. The observer receives the complete sequence of noisy sums. The patient sampling coins remain hidden. Every note contributes a measurable function of the previous noisy sums and its own data, with norm at most one at every history. Each patient and clinician pair has at most one note. The protected clinician contributes at most \(s\) notes. The patient roster, sampling law and contribution rules of surviving notes are common to both inputs.
>
> For \(0\le q\le1\), \(\sigma>0\) and \(\varepsilon\ge0\), the displayed expectation is the least upper bound of either directed hockey-stick divergence over all such finite instances, allowing arbitrarily many notes per patient.

#### Decoding and attainment

The lemma at lines 1269 to 1274 handles a countable mixing variable and shifts separated by at least one before multiplication by \(M\).

It establishes that every uniform upper bound for the shifted mixture divergences also bounds the average conditional divergence.

At lines 1631 onward, the lower-bound construction uses one common unit vector per note. The common clinicians shift the output by \(MK_t\). The conditional means are \((M+1)K_t\) and \(MK_t\).

For large finite \(M\), the count can be inferred with high probability. Unbounded Gaussian noise prevents exact decoding at a fixed finite separation in general.

Lines 64 and 78 currently risk implying exact recovery for sufficiently large finite \(M\).

The earlier report separately proves nonattainment for positive \(\varepsilon\), positive \(s,T\) and \(0<q<1\). The present file establishes the least upper bound. Its disclaimer at line 99 is accurate.

**Replacement for lines 64 and 76 to 78**

> The lower-bound argument separates the conditional Gaussian distributions by increasing the contribution of common notes. As \(M\) tends to infinity, the probability of incorrectly decoding the count vector tends to zero. The hidden-mixture divergences therefore approach the public-count bound.

**Replacement for lines 84 and 91**

> The averaging queries use finite lists of notes, including repeated entries. The sampling query uses finite sets of note identifiers with patient and clinician ownership maps. Sampling uses a common patient roster and common contribution rules for surviving notes. The released object is the complete noisy transcript.

### 4.8. Numerical verification

I independently enumerated all positive ordered compositions for

\[
1\le m\le6,\qquad m\le s\le15.
\]

I used rational arithmetic and checked both the maximum value and the characterization of equality by balanced counts.

Every case passed.

| Parameters | Independent value | Lean status |
|---|---|---|
| \(m=2,s=3,C=1\) | \(7/3\) | Proved |
| Harmonic expression for \(m=2,s=3,C=1\) | \(12/5\) | Proved |
| Harmonic gap | \(1/15\) | Follows from proved values |
| \(r=8,m=5,s=20\), clip only mean | \(10C\) | Proved |
| Same parameters, clip notes first | \(8C\) | Proved |
| Same parameters, fixed divisor | \(2.5C\) | Proved |
| \(r=s=m=1\), repeated selection | \(2C\) | Proved |
| Same parameters, fixed membership | \(C\) | General theorem specialization |

For the sampling example, the count probabilities are \(0.49,0.42,0.09\). I evaluated the Gaussian profile over all count vectors.

| \(q\) | \(\sigma\) | \(s\) | \(\varepsilon\) | \(T\) | Independent value |
|---:|---:|---:|---:|---:|---:|
| 0.3 | 1 | 2 | 0.5 | 1 | 0.1540638230847021 |
| 0.3 | 1 | 2 | 0.5 | 2 | 0.2784045158829876 |

Both decimal values at line 102 are correct to the displayed precision. They are numerical evaluations outside Lean.

**Replacement for lines 101 to 102**

> Independent numerical verification enumerated all positive count compositions with \(1\le m\le6\) and \(m\le s\le15\). The integer maximum and equality characterization agreed in every case. For \(q=0.3,\sigma=1,s=2,\varepsilon=0.5\), numerical evaluation of the sampling supremum gives approximately 0.15406 for one step and 0.27840 for two steps.

### 4.9. Prior art for O3 and the additions

I repeated the search for overlapping ownership, grouped averaging, bounded contribution selection, hierarchical gradients, cluster sampling and Gaussian privacy accounting.

| Result | Verdict |
|---|---|
| Clipping only the mean | Follows easily from the diameter of the clipping ball. |
| Exact balanced integer formula | I did not find an earlier matching sensitivity theorem. The discrete balancing argument itself is elementary. |
| Public upper limits | Follows easily from the integer inequality and a balanced witness. |
| Zero-out with surviving notes | Follows easily from the per-patient bound already in the earlier review. |
| Zero-out after clipping only the average | Follows easily from the clipping diameter and an unbounded raw-vector witness. |
| Fixed divisor | Follows easily from bounded sums. |
| Repeated prefix selection | Partly known. The deletion and replacement counting argument appears in earlier work. |
| Gaussian GDP equivalences | Follow easily from the exact Gaussian tradeoff and attained sensitivity. |
| Multiple sampled patients | Follows easily from the existing public-coin theorem and decoding construction. |

The closest averaging precedent remains [Subject Granular Differential Privacy in Federated Learning, Section 3.2](https://arxiv.org/html/2206.03617v2#S3.SS2). It clips gradients and averages within subjects. It additionally normalizes across sampled subjects. The overlapping-clinician deletion calculation is a separate result.

[Mind the Privacy Unit, Algorithm 2](https://arxiv.org/html/2406.14322v3) provides the other clipping order. [ULDP-FL](https://arxiv.org/html/2308.12210v3) contains the whole-update clipping baseline. `DPLean/Sampling/SiloUserNaive.lean`, lines 795 to 800, already establishes the corresponding diameter effect in its silo model.

[It's My Data Too, Section 2](https://arxiv.org/html/2503.03622v1#S2) supplies the multiple-attribution adjacency framework. Its definitions do not establish these exact averaging constants.

**A direct precedent for repeated selection.** Aden-Ali et al., [Node Differential Privacy via Node-Stable Graph Projections, Appendix A](https://arxiv.org/html/2611.33672v1#A1), analyze a fixed ordered prefix of bounded edge vectors. Deleting a vertex removes at most \(D\) selected edges and admits at most \(D\) subsequent edges. They obtain sensitivity \(2D\) for the sum.

That is the same replacement-count argument underlying `avnSelected_remove_le`. The present theorem distributes the removal across patient prefixes, incorporates the public divisor, and establishes sharpness for \(s\le mr\).

**Gaussian GDP.** [Gaussian Differential Privacy, Theorem 2.7](https://arxiv.org/html/1905.02383) gives the Gaussian tradeoff calculation. `Core/GaussianTight.lean`, lines 264 to 277, already gives the exact equivalence when sensitivity is attained.

**Sampling.** [Controlling Privacy Loss in Sampling Schemes, Theorem 5.3](https://arxiv.org/html/2007.12674v2#S5.SS2) connects cluster inclusion inference with loss of amplification. Its sampling model selects a fixed number of clusters.

The direct formal precedents are `DPLean/Sampling/TwoLevelMultiStep.lean`, lines 204 to 216 and 1025 onward. Its public-coin theorem supplies the adaptive upper bound. Its decoding construction supplies the main lower-bound idea.

I found no external source with the complete multiple-patient, independent-binomial, adaptive Gaussian supremum in this exact ownership model. The classification **follows easily** remains appropriate.

**Replacement for lines 106 to 115**

> Clipping only the mean gives the familiar whole-update diameter bound. Related mechanisms appear in *Mind the Privacy Unit* and *ULDP-FL*. Hierarchical clipping and averaging appears in Section 3.2 of *Subject Granular Differential Privacy in Federated Learning*. We did not find an earlier exact balanced integer sensitivity formula for removing an overlapping clinician.
>
> The upper-limit and surviving-note formulas follow easily from the same integer inequality and their per-patient bounds. The fixed-divisor values follow from bounded sums. The repeated-selection argument is partly known. Aden-Ali et al., Appendix A, already bound the number of entries displaced from an ordered prefix under deletion. Here we give the sharp value across patient prefixes.
>
> The Gaussian equivalences follow easily from the exact Gaussian tradeoff and attainment of sensitivity. The multiple-patient sampling formula follows easily from the public-coin bound and decoding construction in `TwoLevelMultiStep.lean`. Bun et al., Theorem 5.3, give an earlier connection between cluster inclusion inference and privacy amplification.

## 5. Numerical publication status

| File and lines | Numbers outside the original Lean theorem statements | Required treatment |
|---|---|---|
| `MultiTurnSecret.lean` 68 to 73 | 41 states, 377 inequalities, seven lower-bound states | Verified structural counts. The first two also passed additional scratch kernel checks. |
| `MultiTurnSecret.lean` 79 to 81 | Conditional-floor attainment at 0.58 and 0.2 | Explicitly identify the earlier mathematical verification. The floor values themselves occur in `printed_bound_example`. |
| `MultiTurnSecret.lean` 86 to 87 | 0.394478449, 0.47594, 0.75282, 0.54419 | Already labelled numerical. Use approximate equality. |
| `SecretSketch.lean` 23 to 25 | Experimental \(K=18\), reported \(10^{-5}\), experimental scale 0.1071 | Identify the published parameters. The formal result quantifies over \(K\) and a range of \(\delta\). The displayed scale is treated as exact. |
| `SecretSketch.lean` 104 to 105 | 0.00294 and 0.00305 | Distinguish the earlier mathematical certificate from numerical evaluation. Use 0.00305679 for the constant-norm calculation. |
| `SecretSketch.lean` 110 to 112 | Review date, \(d=1000,b=100\) | Verified source metadata and proposed diagnostic. |
| `AveragedNotes.lean` 101 to 102 | Enumeration limits, 0.15406 and 0.27840 | Explicitly label these as independent numerical checks. |

All other displayed mathematical fractions, threshold bounds and specialized sensitivity values in the three module docstrings are supported by the checked statements or are direct algebraic evaluations of them. The source dates, version identifiers and theorem numbers are bibliographic facts.