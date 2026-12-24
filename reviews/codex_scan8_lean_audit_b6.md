# codex review (lean audit b6: label privacy), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review; they differ from the line numbers in this repository. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Finding |
|---|---|---|
| Lean axioms | OK | All 82 audited declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. |
| L1. Theorem 3 printed formula | OK | `printedEps` matches both versions of the main theorem. |
| L1. Preference model | PROBLEM | The prose omits several hypotheses and does not fully distinguish the two likelihood expressions in the source. |
| L1. Four-comparison counterexample | OK | The probability ratio is exactly 2. The printed parameter is exactly \(1/2\). Both fitted parameters satisfy the radius bound. |
| L1. Other readings | PROBLEM | The Lean results are correct. The phrase “at one prompt” understates the diameter hypothesis. I verified a counterexample to that weaker reading in Lean. |
| L1. Repaired bound | PROBLEM | The prose omits positive coverage and the distinction between a global mechanism and a pairwise guarantee. |
| L1. Optimal multiplier | PROBLEM | The multiplier 4 is optimal uniformly over the family. The prose does not specify which parameters may vary. |
| L1. Approximate Theorem 1 | PROBLEM | Both formal counterexamples work. The interpretation of the dataset-dependent budgets requires more precise wording. |
| L1. Modelling table and proof explanation | PROBLEM | The table reproduces the report but needs additional qualifications. The proof explanation contains an incorrect MLE formula. |
| L1. Prior art and numbers | PROBLEM | The novelty verdict agrees with the report. One numerical comparison lacks a numerical label. |
| L2. Training model | OK | The two GDP assumptions are appropriate and noncircular. |
| L2. Three exact maxima | OK | All three `IsGreatest` statements have the intended scope. Their sets are nonempty under the stated hypotheses. |
| L2. Attainment | PROBLEM | The three witnesses use different parameters of `countMech`. The prose suggests one common mechanism. |
| L2. Strict inequalities and proof | PROBLEM | Several positivity and endpoint conditions are missing from the prose. |
| L2. `three_units_ordered`, `three_units_at_one` | OK | Both statements hold with the advertised parameters. |
| L2. Prior art | OK | The partly known annotator result and the qualified joint novelty claim agree with Section 9. |
| L3. Objective and sensitivity | OK | The label encoding, logistic loss, sign sensitivity and Gaussian normalization agree. |
| L3. Exact recovery | PROBLEM | The prose omits positive noise and the measurable-space condition needed for injective recovery. |
| L3. Full-space minimiser and ridge | OK | The hypotheses are appropriate. The ridge specialization proves existence, uniqueness and measurability. |
| L3. Theorem 5.2 | PROBLEM | The formula is correct. The source has a strict upper endpoint for \(\delta\). The wording must say “valid but not the least”. |
| L3. Numerical table and prior art | OK | All six numerical entries reproduce correctly. The prior-art verdict agrees with Section 10. |

## 1. Verification

I audited the three supplied modules against `reviews/codex_scan8_audit_check.md`, Sections 8, 9 and 10.

I read the HTML versions of both source papers, including the relevant appendices. I also checked the cited prior-art theorem statements.

I imported the three existing library modules together in `scratch/night8/codex_l8_b6/Check.lean`. I ran Lean with both implicit-variable options disabled.

| Module | Axiom checks | Result |
|---|---:|---|
| `LabelDPPrintedBound.lean` | 27 | Standard axioms only |
| `RandomizedLabelsGDP.lean` | 25 | Standard axioms only |
| `ObjectivePerturbationLabels.lean` | 30 | Standard axioms only |

The checks include the counterexamples, repaired bounds, extremum statements, exact privacy statements, attainment results, minimiser results and noise comparisons.

I found no `sorryAx`, additional axioms or vacuous main theorem.

I also compiled two independent scratch Lean files containing scope and existence checks. The numerical calculations used 90 decimal digits of working precision.

I did not run `lake build`. I made no changes outside the designated scratch directory.

## 2. L1. `DPLean/PostTraining/LabelDPPrintedBound.lean`

### 2.1. Printed Theorem 3 and the model

**Lines 9 to 23, 223 to 321.**

The dates are correct. Version 1 is dated 23 May 2025. Version 2 is dated 15 October 2025.

I checked [2505.18407v1](https://arxiv.org/html/2505.18407v1) and [2505.18407v2](https://arxiv.org/html/2505.18407v2).

The correspondence is as follows.

| Quantity | Paper | Lean | Verdict |
|---|---|---|---|
| Released object | One sampled action at a fixed prompt | `PrefModel.release` | OK |
| Private information | One preference label | `OneLabelAdj` | OK |
| Feature difference | First feature minus second feature | `PrefModel.diff` | OK |
| Covariance | \(\lambda I+\sum_i x_ix_i^\top\) | `PrefModel.cov` | OK |
| Fitted likelihood | Logistic likelihood of linear reward differences in Section 4.3 | `labelProb`, `nll` | OK |
| Confidence penalty | Elliptical feature norm | `penalty` | OK |
| Policy | Equation (11) in v1, equation (13) in v2 | `weight`, `policy` | OK |
| Pure privacy parameter | Main Theorem 3 | `printedEps` | OK |

Both main Theorem 3 statements give

\[
\varepsilon_{\rm print}
=\frac{2+2e^{2B}}
{\eta(\lambda_{\min}(\Sigma)-\lambda)}.
\]

Lines 304 to 305 reproduce this exactly.

The paper permits a change in at most one label. Lean requires exactly one changed label. The omitted identical-input case is automatic for the nonnegative privacy parameters used here.

The normalization is correct. `nll` sums the likelihood terms. `info` sums the outer products. Neither uses an additional factor \(1/n\).

`isUnit_cov`, lines 409 to 418, establishes genuine invertibility for positive \(\lambda\). The examples do not exploit Lean's definition of the inverse at singular operators.

**Problem 1. The list of hypotheses is incomplete.**

Lines 21 to 23 mention only the feature and true-parameter bounds. `Admissible`, lines 313 to 321, additionally requires positive normalized reference probabilities, positive \(\eta,\beta_0,\lambda\), and positive coverage.

Version 2 also imposes a uniform reference-policy regularity condition in Section 3.1, equation (2). Positivity alone does not imply a uniform bound over an arbitrary infinite prompt space. The concrete examples have two prompts and satisfy this condition.

The paper writes the ground-truth reward codomain as \(\mathbb R^+\). The examples use zero reward. Their applicability assumes that this notation includes zero. The report did not discuss this convention.

**Replacement for lines 21 to 23**

> Both versions bound each feature norm by one and the true parameter norm by \(B\). We consider finite action sets, positive reference probabilities, positive \(\eta,\beta_0,\lambda\), and positive coverage \(\lambda_{\min}(\Sigma)>\lambda\). Version 2 also assumes a uniformly regular reference policy. Our examples satisfy that condition. We interpret the ground-truth reward range as including zero.

**Problem 2. The two likelihood expressions need an explicit distinction.**

Both versions print a preference-generation probability involving a difference of exponentiated rewards in Section 3.2. Both use ordinary reward differences in the fitted likelihood in Section 4.3 and Appendix D.

The Lean implementation follows Section 4.3. This is a directly supported reading. The source's preference-generation expression does not invalidate the four-comparison example. At the generating parameter zero, both expressions give probability \(1/2\).

**Replacement for lines 14 to 19 and 83 to 84**

> We fit the logistic likelihood of the linear reward difference displayed in Section 4.3 and used in Appendix D. Section 3.2 prints a different expression for preference generation, involving exponentiated rewards. Both expressions assign probability \(1/2\) to either preference when the true parameter is zero. The alternative fitted likelihood is considered separately in a numerical calculation.

### 2.2. The three counterexamples

**Lines 29 to 45, 846 to 1005.**

All three formal counterexamples are genuine. The estimates, adjacency, reference probabilities and coverage can be satisfied simultaneously.

The independent calculations give the following values. Decimal entries are numerical.

| Theorem | Training features | Evaluation features | Positive labels | Actual log ratio | Printed \(\varepsilon\) |
|---|---|---|---|---:|---:|
| `printed_theorem3_fails` | \(\pm1\) | \(\pm1\) | 2 and 3 of 4 | \(0.693147180560\) | \(0.5\) |
| `printed_theorem3_fails_unit_diff` | \(\pm1/2\) | \(\pm1\) | 50 and 51 of 100 | \(0.478027101552\) | \(0.416659725115\) |
| `printed_theorem3_fails_unbounded_estimate` | \(\pm1/2\) | \(\pm1/2\) | 8 and 9 of 10 | \(0.693147180560\) | \(0.4\) |

For the first example,

\[
\widehat\theta_D=0,\qquad
\widehat\theta_{D'}=\frac{\log3}{2}=B.
\]

The information eigenvalue is \(4\cdot2^2=16\). Both actions have the same confidence penalty. Their relevant probabilities are \(1/2\) and \(1/4\).

Consequently,

\[
\frac{P_D(a_2)}{P_{D'}(a_2)}=2
>e^{1/2}=1.648721270700\ldots
\]

The second example uses \(B=\log(51/49)\) and \(\eta=1/10\). Both estimates lie in the ball. The evaluation diameter is two.

The third example uses \(B=0\) and \(\eta=1\). Its estimates are \(\log4\) and \(\log9\). The true parameter satisfies the bound. Neither fitted parameter does.

The global constrained counterexample at lines 910 to 930 is also nonvacuous. `exists_isBallMLE` supplies an estimator for every label vector. Uniqueness follows from positive coverage.

I separately proved in `Scope.lean`, lines 12 to 23, that there exists a constrained estimator for this example which satisfies the repaired guarantee and violates the printed guarantee.

**Replacement for lines 29 to 32 and 41 to 45**

> Under the individual feature bound in Section 3.2, the inequality as printed fails for these parameters. Four comparisons with features \(\pm1\), two versus three positive labels, a uniform reference, \(\eta=1\), \(\theta^*=0\) and \(B=\log(3)/2\) give an action probability ratio of 2. The printed parameter is \(1/2\). The example applies to both unconstrained fitting and fitting over the closed ball. A separate example with 100 comparisons shows that bounding only the training differences by one is insufficient. A ten-comparison example shows that bounding every within-prompt diameter by one is insufficient when only the true parameter is bounded.

### 2.3. The diameter-one result

**Lines 41 to 45, 62, 639 to 658.**

This is a substantive prose problem.

The hypothesis of `printed_bound_of_diam_le_one` is

\[
\forall x,a,b,\quad
\|\phi(x,a)-\phi(x,b)\|\leq1.
\]

The quantifier covers every prompt.

The phrase “at one prompt” permits an interpretation under which the bound applies only at the evaluation prompt.

I verified that this weaker interpretation is false. The additional theorem `Audit.eval_only` compiled in `Scope.lean`, lines 25 to 63.

Its parameters are

\[
n=8,\quad k=4,5,\quad
\eta=\frac1{12},\quad
B=\frac12\log(5/3).
\]

Training features are \(\pm1\). Evaluation features are \(\pm1/2\). Both fits are constrained MLEs.

The evaluation diameter is one. The printed parameter is 2. The action ratio is

\[
\frac{1+(5/3)^6}{2}
=\frac{8177}{729}>e^2.
\]

This establishes that the missing quantifier changes the mathematical claim.

**Replacement for lines 41 to 43, 62 and 639 to 640**

> Suppose the feature diameter is at most one at every prompt, including every training prompt and the evaluation prompt. Suppose the estimator maximises the likelihood over the closed ball of radius \(B\). Under positive coverage, positive temperature and positive evaluation reference probabilities, the printed privacy parameter is sufficient.

### 2.4. Repaired bound and its hypotheses

**Lines 33 to 37, 117, 511 to 561, 590 to 674.**

Write

\[
s=\lambda_{\min}\left(\sum_i x_ix_i^\top\right)>0.
\]

The general result proves the bound

\[
\frac{R\rho(2+e^{RB}+e^{-RB})}{\eta s},
\]

where \(R\) bounds training differences and \(\rho\) bounds the evaluation diameter.

Setting \(R=\rho=2\) gives the advertised repaired bound. Setting \(R=\rho=1\) gives the stronger-model result because

\[
2+e^B+e^{-B}\leq2+2e^{2B}.
\]

The finite-dimensional hypotheses and positive coverage carry real mathematical content. Without positive coverage, the sensitivity proof cannot divide by \(s\).

`repaired_label_dp` proves a global DP statement for a total estimator returning a ball-constrained MLE for every label vector.

`repaired_label_dp_mle` proves `SymIndist` for one neighbouring pair whose unconstrained MLEs exist and satisfy the radius bound.

The second statement does not establish existence or boundedness of the unconstrained MLE throughout the dataset domain.

**Replacement for lines 33 to 37 and 117**

> Let the parameter space have positive finite dimension. Assume a finite action set, positive evaluation reference probabilities, \(\eta>0\), individual feature norms at most one and coverage \(s>0\). The mechanism using a likelihood maximiser over the closed ball of radius \(B\) satisfies pure label DP with parameter \(4(2+e^{2B}+e^{-2B})/(\eta s)\). The same parameter bounds both directions for each neighbouring pair whose unconstrained MLEs exist and have norm at most \(B\). The dependence on \(1/(\eta s)\) is preserved.

### 2.5. `IsLeast`, `IsLUB` and optimality

**Lines 229 to 232, 350 to 359, 1009 to 1165.**

`lamMin_isLeast` uses the set of all real eigenvalues of a symmetric linear operator. Its domain is nontrivial and finite-dimensional. The proof establishes membership and minimality. The set is nonempty.

`sharp_logRatio_isLUB` uses precisely the set

\[
\left\{
\log(1-p+pe^{2t/\eta}) : 0<p<1
\right\}.
\]

It is nonempty. For example, \(p=1/2\) is admissible.

For \(t>0\) and \(\eta>0\), its supremum is \(2t/\eta\). Every member is strictly smaller. The theorem proves both facts.

The supremum concerns one action in the symmetric binary family with fitted parameters \(0,t\). It does not quantify over arbitrary preference models.

For \(m\geq2\), the sharpness construction uses

\[
n=2m,\qquad
B=t_m=\frac12\log\frac{m+1}{m-1}.
\]

The repaired parameter simplifies to

\[
\frac{2m}{(m^2-1)\eta}.
\]

The exact ratio of the supremum to the repaired parameter is

\[
\frac{m^2-1}{2m}\log\frac{m+1}{m-1}
\geq 1-\frac1{m^2}.
\]

The lower bound follows from the stated logarithm inequality. It tends to one.

`repaired_constant_optimal`, lines 1116 to 1121, fixes \(C<4\) and arbitrary positive \(\eta,\beta_0,\lambda\). It then chooses \(m,p,B\), a neighbouring label pair and their estimates.

The theorem establishes uniform optimality. It leaves open the best multiplier for fixed \(B\), fixed sample size, a uniform reference, or a predetermined cap on reference-policy regularity.

**Replacement for lines 38 to 40**

> For every \(C<4\) and every fixed positive \(\eta,\beta_0,\lambda\), there is a symmetric binary example with some \(n=2m\), \(m\geq2\), radius \(B=\log((m+1)/(m-1))/2\) and strictly positive reference probabilities for which multiplier \(C\) is insufficient. Thus 4 is optimal uniformly over this family, with no fixed upper bound on reference-policy regularity. For fixed \(m\), the supremum of the specified action log ratio over \(0<p<1\) is \(2B/\eta\). It is unattained and is at least \(1-1/m^2\) times the repaired parameter.

### 2.6. Theorem 1 and dataset-dependent budgets

**Lines 49 to 52, 64 to 68, 87 to 95, 1170 to 1218, 1305 to 1443.**

The formulas in Lean agree with the main theorem statements in [v1, Section 4.1](https://arxiv.org/html/2505.18407v1) and [v2, Section 4.1](https://arxiv.org/html/2505.18407v2).

Define

\[
a(t)=\frac{4R/t+\beta_0/t^{3/2}}{\eta}.
\]

Version 1 gives

\[
\varepsilon=a(N_0),\qquad
\delta=K\exp\left[
a(N_0)+\frac{\beta_0}{\eta}
\left(\frac1{\sqrt{N_{\max}}}-\frac1{\sqrt{N_0}}\right)
\right].
\]

Version 2 gives

\[
\begin{aligned}
C_1&=\frac{\beta_0}{\eta\sqrt{N_{\bar a}-1}},\\
C_2&=\frac R\eta+\sigma+
\frac{\beta_0}{\eta\sqrt{N_{\max}-1}},\\
\delta&=K\exp\left(\min(C_1,C_2)
-\frac{\beta_0}{\eta\sqrt{N_0+1}}\right),\\
\varepsilon&=a(N_0)-\log(1-\delta).
\end{aligned}
\]

`banditEps`, `banditDeltaV1`, `banditDeltaV2` and `banditEpsV2` implement these expressions correctly.

There are four modelling qualifications.

* Both versions use add/remove adjacency. `AddOne` supplies one permitted neighbouring pair.
* Version 1 specifies the penalty \(1/\sqrt N\). Version 2 describes its order in Section 4.1 and uses the exact inverse-square-root expression in Appendix B. Lean uses that exact expression.
* The approximate theorem permits positive \(N_0\) and \(\beta_0\). The examples satisfy these conditions. The v2 discussion of typical temperature values imposes no theorem restriction.
* Ordinary DP uses fixed privacy parameters. Both theorem statements express parameters through dataset-dependent quantities. Neither statement fully specifies how to use those quantities across the two directions of a pair.

The dataset in Lean has two zero rewards for arm one and 10,000 rewards of \(1/100\) for arm two. The neighbouring dataset adds reward one to arm one.

The empirical means of arm one change from zero to \(1/3\). Arm two retains mean \(1/100\). The unpenalised maximizing arm changes.

The uniform reference has regularity zero. All rewards lie in \([0,1]\). All counts exceed one.

The independent numerical results are as follows.

| Quantity | v1 | v2 |
|---|---:|---:|
| \(\varepsilon(D)\) | 10.0625 | 10.062500004254 |
| \(\delta(D)\) | \(9.66559473349\cdot10^{-5}\) | \(4.25397808147\cdot10^{-9}\) |
| Forward discrepancy | 0.9999999999998598 | 0.9999999999998598 |
| Reverse discrepancy using \(D\)'s budget | 0.999999999999999994 | 0.999999999999999994 |

The arm-one probabilities are approximately \(1.91531847406\cdot10^{-156}\) and \(0.999999999999999994\).

Lean proves stronger-than-needed separation for this purpose. Both discrepancies exceed \(49/50\), while both printed deltas are below \(1/1000\).

I checked the orientation against `DPLean/Core/Indist.lean`, lines 104 to 107 and 216 to 219. `Indist c Q P` bounds \(P\) using \(Q\). The first negated `Indist` in each bandit theorem is the forward violation.

**The budget issue matters for the reverse direction.**

For v1, the maximum count remains 10,000. The two datasets give the same budget.

For v2, recomputation at \(D^+\) uses a best-arm count of three. Numerically, it gives

\[
\delta(D^+)\approx1.00809358111\cdot10^{143}.
\]

I independently proved \(\delta(D^+)>1\) in `Budgets.lean`, lines 18 to 40.

Consequently, the printed real logarithm in the corresponding \(\varepsilon(D^+)\) is outside its ordinary domain. The reverse direction with freshly computed parameters supplies no meaningful violation. The forward direction remains conclusive.

**Replacement for lines 49 to 52 and 94 to 95**

> Let \(D\) contain two zero rewards for arm one and 10,000 rewards of \(1/100\) for arm two. Let \(D^+\) add one reward of one to arm one. Use a uniform reference, \(R=1\), \(\beta_0=1/2\), \(\eta=1/1000\) and \(N_0=400\). In both versions, the approximate inequality as printed fails for these parameters in the direction from \(D\) to \(D^+\), using the budget evaluated at \(D\). Both directed inequalities fail when that same budget is used for the pair. In v2, recomputing the budget at \(D^+\) gives \(\delta>1\).

### 2.7. Original bandit example and Corollary 1

**Lines 64 to 68, 88 to 92.**

For the report's first example, I recomputed the parameters using one zero reward, 100 rewards of \(1/100\), \(\eta=1/100\) and \(N_0=10\).

The numerical v1 result is

\[
\delta=4.61490600691\cdot10^{13}.
\]

I also proved that this exceeds one in `Budgets.lean`, lines 6 to 16. The audited module itself contains no such theorem.

For v2, the numerical values are

\[
\delta=0.00008633884268954,\qquad
\varepsilon=41.5812251726543.
\]

The discrepancy in the direction from \(D^+\) to \(D\), evaluated using \(D\)'s budget, is approximately \(0.987951006674\).

The report's interpretation-dependent verdict is correct.

Version 2 Corollary 1 requires \(\beta_0>1\). It also specifies \(R=1\), a best-arm coverage condition, a particular choice of \(N_0\), and a temperature condition. Neither example establishes a failure of that corollary.

**Replacement for lines 64 to 68**

> For the first bandit example in Section 8.9 of the report, numerical evaluation gives \(\delta>1\) in v1. In v2, the observed violation uses the budget of \(D\) for the direction from \(D^+\) to \(D\). The second example establishes a forward violation in both versions. Neither example satisfies the additional hypotheses of v2 Corollary 1.

### 2.8. Completeness of the modelling table

**Lines 70 to 95.**

The table includes every row from Section 8.3 of the report. It needs the following additions or replacements for publication.

| Choice | v1 | v2 | Replacement finding |
|---|---|---|---|
| Finite action set | Covered | Covered | The formalized examples have two actions. |
| Positive coverage | Used | Used | The examples satisfy \(\lambda_{\min}(\Sigma)>\lambda\), so the displayed parameter is finite. |
| Positive reference probabilities | Used | Required by regularity | The examples use a positive normalized reference. |
| Uniform regularity | No corresponding global assumption identified | Required | The uniform reference has regularity zero. The sharpness family allows varying finite regularity. |
| Zero ground-truth reward | Depends on notation | Depends on notation | The examples interpret \(\mathbb R^+\) as including zero. |
| Ball-constrained fitting | Additional reading | Additional reading | The displayed MLE definition has no explicit radius constraint. Appendix D uses a fitted-parameter bound. |
| Within-prompt diameter at most one | Additional restriction | Additional restriction | This condition applies at every prompt in `printed_bound_of_diam_le_one`. |
| Inverse-square-root bandit penalty | Explicit | Used in Appendix B | The formal policy uses the exact penalty \(1/\sqrt N\). |
| Budget evaluated at \(D\) | Dataset-dependent | Dataset-dependent | The forward comparison uses the budget of its own first dataset. The reverse comparison retains that budget. |

The existing row about bounded fitted parameters should distinguish compatibility with the example from an explicit assumption of the published theorem.

### 2.9. Proof explanation

**Lines 99 to 113.**

The MLE description at lines 99 to 100 is incorrect as written.

The logistic function is evaluated at \(2c\widehat\theta\), where the training features are \(\pm c\). The finite MLE requires \(0<k<n\).

**Replacement**

> For training features \(\pm c\), with \(c>0\) and \(0<k<n\), the likelihood maximiser satisfies \(\operatorname{sigmoid}(2c\widehat\theta)=k/n\). Hence \(\widehat\theta=\log(k/(n-k))/(2c)\). The two evaluation actions have equal confidence penalties, which cancel in their probability ratio.

Lines 103 to 106 need the precise eigenvalue, the signed label change and the temperature factor.

**Replacement**

> Write \(d=\widehat\theta'-\widehat\theta\), \(S=\sum_i x_ix_i^\top\) and \(\gamma=1/(2+e^{2B}+e^{-2B})\). The two optimality conditions imply \(\gamma\lambda_{\min}(S)\|d\|^2\leq(y_i'-y_i)\langle x_i,d\rangle\) for the changed label. The action log ratio is bounded by the range of the evaluation score changes divided by \(\eta\). The training difference and the evaluation diameter are each at most two.

The discussion of Appendix D is supported by both HTML versions.

* The Hessian estimate uses a bound on the varying fitted parameter.
* The transition after equation (28) in v1 and equation (33) in v2 uses a matrix order inside a mixed bilinear form.
* Equation (30) in v1 and equation (35) in v2 require a feature-difference bound that does not follow from the individual unit bound.
* The final label argument passes through deletion and insertion.

The v2 Appendix D restatement also assigns the primed and unprimed parameters inconsistently with its prose. The main Theorem 3 formula remains unambiguous.

**Replacement for lines 109 to 111**

> Appendix D uses a norm bound on the fitted parameters along the interpolation segment. The stated bound on the generating parameter alone does not establish this condition. The argument following equation (28) in v1 and equation (33) in v2 also applies matrix order to a mixed bilinear form. The feature-difference estimate in equation (30) of v1 and equation (35) of v2 requires an additional factor under the individual feature bound. We use the pure parameter displayed in the main Theorem 3. The primed parameter assignments in the v2 appendix restatement differ from its prose.

The bandit proof issue also differs between versions.

**Replacement for the bandit sentence at line 111**

> In v1, the low-count probability argument uses the smallest penalty without establishing that the corresponding arm maximises the unpenalised score. In v2, the final comparison after equations (14) and (15) requires control of the maximizing arm across neighbouring datasets. One added observation can change that arm.

### 2.10. Numerical alternative likelihood

**Lines 126 to 127.**

The numerical label already appears in the text. The value is correct.

Fitting the Section 3.2 expression gives

\[
\widehat\theta'
=\operatorname{arsinh}(\log(3)/2)
=0.524872391552614\ldots
\]

The numerical log ratio is

\[
\log\frac{1+e^{2\widehat\theta'}}2
=0.656722247042377\ldots
\]

This exceeds \(1/2\). The result is outside the audited Lean module.

**Replacement**

> Numerical calculation using the Section 3.2 preference-generation expression as the fitted likelihood gives a log action ratio of approximately \(0.656722\) for the four-comparison example. This alternative fit is outside the Lean formalization.

### 2.11. Remaining valid statements and novelty

**Lines 115 to 140.**

The report's qualifications are substantially preserved.

The pure bandit bound retains its minimum-count condition. The pure exponential-policy lemma requires a public reference and uniform sensitivity. The forward implication in Proposition 1 and the conclusion of v2 Proposition 3 remain valid under their respective hypotheses.

The dataset-size mechanism disproves the printed converse of Proposition 1. Its output is unchanged under replacement and changes deterministically under insertion.

The approximate bandit repair and approximate RLHF counterexample belong to the report. They are outside this Lean file.

I checked [2608.26324v1, Appendix A](https://arxiv.org/html/2608.26324v1). It cites the KL-regularization result. Its discussion contains no corresponding counterexample.

The novelty classifications agree with report lines 15 to 17 and 2207 to 2219. The capitalized verdicts should be replaced with qualified publication prose.

**Replacement for lines 129 to 140**

> Under the individual feature bound in Section 3.2 and the fitted likelihood in Section 4.3, the pure label-DP inequality as printed in Theorem 3 of both versions fails for the specified four-comparison example. The action probability ratio is 2 and the displayed bound is \(e^{1/2}\). The repaired bound preserves the coverage and temperature dependence under bounded fitting. The approximate bandit inequality as printed in Theorem 1 also fails for the specified neighbouring datasets. The pure bandit guarantee retains its coverage hypothesis. These examples do not establish a failure of v2 Corollary 1.
>
> We did not find these counterexamples or a corresponding correction in the sources examined. Appendix A of arXiv 2608.26324 discusses the earlier private-alignment result. The repaired upper bound follows readily from the curvature method of Appendix D and the standard analysis of normalized exponential weights.

## 3. L2. `DPLean/PostTraining/RandomizedLabelsGDP.lean`

### 3.1. Mechanism and GDP assumptions

**Lines 14 to 28, 721 to 757.**

`trainOnRR` correctly implements independent randomized response followed by training.

The underlying `rrLabels` in `DPLean/PostTraining/Coverage.lean`, lines 179 to 184, uses a product measure. The binary mechanism in `DPLean/Core/Discrete.lean`, lines 45 to 49, has the advertised truthful-response probability.

The released object is the output of the conditional training mechanism. The original labels enter through randomized response exactly once.

`GDPTraining` requires three properties.

1. Every conditional output is a probability measure.
2. Every change of at most one randomized label satisfies the label GDP bound, uniformly over the patient input.
3. Every `AdjX` change satisfies the patient GDP bound, uniformly over the randomized label vector.

These are reasonable hypotheses. They are exactly the training assumptions in report lines 2236 to 2243.

They do carry substantive content. In particular, the patient assumption must cover the complete patient contribution. A single-record training guarantee does not establish it for a patient with multiple records.

The conditional guarantees do not assume any of the three final mixture curves.

`Indist` is written in one direction. For probability measures, `Indist.gdp_symm` in `DPLean/Core/GDPTest.lean`, lines 108 to 115, supplies the reverse GDP inequality.

**Problem. The domain and adjacency need slightly more precision.**

`annotatorAdj` is Hamming distance at most \(k\) with fixed patient input. It permits arbitrary changed positions. The Lean definition does not record ownership.

`hammingDist_le_of_group` proves the implication from an actual annotator group of size at most \(k\). The attaining construction can choose any specified set of \(k\) positions.

**Replacement for lines 14 to 28**

> Fix a finite set of binary label positions and nonnegative finite parameters \(\varepsilon_0,\mu_X,\mu_L\). Each label independently undergoes randomized response once. The complete training output satisfies \(\mu_L\)-GDP for each single randomized-label change and \(\mu_X\)-GDP for each allowed patient-input change, uniformly over the remaining inputs. The annotator relation permits changes at any \(k\) or fewer label positions. This includes a fixed annotator group of size at most \(k\). The patient relation keeps the labels fixed. The joint relation permits both changes.

### 3.2. The three `IsGreatest` statements

**Lines 861 to 895, 1042 to 1195.**

The binomial coefficients and probabilities are correct.

\[
P_i=\binom ki p^i(1-p)^{k-i},
\qquad
Q_i=\binom ki(1-p)^ip^{k-i}.
\]

The formalized curves agree with Section 9.

| Unit | First distribution | Second distribution |
|---|---|---|
| Annotator | \(\sum_iP_iN(i\mu_L,1)\) | \(\sum_iQ_iN(i\mu_L,1)\) |
| Patient | \(N(\mu_X,1)\) | \(N(0,1)\) |
| Joint | \(\sum_iP_iN(\mu_X+it_*,1)\) | \(\sum_iQ_iN(it_*,1)\) |

Here

\[
t_*=
\begin{cases}
\mu_L,&\mu_X=0,\\
\min(\mu_L,2\varepsilon_0/\mu_X),&\mu_X>0.
\end{cases}
\]

`divergences`, lines 1107 to 1110, quantifies over real-output training mechanisms satisfying `GDPTraining` and ordered adjacent dataset pairs.

Its orientation is correct. The expression is `hockeyStick s (trainOnRR ε₀ M b) (trainOnRR ε₀ M a)` for `Adj a b`. This agrees with the library's `Indist` orientation.

The three upper bounds permit arbitrary measurable output spaces. The real-output restriction on the maximizing set therefore causes no loss in the optimal value.

All three `IsGreatest` statements prove membership as well as the upper bound.

| Theorem | Nonemptiness and attainment hypotheses |
|---|---|
| `annotatorCurve_isGreatest` | `Nonempty X` and \(k\leq|\iota|\) |
| `patientCurve_isGreatest` | Distinct \(x_0,x_1\) with `AdjX x₀ x₁` |
| `jointCurve_isGreatest` | A distinct adjacent patient pair and \(k\leq|\iota|\) |

The nonnegative privacy parameters and \(s\geq0\) are present where required.

I instantiated all three in `Scope.lean`, lines 71 to 83, with Boolean patient inputs and one label position. All compiled.

### 3.3. Attainment is separate for each unit

**Lines 43 to 46, 89 to 90, 1125 to 1162.**

The sentence “All three maxima are attained by one scalar Gaussian mechanism” is too strong.

The witnesses are three instances of a common construction.

| Unit | Patient shift | Label shift | Counted set |
|---|---:|---:|---|
| Annotator | \(0\) | \(\mu_L\) | \(k\) positions |
| Patient | \(\mu_X\) | \(0\) | Empty |
| Joint | \(\mu_X\) | \(t_*\) | \(k\) positions |

Each witness uses one fixed mechanism and one fixed neighbouring pair simultaneously for all \(s\). The three existence theorems do not produce a common witness across units.

The patient witness ignores labels altogether. Its attainment theorem has no lower bound on the number of label positions.

Lines 89 to 90 correctly mention distinct neighbouring patient inputs. They attach the label-count requirement too broadly and omit the annotator case.

**Replacement for lines 43 to 46 and 89 to 90**

> Each maximum is attained by a scalar Gaussian mechanism from the family `countMech`. The parameters of the mechanism depend on the privacy unit. Within each unit, one mechanism and one neighbouring pair attain the curve simultaneously for every \(s\geq0\). The upper bounds hold for arbitrary measurable output spaces. The formal maxima range over real-output mechanisms and ordered neighbouring pairs. Annotator attainment assumes a nonempty patient-input space. Patient and joint attainment assume two distinct neighbouring patient inputs. Annotator and joint attainment also assume at least \(k\) label positions.

### 3.4. Closed forms, ordering and boundary cases

**Lines 50 to 59, 1014 to 1032, 1215 to 1428.**

`shiftCurve_eq_thresholdSup` establishes threshold sufficiency for the selected optimal shift. It does not claim that every arbitrary signed shift has a threshold-optimal event.

`shiftCurve_le_jointCurve` proves the advertised optimization over \(|t|\leq\mu_L\). It also proves monotonicity in the number of labels.

`annotatorCurve_one` requires \(\mu_L>0\), \(0\leq s<\varepsilon_0\).

`jointCurve_eq_of_le` requires \(\mu_X>0\) as well as \(2\varepsilon_0\leq\mu_X\mu_L\).

`patientCurve_lt_jointCurve` requires

\[
\varepsilon_0>0,\quad
\mu_X>0,\quad
\mu_L>0,\quad
k\geq1,\quad s\geq0.
\]

The unconditional strictness sentence at line 57 is false. I verified in `Scope.lean`, lines 85 to 86, that

\[
\operatorname{jointCurve}(\varepsilon_0,\mu_X,\mu_L,0,s)
=\operatorname{patientCurve}(\mu_X,s)
\]

for arbitrary real parameters.

Equality also occurs when label randomization removes all original label information or the allowed label shift is zero.

**Replacement for lines 50 to 57**

> The optimal-shift curves equal suprema over upper-threshold events. The joint curve is nondecreasing in \(k\), and its selected shift maximises the divergence over \(|t|\leq\mu_L\). For one label and \(\mu_L>0\), the annotator curve has the stated closed form on \(0\leq s<\varepsilon_0\). It vanishes for \(s\geq k\varepsilon_0\) in the general \(k\)-label case. When \(\mu_X>0\) and \(2\varepsilon_0\leq\mu_X\mu_L\), the joint curve has an explicit optimal threshold. For positive \(\varepsilon_0,\mu_X,\mu_L\) and \(k\geq1\), the joint curve strictly exceeds the patient curve at every \(s\geq0\).

### 3.5. `three_units_ordered` and `three_units_at_one`

**Lines 58 to 59, 1366 to 1428.**

Both theorems are correct.

For \(\varepsilon_0=\mu_X=\mu_L=1\) and \(k=1\),

\[
p=0.731058578630005\ldots,\qquad t_*=1.
\]

The two strict inequalities hold for every nonnegative level.

At \(s=1\), the annotator curve is exactly zero. The patient curve is strictly positive. The joint curve is strictly larger.

Independent numerical values are

| \(s\) | Annotator | Patient | Joint |
|---:|---:|---:|---:|
| 0 | 0.176956176652 | 0.382924922548 | 0.499086009767 |
| 1 | 0 | 0.126936737507 | 0.254196071307 |

The strict ordering and the zero at \(s=1\) are Lean theorems. The decimal values here are numerical checks.

### 3.6. Proof explanation

**Lines 71 to 79, 279 to 346, 357 to 423, 443 to 472, 812 to 853.**

Two qualifications are missing.

The probit representation requires event probabilities strictly between zero and one. The proof handles zero and one separately.

The single finite peak and spacing \(2\varepsilon_0/\mu_X\) require \(\mu_X>0\). At zero patient shift, the summands are monotone, antitone or constant.

The chain length also depends on the actual Hamming distance. It is \(j+1\) when \(j\leq k\) positions differ.

**Replacement for lines 71 to 79**

> Fix an event and let \(j\leq k\) be the actual number of changed labels. Average over the randomized labels at unchanged positions. For probabilities strictly between zero and one, the Gaussian testing inequality bounds successive probit differences by \(\mu_L\). Endpoint probabilities are handled separately. Averaging over permutations of the changed positions reduces the bound to chains of length \(j+1\). For positive patient shift, the summand maximisers are spaced by \(2\varepsilon_0/\mu_X\). An affine chain of the selected slope weakly improves every summand. For zero patient shift, the proof uses monotonicity of the summands. Threshold events of the scalar Gaussian mechanism realise the resulting affine chains.

### 3.7. Clinical interpretation and prior art

**Lines 61 to 67, 83 to 103.**

The clinical interpretation is reasonable as a conditional application. The sentence assigning patient protection exclusively to training noise should retain the worst-case qualification.

**Replacement for lines 63 to 67**

> In a clinical application, the patient may supply the prompt and the clinician may supply the preference labels. Under the stated training guarantees, the worst-case clinician curve incorporates both randomized response and training privacy. The worst-case patient curve depends only on the patient-input GDP budget. The joint curve applies when the protected change includes both contributions.

The published precedents agree with the report.

* [Gaussian Differential Privacy, Theorem 2.14](https://arxiv.org/html/1905.02383v3) establishes the \(k\mu\) group guarantee.
* [Unified Mechanism-Specific Amplification by Subsampling and Group Privacy Amplification, Theorems 3.7 and 3.8](https://arxiv.org/html/2403.04867v3) gives related binomial mixtures and one-dimensional Gaussian extremal constructions.
* [Privacy Amplification by Subsampling, Theorem 2](https://arxiv.org/html/1807.01647v2) gives the related divergence identity.

The annotator result is appropriately classified as partly known. The patient result follows readily from GDP. The joint novelty statement is properly qualified.

The internal comparison at lines 101 to 103 needs group-level quantifiers. `Coverage.lean`, lines 112 to 118 and 303 to 312, confirms these conditions.

**Replacement for lines 100 to 103**

> We did not find the joint randomized-label and patient-input curve with this explicit optimal shift in the sources examined. For a common grouping, `PostTraining.full_of_label_input_gdp` adds the input and label GDP budgets of an entire group. `PostTraining.rrLabels_exact` gives the exact pure parameter \(k\varepsilon\) for independent randomized response when the largest group has size \(k\).

## 4. L3. `DPLean/PostTraining/ObjectivePerturbationLabels.lean`

### 4.1. Objective, adjacency and label normalization

**Lines 17 to 37, 138 to 220, 448 to 473.**

The objective corresponds to the binary logistic loss in [2310.19733v1, Section 2 and equation (8)](https://arxiv.org/html/2310.19733v1).

With \(u=\langle x_i,\theta\rangle\) and \(s_i=2y_i-1\),

\[
\log(1+e^{-s_i u})
=\log(1+e^u)-y_i u.
\]

`logistic_term_eq` proves this identity exactly.

The statistic is

\[
S(y)=\sum_i y_ix_i.
\]

Changing one binary label changes its coefficient by one in absolute value. Under the signed-label representation, the difference of two signs has magnitude two and the encoding contributes the compensating factor \(1/2\).

Thus the one-label sensitivity is \(\|x_i\|\). The annotator sensitivity is exactly

\[
D_I=\max_{s_i\in\{-1,1\}}
\left\|\sum_{i\in I}s_ix_i\right\|.
\]

There is no missing factor of two or one-half.

`LabelAdj` allows arbitrary replacement inside \(I\) and equality outside it. This agrees with the intended model.

`signSens` takes the maximum over all Boolean assignments on the finite index type. The values outside \(I\) have no effect. This introduces duplicate representations of the same sign vector without changing the maximum.

The set is nonempty even when \(I\) is empty. The resulting sensitivity is zero in that case.

`exists_labelAdj_norm_eq` constructs a maximizing pair by complementing labels on \(I\) and preserving labels elsewhere.

One wording change would clarify the sign convention. Lean uses \(W-S(y)\) as the random linear coefficient. The report uses its negative. Both give the same privacy parameters.

**Replacement for lines 29 to 31 and 89 to 91**

> With \(s_i=2y_i-1\), the binary logistic term equals \(\log(1+\exp(-s_i u))\). The statistic difference \(S(y)-S(y')\) is \(\sum_{i\in I}(y_i-y_i')x_i\). The random linear coefficient \(W-S(y)\) has mean \(-S(y)\). Its sensitivity is \(D_I\). A maximizing pair has complementary labels on \(I\) and identical labels outside \(I\).

### 4.2. Exact Gaussian privacy and measurable recovery

**Lines 10, 21 to 24, 38 to 45, 232 to 246, 269 to 433.**

`objective_eq` establishes the public objective plus the random linear coefficient.

`statLaw_eq_mech` identifies the coefficient law with the Gaussian mechanism applied to \(-S(y)\).

`release_gdp` and `release_kernel_gdp` prove the intended upper bounds. The latter permits arbitrary Markov-kernel postprocessing of the perturbed statistic.

`statLaw_gdp_iff` and `statLaw_approx_iff` establish exactness using an attaining adjacent pair. Both handle zero sensitivity separately.

The exact statements require \(\sigma>0\). The GDP equivalences use nonnegative candidate parameters. The approximate-DP equivalences use nonnegative \(\varepsilon\).

**Problem 1. The module title is too broad.**

Arbitrary objective perturbation releases can discard information. `release_const_gdp_zero`, lines 433 to 435, demonstrates this.

**Replacement for line 10**

> Objective perturbation with private labels: Gaussian sufficient statistic and exact privacy of recoverable releases

**Problem 2. Positive noise and independence are missing from the setting.**

**Replacement for lines 21 to 24**

> Let \(W\sim N(0,\sigma^2 I)\) be independent of the private labels, with \(\sigma>0\). The feature differences, regulariser and any constraint set are public. The annotator may replace any subset of the labels in \(I\), while all labels outside \(I\) remain fixed.

**Problem 3. Injectivity requires a measurable-space assumption.**

`exists_recover`, lines 241 to 246, assumes a nonempty standard Borel domain and a countably separated output space.

The finite-dimensional input space supplies the domain condition. The output-space condition appears at line 377 and applies to the injective-release results.

Injectivity alone is insufficient for arbitrary measurable output spaces. An injective identity map into the same underlying set equipped with the indiscrete sigma algebra reveals no measurable information.

`release_dp_iff_statLaw` instead takes an explicit measurable left inverse. That version needs no such output-space restriction.

**Replacement for lines 42 to 45**

> A measurable release with a measurable left inverse has exactly the privacy curves of the Gaussian statistic. For a countably separated output space, a measurable injective release admits such a recovery map. Its least nonnegative GDP parameter is \(D_I/\sigma\), and its exact approximate-DP profile is \(\delta_{\rm Gauss}(\varepsilon,D_I/\sigma)\) for \(\varepsilon\geq0\). For a grouping of annotators, the GDP guarantee holds precisely when the candidate parameter is at least \(D_u/\sigma\) for every annotator \(u\).

### 4.3. Exactness of the unconstrained minimiser

**Lines 46 to 53, 485 to 504, 535 to 595.**

The hypotheses of `minimiser_gdp_iff` are acceptable and agree with report lines 2548 to 2556.

They require:

* A finite-dimensional real inner-product space.
* Positive noise.
* A differentiable regulariser.
* Strict convexity of the public part.
* A minimiser for every label vector and every noise vector.
* Measurability of the minimiser in the noise.

The hypotheses do not assume privacy, injectivity or recovery.

The proof derives uniqueness from strict convexity. It uses uniqueness to show that the selected minimiser depends on the data through the common linear coefficient. It then proves injectivity from the first-order condition.

For \(v=W-S(y)\),

\[
\nabla A(\widehat\theta)=-v.
\]

The release therefore determines the perturbed statistic.

The existence assumption matters. Strict convexity and differentiability alone need not guarantee a minimiser under every linear perturbation.

The prose at lines 46 to 48 is accurate. A more precise publication sentence is appropriate.

**Replacement**

> Assume that \(R\) is differentiable and the public part of the objective is strictly convex on the full parameter space. Assume that a minimiser exists for every label vector and every perturbation, and that the minimiser is measurable in the perturbation. The first-order condition and uniqueness establish recovery of the Gaussian statistic. The released minimiser therefore has exact GDP parameter \(D_I/\sigma\).

### 4.4. Ridge specialization

**Lines 49 to 51, 607 to 773.**

The ridge coefficient is correctly normalized as

\[
R(\theta)=\frac{\beta}{2}\|\theta\|^2.
\]

For every \(\beta>0\), the file proves existence, uniqueness and Lipschitz continuity of the minimiser.

The stability inequality is

\[
\beta\|a-b\|\leq\|v-v'\|.
\]

`ridge_gdp_iff` and `ridge_approx_iff` still take an exact minimiser as an argument. `existsUnique_ridge_min` establishes that such a function exists. `measurable_ridge_min` supplies its measurability.

I checked a nonzero concrete instance in `Scope.lean`, lines 92 to 103. It has one label, \(x=1\), \(\sigma=1\) and \(\beta=1\). Lean proves existence of the minimiser mechanism and its exact GDP threshold of one.

There is no vacuity here.

### 4.5. Theorem 5.2 and the averaging convention

**Lines 55 to 76, 784 to 910.**

I checked [2310.19733v1, Assumption 2.1, Definition 2.2, Section 5.2 and Appendix D.2](https://arxiv.org/html/2310.19733v1).

The source correspondence is as follows.

| Item | Paper | Lean | Verdict |
|---|---|---|---|
| Feature bound | \(\|\phi(s,a)\|\leq L\) | \(\|x_i\|\leq2L\) | OK |
| Differential feature | \(\phi(s,a^1)-\phi(s,a^0)\) | Public `x i` | OK |
| Labels | \(0,1\) | `Bool`, `labelVal` | OK |
| Central adjacency | One changed label | `OneLabelAdj` | OK |
| Gaussian perturbation | Covariance \(\sigma^2I\) | `isoGaussian E σ` | OK |
| Printed standard deviation | \(L\sqrt{8\log(2/\delta)+4\varepsilon}/\varepsilon\) | `printedNoise` | OK |
| Theorem parameter range | \(\varepsilon>0,\ 0<\delta<1\) | \(\varepsilon>0,\ 0<\delta\leq1\) | Lean extends the endpoint |
| Regulariser | Positive ridge coefficient | `ridge β` | OK |
| Constraints | Zero-sum condition and norm bound | General measurable postprocessing | Upper bound only |

The paper uses two equivalent objective presentations.

Equation (8) defines a summed negative log likelihood. The main Section 5.2 objective uses that sum with the ordinary ridge and linear perturbation terms.

Algorithm 2 and equation (24) use the averaged likelihood, with ridge coefficient \(\beta/(2n)\) and linear perturbation divided by \(n\).

Multiplication by \(n>0\) gives the Lean objective. There is no missing noise factor.

The paper's Definition 2.2 permits \(\delta=1\). Theorem 5.2 itself specifies the open interval \((0,1)\). The distinction should appear in the prose.

**Replacement for lines 55 to 63 and 69**

> Theorem 5.2 of arXiv 2310.19733v1: the printed noise is valid but not the least.
>
> The theorem considers \(\varepsilon>0\) and \(0<\delta<1\). For \(L>0\), its printed standard deviation is \(L\sqrt{8\log(2/\delta)+4\varepsilon}/\varepsilon\). Assumption 2.1 bounds individual feature norms by \(L\), giving comparison-feature norms at most \(2L\). Equation (8) uses the summed loss. Algorithm 2 and equation (24) divide the loss, ridge penalty and linear perturbation by \(n\). Multiplication by \(n\) gives the objective formalized here. Our noise inequalities also hold at \(\delta=1\).

### 4.6. Validity and strict improvement of the printed noise

**Lines 71 to 76, 806 to 854, 867 to 910.**

The proof is sound.

At maximum sensitivity \(2L\), the printed noise gives

\[
\mu_{\rm print}
=\frac{\varepsilon}
{\sqrt{2\log(2/\delta)+\varepsilon}}.
\]

For

\[
\mu_t=\frac{\varepsilon}
{\sqrt{2\log(1/t)+\varepsilon}},
\]

the file proves

\[
\delta_{\rm Gauss}(\varepsilon,\mu_t)\leq t.
\]

Taking \(t=\delta/2\) establishes the printed guarantee with \(\delta/2\).

Taking \(t=\delta\) gives the smaller sufficient standard deviation

\[
\sigma'
=\frac{L\sqrt{8\log(1/\delta)+4\varepsilon}}{\varepsilon}.
\]

The strict inequality \(\sigma'<\sigma_{\rm print}\) requires \(L>0\). This condition appears in Lean and is missing from the prose.

`printedNoise_not_tight` establishes existence of a strictly smaller sufficient noise. Its proof supplies the explicit witness. It does not characterize the least sufficient noise analytically.

**Replacement for lines 71 to 76**

> For \(L>0\), \(\varepsilon>0\) and \(0<\delta\leq1\), the printed noise gives \((\varepsilon,\delta/2)\)-DP for every measurable release of the perturbed statistic under one-label adjacency. The strictly smaller standard deviation \(L\sqrt{8\log(1/\delta)+4\varepsilon}/\varepsilon\) suffices for \((\varepsilon,\delta)\)-DP. The printed noise is valid but not the least.

### 4.7. Constrained estimator

**Lines 64 to 67, 98 to 105.**

The limitation is correctly identified.

The source optimizes over

\[
\Theta_B=
\{\theta:\langle\mathbf1,\theta\rangle=0,\ 
\|\theta\|\leq B\}.
\]

For a fixed public constraint set and a measurable selection depending only on the perturbed objective, the estimator inherits the Gaussian upper bound.

The file does not define the source's particular constrained minimiser or establish its exact privacy parameter. The equality theorems require full-space minimization or a separate recovery hypothesis.

There is a concrete reason for this restriction. A zero-sum constraint removes sensitivity to the component of the linear coefficient along the all-ones vector. A singleton constraint makes the minimiser constant.

**Replacement for lines 64 to 67**

> The source restricts the estimator to a public zero-sum, norm-bounded parameter set. A measurable constrained estimator computed from the perturbed objective inherits the Gaussian upper bound. The full-space recovery theorem does not establish the exact privacy parameter of this constrained estimator.

### 4.8. Numerical table

**Lines 78 to 85 and 105.**

I recomputed the table using

\[
G_\mu(\varepsilon)
=\Phi\left(\frac\mu2-\frac{\varepsilon}{\mu}\right)
-e^\varepsilon
\Phi\left(-\frac\mu2-\frac{\varepsilon}{\mu}\right).
\]

I used sensitivity \(2L\) and solved \(G_{2L/\sigma}(\varepsilon)=10^{-5}\) independently.

| \(\varepsilon\) | Recomputed numerical \(\delta\) | Recomputed numerical noise ratio | Printed rounding |
|---:|---:|---:|---|
| 0.1 | \(1.47474588647635\cdot10^{-9}\) | 0.621081125433088 | Correct |
| 1 | \(1.39554160264983\cdot10^{-8}\) | 0.740051091950146 | Correct |
| 10 | \(6.45982205953775\cdot10^{-8}\) | 0.852152604959072 | Correct |

All six reported values are correct to the displayed precision.

Line 105 labels the table numerical. The caption should also specify the maximum-sensitivity statistic and the scope of the minimum.

**Replacement for lines 78 to 81**

> Numerical calculations for the Gaussian statistic with sensitivity \(2L\) and target \(\delta=10^{-5}\). The second column evaluates its exact Gaussian privacy profile at the printed noise. The final column gives the numerically determined least sufficient standard deviation for this statistic divided by the printed standard deviation.

### 4.9. Prior art

**Lines 107 to 121.**

The classification as partly known agrees with report lines 2689 to 2701.

The relevant precedents are accurately identified.

* [Differentially Private Reward Estimation with Preference Feedback](https://arxiv.org/html/2310.19733v1), Theorem 5.2 and Appendix D.2, already treats private labels and Gaussian objective perturbation. Its proof explicitly exploits the label-independent Hessian and the fixed gradient difference from a label change.
* [Improving the Privacy and Practicality of Objective Perturbation](https://arxiv.org/html/2401.00583v1), Section 3, gives general-record privacy comparisons with Gaussian distributions.
* [Differential Privacy of Gradient Descent on Perturbed Objectives](https://arxiv.org/html/2610.02716v1), Theorem 4.1 and Corollary 4.4, studies finite gradient descent and invertibility properties of the perturbation map.
* [Quadratic Objective Perturbation](https://arxiv.org/html/2605.05905v2), Theorem 3.1 and Section 5, treats random quadratic perturbation and compares it with linear objective perturbation.

The original wording does not claim priority for the underlying objective-perturbation method. That restraint is appropriate.

The source paper's use of the fixed label-gradient difference is sufficiently close that it deserves explicit acknowledgment.

**Replacement for lines 109 to 121**

> This result is partly known. Theorem 5.2 and Appendix D.2 of arXiv 2310.19733v1 already analyse Gaussian objective perturbation for private preference labels. Their proof uses the label-independent Hessian and the fixed gradient difference produced by a label change. Related general-record analyses appear in arXiv 2401.00583v1, Section 3, arXiv 2610.02716v1, Theorem 4.1 and Corollary 4.4, and arXiv 2605.05905v2, Theorem 3.1 and Section 5. We did not find in these sources the exact annotator-level sign-vector sensitivity together with the two-way postprocessing equivalence for the unconstrained private-label estimator.

## 5. Numerical and publication-status inventory

This inventory distinguishes mathematical constants, numerical calculations and conditions taken from published sources.

| File and lines | Quantity | Status |
|---|---|---|
| L1, 9 | Version dates | Verified against arXiv submission history. |
| L1, 17 | Equations (11) and (13) | Verified against v1 and v2. |
| L1, 21 to 23 | Printed numerator and denominator | Exact Lean definition and eigenvalue identity. |
| L1, 29 to 32 | Four comparisons, labels 2 and 3, \(B=\log(3)/2\), ratio 2, \(\varepsilon=1/2\) | Lean theorems. |
| L1, 34 to 40 | Multiplier 4, \(2m\), \(1-1/m^2\) | Lean theorems with the quantifier qualifications above. |
| L1, 41 to 45 | Diameter one | Lean theorem for every prompt. |
| L1, 49 to 52 | Two arms, \(R=1,\beta_0=1/2,\eta=1/1000,N_0=400\), minimum count two | Formalized and verified. |
| L1, 64 | First example's v1 \(\delta>1\) | **Unlabelled external calculation in the audited module.** Independently verified numerically and in scratch Lean. |
| L1, 65 | First example's v2 directional verdict | Report calculation. The publication wording should mark it numerical. |
| L1, 68 and 91 | Corollary condition \(\beta_0>1\) | Verified published hypothesis. |
| L1, 99 to 107 | MLE and curvature factors | Curvature is correct. The MLE explanation requires the argument \(2c\widehat\theta\). |
| L1, 113 | Logarithm inequality with \(x=1/m\) | Valid for the sharpness construction with \(m\geq2\). |
| L1, 127 | \(0.6567\ldots\) | Correct numerical value. Already identified as numerical. |
| L2, 14 to 41 | Response probability, mixture weights, unit variance and optimal shift | Exact definitions and Lean theorems. |
| L2, 53 to 59 | One-label formula, cutoff, strict ordering | Lean theorems with the specified boundary conditions. |
| L2, 74 to 76 | Chain size and peak spacing | Exact for the actual changed-label count and positive patient shift. |
| L2, 94 to 103 | Prior-art theorem numbers and \(k\mu,\mu_X+\mu_L,k\varepsilon\) | Verified with the group-level qualifications above. |
| L3, 18 to 31 | Binary and signed encodings, factors 2 and \(1/2\) | Exact Lean identities. |
| L3, 39 to 53 | \(D_I/\sigma\), \(\beta/2\), zero-GDP constant release | Lean theorems for the stated domains. |
| L3, 55 to 76 | Theorem 5.2 noise, \(2L\), \(\delta/2\), smaller sufficient noise | Verified published formula and Lean inequalities. |
| L3, 78 to 85 | Target \(10^{-5}\), three epsilon inputs and six calculated values | Correct numerical values. Already labelled numerical. |
| L3, 95 to 96 | Ridge stability inequality | Lean theorem. |
| L3, 111 to 118 | Prior-art theorem and section numbers | Verified against the cited HTML papers. |

The additional scratch proofs establish the evaluation-only diameter counterexample, existence of a constrained mechanism exhibiting both L1 conclusions, all three concrete L2 maxima, the zero-label equality, a nonzero exact ridge instance, and the two bandit budget inequalities. Each named scratch theorem checked by `#print axioms` also uses only the three standard axioms.