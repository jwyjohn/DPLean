# codex review (audit of rounds 11 and 12, part g8: theorems J2, K1, K2 of round 12), 29 December 2026

> Note for this repository: this is the original text of the review. The reviewer's own check files (the paths that start with `work/`), the files in `scratch/` and other working files are not in this repository. After the review, an independent instance of another model (Claude Opus 5.6) checked each finding again, and the text of the Lean files and of the documents was corrected; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files and documents at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. This audit had eight parts. The sixth part (theorems I1, I2, I3 of round 12) did not finish, so it has no report.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Severity | Finding |
|---|---|---|---|
| J2, Theorems A to C | OK | | The universal privacy curve is exact. The extremal judges and distributions are genuine. |
| J2, fixed distribution and tradeoff | OK | | The quantifiers, directions and attainable event probabilities agree with the claims. |
| J2, Theorem D | OK | | The softmax bound is exact for a fixed finite distribution and unrestricted bounded scores. |
| J2, public description | PROBLEM | moderate | Several sentences omit the distinction between a universal guarantee and a guarantee for one fixed distribution. |
| J2, numerical examples | PROBLEM | moderate | The rounded values are consistent with the calculations. Some rounded budgets fail the stated privacy target when used literally. The composition example needs a more precise model. |
| J2, earlier work | PROBLEM | moderate | Earlier results give the two event bounds in Theorem A for finite alphabets. The literature discussion misses them. |
| K1, stopping law and one bit | OK | | The bound holds for conditional stopping probabilities. The subset of checks can depend on the test. |
| K1, exact profiles and converse | OK | | Both maxima are attained. The two directions and the adjacency relation are correct. |
| K1, application to training | PROBLEM | moderate | The document introduces publication of a model without stating the additional condition needed for that release. |
| K1, numerical examples | OK | | The Gaussian calibration table, the sum example and the mixed direction example reproduce. |
| K1, interpretation of noise size | PROBLEM | minor | The Laplace comparison needs its precise calibration and a definition of the combined standard deviation. |
| K2, finite bounds | OK | | The Gaussian parameters, logarithmic bound and scaled constants are correct. |
| K2, unbounded number of checks | OK | | There is genuine separation, even with one direction. The construction uses unrestricted real query values. |
| K2, printed Theorem 1 | OK | | The inequality as printed fails for the specified parameters and reading. The one direction result survives. |
| K2, binary queries | PROBLEM | serious | I found a counterexample with binary queries and public threshold 3. I certified it using rational bounds. The stated open question has a negative answer under this reading. |
| K2, proof explanation | PROBLEM | moderate | The document moves the threshold incorrectly in one of the two monotone cases. |
| K2, previous results | PROBLEM | moderate | The cited Rényi result uses a moment of a conditional expectation. Its connection to the explicit finite bound is stronger than the discussion says. |
| K2, numerical examples | PROBLEM | moderate | The reported approximations reproduce. The experimental budget is rounded. The noise calibration needs its formula and scale allocation. |
| Section 7, file references | OK | | All 45 listed theorem names exist. All three file lengths agree. |
| Sections 0 and 7, review statements | PROBLEM | minor | Some claims about earlier reviews and their completeness cannot be established from the supplied material. |

## 1. Files and audit method

I use these references below.

| Reference | File |
|---|---|
| H | `DPLean/Selection/HiddenCandidates.lean` |
| K | `DPLean/Selection/StoppingTimeOnly.lean` |
| G | `DPLean/Selection/GaussianAboveThreshold.lean` |
| D | `docs/训练程序的细节、评委与版本、提前停止与三个公开问题.md` |

I read the supplied statements and the relevant definitions. I used the compilation and axiom facts in the question.

I searched the literature again on 2026-12-29. I used HTML sources. I did not consult earlier project reviews.

I wrote and ran five independent Python programs under `work/`. They use the Python standard library. The binary counterexample has a separate rational arithmetic certificate.

I found no false main Lean statement in these three files. Several publication claims need qualification. The binary result requires a substantive change to the list of open questions.

## 2. J2

### 2.1. Mechanism and privacy definition

**H 101–128, 138–152, 282–325.**

`selectLaw` uses the product of the candidate law and the independent judge randomness. The reported value is the candidate at the selected index.

The observer sees exactly one text.

The judge can inspect the entire tuple. The judge can use private data through the selection rule. The underlying candidate distribution stays fixed.

`ValidFor` allows the two judges to have different auxiliary probability spaces and different probability laws. This is a genuine generalization of a common random seed.

`ValidForAll` quantifies over all base probability measures and measurable spaces in its specified universe. It does not restrict the candidate laws to language models.

The direction of `Indist` is easy to misread.

`DPLean/Core/Indist.lean` 104–107 defines `Indist c P Q` by bounding `Q(S)` using `c(P(S))`. `DPLean/Core/Curve.lean` 102–111 defines the approximate privacy curve.

Consequently, the reversed argument order at H 307 is correct. The same applies at H 846–847.

`dp_selectLaw` uses the ordinary library definition of privacy at `DPLean/Core/Indist.lean` 170–177. Its proof can ignore the adjacency hypothesis because the bound holds for arbitrary judges.

This does not hide a vacuity. Arbitrary pairs of judges include every pair arising from a specified adjacency relation.

The exactness theorem concerns the entire class. It does not claim exactness for every choice of adjacency relation.

### 2.2. Event bounds, universal maximum and converse

**H 162–181, 222–266, 346–449, 455–543. D 390–399.**

For \(s=\pi(S)\), the event bounds are

\[
s^n\le P(S)\le 1-(1-s)^n.
\]

The lower bound follows from every candidate belonging to \(S\). The upper bound follows from at least one candidate belonging to \(S\).

The extreme selectors at H 351–405 attain both bounds. The selectors are measurable for every measurable event. They need no auxiliary randomness.

Theorem A mentions every \(n\). When \(n=0\), a selector into `Fin 0` cannot exist on the probability space in question. That instance is vacuous. All substantive applications have \(n\ge1\).

For a fixed event, the worst directional excess is

\[
f(s)=1-(1-s)^n-e^\varepsilon s^n.
\]

For \(n\ge2\), its maximum occurs at

\[
s_*=\frac{1}{1+e^{\varepsilon/(n-1)}}.
\]

Substitution gives

\[
\delta_n(\varepsilon)
=1-\left(1+e^{-\varepsilon/(n-1)}\right)^{-(n-1)}.
\]

The Boolean distribution in `exists_twoTexts_eq` has both masses strictly positive. Its probability parameter can depend on \(\varepsilon\).

The following sets and equivalences have the intended quantifiers.

| Statement | Lines | Audit |
|---|---|---|
| `validFor_iff` | H 417–432 | All measurable events, one fixed probability measure, all pairs of measurable judges, \(n\ge1\). |
| `isLeast_validFor_finite` | H 436–449 | All valid extended nonnegative values of \(\delta\). The proof requires measurable singletons. |
| `isLeast_hiddenDelta` | H 481–490 | All base probability measures and all judges. The attaining distribution has two texts. |
| `isLeast_two` | H 494–496 | The same universal class with two candidates. |
| `indist_withIndex_iff` | H 528–543 | Two distinct constant indices, with the index and the text observed. Exactly \(\delta\ge1\) works. |
| `one_le_tradeoff` and `tradeoff_pickIn` | H 323–336, 406–413 | The complement and the two probability directions are correct. |

The maximum over finite events includes the empty event. Its excess is zero. Conversion to `ENNReal` does not lose the maximum.

The same observation handles negative values of individual event excesses in `validFor_iff`.

The tradeoff inequality is

\[
P_2(S)^{1/n}+(1-P_1(S))^{1/n}\ge1.
\]

The two extreme selectors attain equality for each chosen event.

The total variation bound at H 498–520 follows from the case \(\varepsilon=0\). It is attained on a two point space.

The universal absence of pure DP at H 521–524 is correct.

### 2.3. Universal pure privacy and fixed distributions

**Problem, moderate. H 34–46, 65–66. D 28, 392, 419, 472.**

The formal theorem `not_validForAll_pure` has the quantifiers

\[
\forall\varepsilon,\quad
\neg\bigl(\forall\pi,\ \forall J_1,J_2,\ 
                 (\varepsilon,0)\text{ holds}\bigr).
\]

This distinction matters even in the document's own example.

For a fixed uniform law on two texts and \(n=2\), every event probability for either singleton lies between \(1/4\) and \(3/4\).

Every pair of judges therefore satisfies pure \(\ln 3\)-DP. The extreme pair attains this value.

More generally, a fixed probability distribution on a finite alphabet has a positive minimum mass on its support. The event bounds give a finite pure guarantee for all judges on that distribution.

D 472 can be read as excluding these guarantees.

**Replacement for D 28 and 472**

> For \(n\ge2\), no finite pure privacy parameter works uniformly over all public distributions and all judges. A fixed finite distribution can admit a finite pure privacy parameter for all judges.

**Replacement for the heading at D 377**

> J2. For \(n\ge2\), the least \(\delta\) valid for all public candidate distributions and all judges is \(1-(1+e^{-\varepsilon/(n-1)})^{-(n-1)}\).

**Replacement for H 31 and 176**

> For every \(n\ge1\), every measurable selection rule and every measurable event \(S\), the probability of selecting a text in \(S\) lies between \(s^n\) and \(1-(1-s)^n\).

**Replacement for H 313–315**

> For every adjacency relation, the released text satisfies the stated event inequality for every real \(\varepsilon\). For \(\varepsilon\ge0\), this gives the usual approximate DP guarantee.

The last qualification distinguishes the mathematical extension to negative \(\varepsilon\) from the conventional definition of DP.

### 2.4. Softmax selection

**H 47–52, 549–565, 659–713, 746–773, 783–861. D 406–409.**

`softLaw` correctly counts candidate occurrences. Repeated copies of the same text contribute separately to its selection probability.

For a fixed tuple with \(j\) candidates in \(S\), the smallest and largest conditional probabilities are

\[
\frac{j}{j+(n-j)e^a},
\qquad
\frac{j}{j+(n-j)e^{-a}}.
\]

The binomial average at H 558–559 has the correct coefficients and powers.

`softLaw_sub_eq` proves equality for complementary extreme scores. The identity itself has weaker hypotheses than a probability statement. This is harmless. The main bound and the exact minimum impose the probability and score assumptions.

`isLeast_softLaw` quantifies over real \(\delta\), all pairs of score functions with values in \([0,a]\), and all events of the given finite alphabet.

It fixes \(p,n,a,\varepsilon\).

The set is nonempty. The empty event forces \(\delta\ge0\). The extreme scores used in the proof belong to the allowed class because \(a\ge0\).

`softNoise` constructs a random index for each possible candidate tuple. This auxiliary law is independent of the actual sampled tuple. Reading its corresponding coordinate produces the required softmax probabilities.

`selectLaw_softRule` proves the relationship between the finite mass formula and the measurable selection model. `indist_softRule` gives the correct inequality.

**Problem, minor. H 659.**

The number \(j\) determines the two bounds. The actual conditional probability also depends on the individual scores.

**Replacement for H 659**

> For a fixed candidate tuple, the number of candidates in \(S\) determines the following upper and lower bounds on its softmax selection probability.

**Problem, moderate. D 408.**

The sentence about two arbitrary score functions can be read as asserting exactness for each given pair.

Identical score functions already give a counterexample to that interpretation. For \(\varepsilon\ge0\), their least \(\delta\) is zero.

**Replacement for D 408**

> For fixed \(p,n,a,\varepsilon\), the least \(\delta\) valid simultaneously for every pair of score functions in \([0,a]\) is the maximum of \(U(p(S))-e^\varepsilon L(p(S))\) over all events \(S\).

**Replacement for H 11–12 and D 406**

> This selection law is obtained by adding independent Gumbel noise of scale one to each normalized candidate score and returning a candidate with maximum perturbed score.

The independence and the scale matter. The Lean file establishes the softmax law directly. It does not formalize the Gumbel representation.

### 2.5. Index and rejected drafts

**Problem, minor. H 72–73. D 395, 411, 472.**

`indist_withIndex_iff` establishes a precise example of complete distinguishability. It makes no universal claim that every release of an index has this effect.

The advice about rejected draft counts also lacks a model.

In the stated fixed \(n\) procedure, selecting one candidate leaves exactly \(n-1\) unselected candidates. That count is public. It costs no additional privacy.

A variable number of attempts is a different mechanism.

**Replacement for H 72–73 and D 411**

> Releasing the selected index can allow perfect distinction between two judges. A data dependent number of generation attempts requires a separate privacy analysis. In the fixed \(n\) model, the number of unselected candidates is always \(n-1\).

### 2.6. Numerical results

**H 70–71. D 399–409, 418.**

I evaluated the privacy curve directly. I also computed its inverse numerically.

| \(n\) | \(\delta_n(0)\) | \(\delta_n(1)\) | \(\delta_n(5)\) | \(\varepsilon\) for \(\delta=10^{-5}\) |
|---|---:|---:|---:|---:|
| 2 | 0.5 | 0.2689414214 | 0.0066928509 | 11.512915465 |
| 4 | 0.875 | 0.8022826363 | 0.4048988969 | 37.834593261 |

The entries at D 403–404 are correctly rounded.

The example at D 399 gives \(3/4\), \(1/4\) and a difference of \(1/2\). All are correct.

For the softmax example at D 409, I enumerated the four equally probable candidate tuples.

With \(a=4\) and \(s=1/2\),

\[
U=0.7410068950,\qquad L=0.2589931050.
\]

At \(\varepsilon=0.2\),

\[
U-e^{0.2}L=0.4246720023.
\]

The reported 0.425 is correct. The conditional pure bound \(2d=0.2\) is also correct under the stated score sensitivity assumption.

**Problem, moderate. H 70. D 403–404.**

The rounded privacy parameters are slightly too small for literal use.

| Literal budget | Actual universal \(\delta\) |
|---|---:|
| \(n=2,\ \varepsilon=11.51\) | \(1.00291969\,10^{-5}\) |
| \(n=4,\ \varepsilon=37.83\) | \(1.00153225\,10^{-5}\) |

D 399 identifies the table as approximate. H 70 uses equality signs.

**Replacement for H 70 and the explanation at D 399**

> Numerical calculation gives minimum budgets of approximately 11.51292 for \(n=2\) and 37.83460 for \(n=4\), at \(\delta=10^{-5}\). The displayed approximations describe the calibration accuracy.

### 2.7. Twenty releases

**Problem, moderate. H 71. D 418, 956.**

I obtained

\[
\varepsilon=51.309316892
\]

for the independent extremal experiment at \(\delta=10^{-5}\).

At \(\varepsilon=51\), the calculated value is

\[
\delta=1.17339924\,10^{-5}.
\]

The original approximation is reasonable as an indication of magnitude.

The model needs further specification.

A probability law on ordinary finite text strings lives on a countable alphabet. Such a law must give positive mass to at least one string.

On general measurable spaces, zero singleton mass also need not imply atomlessness.

For a reproducible calculation, take independent uniform draws on \([0,1]\). One judge selects the larger of the two draws. The other selects the smaller.

Their output densities are \(2x\) and \(2(1-x)\). Their one release likelihood ratio is \(x/(1-x)\).

Under the first law, the moment generating function of the privacy loss is

\[
M(z)=(1+z)\frac{\pi z}{\sin(\pi z)}.
\]

I numerically inverted the transform of the twenty release excess using \(M(z)^{20}\). Two integration step sizes gave the same displayed result.

This pair attains the universal single release tradeoff at every level. The calculation also supplies a concrete independent composition example.

The Lean file contains no composition theorem.

**Replacement for H 71 and D 418**

> In a continuous idealization, draw two independent uniform values on \([0,1]\) for each release. Compare the judge that selects the larger value with the judge that selects the smaller value. For 20 independent releases, numerical integration gives a minimum budget of approximately 51.30932 at \(\delta=10^{-5}\). This composition calculation is outside Lean.

### 2.8. Prior work and novelty

**H 75–87. D 413, 934, 956.**

I checked the following claims.

* [arXiv 2302.04658v3, Lemma 29, equations 84–88](https://arxiv.org/html/2302.04658) gives the density ratio upper bound \(n\). Its proof gives the event inequality \(P(S)\le n\pi(S)\). The candidate draws are independent. The selection rule may depend on the entire sample. The citation is correct.
* [arXiv 2505.03156v1, Definition 2, equation 3](https://arxiv.org/html/2505.03156v1) gives independent draws followed by softmax selection and release of the selected value. The temperature is positive. This agrees with the normalized scores in J2.
* [arXiv 2608.26324v1, Algorithm 1, Theorem 3.1 and Appendix B](https://arxiv.org/html/2608.26324v1) gives the Gumbel mechanism and the pure guarantee with scale \(2\Delta_r/\varepsilon\). Its proof conditions on the candidates. The sensitivity concerns reward changes under a change of one individual's data. The citation is correct.

I found closer precedents for Theorem A.

[arXiv 2410.18234v2, Theorem 2, equation 5 and Example 1](https://arxiv.org/html/2410.18234) gives the two candidate selection condition

\[
q(S)\ge p(S)^2
\]

for every subset. Taking complements gives the upper bound. Example 1 contains the interval \([0.25,0.75]\) for the uniform two symbol law.

[arXiv 2502.18779v1, Section 3, equation 8, and Section 4](https://arxiv.org/html/2502.18779v1) gives the finite alphabet condition for arbitrary numbers of draft tokens. At acceptance probability one, its subset formula requires

\[
q(S)\ge P_{\rm draft}(S^n).
\]

For independent draws, the right hand side is \(p(S)^n\). Taking complements gives the other endpoint of Theorem A.

The formula also treats general joint draft distributions.

The capacity and containment interpretation has a longer history. [arXiv 2512.04539v4, Lemma 4.1, equation 4.2](https://arxiv.org/html/2512.04539) presents the corresponding unrestricted event extrema for selections from random intervals.

These are relevant precedents. The universal privacy curve follows easily by combining the two endpoints and maximizing over \(s\).

I did not find an earlier source explicitly stating the full J2 universal privacy curve or the exact bounded softmax privacy curve.

The description of `BestOfKPatient.lean` is accurate. Its individual run law changes with the private input.

**Replacement for H 77–85 and D 413, 934**

> The event bounds in Theorem A are partly known. For finite alphabets they follow from arXiv 2410.18234v2, Theorem 2, for two draws, and arXiv 2502.18779v1, equation 8, for general \(n\). The weaker one sided bound appears in arXiv 2302.04658v3, Lemma 29. The universal privacy curve follows easily by maximizing the event excess. We did not find an earlier explicit statement of this curve or of the exact bounded softmax privacy curve.

**Replacement for the dependent candidate part of D 956**

> For dependent candidates with a known public joint distribution, the event bounds use the probabilities that all candidates belong to the event and that at least one belongs to it. The exact privacy consequences for particular generation procedures, including beam search, remain to be worked out here.

The elementary joint distribution statement follows directly from the two extreme selection rules.

## 3. K1

### 3.1. Stopping law and conditional probabilities

**K 9–20, 99–106, 130–153, 238–260. D 485–498, 512–531.**

The stopping law is

\[
P(\tau=t)=p_t\prod_{i<t}(1-p_i),
\qquad
P(\tau=\mathrm{never})=\prod_i(1-p_i).
\]

These formulas require the \(p_t\) to be conditional stopping probabilities given survival to check \(t\).

The normalization identity is algebraic. `sum_stopLaw` alone does not require valid probabilities. `stopLaw_test_le` supplies the necessary inequalities

\[
0\le p_t\le q_t\le1.
\]

It also requires a nonnegative factor \(g\) and a test taking values in \([0,1]\).

`stopProb_sub_le_oneBitGain` specializes the result to events.

`oneBitGain` maximizes over all subsets of the checks, including the empty subset. The empty products are one. The separate maximum with zero is necessary.

The result holds for zero checks. Both laws then always output `none`.

The one bit claim requires care. The theorem compares with the event of never stopping in a run that retains a suitable subset of the checks.

It does not assert that observing whether the original run ever stops is always an optimal test.

K 64–66 and D 568 correctly acknowledge this limitation.

I checked the example at K 66. Take two checks. Change only the first conditional stopping probability from \(\Phi(-1)\) to \(1/2\). Let both second probabilities equal \(1/2\).

At \(\varepsilon=0\), the gain of surviving the first check is \(0.3413447461\). The gain of never stopping is \(0.1706723730\).

**Problem, minor. K 17–19.**

The opening description omits the word “conditional.” The formal definition and D 526 give the precise meaning.

**Replacement for K 17–18**

> Let \(p_t\le q_t\) be the probabilities of stopping at check \(t\), conditional on reaching that check in the respective runs.

**Replacement for D 531**

> For every test, some subset of the checks gives a comparison in which the event of never stopping has at least the same positive excess. This subset can depend on the test and on the pair of runs.

### 3.2. The Gaussian model

**K 594–695. D 512–524, 570.**

`scoreLaw` is a product of Gaussian laws with means \(v_t\) and variance \(\sigma^2\).

`stopTime` reports the first check satisfying \(c_t\le x_t\), or `none`.

The two `iff` statements at K 600–605 characterize the correct events. They use the strict inequality at all earlier checks. Ties count as positive.

`scoreLaw_stopTime` at K 659–660 connects this mechanism to the abstract stopping law. Its conditional stopping probabilities are

\[
1-\Phi((c_t-v_t)/\sigma).
\]

`ScoreAdj` at K 682 is directed:

\[
u_t\le v_t\le u_t+\Delta
\]

at every check.

The theorem obtains the other privacy direction by exchanging the output laws while retaining this ordered pair.

This models the addition of a validation patient when all score changes have the same sign. It does not automatically cover replacement of one patient by another.

The fixed scores and thresholds carry substantial content. A rule that changes a later score using an earlier hidden noisy score lies outside the model.

The following conditions are sufficient for conditioning on training randomness.

* The training randomness has the same distribution on both validation datasets.
* It is independent of the validation noise.
* For each fixed training outcome, the resulting score sequences satisfy the stated adjacency condition.

The file does not formalize this conditioning argument.

### 3.3. Publication of a trained model

**Problem, moderate. D 487, 496, 519, 524, 570.**

The hospital story says that the hospital releases the model at the stopping time.

The formal output is an element of `Option (Fin T)`.

A model release can inherit this validation privacy guarantee when the training trajectory is independent of the validation patients and validation noise. Conditional on the trajectory, choosing a checkpoint is postprocessing of the stopping time.

The story omits that qualification. It also assumes that the released model reveals its training round. That need not hold.

**Replacement for D 487**

> The hospital releases the stopping round. It may also release the checkpoint selected by that round when the training trajectory is independent of the validation patients and of the validation noise.

**Replacement for D 524**

> The thresholds are identical in the two runs. Each threshold may depend on the check number, public information and survival to that check. The checkpoint trajectory is fixed independently of the validation patients and validation noise. Training patients require a separate privacy guarantee.

**Replacement for D 570**

> Lean treats the scores and thresholds as fixed real numbers. Independent training randomness can be handled by conditioning on its value, provided the score adjacency condition holds for every such value. This conditioning argument is outside the file.

### 3.4. Equal thresholds and the exact profiles

**K 291–381, 410–445, 491–528, 538–589, 685–785. D 533–544.**

The analytic inequality is

\[
\phi(a)\bigl(a\Phi(a)+\phi(a)\bigr)<\Phi(a)^2.
\]

This is the positive conditional variance inequality described in the docstring.

`prod_Phi_shift_le` requires a nonempty subset \(J\), \( |J|\le T\), and \(s\ge0\). It produces a common normalized threshold \(b\) satisfying

\[
\prod_{t\in J}\Phi(a_t)=\Phi(b)^T
\]

and

\[
\prod_{t\in J}\Phi(a_t+s)\le\Phi(b+s)^T.
\]

The directions are correct.

The result concerns normalized thresholds. It need not assert equality of the raw thresholds for a prescribed nonconstant score sequence.

The definitions of `lateProfile` and `earlyProfile` are suprema over all real thresholds. The boundedness and attainment lemmas supply the required mathematical content.

The exact profiles are

\[
L_T(s,\varepsilon)
=\max_a\{\Phi(a+s)^T-e^\varepsilon\Phi(a)^T\},
\]

\[
E_T(s,\varepsilon)
=\max_a\{1-\Phi(a)^T-e^\varepsilon(1-\Phi(a+s)^T)\}.
\]

The sets in the exactness statements are correct.

| Statement | Lines | Set and direction |
|---|---|---|
| `isGreatest_late` | K 747–755 | All common threshold vectors, all ordered adjacent score vectors and all stopping time events. Smaller scores appear first. |
| `isGreatest_early` | K 759–767 | The same class. Larger scores appear first. |
| `stopTime_dp_iff` | K 771–785 | Both inequalities for every event and every admissible triple of vectors. |

The hypotheses \(T\ge1\), \(\sigma>0\), \(\Delta>0\) and \(\varepsilon\ge0\) are present.

The witnesses use constant scores \(0\) and \(\Delta\), with threshold \(\Delta+\sigma a\).

The maximizing \(a\) can differ between the two directions. Each direction has its own attainment statement.

The event class includes every event because the output space is finite.

The real value of \(\delta\) in the converse causes no issue. The empty event excludes negative values.

There is no hidden restriction to thresholds selected independently in advance of the proof of attainment.

**Problem, minor. K 21, 73–75. D 506, 544.**

The equal threshold wording and the maximum comparison can be read as a property of each fixed training run.

**Replacement for K 21**

> The product inequality shows that one common normalized threshold suffices to attain the worst value over the allowed score and threshold sequences.

**Replacement for D 506 and 544**

> Over the stated class of score and threshold sequences, the worst privacy excess equals that of an optimally placed threshold test on the maximum of \(T\) independent standard normal variables and its shift by \(\Delta/\sigma\).

### 3.5. Numerical calibration

**K 55–62. D 546–554.**

I solved the stationary equations for both profiles. I then solved for the noise level at which the larger profile equals \(10^{-5}\).

For full publication of the Gaussian score vector, the worst Gaussian parameter is \(\sqrt T\,\Delta/\sigma\).

| \(T\) | Full Gaussian vector, \(\sigma/\Delta\) | Stopping time only, \(\sigma/\Delta\) |
|---:|---:|---:|
| 1 | 3.730631635 | 3.730631635 |
| 2 | 5.275909854 | 5.024616743 |
| 20 | 16.683891869 | 11.302448111 |
| 100 | 37.306316348 | 16.600770627 |

The table at D 550–552 is correctly rounded.

The comparison at K 57, 60 and D 554 also reproduces.

The values 3.7, 5.0, 11.3 and 16.6 are descriptions of approximate minima. At those literal values, the stopping time excesses are respectively

\[
1.14561\,10^{-5},\quad
1.08081\,10^{-5},\quad
1.00287\,10^{-5},\quad
1.00056\,10^{-5}.
\]

D 546 already labels its table numerical.

**Problem, minor. D 544.**

The statement that composition means adding up the costs can be misread as ordinary addition of \(\varepsilon\) values. That calculation would not give the displayed Gaussian numbers.

**Replacement for D 544**

> Publishing all \(T\) independent Gaussian scores gives the Gaussian parameter \(\sqrt T\,\Delta/\sigma\). Publishing only the stopping time is postprocessing of this vector. The table uses the exact Gaussian privacy profile for the full vector.

### 3.6. Laplace comparison

**K 59–62. D 30, 508, 554, 561, 633, 656.**

The claimed comparison uses a valid known Laplace calibration.

[Understanding the Sparse Vector Technique for Differential Privacy, Section 4.3, Theorem 4.9](https://arxiv.org/html/1603.01699) gives the monotonic query improvement. Its proof treats the two directions separately.

[Unbounded Differentially Private Quantile and Maximum Estimation, Algorithm 1 and Lemma 3.1](https://arxiv.org/html/2305.01177) states the one positive answer version directly.

For one direction, allocate \(1/2\) of the pure privacy budget to each noise source. The threshold and query Laplace scales are both \(2\Delta\).

The standard deviation of their difference is

\[
\sqrt{2(2\Delta)^2+2(2\Delta)^2}=4\Delta.
\]

For one check, a Laplace scale of \(\Delta\) gives standard deviation \(\sqrt2\Delta\).

The Gaussian stopping time calibration is already above \(4\Delta\) at two checks. The worst privacy profile is nondecreasing with the number of checks. An observer can recover the stopping time of an initial segment by mapping later stops to `none`.

The comparison for every positive \(T\) follows.

The quantity \(4\Delta\) is the standard deviation of the noise in a single threshold comparison. The shared threshold creates dependence between comparisons.

The calculation does not establish a general utility ordering of the procedures.

**Replacement for K 59–62 and D 554**

> For monotone queries and \(\varepsilon=1\), independent Laplace noises of scale \(2\Delta\) on the threshold and each query give a pure DP guarantee for every \(T\). The standard deviation of the noise difference in one comparison is \(4\Delta\). At \(T=1\), a single Laplace noise of scale \(\Delta\) suffices. Numerical calibration at \((1,10^{-5})\) gives Gaussian standard deviations of approximately \(3.73063\Delta\) and \(5.02462\Delta\) for one and two checks.

**Replacement for D 30, 508 and 656**

> At the numerical privacy target in Section 3.2, the stated Laplace calibration has a smaller standard deviation per comparison than the Gaussian calibrations considered here.

**Replacement for the last sentence of D 561**

> The Laplace comparison here concerns the standard deviation of the noise in one threshold comparison at the specified privacy target.

### 3.7. Reusing the hidden scores and mixed directions

**K 31, 39–43, 804–809. D 558–559.**

`sum_rule_gap` is an exact identity for the event that the sum is below the specified threshold.

It constructs constant score sequences \(0\) and \(\Delta\). It does not claim exactness over every stopping rule that reuses hidden scores.

At \(T=3,\ s=1,\ \varepsilon=0\), the sum example gives

\[
2\Phi(\sqrt3/2)-1=0.6135237692.
\]

The K1 formula gives

\[
0.5010665822.
\]

Both reported approximations are correct.

I also independently reproduced the mixed direction example.

Use \(\sigma=\Delta=1\). Number the checks from one to three. Set

\[
c=(0.735,0.249,0.249),
\]

\[
v=(-0.5,0.5,0.5),\qquad
v'=(0.5,-0.5,-0.5).
\]

Take the event that the first stop occurs at check two or three.

The excess at \(\varepsilon=0\) is \(0.5097256304\). It exceeds the same direction maximum of \(0.5010665822\).

This is a reproducible numerical counterexample. It is outside `ScoreAdj`.

**Replacement for K 42–43 and D 559**

> Numerical example with \(T=3,\ \sigma=\Delta=1,\ \varepsilon=0\). The thresholds are \((0.735,0.249,0.249)\). The score vectors are \((-0.5,0.5,0.5)\) and \((0.5,-0.5,-0.5)\). The event of stopping at check two or three has excess 0.50972563. The same direction formula gives 0.50106658.

### 3.8. Prior work

**K 85–89. D 563, 936.**

The qualification about an incomplete search is appropriate.

I checked these nearby sources.

* [arXiv 2302.11044v2](https://arxiv.org/html/2302.11044) develops target charging and discusses threshold tests.
* [arXiv 2612.17559v1, Appendix B.3](https://arxiv.org/html/2612.17559) studies Gaussian conditional release. It assumes a lower bound on the score and releases the noisy value after a positive test.
* [arXiv 2402.06137v2, Theorems 6, 7 and 10](https://arxiv.org/html/2402.06137v2) studies Gaussian threshold noise and query noise. It includes Rényi and output dependent guarantees.
* [arXiv 2508.06377v1, Algorithm 1 and Theorem 1](https://arxiv.org/html/2508.06377v1) studies a two boundary mechanism. Its output reveals the stopping time and which boundary was crossed. The thresholds receive noise.

I did not find the exact K1 maximum in these sources or in the additional searches.

I also did not find the exact subset comparison for arbitrary ordered conditional hazards and arbitrary \(g\ge0\).

**Replacement for the literature sentence at D 936**

> We did not find the exact finite horizon privacy profile in the sources searched. Related results include target charging, Gaussian conditional release with a lower bounded score in arXiv 2612.17559v1 Appendix B.3, noisy threshold analysis in arXiv 2402.06137v2, and the two boundary mechanism in arXiv 2508.06377v1. The search was incomplete.

## 4. K2

### 4.1. Mechanism and observers

**G 9–38, 125–174. D 589–603.**

The noise distribution uses `noisePi`. Its definition at `DPLean/OneDirection/RandomShift.lean` 106–108 is the product of centered Gaussians with coordinate variances given by the squares of the scales.

The `none` coordinate holds the threshold noise. The `some t` coordinates hold the independent query noises.

`stop` uses the first index satisfying the weak threshold inequality.

`stop_eq_some_iff` and `stop_eq_none_iff` give the intended stopping events.

`prob` measures an arbitrary subset of the finite output space. The measurability results and probability instance at G 147–165 justify its probability interpretation.

Every comparison uses the same public threshold. The threshold has already been subtracted from each query value.

The mixed adjacency condition is exactly

\[
|v_t-v'_t|\le1.
\]

The one direction condition is its union of the two coordinatewise orderings.

The definitions do not impose nonnegativity, boundedness, integrality or a particular origin for the query vectors.

The observer sees the first positive index or absence of a positive index. There is no release of a noisy score or of the threshold noise.

The model agrees with the advertised mechanism.

### 4.2. Finite Gaussian bounds

**G 178–245, 260–303, 316–385, 402–427. D 594–605, 623.**

The Gaussian profile in `DPLean/Core/GaussianProfile.lean` 26–30 is

\[
\delta_\mu(\varepsilon)=
\Phi(-\varepsilon/\mu+\mu/2)
-e^\varepsilon\Phi(-\varepsilon/\mu-\mu/2).
\]

`DPLean/Core/Curve.lean` 236–238 supplies the standard normal CDF.

The scales are positive in the main theorems. The profile conversion at `DPLean/OneDirection/ImpliedParameter.lean` 37 is applicable.

The outcome mapping uses two shifts. Let \(a\) be the threshold noise shift. Let \(c\) be the selected query noise shift.

The required inequalities at G 215–216 are

\[
v'_i\le v_i+a,\qquad v_t+a\le v'_t+c.
\]

The actual shifts are as follows.

| Direction from \(v\) to \(v'\) | \(a\) | \(c\) |
|---|---:|---:|
| Mixed signs | 1 | 2 |
| All coordinates increase | 1 | 1 |
| All coordinates decrease | 0 | 1 |

The resulting Gaussian parameters are

\[
\mu_0^2=s_T^{-2}+4s_q^{-2},
\qquad
\mu_1^2=s_T^{-2}+s_q^{-2}.
\]

The decreasing case has an even smaller shift norm.

The sum over the possible outcomes gives

\[
P(S)\le e^\varepsilon P'(S)
       +T\delta_\mu(\varepsilon)
       +\delta_{1/s_T}(\varepsilon).
\]

`prob_le_mixed` permits every real \(\varepsilon\). `prob_le_same` requires \(\varepsilon\ge0\). The document preserves this distinction.

`deltaGauss_le_exp` requires \(\mu>0\) and \(\varepsilon\ge\mu^2/2\). The explicit budget implies that requirement.

The statements `approx_mixed` and `approx_same` allow \(0<\delta\le1\). The scaled statements require \(0<\delta\le1/(T+1)\).

With \(s_T=2/\varepsilon_0\) and \(s_q=4/\varepsilon_0\), I obtained

| Relation | \(\mu^2/\varepsilon_0^2\) | Quadratic coefficient | Square root coefficient |
|---|---:|---:|---:|
| Same direction | \(5/16\) | \(5/32\) | \(\sqrt5/2\) |
| Mixed directions | \(1/2\) | \(1/4\) | \(\sqrt2\) |

The coefficients match both main Lean statements.

The step at G 386–396 uses

\[
\log((T+1)/\delta)\le2\log(1/\delta).
\]

It is valid under the scaled statements' assumptions.

**Problem, moderate. D 605.**

The Chinese explanation retains a threshold shift of one while replacing the query shift of two by one in both monotone directions.

For a decreasing query with \(v'_t=v_t-1\), this would require

\[
v_t+1\le v_t-1+1.
\]

The inequality fails. The Lean proof correctly uses \(a=0\) at G 293–301.

**Replacement for D 605**

> For mixed directions, increase the threshold noise by one and the selected query noise by two. When every query increases, increase both noises by one. When every query decreases, leave the threshold noise unchanged and increase the selected query noise by one. For the event of never stopping, only the threshold shift is needed. Sum the resulting bounds over the possible outputs.

### 4.3. The limit without a bound on the number of checks

**G 33–38, 444–478, 575–610, 656–711, 714–732. D 607–613.**

`exists_separation` has genuine quantifier strength.

For every pair of positive scales and every \(\eta>0\), it constructs a finite number of checks, a pair of score vectors and one event with

\[
P(A)\ge1-\eta,\qquad P'(A)\le\eta.
\]

The score condition is

\[
v_t-1\le v'_t\le v_t.
\]

This is one direction.

The event refers to stops in even numbered blocks, using the zero based block numbering in Lean.

The proof chooses a good range of threshold noise, avoids small neighborhoods of the integer levels, and then uses blocks with increasingly concentrated maxima.

The construction subtracts \(s_q b_n\) from each level, with \(n\Phi(-b_n)=1\) for \(n\ge2\).

The query values therefore become arbitrarily negative relative to the public threshold.

`exists_collapse` takes the separation tolerance to be \(\eta/(1+e^\varepsilon)\). Its conclusion has the correct excess.

`one_le_of_forall_checks` assumes one common pair of privacy parameters across every number of checks and every ordered adjacent pair. Its conclusion \(\delta\ge1\) is correct.

There is no contradiction among these hypotheses.

For a fixed budget, the exact worst excess is nondecreasing in the allowed horizon. The observer can recover an initial segment's stopping time from an extended run. Thus the existential statements also imply convergence of the unrestricted worst excess to one.

They provide no fixed \(\delta<1\) asymptotic rate for the minimum budget.

**Problem, minor. G 46–47, 67–69, 101. D 31, 607, 647.**

The negative result is about a uniform guarantee for the unrestricted class. An individual unbounded collection of queries need not exhibit the construction.

The lower bound concerns values relative to the public threshold.

**Replacement**

> For fixed positive noise scales, no finite \(\varepsilon\) and \(\delta<1\) work uniformly over all horizons and all one direction query pairs whose values relative to the public threshold are unrestricted below.

**Replacement for G 101 and D 647**

> The file proves that a uniform finite budget is impossible for the unrestricted class at fixed \(\delta<1\). It gives no asymptotic growth rate for the minimum budget at a fixed \(\delta\).

### 4.4. The printed theorem

**G 71–94, 402–427, 841–847. D 31, 56, 574–578, 615–627, 644, 655.**

I read [arXiv 2509.08804v1, Sections 2, 3, 4, 5 and 7](https://arxiv.org/html/2509.08804v1).

The following details establish the correspondence.

| Item | Paper | Lean |
|---|---|---|
| Version | v1, 10 September 2025 | v1 named |
| Algorithm | Algorithm 1, SVT-Gauss | `noise`, `stop`, `prob` |
| Gaussian parameter | Section 2 explicitly uses standard deviation | The squared scales are Gaussian variances |
| Threshold | One Gaussian draw with mean equal to the public threshold | One centered threshold coordinate after subtracting the public threshold |
| Query | Fresh Gaussian draw with mean \(q[i]\) | Independent centered query coordinates |
| Adjacency | Each coordinate differs by at most one | `∀ t, \|v t - v' t\| ≤ 1` |
| Positive answer | Query draw at least the threshold draw | Same inequality |
| Observer | First positive position encoded by the printed bit vector, or all zero | First positive index or `none` |
| Positive answers | One | One |
| Privacy parameter | Positive algorithm parameter | Positive `ε₀` |
| Failure parameter | \(0<\delta\le1/(N+1)\) | Same range in the scaled upper bounds |

The printed Theorem 1 states the budget condition

\[
\varepsilon_{\rm prv}\ge
\frac{5\varepsilon_0^2}{32}
+\frac{\sqrt5}{2}\varepsilon_0\sqrt{\log(1/\delta)}.
\]

G 405 and 846 reproduce the coefficients and the logarithm correctly.

The paper attributes the result to earlier work. It gives no derivation of these constants in the text I examined.

The paper's Section 3 defines adjacency using absolute coordinate differences. That condition admits mixed directions.

Section 3 also studies a binary example with threshold zero. Section 4 restricts the verification language's finite domain to a finite subset of the rationals.

This last detail deserves explicit treatment. The mathematical reading with arbitrary real query answers extends beyond the verification language. The counterexamples can also be realized with finite rational domains.

The distinction between the bit vector and the stopping position does not change the privacy comparison in Algorithm 1. The initial zeros and the first positive bit determine the stopping outcome. The remaining positions contain no additional data dependent answers.

The verification algorithm in Section 5 compares probabilities for a supplied privacy budget. It does not use Theorem 1 as a premise for establishing privacy.

The formal verdict is correct under the stated reading.

**Problem, moderate. G 73–90. D 31, 56, 576–578, 615, 644.**

The restriction to finite rational domains appears too late or too weakly in the descriptions. The opening verdict should also specify that the failing budget is the lower endpoint of the printed range.

Failure at that endpoint refutes the assertion quantified over every larger permitted budget. It does not establish failure at every larger budget.

**Replacement for the opening paper comparison in G and D**

> We examine arXiv 2509.08804v1, Algorithm 1 and Theorem 1. We interpret the Gaussian parameters as standard deviations and allow mixed coordinate changes of magnitude at most one. The observer receives the first positive position or no positive position. At the printed minimum budget, the inequality as printed fails for these parameters and this reading, with \(\delta=1/(N+1)\) and sufficiently large even \(N\). The one direction guarantee remains valid with the printed constants. The verification language uses finite rational input domains.

### 4.5. Formal mixed direction counterexample

**G 774–779, 817–818, 841–1004. D 620, 625.**

The exact quantifier order is

\[
\forall\varepsilon_0>0,\ 
\exists N_0,\ 
\forall N\ge N_0,\quad
N\text{ even}\Longrightarrow
\exists v,v',A.
\]

The main theorem includes a strict inequality at the printed budget.

The witness construction uses two blocks of equal length \(n=N/2\).

Set

\[
s=\varepsilon_0/4,\qquad
b=\Phi^{-1}(1-1/n),\qquad
m=0.45b-0.01s.
\]

The first vector has block values

\[
s_q(m-b),\quad s_q(m-b+0.03s).
\]

The second vector adds one to the first block and subtracts one from the second.

The observer's event is stopping in the second block.

These values are present explicitly at G 882–886. The proof establishes the mixed adjacency condition.

The six eventual inequalities at G 775–779 occur inside the proof. They are established there. They are not assumptions imposed on the user of the theorem.

The theorem supplies no explicit numerical \(N_0\).

The constants in the asymptotic argument are internally compatible. In particular \(3.32<3.472\), and \(2\sqrt{5(0.55)}<3.32\). The tail estimate at G 818 has the required direction.

### 4.6. Independent finite rational counterexamples

**G 87–90. D 625.**

I computed the two block probability directly.

For block lengths \(n_1,n_2\), centered query values \(x,y\), and standard normal threshold coordinate \(Z\), the probability of stopping in the second block is

\[
P(x,y)=
\int_{\mathbb R}\phi(z)
\Phi\left(\frac{s_Tz-x}{s_q}\right)^{n_1}
\left[
1-\Phi\left(\frac{s_Tz-y}{s_q}\right)^{n_2}
\right]\,dz.
\]

The second data vector uses \(x+1,y-1\).

I evaluated the integral using logarithmic survival probabilities. Independent meshes agree to the displayed digits.

| Quantity | Example 1 | Example 2 |
|---|---:|---:|
| \(\varepsilon_0\) | 8 | 1 |
| \(N\) | 800 | 1,000,000 |
| First block length | 400 | 500,000 |
| Second block length | 400 | 500,000 |
| \(x\) | −0.776 | −11.369 |
| \(y\) | −1.040 | −14.019 |
| Printed minimum budget | 33.12723234 | 4.31189549 |
| \(P(A)\) | 0.00224662831 | 0.000014111475 |
| \(P'(A)\) | \(3.62473887\,10^{-18}\) | \(1.66716208\,10^{-7}\) |
| Excess | 0.00136303803 | \(1.67749243\,10^{-6}\) |
| Excess divided by \(\delta\) | 1.09179346 | 1.67749410 |

The first example reproduces the reported \(1.09\delta\). The second independently confirms the existence of a numerical example with a million checks.

All four query values in each pair are rational. A public threshold of zero suffices for these particular examples.

The cases are far from the paper's experimental setting. The first has a very large privacy budget. The second has a large horizon and substantially negative centered queries.

The numerical witnesses differ from the asymptotic proof's particular parameter formula. For example, substituting \(N=800,\varepsilon_0=8\) into that formula gives a negative excess for the second block event.

**Replacement for G 87–89 and D 625**

> Numerical example outside Lean. At \(\varepsilon_0=8\), take two blocks of 400 checks with centered query values \(-0.776\) and \(-1.040\). Increase the first value by one and decrease the second by one on the neighboring input. At the printed budget of approximately 33.12723, stopping in the second block gives an excess of approximately \(1.09179\delta\). This finite numerical example uses separately chosen query values. The Lean theorem proves failure for all sufficiently large even horizons.

**Additional replacement for the last sentence of D 625**

> A second numerical example uses \(\varepsilon_0=1\), two blocks of 500,000 checks and centered values \(-11.369\) and \(-14.019\). The same changes give an excess of approximately \(1.67749\delta\).

### 4.7. Binary queries

**Problem, serious. G 89–90. D 56, 627, 648, 959.**

The question at D 959 asks whether the printed inequality holds for all \(N\) when queries take values in \(\{0,1\}\) and mixed changes are allowed.

It has a negative answer when the public threshold can be chosen as in Algorithm 1.

I found the following example. Its validity can be established with explicit bounds on elementary functions.

#### Parameters

| Parameter | Value |
|---|---:|
| Public threshold | 3 |
| Algorithm parameter \(\varepsilon_0\) | 4 |
| Threshold standard deviation | \(1/2\) |
| Query standard deviation | 1 |
| First block length \(n\) | 100,000,000 |
| Second block length \(m\) | 100,000 |
| \(N\) | 100,100,000 |
| \(\delta\) | \(1/100100001\) |
| Printed minimum budget | Approximately 21.69462438 |

Use the following query vectors.

| Block | First input | Second input |
|---|---:|---:|
| First \(n\) checks | 0 | 1 |
| Remaining \(m\) checks | 1 | 0 |

Every coordinate difference has magnitude one. The queries are binary.

Take \(A\) to be the event that the first positive answer occurs in the second block.

This is an event about the published output alone.

#### Exact probability expressions

With \(Z\) standard normal, the threshold is \(3+Z/2\).

The two probabilities are

\[
P(A)=\int_{\mathbb R}
\phi(z)\Phi(3+z/2)^n
\left[1-\Phi(2+z/2)^m\right]\,dz,
\]

\[
Q(A)=\int_{\mathbb R}
\phi(z)\Phi(2+z/2)^n
\left[1-\Phi(3+z/2)^m\right]\,dz.
\]

Numerical integration gives

\[
P(A)\approx3.873730894\,10^{-8},
\]

\[
Q(A)\approx4.890866562\,10^{-18}.
\]

The excess is approximately \(2.5843753\delta\).

#### Rational certificate

I used rational lower and upper bounds to establish the strict inequality independently of floating point integration.

Write \(R(x)=1-\Phi(x)\).

For \(x>0\), use the Mills bounds

\[
\frac{x}{1+x^2}\phi(x)
\le R(x)\le\frac{\phi(x)}x.
\]

Use

\[
0.398<\frac1{\sqrt{2\pi}}<0.400
\]

and bound each exponential by rational powers. For \(u\ge0\), with \(k=2^{40}\),

\[
\max(0,1-u/k)^k
\le e^{-u}\le(1+u/k)^{-k}.
\]

I evaluated the powers by repeated squaring with outward rounding.

For \(0\le r<1\),

\[
\exp\left(-\frac{nr}{1-r}\right)
\le(1-r)^n\le e^{-nr}.
\]

On each interval \([a,b]\) of a partition of \([0,11]\), let \(x\) be an upper bound on \(R(3+a/2)\). Let \(y\) be a lower bound on \(R(2+b/2)\).

A lower bound for the first integrand throughout the interval is

\[
\phi(b)e^{-nx/(1-x)}(1-e^{-my}).
\]

An upper bound for the second integrand throughout the interval is

\[
\phi(a)e^{-ny}\min(1,mx).
\]

The contribution to \(Q(A)\) below zero is at most \(e^{-nR(2)}\). The contribution above eleven is at most \(R(11)\).

I discarded these two tails in the lower bound on \(P(A)\).

The rational calculation with intervals of width \(1/100\) established

\[
P(A)>3.2985\,10^{-8},
\]

\[
Q(A)<5.6555\,10^{-18}.
\]

The printed budget has the form

\[
\varepsilon_*=\frac52+\sqrt{20\log(100100001)}.
\]

Since \(\log(100100001)<19\),

\[
\varepsilon_*<22,\qquad e^{\varepsilon_*}<3.6\,10^9.
\]

Consequently,

\[
\begin{aligned}
P(A)-e^{\varepsilon_*}Q(A)
&>3.2985\,10^{-8}
  -3.6\,10^9(5.6555\,10^{-18})\\
&>1.26\,10^{-8}\\
&>\frac1{100100001}.
\end{aligned}
\]

Repeating the certificate with intervals of width \(1/200\) gave an even larger certified lower bound on the excess.

This calculation is outside Lean.

It establishes that the inequality as printed fails for these parameters and this reading, even with binary queries.

The public threshold is three. This lies above the range of the unperturbed query values. Algorithm 1 and Theorem 1 impose no restriction excluding such a threshold.

The result has no implication for the paper's small experimental instances. It also leaves the special case of binary queries with public threshold fixed at zero unresolved.

**Replacement for G 89–90 and D 627**

> The formal counterexample uses real query values. A separate calculation with rational bounds establishes failure for binary queries at public threshold 3, \(\varepsilon_0=4\), \(N=100100000\) and \(\delta=1/(N+1)\). It uses unequal blocks of 100000000 and 100000 checks. These parameters are far from the experiments.

**Replacement for the binary sentence at D 56**

> The formal counterexample permits real query values. A separate binary example with public threshold 3 also violates the printed inequality, at a much larger horizon than the experiments.

**Replacement for D 648 and the final question at D 959**

> For binary queries and a public threshold fixed at zero, does the printed inequality hold for every \(N\) when mixed directions are allowed?

### 4.8. Experimental parameters

**G 92–94. D 31, 56, 576, 621, 627, 655.**

[The paper's Section 3 and Section 7.2](https://arxiv.org/html/2509.08804v1) distinguish exhaustive verification from verification of one pair.

The all pair experiments use binary vectors. They reach \(N=5\). The single pair experiments use \(0^N\) and \(0^{N-1}1\). They reach \(N=25\).

The latter pair has one direction.

The main experimental values are \(\varepsilon_0=0.5\), \(\delta=0.01\) and privacy budget 1.24.

At these parameter values, the printed minimum budget is

\[
0.0390625+
\frac{\sqrt5}{4}\sqrt{\log100}
=1.2386939780.
\]

The experimental 1.24 is a rounding upward.

For mixed directions,

\[
\mu_0=\sqrt{0.125},\qquad 1/s_T=0.25.
\]

My calculations give the following upper bounds from `prob_le_mixed`.

| \(N\) | At the printed minimum | At 1.24 |
|---:|---:|---:|
| 5 | 0.0001867671 | 0.0001841588 |
| 25 | 0.0009337099 | 0.0009206719 |
| 26 | 0.0009710571 | 0.0009574975 |
| 99 | 0.0036973984 | 0.0036457703 |

The quoted 0.0009 is correct.

There is also a simple analytic check.

For \(a=\varepsilon/\mu-\mu/2>0\), the profile satisfies

\[
\delta_\mu(\varepsilon)
=\int_a^\infty\phi(x)(1-e^{-\mu(x-a)})\,dx
\le \frac{\mu\phi(a)}{a^2}.
\]

At the printed minimum budget, \(a>3.3\) for \(\mu=\sqrt{0.125}\). This gives

\[
100\delta_\mu(\varepsilon)
<100\frac{0.354\phi(3.3)}{3.3^2}
<0.0056.
\]

The bound for every admissible \(N\le99\) is consequently below 0.01. This includes all the stated experimental horizons.

The paper's verification result remains intact.

**Replacement for G 92–94 and D 56, 576, 621, 627, 655**

> For \(\varepsilon_0=0.5\) and \(\delta=0.01\), the printed minimum budget is approximately 1.238694. The experiments use 1.24. Numerical evaluation of `prob_le_mixed` at \(N=25\) gives upper bounds of approximately 0.000934 and 0.000921 at these two budgets. Both are below 0.01. The paper reports exhaustive binary verification through \(N=5\) and single pair verification through \(N=25\).

### 4.9. Collapse example

**G 56–60, 67–69. D 609–611.**

I used the level sequence and query centering in the proof.

For \(n=10000\),

\[
b_n=\Phi^{-1}(1-1/n)=3.7190164855.
\]

There are thirteen integer levels from \(-6\) to \(6\). Each level uses two blocks. The total number of checks is 260,000.

With \(s_T=s_q=1\), the centered query at level \(\ell\) is \(\ell-b_n\). In the neighboring run the first block at each level is lowered by one.

Conditional on \(Z=z\), the survival probability of a block with centered query \(v\) is

\[
\Phi(z-v)^{10000}.
\]

I accumulated the probability of the first stop in any first block. I then integrated over \(z\).

| Input | Probability |
|---|---:|
| Original | 0.8359773440 |
| Neighbor | 0.1640226548 |

The reported values 0.84 and 0.16 are correct.

The illustration with \(z=2.5\), level three and a decrease to level two describes the limiting block behavior. At finite block length it is probabilistic.

**Problem, minor. D 609–611.**

The document omits the centering \(b_n\) from its account of the numerical construction. It also describes the limiting behavior categorically.

**Replacement**

> At level \(\ell\), use two blocks of \(n\) queries with centered value \(\ell-s_q b_n\), where \(n\Phi(-b_n)=1\). Lower the first block of each pair by one on the neighboring input. For threshold noise 2.5, the probabilities of stopping in the indicated blocks at level three approach one as the block length increases.

### 4.10. Noise calibration for practical use

**G 45–47. D 603, 631–633.**

There are three different ways to use the displayed bounds.

For equal threshold and query standard deviations \(s_T=s_q=b\) in the one direction case,

\[
\mu_1=\sqrt2/b.
\]

The standard deviation of the difference in one comparison is \(\sqrt2b=2/\mu_1\).

I evaluated the following three sufficient calibrations at \((1,10^{-5})\).

| Calibration | \(T=20\) | \(T=1000\) |
|---|---:|---:|
| Exact Gaussian profile at \(10^{-5}/(T+1)\) | 8.74982634 | 10.20097134 |
| Direct sum of the two profile terms in `prob_le_same` | 8.73031043 | 10.20061758 |
| Explicit square root bound in `approx_same` | 10.97389484 | 12.30231737 |

The reported values 8.7 and 10.2 are consistent with using the Gaussian profile. They do not come from direct inversion of the displayed elementary sufficient condition at D 603.

The allocation of the scales is missing.

The rounded standard deviations 8.7 and 10.2 also give certified profile bounds slightly above the requested \(\delta\). For 8.7, the direct sum bound is approximately \(1.07854\,10^{-5}\).

**Replacement for D 633**

> Numerical calculation with \(s_T=s_q\), one direction, \(\varepsilon=1\) and \(\delta=10^{-5}\). Solving \((T+1)\delta_{\mu_1}(1)=10^{-5}\) gives a standard deviation for the noise difference of approximately 8.74983 at \(T=20\) and 10.20098 at \(T=1000\). The elementary square root sufficient condition gives larger values. The stated Laplace calibration gives 4 for every \(T\).

### 4.11. Prior Rényi results

**G 67–68, 105–108. D 613, 637–638, 937, 943.**

I read [arXiv 2402.06137v2, Theorems 6 and 7](https://arxiv.org/html/2402.06137v2).

Theorem 6 assumes sensitivity at most \(\Delta\), \(\gamma>1\) and finite \(\alpha>1\).

With \(X\) the threshold noise and \(\tau\) the stopping time, its bound is

\[
D_\alpha\le
\frac{\gamma}{\gamma-1}
\frac{\alpha\Delta^2}{2s_T^2}
+\frac{2\alpha\Delta^2}{s_q^2}
+\frac{\log\mathbb E_X[(\mathbb E[\tau\mid X])^\gamma]}
{\gamma(\alpha-1)}.
\]

The last term involves a moment of the conditional mean stopping time.

The distinction matters. A moment of the unconditional stopping time can be larger.

Theorem 7 assumes nonnegative queries, a nonnegative threshold and \(s_q\ge\sqrt3s_T\). It gives an RDP bound depending on the threshold and the noise scales. The conditions quoted in G 67 and D 613 are correct.

The centered query \(v_t=q_t-\rho\) is not the quantity required to be nonnegative in Theorem 7. Its condition applies to \(q_t\).

The collapse theorem allows centered values to become arbitrarily negative. With a fixed public threshold this eventually leaves the nonnegative query class.

The binary example in Section 4.7 of this report has nonnegative queries. It creates no conflict with Theorem 7. That theorem gives a different budget.

#### A stronger connection to the finite bound

The explicit mixed direction budget follows easily from Theorem 6.

For a capped procedure, the required conditional mean can be bounded by \(T+1\). The extra outcome accounts for a run with no positive check.

The cited algorithm is written as an unbounded stream. The finite procedure can be recovered by appending public queries of increasing values \(Bj\) and mapping any later stop to `none`. As \(B\) increases, the conditional expected number of checks is bounded in the limit by \(T+1\).

For each fixed \(\gamma\), the conditional expectation has an integrable polynomial majorant in the threshold noise. This justifies the limiting moment bound.

Taking \(\gamma\) to infinity gives, at sensitivity one,

\[
D_\alpha\le
\frac{\alpha\mu_0^2}{2}
+\frac{\log(T+1)}{\alpha-1}.
\]

The usual RDP conversion and optimization over \(\alpha\) give

\[
\varepsilon=
\frac{\mu_0^2}{2}
+\mu_0\sqrt{2\log((T+1)/\delta)}.
\]

This is precisely the sufficient budget in `approx_mixed`.

The sharper sum of Gaussian privacy profiles is a distinct statement. I did not find that formula in the cited HTML.

**Problem, moderate. G 105–108. D 637–638, 937.**

**Replacement**

> Theorem 6 of arXiv 2402.06137v2 restates a Rényi bound involving a moment of the conditional mean stopping time given the threshold noise. The explicit mixed direction budget in `approx_mixed` follows easily from this bound and the usual Rényi conversion. We did not find the sharper sum of Gaussian privacy profiles in this form.

#### NeurIPS 2020 access

I read the [NeurIPS 2020 proceedings abstract for Improving Sparse Vector Technique with Renyi Differential Privacy](https://proceedings.neurips.cc/paper/2020/hash/e9bf14a419d77534105016f5ec122d62-Abstract.html).

The proceedings page confirms that the work introduces a Gaussian sparse vector mechanism and Rényi analysis.

I could not read the paper body or its supplement as HTML. I did not consult the PDF versions.

Consequently I cannot certify that the original work lacks the sharper finite bound, the separation result or commentary relevant to the printed constants.

**Replacement for G 105–108 and D 635–637, 943**

> We read the NeurIPS 2020 proceedings abstract and the restatements in arXiv 2402.06137v2, Theorems 6 and 7. We could not inspect the original paper body or supplement in HTML. Our search for earlier statements is incomplete.

### 4.12. Threshold monitor lower bound

**G 109–113. D 63, 639, 937.**

I read [arXiv 2403.00028v2, Problem 6, Theorem 7 and Theorem 13](https://arxiv.org/html/2403.00028v2).

The threshold monitor receives binary updates. It must report a negative answer below cumulative count \(k/2\). It must halt positively upon reaching cumulative count \(k\). An intermediate answer can go either way.

Theorem 7 uses \(\varepsilon=0.1\), \(\delta\le1/(100k)\), \(k\le\frac12\log T\), and success probability 0.99.

Theorem 13 states the lower bound with \(\varepsilon=1/2\), \(\delta=1/(100k)\), and \(k\le\frac12\log T-5\).

The reduction claimed in the module works.

Use cumulative counts as the queries. Use public threshold \(3k/4\). A change in one update moves a suffix of the query sequence by one in a common direction.

The output of the monitor is recovered from the stopping time.

Take \(T=\lceil e^{3k}\rceil\). For fixed positive scales, the probability that either threshold noise exceeds \(k/8\) in magnitude or any query noise exceeds \(k/8\) in magnitude is bounded by

\[
2\Phi(-k/(8s_T))
+2T\Phi(-k/(8s_q)).
\]

This tends to zero. For sufficiently large \(k\), the monitor succeeds with probability at least 0.99.

A uniform privacy guarantee at \(\varepsilon\le1/2\) and \(\delta_0=1/(100k)\) would contradict Theorem 13.

The reduction uses nonnegative queries and a threshold growing with \(k\). The threshold dependence in the known upper bound is relevant here.

The claim about a small constant \(\delta_0\) is sound.

The stronger conclusion for every fixed \(\varepsilon\), with worst excess tending to one, is not the statement of those two published theorems. I did not find that stronger result in my additional search.

**Replacement for G 109–112 and D 639, 937**

> The small constant \(\delta\) impossibility is partly known. It follows easily from arXiv 2403.00028v2, Problem 6 and Theorem 13, by applying Gaussian AboveThreshold to cumulative counts with public threshold \(3k/4\). Theorem 7 gives a related statement at \(\varepsilon=0.1\). The reduction is outside Lean. We did not find the stronger limit of one for the worst excess at every fixed \(\varepsilon\).

### 4.13. Other scope limitations

**G 98–101. D 580–585, 645–648, 654, 959.**

The observation about adaptively chosen queries is valid for an analyst whose choices depend only on previous public answers and independent public randomness. Before the first positive check, the earlier public answers are all negative.

This argument does not cover a query chosen using hidden noisy scores or a private internal state with unrestricted sensitivity.

**Replacement for G 98–99 and D 645**

> The formal results use fixed query values. They also apply after conditioning on independent analyst randomness when each next query depends only on earlier published answers and retains the required sensitivity and direction conditions. This extension is outside Lean.

D 583 states that only the winning check needs its own noise for protection. The proof charges a shifted query coordinate only at the selected check for each outcome. Earlier checks still require their independent randomized comparisons.

**Replacement for D 583**

> In the probability comparison for a specified first positive index, the proof shifts only that query's noise. All checks still use fresh independent noise.

The lack of tightness for small \(T\) can be seen without numerical optimization. For \(T=1\), the comparison depends on the difference of two independent Gaussian noises. Its exact Gaussian parameter is

\[
\frac1{\sqrt{s_T^2+s_q^2}}.
\]

The general bounds charge a larger shift together with an additional outcome term.

**Replacement for G 100 and D 646, 959**

> The finite bounds are conservative already at \(T=1\). In that case the noise difference is Gaussian with variance \(s_T^2+s_q^2\), and the exact worst privacy profile is the Gaussian profile with parameter \(1/\sqrt{s_T^2+s_q^2}\).

## 5. Numbers and publication labels

The following inventory covers numerical claims in the requested sections and module docstrings. Definitions, theorem hypotheses, theorem numbers and illustrative input choices are distinguished from computed guarantees.

| Location | Numbers or claim | Verification | Label assessment |
|---|---|---|---|
| H 29–46, D 28, 391–395 | \(n=1,2\), universal curve, total variation, index threshold 1 | Formal statements and independent algebra | Theorem scope needs the qualifications above |
| H 69, D 409 | \(2d\), \(d=0.1\), pure \(0.2\) | Correct external sensitivity result | Identified as known |
| H 70, D 403–404 | \(11.51,37.83\), six profile entries | Reproduced | Numerical labels present. H uses overprecise equality signs |
| D 399 | \(1/2,3/4,1/4,1/2\) | Exact enumeration | Illustrative arithmetic |
| D 409 | \(n=2,s=1/2,a=4,d=0.1,0.425\) | Reproduced | Numerical label present |
| H 71, D 418 | 20 releases, 51 | Reproduced under the continuous extremal model | Numerical label present. Model incomplete |
| D 489 | 80, 79, seventh check | Correct illustrative threshold comparison | Illustrative inputs |
| K 41–43, D 558–559 | \(T=3,s=1,\varepsilon=0\), 0.614, 0.501, 0.5097, 0.5011 | Reproduced | Numerical labels present |
| K 57–62, D 550–554 | 3.7, 5.0, 11.3, 16.6, 16.7, 37.3 | Reproduced | Numerical labels present |
| K 59–62, D 554 | \(2\Delta,4\Delta,1.4\Delta\) | Correct Laplace scale calculation | External result. Source absent from the passage |
| D 30, 508, 656 | Laplace comparison | Correct for the stated metric and target | Numerical qualification incomplete at 30 and 508 |
| G 26–31, D 596–603, 619, 623 | Gaussian coefficients | Recomputed | Lean theorems |
| G 68–69, D 609–611 | 10,000, thirteen levels, 0.84, 0.16 | Reproduced | Numerical label present |
| G 88, D 625 | 8, 800, \(1.09\delta\), 33 | Reproduced | Numerical label present |
| D 625 | 1 and one million checks | Independently reproduced | Numerical label present |
| G 92–94, D 56, 621 | 0.5, 0.01, 25, 1.24, 0.0009 | Reproduced | Numerical result stated without a local qualification at D 56 |
| D 31, 655 | Validity at experimental parameters | Verified independently | Numerical provenance omitted from these sentences |
| D 633 | 20, 1,000, 8.7, 10.2, 4.0 | Reproduced with equal Gaussian scales | Numerical label present. Formula ambiguous |
| G 109–111, D 639 | 0.1 and \(1/2\) | Verified against the cited theorem statements | External result identified |
| D 976, 978, 979 | 867, 826, 1007 | Exact line counts | Correct |
| D 987–988 | 9230 build tasks, 21472 checked theorems | No corresponding build log or axiom output supplied | Historical counts unverified |

The Gaussian and J2 tables use rounded quantities. They are suitable as numerical illustrations with that qualification. Several values are unsafe as literal privacy calibrations.

## 6. Differences between the document and the module docstrings

| Subject | Document | Lean module | Finding |
|---|---|---|---|
| J2 universal pure privacy | D 472 | H 43–44, 521–524 | Document loses the universal distribution quantifier |
| J2 measurable events | D 390, 394 | H 31, 36–38, 417–419 | Document uses unrestricted event language |
| J2 softmax exactness | D 408 | H 47–52, 753–760 | Document can suggest pairwise exactness |
| J2 composition | D 418 | H 71 | Zero singleton masses and atomlessness are conflated |
| J2 rejected drafts | D 411 | H 72–73 | Both texts overlook the fixed count |
| K1 stopping hazards | D 526 | K 17–19, 99–100 | Document gives the clearer condition |
| K1 output | D 487 | K 9–11, 35–40 | Document introduces a checkpoint release |
| K1 sum example | D 558 | K 804–809 | Document omits the constant score construction |
| K1 Laplace calibration | D 554 | K 59–62 | Document omits both Laplace scales |
| K2 one direction shift | D 605 | G 51–54, 285–303 | Document misses the zero threshold shift |
| K2 collapse illustration | D 609–611 | G 56–60, 444–445, 670–671 | Document omits the block centering |
| K2 input domain | D 644 | G 79–83 | Both need the finite rational domain detail |
| K2 experimental comparison | D 621, 627 | G 92–94 | Both conflate the exact endpoint and its rounding |
| K2 binary question | D 648, 959 | G 89–90 | Independent binary counterexample resolves the general question |
| K2 earlier Rényi result | D 637, 937 | G 105–108 | Both need the conditional mean distinction |
| K2 noise comparison | D 633 | G 45–47 | Document supplies extra calculated values without specifying the scale allocation |

**Replacement for D 390 and 394**

> In these statements, \(S\) ranges over measurable sets of texts. For a finite discrete alphabet, every subset is measurable.

**Replacement for D 558**

> Consider two constant score sequences, one equal to zero and the other equal to \(\Delta\) at every check. If the procedure compares the sum of all noisy scores with \(T\Delta+\sqrt T\,\sigma a\) only at the last check, the excess of never stopping equals the one check expression with shift \(\sqrt T\,\Delta/\sigma\).

The theorem names at D 976, 978 and 979 are correct. I found 21 matching declarations for J2, 12 for K1 and 12 for K2.

## 7. Review history and publication status

**Problem, minor. D 39, 59, 477, 504, 658, 927, 987–991, 1002.**

The supplied compilation and axiom facts establish proof acceptance under the stated assumptions.

They establish no correspondence between a paper's intended model and a Lean definition. They also provide no evidence that every error in the explanatory material has been corrected.

D 991 makes a completeness claim about earlier corrections. The findings in this audit make that claim unsafe.

The earlier review files were outside the permitted material. I could not establish their authorship, coverage or conclusions.

The two historical build counts were outside the supplied facts. I could verify the file lengths and declared theorem names directly.

**Replacement for D 39 and 991**

> Earlier reviews examined the formal statements and explanatory material. Their conclusions are limited to the checks they performed. The correspondence between the formal definitions, the source papers and the intended applications requires independent examination.

**Replacement for D 987–988**

> The complete library compiled successfully. The axiom check reported only `propext`, `Classical.choice` and `Quot.sound`.

**Replacement for the model correspondence sentence at D 477 and 658**

> Lean checks the formal statements using the definitions in the library. The correspondence with an implementation or a published mechanism is a separate mathematical and textual question.

## 8. Lean tests requested

None.

The nonemptiness and attainment questions are settled directly by the existing witnesses and hypotheses.

The binary counterexample uses an independent mathematical certificate. Its verification requires Gaussian integral bounds for a concrete mechanism. It does not depend on an unresolved Lean elaboration, typeclass or consistency question.