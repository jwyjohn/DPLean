# codex review (audit of rounds 11 and 12, part g7: theorems I4, J1, J3 of round 12), 29 December 2026

> Note for this repository: this is the original text of the review. The reviewer's own check files (the paths that start with `work/`), the files in `scratch/` and other working files are not in this repository. After the review, an independent instance of another model (Claude Opus 5.6) checked each finding again, and the text of the Lean files and of the documents was corrected; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files and documents at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. This audit had eight parts. The sixth part (theorems I1, I2, I3 of round 12) did not finish, so it has no report.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Severity | Finding |
|---|---|---|---|
| I4. Loader lower bound | OK | | The formula, adjacency, construction and both directions agree with Lean. |
| I4. Impossibility claim | PROBLEM | moderate | The short descriptions omit essential quantifiers on the rate, steps and batch size. |
| I4. Changed-rate accounting | PROBLEM | moderate | The reverse second-moment formula needs an additional support condition. |
| I4. Numerical examples | PROBLEM | serious | The claim of no violation when the added contribution is zero fails for a permitted high-dimensional construction. |
| I4. Practical interpretation | PROBLEM | moderate | The assertion that real gradients leak less has no general justification. |
| I4. Prior work | PROBLEM | minor | The cited work is relevant. An earlier treatment of rounding and private sample sizes is missing. |
| J1. Four sensitivity results | OK | | The main bounds and witnesses agree with their formal definitions. |
| J1. Three GDP equivalences | OK | | All three have genuine adjacent witnesses and quantify over the intended batch classes. |
| J1. Own-group description | PROBLEM | serious | The document omits the sample-deviation convention. The shorter descriptions extend the strict bound to other algorithms. |
| J1. Stabilised whitening | PROBLEM | serious | The claimed bound requires a reward-range restriction. It fails for unrestricted real rewards. |
| J1. Published algorithm | PROBLEM | moderate | The paper uses a different clipping operation. Its sensitivity guarantee is an upper bound. Its experimental batch size is an expectation. |
| J1. Prior work | PROBLEM | moderate | An earlier paper gives the exact scalar add/remove covariance identity used for the single-rollout result. |
| J3. Mathematical dichotomy | OK | | The finite-prefix bounds and divergent example are nonvacuous and agree with Lean. |
| J3. Growing cohort and observer | PROBLEM | moderate | Lean fixes a finite patient universe and releases every noisy sum. Several descriptions omit these restrictions. |
| J3. Practical conclusions | PROBLEM | serious | The short recommendation about fixed steps and fixed epochs omits the growth assumptions. |
| J3. Sharpness and open questions | PROBLEM | moderate | An imported theorem already gives the exact worst-case finite-transcript curve. |
| J3. Numerical examples | OK | | All displayed costs, constants and the reported approximate privacy budget reproduce. |
| Section 7. Theorem inventory | OK | | All 54 listed theorem names exist. All three file lengths agree. |

## 1. Scope and definitions

I audited the supplied sources on 29 December 2026. I used the compilation and axiom facts supplied in the request. I did not run Lean.

The following abbreviations identify files throughout this report.

| Reference | File |
|---|---|
| I | `DPLean/Sampling/PrivateSamplingRate.lean` |
| J | `DPLean/PostTraining/RewardBaselines.lean` |
| R | `DPLean/Sampling/RepeatedVersions.lean` |
| D | `docs/训练程序的细节、评委与版本、提前停止与三个公开问题.md` |

I checked the following imported definitions.

* `DPLean/OneDirection/RandomShift.lean:21–23` defines the ordered hockey-stick divergence as the supremum of \(P(A)-e^\varepsilon Q(A)\), truncated below at zero.
* `DPLean/OneDirection/Dominate.lean:18–20` defines domination at every real \(\varepsilon\).
* `DPLean/OneDirection/SampledStep.lean:24–30` implements independent sampling, addition of contributions, Gaussian noise, and the scalar sampled Gaussian comparison pair.
* `DPLean/OneDirection/DPSGD.lean:137–151` returns the entire sequence of noisy sums. Its `removeCurve` uses a product of scalar comparison distributions.
* `DPLean/Core/Sensitivity.lean:31–33,78` defines sensitivity as an upper bound and clipping as radial rescaling.
* `DPLean/Core/Indist.lean:106–110,172–177` defines privacy through all measurable events and all adjacent inputs.
* `DPLean/Core/GaussianTight.lean:264–269` turns an attained positive sensitivity into an exact GDP threshold.

There are no `IsGreatest`, `IsLUB` or `IsLeast` statements in the three audited files. The three relevant equivalences are in J.

None of these three files formalises a printed inequality from a paper. I found no basis for reporting a failure of a printed privacy guarantee in this audit.

## 2. I4. Sampling rates computed from private size

### 2.1. The loader lower bound is faithful

**I:343–358, 374–385, 457–496, 545–614. D:239–256.**

The two datasets have sizes \(mB\) and \(mB+1\). Their rates are \(1/m\) and \(1/(m+1)\). The added record contributes zero. Every common record contributes the same unit vector.

The projected sum over all steps has means

\[
TB,\qquad \frac{TBm}{m+1}.
\]

Its variance in either run is at most \(T(B+\sigma^2)\).

The midpoint event and Cantelli's inequality give

\[
\delta(\varepsilon)\ge
1-\frac{1+e^\varepsilon}
 {1+TB^2/[4(m+1)^2(B+\sigma^2)]}.
\]

`loader_jump_ge` proves this in both directions.

The statement permits \(T=0\) and \(\sigma=0\). The former gives a trivial lower bound. The text already describes when the bound becomes uninformative.

`exists_batch_forall_gt` proves the eventual lower bound in the smaller-against-larger direction. Its quantifiers require the dataset and unit vector to exist. There is no hidden contradiction. `no_valid_account` explicitly constructs a universe of size \(mB+1\).

The real content is the simultaneous change in the inclusion probabilities of all common records. The contribution of the changed record plays no role in this construction.

### 2.2. The impossibility claim needs its full quantifiers

**I:13–14, 48–53, 592–604. D:26, 237, 256.**

The theorem fixes \(m\ge1\), \(T\ge1\), \(\sigma\ge0\) and a real \(\varepsilon\). It evaluates the proposed accountant at the smaller dataset's rate \(1/m\). It then chooses \(B\) and a neighbouring pair.

The theorem does not exclude an accountant that also knows \(B\), an upper bound on dataset size, or another restriction that limits the size of the jump.

The short wording also admits a literal counterexample. An accountant can return one at every possible positive loader rate and return zero at \(q=0.3\). It has a value below one, yet that value is never used by this loader rule.

The longer statement in D:256 supplies the necessary restrictions.

**Replacement for I:13–14 and D:26,237**

> For every integer \(m\ge1\), every \(T\ge1\), every \(\sigma\ge0\) and every real \(\varepsilon\), a proposed bound below one at the smaller dataset's rate \(1/m\) fails for some batch size \(B\) and some add/remove neighbours with unit-bounded contributions.

**Replacement for the heading of I:592–594**

> No bound below one at an attainable loader rate is uniformly valid over all batch sizes when its only inputs are that rate, the noise, the positive step count and \(\varepsilon\).

### 2.3. The valid changed-rate accountant

**I:60–79, 653–667, 764–817, 861–922, 1317–1348. D:267–281, 290.**

The dominating pair is correct. Write \(A\) for the common records. Its distributions have the form

\[
\begin{aligned}
P&=\bigotimes_{u\in A}\operatorname{Bern}(r'_u)
 \otimes[(1-r'_x)N(0,\sigma^2)+r'_xN(C,\sigma^2)],\\
Q&=\bigotimes_{u\in A}\operatorname{Bern}(r_u)
 \otimes N(0,\sigma^2).
\end{aligned}
\]

The reverse theorem interchanges these laws.

The observer of this comparison pair receives the common records' sampling pattern. The actual observer receives the noisy sum. Revealing the pattern is an upper-bound argument.

The following hypotheses carry the result.

* The inclusion probabilities are fixed before the run.
* The same measurable contribution function applies in both runs.
* A common record's contribution at the same history is identical in both runs.
* Only the changed record requires the norm bound \(C\).
* The noise is positive.
* The two relevant rates are at most one.

The multistep theorem allows rates, noise and norm bounds to vary by step. `dominates_ruleRun` restricts them to the appropriate constant choices.

`ruleRun_public` correctly bounds both directions by the remove curve for \(\varepsilon\ge0\).

The phrase about four quantities being public is too categorical. These are sufficient conditions for the particular accounting argument. The theorems establish no general necessity result about all possible private algorithms.

**Replacement for I:38,95–97,1338–1340 and D:13,43,281,294**

> The usual fixed-rate accounting argument applies here when the sampling rate, positive noise, step count and any final divisor are fixed independently of the private dataset, and each contribution uses only its own record and the released history.

**Replacement for D:249**

> A common public nonzero divisor preserves the privacy curve of the released sums.

**Replacement for I:463**

> For \(N=0\), `loaderRate` evaluates to infinity in Lean. The privacy results for the loader examples use positive dataset sizes.

The existing comment says no theorem uses the zero-size value. `loaderRate_mul` at I:467 permits \(m=0\).

### 2.4. The reverse second moment has a support problem

**I:67–71, 940–960, 977–1005. D:270.**

For a bit with numerator probability \(q'\) and denominator probability \(q\), the identity is

\[
\frac{q'^2}{q}+\frac{(1-q')^2}{1-q}
=1+\frac{(q'-q)^2}{q(1-q)}.
\]

`patternMoment_eq` requires \(0<q<1\) and permits \(0\le q'\le1\). This is correct.

The sentence about the reverse order omits \(0<q'<1\). When \(q'=0\) and \(q=1/2\), the reverse second moment is infinite.

There is an additional implementation issue. `patternMoment` at I:948–949 returns a real number. Lean evaluates division by zero as zero. The definition therefore drops contributions from outcomes with zero denominator probability.

For the reverse example just given, the definition returns \(1/4\). The actual second moment is infinite.

The proved identities avoid this problem through their hypotheses. The unrestricted description of the definition does not.

**Replacement for I:67–68**

> The formula applies when every denominator probability lies strictly between zero and one. Reversing the two laws requires the same condition on \(q'\). A numerator law with mass outside the denominator law's support has infinite second moment.

**Replacement for I:947**

> This real-valued sum represents the order-two likelihood-ratio moment when \(P\) is absolutely continuous with respect to \(Q\).

### 2.5. The ratio-rule expression is a bound on the pattern cost

**I:69–73, 978–1005. D:270.**

For \(0<B<N\), put \(q=B/N\) and \(q'=B/(N+1)\).

The one-step quantity in the text is

\[
A=\frac{BN}{(N+1)^2(N-B)}.
\]

The exact pattern moment over \(T\) steps is

\[
\left(1+\frac{B}{(N+1)^2(N-B)}\right)^{TN}.
\]

Its logarithm is at most \(TA\). In general it is strictly smaller.

The document's phrase “the second-order term” leaves the distinction unclear. It also omits the direction.

**Replacement for D:270 and I:69–71**

> For the common records' sampling pattern, with \(0<B<N\), the order-two Rényi divergence in the larger-against-smaller direction is \(N\log(1+B/((N+1)^2(N-B)))\) per step. It is at most \(BN/((N+1)^2(N-B))\).

The epoch identity is correct with \(E=TB/N\). It is an algebraic rewriting for fixed \(T\). It does not cover two runs with different step counts.

The relative size of the raw rate changes also follows directly. At \(N=mB\), their ratio is

\[
\frac{1/m-1/(m+1)}{B/N-B/(N+1)}
=\frac{mB+1}{m+1}.
\]

This explains the comparison between the loader and ratio rules. For \(B=1\), the two rules agree on positive integer dataset sizes.

### 2.6. Independent numerical checks

I used independent binomial summation, Gaussian integration and numerical inversion of the privacy-loss characteristic function. I repeated the inversion with two quadrature resolutions.

#### Loader examples

| Parameters | Recomputed value | Status |
|---|---:|---|
| \(N=10^6,B=10000,T=1000,\sigma=1,\varepsilon=3\) | Lower bound 0.914303682 | Lean |
| Same parameters, public \(q=0.01\) | Order-two upper bound 0.0147799915 | Lean |
| \(N=B=1000,T=1,\sigma=1,\varepsilon=1\) | Lower bound 0.941386748 | Lean |
| \(N=50000,B=500,T=100,\sigma=1,\varepsilon=0.718\) | `jumpBound` equals −0.372214326 | Numerical |
| Same parameters, public rate | Required \(\varepsilon\) approximately 0.718035661 | Numerical |
| Same parameters, aligned common contributions | Count-event lower bounds 0.631247959 and 0.630949193 | Numerical |

The first two printed lower bounds, 0.91 and 0.94, are valid. So is the printed upper bound 0.015.

For D:243, the expected reduction in selected common records is 99.009901 per step. It is 99009.90099 over 1000 steps.

The count standard deviations before and after the addition are 99.49874 and 99.00990 per step. Over 1000 steps they are 3146.43 and 3130.97. The document labels these approximations as numerical.

The smaller example at I:104–105 uses a genuine count calculation. I obtained the two lower bounds using thresholds 49825 and 49680 for the sum of the noisy counts.

The public-rate figure 0.718 is rounded down. At exactly \(\varepsilon=0.718\), my public-rate computation gives \(\delta=1.0003811\times10^{-5}\).

**Replacement for I:104–105**

> Numerical calculation gives a public-rate value of approximately \(\varepsilon=0.718036\) at \(\delta=10^{-5}\). At \(\varepsilon=0.718\), the aligned loader construction gives a count-event lower bound above 0.63 in each direction.

#### Ratio-rule examples

**I:97–98,106–107. D:272–279.**

| \(N,B,T,\sigma\) | Public-rate \(\varepsilon\) | Changed-rate forward | Changed-rate reverse |
|---|---:|---:|---:|
| 500, 30, 420, 4.717 | 0.999894 | 1.350845 | 1.331469 |
| 20000, 500, 2000, 1.5 | 3.679955 | 3.686770 | 3.373687 |

All four printed table entries reproduce at their stated precision.

The two exact forward pattern costs over the complete runs are 0.0534031881 and 0.00256384617.

The displayed decimal values are rounded estimates. In particular, 1.35 is slightly below the calculated value needed for the target.

**Replacement for D:272 and I:106–107**

> These are numerical estimates rounded to two decimal places at \(\delta=10^{-5}\). The changed-rate column uses the larger value from the two directions of the dominating pair.

For \(N=B=200,T=100,\sigma=40\), the ordinary full-batch calculation gives \(\varepsilon=0.926341504\).

I independently reproduced the lower bound 1.98. It requires a construction missing from the prose.

Give the common records contribution \(+1\). Give the added record contribution \(-1\). Under the smaller dataset the summed output has mean 20000 and noise standard deviation 400. Under the larger dataset the deficit from 20000 has distribution

\[
\operatorname{Bin}(20000,1/201)
+\operatorname{Bin}(100,200/201)+N(0,400^2).
\]

For the event that the deficit exceeds 1700, I obtained probabilities 0.00008795372 and 0.00001068853. Consequently,

\[
\log\frac{P(A)-10^{-5}}{Q(A)}=1.98694455.
\]

This is a numerical lower bound for constructed data. The example uses full sampling on one side and unusually large noise.

**Replacement for I:97–98 and D:279**

> Numerical example at \(\delta=10^{-5}\). Take \(N=B=200\), \(T=100\), \(\sigma=40\), common contributions \(+1\) and added contribution \(-1\). The public-rate calculation gives approximately 0.93. A threshold event for the sum of the noisy outputs requires \(\varepsilon>1.98\) under the ratio rule.

### 2.7. The small-mean example is unsafe to publish as written

**I:99–103. D:287–288. Serious.**

The claim about real gradients is unsupported. More importantly, a small mean does not specify the distribution of the other contributions.

I reproduced the reported factor of five under a particular projection. I kept the mean direction and the orthogonal direction of the added record. I gave each common record a projection of 0.003 in the mean direction. I used Gaussian approximations for the common selected count.

For \(N=50000,B=500,T=100,\sigma=1,\varepsilon=0.718\), my results are

| Added contribution | Numerical \(\delta\), larger against smaller |
|---|---:|
| Orthogonal unit vector | \(5.2825321\times10^{-5}\) |
| Zero vector | \(2.5179642\times10^{-8}\) |

The second row concerns the retained coordinates. Other coordinates can reveal substantial information.

Here is a counterexample to the general zero-contribution sentence.

Use orthonormal vectors \(e_0,e_1,\ldots,e_{1000}\). For each \(i=1,\ldots,1000\), give 25 records each of the two contributions

\[
0.003e_0+\sqrt{1-0.003^2}\,e_i,\qquad
0.003e_0-\sqrt{1-0.003^2}\,e_i.
\]

There are 50000 common records. Every vector has norm one. Their mean has norm 0.003. The residuals occupy 1000 orthogonal directions. The added record has contribution zero.

In any residual coordinate, one step has the law

\[
\sqrt{1-0.003^2}\,(X-Y)+Z,
\]

where \(X,Y\) are independent \(\operatorname{Bin}(25,q)\) variables and \(Z\sim N(0,1)\).

The probabilities of absolute value above 1.5 are approximately

* 0.213508773 under the larger dataset.
* 0.214217749 under the smaller dataset.

The 100000 coordinate observations across the 100 steps are independent. Count how many exceed the threshold in absolute value. Take the event that this count is at most 21250.

My numerical evaluation gives

\[
P(A)=0.219373543,\qquad Q(A)=0.093305139.
\]

Thus

\[
P(A)-e^{0.718}Q(A)=0.028067362.
\]

This exceeds the target by a factor above 2800. The calculation uses the binomial laws directly. A Gaussian approximation for these residual coordinates also produces a violation.

The construction is deliberately structured. It establishes that the stated mean and qualitative dispersion condition cannot justify the published conclusion.

**Replacement for I:99 and D:287**

> The aligned example uses a dataset size at a loader jump and identical unit contributions from the common records. Other gradient configurations can have different privacy losses.

**Replacement for I:100–103 and D:288**

> Numerical example with a Gaussian approximation. Project the output onto the common mean direction and the orthogonal direction of the added record. Give every common record projection 0.003 in the mean direction. With \(N=50000\), \(B=500\), \(T=100\), \(\sigma=1\) and \(\varepsilon=0.718\), the projected larger-against-smaller divergence is approximately \(5.28\times10^{-5}\) for an orthogonal unit contribution and \(2.52\times10^{-8}\) for a zero contribution. The full output can disclose additional information through its other coordinates.

### 2.8. Earlier work

**I:109–117. D:63,283,299,932.**

I checked the specified HTML versions.

* [arXiv 2602.17454v1, §4.3.7, Figure 8](https://arxiv.org/html/2602.17454v1) shows the reciprocal loader-length expression. The caption identifies the private-size dependence. The surrounding prose discusses the expected batch divisor. The figure does not specify the general loader-length convention needed to derive the ceiling formula.
* [arXiv 2405.20769v2, §9](https://arxiv.org/html/2405.20769v2) explicitly discusses choosing an expected batch size and computing the Poisson rate from the actual dataset size. It discusses private size estimation. It gives no numerical analysis of this rate change.
* [arXiv 2605.15648v1, Definitions 2.7–2.9 and §5.5](https://arxiv.org/html/2605.15648v1) treats normalisation by expected, realised and rounded expected batch sizes. Its mechanism definitions use a common sampling probability.
* [arXiv 2007.12674v2, §§4.1 and 4.3](https://arxiv.org/html/2007.12674) gives a relevant earlier noisy-count example and a deterministic rounding example. Neighbouring population sizes 14 and 15 produce sample sizes one and two at allocation fraction \(1/10\). This concerns a different sampling design. It establishes an earlier precedent for the rounding phenomenon.
* [arXiv 2106.08567v3, Theorem 10](https://arxiv.org/html/2106.08567) supplies adaptive composition of dominating pairs.

I did not find the exact loader lower bound, the uniform impossibility result with these quantifiers, or the stated ratio-rule expression in the earlier literature searched.

I could not verify the historical claim at I:117 about reading public code on 25 December. I did not inspect external project repositories.

**Replacement for I:111–117 and D:283,932**

> The phenomenon is partly known. Figure 8 of arXiv 2602.17454v1 shows the reciprocal loader-length rate. Section 9 of arXiv 2405.20769v2 discusses computing a rate from private dataset size. Sections 4.1 and 4.3 of arXiv 2007.12674v2 give related noisy-count and rounding examples for a different sampling design. The adaptive upper bound follows easily from joint release of the pattern and the dominating-pair composition theorem of Zhu, Dong and Wang. We did not find the precise loader lower bound, its uniform impossibility consequence, or the ratio-rule expression in the sources searched.

### 2.9. Limits and open cases

**D:289,290,954.**

The listed exclusions agree with the model. The final-model question needs narrower wording.

In the loader construction, every contribution is constant across steps. A model updated by adding the noisy sum with a fixed learning rate can encode the sum used by the lower-bound event in its final value. Thus the same lower bound can survive a final-model-only release.

The document also describes a closed ratio-rule bound as open. A coarse bound follows immediately from the pattern moment and the Gaussian second moment. The interesting remaining question concerns sharp or practically useful bounds.

**Replacement for D:954**

> The file leaves open sharp ratio-rule privacy bounds and worst-case data under specified norm restrictions, accounting with size-dependent step counts, sharper guarantees for specified final-model updates, and patient-level accounting with multiple records per patient.

## 3. J1. Reward baselines and clipping

### 3.1. Formal model and sensitivity statements

**J:104–143, 254–287, 321–371, 407–449, 478–528, 563–568, 653–675, 801–872. D:331–356.**

The four definitions implement the stated order of averaging, centring and clipping.

| Rule | Formal result | Essential conditions |
|---|---|---|
| (a) `clipThenCentre` | Exact \(2(1-1/n)C\) | \(n\ge2,\ G\ge1,\ r\in[0,1]\), sufficient prompts and a vector of norm \(C\) |
| (b) `ownGroupSum` | Exact even factor \(C\sqrt{(G-1)/G}\) | Even \(G\ge2\), sample standard deviation, score clipping |
| (b) Odd case | Exact factor \(C\sqrt{(G-1)(1-1/G^2)/G}\) | Odd \(G\ge3\), same conventions |
| (c) `centreThenClip` | Upper bound \((2n-1)C\), attained for \(G=2\) | Upper bound allows all rewards. The witness uses binary rewards and unrestricted raw scores. |
| (d) `clipThenWhiten` | Witness \(2\sqrt{n-1}C\), unbounded ratio to \(C\) | \(G\ge1,\ C>0\), arbitrarily many prompts, nontrivial vector space |

The strict own-group inequality requires \(C>0\). When \(G=1\), the own-group advantage is zero.

Rule (c)'s general upper bound allows \(G=0\). All rollout averages then vanish through Lean's division convention. The upper bound is trivial in that case. The attainment theorem requires two rollouts.

The whitening theorem uses `[Infinite ι]`. This matters. For a fixed finite prompt universe there is a finite bound depending on its size.

For example, with \(n\) prompts, the population-standardised advantages have a sum of squares at most \(nG\). Cauchy–Schwarz bounds the update norm by \(nC\). Hence the change is at most \((2n-1)C\). The theorem rules out a constant independent of \(n\).

**Replacement for J:8–9,46–48 and D:27,309,351,356,471**

> For one add/remove update, rules (a) and (b) have attained sensitivity bounds under the stated conditions. Rule (c) attains its general upper bound with two rollouts. For rule (d), the ratio of sensitivity to \(C>0\) is unbounded as the number of available prompts grows.

### 3.2. The own-group standard deviation is essential

**J:20–24,114–119,124–126. D:337,349,354,366,471. Serious.**

Lean uses

\[
s_{\rm group}^2=\frac{\sum_g(r_g-\bar r)^2}{G-1}
\]

for rule (b).

It uses denominator \(nG\) for rule (d).

The document calls both quantities standard deviations without specifying the denominator. This affects an asserted exact sensitivity.

For two rewards \(1,0\) and scores \(+C,-C\), sample standardisation gives \(C/\sqrt2\). Population standardisation gives exactly \(C\).

More generally, even \(G\) with equally many zeros and ones gives exactly \(C\) under population standardisation.

The claim that using one's own group gives sensitivity strictly below \(C\) therefore depends on both score clipping and sample standardisation.

**Replacement for D:337,349**

> Rule (b) divides by the sample standard deviation of the \(G\) rewards, using denominator \(G-1\). Rule (d) divides by the population standard deviation of all \(nG\) rewards, using denominator \(nG\). Both rules assign zero advantage when the deviation is zero.

**Replacement for J:32–35,57–59 and D:27,354,366,471**

> For \(C>0\), clipping each rollout's score vector and standardising within its prompt using the sample standard deviation gives sensitivity strictly below \(C\). The exact factor depends on whether \(G\) is even or odd.

**Replacement for J:68–70**

> Assign sign \(+1\) to every nonnegative advantage and sign \(-1\) to each negative advantage. For odd \(G\), these signs have an odd sum \(q\), so \(q^2\ge1\).

The zero-sign convention is used explicitly at J:682.

### 3.3. The Gaussian equivalences are genuine

**J:886–906, 936–970, 998–1069. D:358–362.**

`Batch` contains a finite prompt set and arbitrary reward and score functions. `IsRemoval` requires that every remaining prompt keep all its rewards and scores. `AddRemove` checks both batches against the class predicate and allows either orientation.

`BoundedBatch N` imposes the cardinality limit and the reward range. It imposes no score bound.

The observer receives one Gaussian-perturbed vector.

The equivalences say the following.

* `clipThenCentre_gdp_iff` quantifies over every adjacent pair of bounded batches. The exact threshold is \(2(1-1/N)C/\sigma\). It requires \(G\ge1\), \(N\ge2\), \(C,\sigma>0\), a nontrivial finite-dimensional inner product space and \(N\) distinct available prompts.
* `ownGroupSum_gdp_iff` uses all finite batches with arbitrary real rewards. It requires positive even \(G\), \(C,\sigma>0\), one available prompt and a nontrivial space. The exact threshold is \(C\sqrt{(G-1)/G}/\sigma\).
* `centreThenClip_gdp_iff` uses bounded batches with exactly two rollouts per prompt. Its exact threshold is \((2N-1)C/\sigma\). Its cardinality and dimension requirements match the first equivalence.

The witnesses at J:1018–1023,1043–1053,1064–1069 ensure nonempty adjacency classes. The own-group witness compares a singleton batch with the empty batch.

These are exact thresholds for the specified mechanisms over arbitrary allowed inputs. They do not establish that the extremal reward and score arrays arise from a particular trained policy or a particular random rollout process.

**Replacement for J:51–55 and D:358–362**

> For one release with independent Gaussian noise of standard deviation \(\sigma>0\), the following GDP thresholds are exact over the stated classes of reward and score arrays. Assume \(C>0\) and positive finite dimension. Rules (a) and (c) require at least \(N\ge2\) available prompts and rewards in \([0,1]\). Rule (a) requires \(G\ge1\). Rule (b) requires one available prompt and even \(G\ge2\). Rule (c) requires \(G=2\).

### 3.4. Auxiliary sensitivity statements

**J:28–31,38–45,283–284,489–528. D:353–355,374.**

The singleton bound \(C/2\) for rule (a) is correct. The displayed two-rollout example attains it. For arbitrary odd \(G\), its sharp value is smaller.

For \(G=1\), rule (c) has change at most \((2n-2)C\). This informal result is correct. At least one surviving reward lies on the side of the old mean opposite the mean's movement. Its clipped contribution cannot reverse direction. Its change is at most \(C\). The other \(n-2\) original contributions can each change by at most \(2C\). The added one contributes at most \(C\).

For \(G\ge3\), the informal attainment claim is correct. Extend the two-rollout example with \(G-2\) rollouts of reward \(1/2\) and score zero for each surviving prompt. Multiply the original two scores by \(G/2\). Give the added prompt \(G\) rewards equal to one and the original constant added-prompt score. The relevant means and gradients are unchanged.

I tested these constructions numerically for several batch sizes and rollout counts.

**Replacement for J:283–284**

> For a singleton batch the change is at most \(C/2\). With two rollouts, rewards \(1,0\) and opposite scores of norm \(C\) attain this bound. This attainment example is outside the Lean theorem.

**Replacement for J:38–39 and D:374**

> By an elementary argument outside Lean, the change for \(G=1\) and \(n\ge2\) is at most \((2n-2)C\). The two-rollout construction extends to every \(G\ge3\) by adding zero-score rollouts and rescaling the original scores.

The bounded-raw-score theorem requires an inner product space, positive \(G\), and rewards in \([0,1]\). Its condition on raw scores concerns the surviving prompts.

`exists_raw_score_ge` proves that one surviving raw score has norm at least \(2nC\) when the general upper bound is attained.

**Replacement for D:355**

> In an inner product space with \(G\ge1\) and rewards in \([0,1]\), a bound \(B\) on every surviving raw score gives change at most \(C+(1-1/n)B\). Attaining \((2n-1)C\) for \(n\ge2\) requires a surviving raw score of norm at least \(2nC\).

### 3.5. Stabilised whitening

**J:48–50. D:375. Serious.**

The claim is

\[
\Delta\le (2/s+1/s^2)C
\]

after adding a public \(s>0\) to the denominator.

A reward bound is missing.

For a numerical counterexample, take \(C=s=1\), \(G=1\), and eight original prompts. Repeat the following pair four times.

* Reward \(10^6\), score \(-1\).
* Reward zero, score \(+1\).

Add one prompt with reward \(10^{15}\) and score \(+1\).

The absolute change is approximately 10.8284111. The claimed bound is 3.

For rewards in \([0,1]\), the stated formula does hold by an elementary argument. Write \(d,d'\) for the two population deviations. The mean changes by at most \(1/n\), and the variance changes by at most \(1/n\).

The changed numerator terms contribute at most \(2C/s\). For the surviving terms, the sum of absolute centred rewards after rollout averaging is at most \((n-1)d'\). Also,

\[
d'|d-d'|\le |d^2-d'^2|\le1/n.
\]

The denominator change therefore contributes at most \(C/s^2\).

**Replacement for J:48–49 and D:375**

> For rewards in \([0,1]\), replacing the population standard deviation \(d\) in rule (d) by \(d+s\), with public \(s>0\), gives the upper bound \((2/s+1/s^2)C\) by an elementary argument outside Lean. This bound can be large for small \(s\). Unrestricted real rewards require a separate analysis.

### 3.6. The stronger whitening example is an analytic statement

**J:49–50.**

The text labels a universally quantified claim as numerical. A finite numerical experiment cannot establish every odd \(n\) and every \(\eta>0\).

The claim itself has a simple proof.

Let \(n-1\) be even. Give half the surviving prompts reward \(h\) and score \(-C\), and the other half reward zero and score \(+C\). Give the added prompt reward one and score \(+C\). Repeat the same rollout within each prompt.

Before addition, the update is \(-(n-1)C\). As \(h\) tends to zero through positive values, the surviving terms cancel in the new update. The added term tends to \(\sqrt{n-1}C\).

The change approaches

\[
(n-1+\sqrt{n-1})C.
\]

At \(h=10^{-9}\), my checks give 3.414213560 for \(n=3\) and 5.999999995 for \(n=5\), with \(C=1\).

**Replacement for J:49–50**

> An elementary construction outside Lean shows that for odd \(n\ge3\), rewards in \([0,1]\) can give changes arbitrarily close to \((n-1+\sqrt{n-1})C\). Give equal numbers of surviving prompts rewards \(h\) and zero with opposite scores, add a reward-one prompt, and let \(h\) decrease to zero through positive values.

### 3.7. The published DP-GRPO algorithm

**J:85–88. D:27,325,368,374,471,933.**

I read [arXiv 2610.07212v1](https://arxiv.org/html/2610.07212v1), including Definitions 2 and 3, Sections III–VI, Algorithm 1, Table I and the relevant appendix material.

The distinctions are important.

| Property | Published Algorithm 1 | J1 rule (b) |
|---|---|---|
| Privacy unit | Occupied prompt slot, including reference answer | Prompt and fixed rollout arrays |
| Adjacency | One presence bit changes in a public slot universe | Add/remove one prompt while retaining common arrays |
| Normalisation | Within-prompt sample deviation plus \(10^{-4}\) | Within-prompt sample deviation |
| Clipping | One complete gradient per prompt | Each rollout score vector |
| Loss | Token-normalised policy loss with a KL term | Average of advantage times score |
| Sampling | Independent Bernoulli selection of slots | No prompt sampling |
| Noise | Standard deviation \(\sigma C\) | Standard deviation \(\sigma\) |
| Divisor | Public \(qn\) | No divisor |
| Release | Weight trajectory over \(T\) rounds | One noisy update |

The paper's Definition 2 uses the maximum of the two hockey-stick divergences between the \(T\)-fold products of

\[
(1-q)N(0,\sigma^2)+qN(1,\sigma^2)
\quad\text{and}\quad N(0,\sigma^2).
\]

Lemma 1 and Theorem 1 apply under assumptions A1–A4. These cover public design, isolation of records, fresh hidden randomness and exact arithmetic.

Section III-D explicitly warns about reward normalisation across prompts. The warning concerns the record-isolation argument.

The paper's clipping gives an upper bound \(C\) on the unnormalised one-record change under its assumptions. Exact attainment for its particular policy and loss would require additional information.

The experimental comparison needs another correction. Table I reports \(C=0.055\), \(G=8\) and **expected** sampled prompt count \(qn=128\). The public slot counts are 6988 and 6961. The sampled count is random.

**Replacement for J:85–88 and D:27,325,368,471,933**

> Algorithm 1 of arXiv 2610.07212v1 computes advantages within each prompt and clips the complete prompt gradient. Under its record-isolation assumptions, the unnormalised sum has add/remove sensitivity at most \(C\). Section III-D warns that normalisation across prompts can invalidate that argument. J1 studies related one-update rules and does not verify the paper's trajectory guarantee.

**Replacement for J:43–45 and D:374**

> Numerical illustration. For \(C=0.055\) and a hypothetical realised batch of \(n=128\), the necessary raw-score threshold \(2nC\) is 14.08. Table I of arXiv 2610.07212v1 reports this clipping norm and an expected batch size of 128. Its algorithm clips complete prompt gradients.

The two-prompt example at J:622–629 and D:364 reproduces exactly. The means are 0.5 and 0.75. The updates are \(C\) and \(-2C\). Their difference has norm \(3C\).

The raw scores \(10C,6C,-4C,-4C\) are constructed inputs. They are not measurements of scores from that paper.

### 3.8. Earlier work and novelty

**J:83–93. D:325,368,933.**

The cited general principle is supported by [arXiv 2303.00654v3, §5.5.1](https://arxiv.org/html/2303.00654). That section discusses shared batch statistics and nondecomposable losses.

There is a closer precedent for the linear dependence on batch size in rule (c). [arXiv 2310.03104v2, §2, discussion following equation (2)](https://arxiv.org/html/2310.03104) derives an \(O(nB)\) sensitivity bound for clipped terms of a nondecomposable objective. It does not give J1's exact reward-baseline witness.

The cited replacement result is accurate. [arXiv 2007.05157v1, Appendix C.1, Lemma 1](https://arxiv.org/html/2007.05157) states sensitivity \(1-1/n\) for unnormalised covariance of two scalar variables in \([0,1]\), with one record replaced.

A closer prior result is missing.

[arXiv 2509.04919v1, Lemma 5.2 and Appendix D.3.2](https://arxiv.org/html/2509.04919) studies add/remove adjacency directly. The last equality in the covariance calculation gives

\[
\operatorname{ucov}(D\cup\{(x,y)\})-\operatorname{ucov}(D)
=\frac{k}{k+1}(x-\bar x)(y-\bar y),
\]

where \(k\) is the original dataset size.

Setting \(k=n-1\) yields the identity at J:91–92. Rescaling the second coordinate to \([-C,C]\) gives exactly the scalar \(G=1\) sensitivity \(2(1-1/n)C\). The same identity extends immediately to vector scores.

I did not find the full collection of reward-baseline results, including the arbitrary-rollout bound, the odd own-group factor and the exact rule (c) construction, in the sources searched.

**Replacement for J:89–93 and D:368,933**

> The single-rollout result is partly known. Appendix D.3.2 of arXiv 2509.04919v1 gives the scalar add/remove covariance identity that yields \(2(1-1/n)C\) after rescaling. Appendix C.1 of arXiv 2007.05157v1 gives the related replacement result. Section 2 of arXiv 2310.03104v2 discusses sensitivity growing linearly with batch size for nondecomposable losses. We did not find these precise reward-baseline statements for general rollout groups in the earlier sources searched.

### 3.9. Other wording and numerical labels

**D:15,44,311,339–342,366,372–375,476,955.**

The statement that one prompt changes every other training signal needs “can”. Adding a group whose mean equals the existing mean leaves the baseline unchanged.

The universal prohibition on batch-dependent weighting is stronger than the theorem. Rule (c) itself gives a valid, larger sensitivity bound.

**Replacement for D:15,311**

> A baseline computed from the whole batch can change the training signal of every other prompt when one prompt is added or removed.

**Replacement for D:44**

> The usual per-record clipping argument requires that a record's contribution depend only on that record and public or previously released information. Batch-dependent weights require a sensitivity analysis that accounts for changes to the other contributions.

**Replacement for J:14–15,59 and D:340,366,476**

> The mechanisms here release an unnormalised sum. A common public nonzero divisor is post-processing. Division by the private batch size requires separate accounting.

The ten-prompt example at D:342 gives the correct arithmetic. It is outside Lean and lacks a numerical label.

**Replacement for D:342**

> Numerical illustration. Nine zero-reward prompts and one added reward-one prompt give a batch mean of 0.1. Each surviving advantage changes from zero to \(-0.1\).

D:955 correctly identifies the absence of sampling, repeated updates, prompt replacement and patient-level grouping. Its open-question wording should identify the scope of the file.

**Replacement for D:955**

> This file leaves untreated prompt sampling, repeated updates, prompt replacement, grouping several prompts per patient, private final divisors, and sharp whitening sensitivity with or without a specified stabiliser and reward range.

## 4. J3. Repeated publication of model versions

### 4.1. The formal dichotomy

**R:7–31, 474–487, 530–674, 679–768. D:421–437.**

Let

\[
S_J=\sum_{j=1}^J T_jq_j^2.
\]

The upper bound is correct. It applies to every finite prefix with \(S_J\le S\), every nonnegative \(\varepsilon\), and both directions:

\[
\delta_J(\varepsilon)
\le \frac14\exp\left((e^{1/\sigma^2}-1)S-\varepsilon\right).
\]

The changed patient must have contribution norm at most one for every step and every history. The bound on the other patients is unnecessary.

The lower construction assigns a fixed unit vector to the changed patient and zero to everyone else. It gives

\[
\delta_J(\varepsilon)\ge
1-(1+e^\varepsilon)\exp(-c(\sigma)S_J)
\]

in both directions for every real \(\varepsilon\).

The positivity theorem for \(c(\sigma)\) requires positive noise. The divergence theorem requires nonsummability of \(T_jq_j^2\). These conditions are sufficient and consistent.

The convergence result is existential in its data construction. An algorithm that always outputs data-independent noise has zero divergence for every schedule.

The public schedule is essential. The formal statements compare the same sampling probabilities and step counts on the two datasets.

### 4.2. The cohort is finite in the formal model

**R:7–8,26–31,474–483,729–733. D:29,315,423,428–430,441.**

`U` has a `Fintype` instance. Every run uses a `Finset U`. Within a run, membership is fixed.

A later arrival can be represented by contributions that are zero until its arrival. This models any specified finite collection of arrivals.

A single fixed finite universe cannot contain one distinct new cohort of \(n_0>0\) patients every year forever.

The numerical growth schedule is a public sequence of rates. Lean does not require that the actual cardinality of the active cohort equal \(jn_0\).

The bounds are uniform over finite universes. This supports the intended finite-prefix interpretation for growing cohorts. An infinite patient population and the law of an infinite observation sequence have not been constructed in this file.

**Replacement for R:7–8,26 and D:315,423,441**

> For each finite release horizon, represent all patients who participate by that horizon in a finite universe. Give later arrivals zero contributions before they join. A public plan specifies the rates for every version. The bounds hold uniformly over finite horizons and finite cohorts.

**Replacement for D:428**

> Each patient is sampled independently as one unit. The upper bound requires that the changed patient's contribution have norm at most one at every step and every history.

**Replacement for R:67–68 and D:429**

> These theorems require identical sampling rates and step counts on the two neighbouring datasets. A schedule computed from the actual cohort size can violate this condition.

The existing categorical claim that neighbouring datasets necessarily have different rates whenever actual size is used is false. A size-dependent rule can be constant over an interval.

### 4.3. The observer and the meaning of a finite budget

**R:11–14,24,61–65,90–91. D:29,46,421,423,435–436,457,463,473.**

The observer receives every noisy sum. A published model computed from these sums and public inputs inherits the upper bound.

A lower bound for the noisy-sum transcript does not automatically transfer to an arbitrary published model. A constant model is a simple counterexample.

The document gives the full observer condition in D:423 and D:463. The short descriptions need it too.

A finite budget here means that for every positive target \(\delta\), there is a finite \(\varepsilon\) valid at every finite horizon. It does not imply pure DP.

**Replacement for R:7–14 and D:29,421**

> For fixed public rates and step counts and common positive Gaussian noise, a finite sum \(\sum_jT_jq_j^2\) gives one approximate-DP bound for every finite transcript of noisy sums. If the sum diverges, a constructed patient-level add/remove pair has transcript divergence tending to one at every fixed real \(\varepsilon\).

**Replacement for D:435–436**

> If the sum is finite, every target \(\delta>0\) admits a finite \(\varepsilon\) that works at every finite horizon. If it diverges, the fixed-unit-vector example eventually violates every fixed budget with \(\delta<1\) for the full noisy-sum observer.

The distinction between fixed steps and fixed epochs depends on the growth rate.

For example, \(q_j=1/2\) and \(T_j=1\) give a divergent sum. Fixed steps alone do not suffice.

For \(q_j=1/j^2\) and \(T_j=j^2\), every version has one expected epoch and the sum converges.

**Replacement for D:46,473**

> With a fixed nominal batch size, fixed positive Gaussian noise and public rates \(q_j=B/(jn_0)\), a constant number of steps per version gives a uniform approximate-DP budget. A positive lower bound on expected epochs per version gives a divergent worst-case privacy cost for the full transcript.

**Replacement for R:61–65 and D:457**

> Linear growth of the planned cohort gives summable squared rates for a constant step count. With a fixed expected epoch count, the relevant sum is proportional to \(\sum_jq_j\). Quadratic planned growth therefore permits a finite budget. The upper bound allows an initial model computed from earlier releases and does not require a warm start.

### 4.4. The likelihood ratios and constants

**R:35–47,76–84,115–124,217–219,305–346,397–425. D:437,439,464–465.**

For \(\sigma>0\), the scalar likelihood ratio is

\[
L_q(x)=1+q\left(\exp((x-1/2)/\sigma^2)-1\right).
\]

Under \(N(0,\sigma^2)\),

\[
E[L_q^2]=1+q^2(e^{1/\sigma^2}-1).
\]

The order-two statement is exact.

The definition of `affinityConst` agrees with the proof description. The closed lower bound

\[
c(\sigma)\ge\frac{(1-e^{-1/(2\sigma^2)})^2}{16}
\]

is valid. The upper comparison \(c(\sigma)\le(e^{1/\sigma^2}-1)/8\) follows immediately from the denominator being at least four.

The local definition comments require some precision.

**Replacement for R:115–121**

> For positive \(\sigma\), `shiftRatio` is the likelihood ratio of \(N(1,\sigma^2)\) against \(N(0,\sigma^2)\). For \(q\in[0,1]\), `rateRatio` is the corresponding sampled likelihood ratio. `affinityConst` is defined from the positive-noise likelihood ratio.

At \(\sigma=0\), the two Gaussian point masses are mutually singular. The real expression using Lean's division convention remains defined.

**Replacement for R:305**

> The centred Gaussian assigns probability at least one half to the closed half-line \(x\le0\).

This matches the actual inequality and covers zero variance.

**Replacement for R:829–830**

> For positive \(B,n_0,\sigma\), the displayed series has the stated closed form. It represents the sampled Gaussian order-two cost when \(B\le n_0\).

`hasSum_order_two_cost` accepts \(B>n_0\) as an analytic identity. Some early values of `linearRate` then exceed one.

### 4.5. The phrase about quadratic cost needs a named quantity

**D:439.**

The document says that the cost of one step is approximately proportional to \(q^2\) for small \(q\).

This is correct for the order-two Rényi divergence.

It fails as a general statement about the privacy curve. At \(\varepsilon=0\), the scalar sampled Gaussian pair has total variation

\[
q\operatorname{TV}(N(1,\sigma^2),N(0,\sigma^2)),
\]

which is exactly linear in \(q\).

**Replacement for D:439**

> With fixed positive noise, the one-step order-two Rényi cost is \(\log(1+q^2(e^{1/\sigma^2}-1))\). For small \(q\), this is approximately \((e^{1/\sigma^2}-1)q^2\).

### 4.6. The closed form and numerical checks

**R:50–57,70–72,92–94,796–850,869–875,899–922. D:443–465.**

The linear schedule in Lean uses zero-based indexing. Its `linearRate B n₀ j` is \(B/((j+1)n_0)\). The document correctly uses one-based indexing.

For \(0<B\le n_0\), define

\[
x=\frac{B}{n_0}\sqrt{e^{1/\sigma^2}-1}.
\]

The product identity gives total order-two cost

\[
T\log\frac{\sinh(\pi x)}{\pi x}.
\]

The factor \(1/4\) in the conversion to approximate DP is correct.

For \(n_0=10000,B=500,\sigma=1,T=1000\), I obtained \(x=0.06554162472\).

| Versions | Constant steps | 50 expected epochs |
|---:|---:|---:|
| 1 | 4.286504370 | 4.286504370 |
| 10 | 6.647387670 | 12.570960555 |
| 100 | 7.013448515 | 22.272378260 |
| 10000 | 7.055761940 | 42.033600478 |
| All finite horizons | 7.056191489 | Divergent |

The second schedule has \(T_j=1000j\), since \(q_j=0.05/j\). Its expected epoch count is exactly 50.

At \(\delta=10^{-5}\), the constant-step bound gives

\[
\varepsilon=7.056191489-\log(4\times10^{-5})
=17.182822593.
\]

The document's 17.2 is correct.

At \(\sigma=1\), independent numerical integration gives

| Quantity | Recomputed value |
|---|---:|
| Closed lower bound on \(c(1)\) | 0.00967613261 |
| \(c(1)\) | 0.09075007184 |
| \(e-1\) | 1.71828182846 |
| Ratio \((e-1)/c(1)\) | 18.93422004 |

I also checked the large-noise approximations.

| \(\sigma\) | \(64\sigma^4\) times the closed lower bound | \(8\sigma^2c(\sigma)\) |
|---:|---:|---:|
| 10 | 0.995015 | 0.962152 |
| 100 | 0.999950 | 0.996032 |
| 1000 | 0.9999995 | 0.999601 |

These support the stated approximations.

The local wording at R:94 uses equality for rounded decimals.

**Replacement for R:94**

> Numerical values are \(c(1)\approx0.0908\) and \(e-1\approx1.718\).

The document attributes some computations to previous reports. These numbers can stand on their independent calculation.

**Replacement for D:448,455**

> The second schedule uses 50 expected epochs per version, giving \(T_j=1000j\). The table reports numerical order-two Rényi costs. For the constant-step schedule, the infinite-series bound gives approximately \(\varepsilon=17.2\) at \(\delta=10^{-5}\).

### 4.7. Sharpness and the open questions

**R:90–94. D:464–465,957.**

The two explicit exponential estimates have different constants. The text is correct about that gap.

There is already an exact answer for the worst-case finite-transcript curve in the imported library.

`DPLean/OneDirection/DPSGD.lean:201–223` contains `dpsgd_one_direction` and `dpsgd_remove_reached`. Together they establish the exact worst-case curve for the fixed public step schedule at every nonnegative \(\varepsilon\).

`dpsgd_remove_reached` uses a singleton dataset and its empty neighbour. It attains the scalar remove curve using one fixed gradient rule for every \(\varepsilon\).

The result applies directly with the step count `stepsUpTo T J`, rates `versionRate T r`, constant norm bound one and constant noise.

R:513–526 independently identifies the scalar projected laws of `soloGrad`.

The document's open question about matching bounds can therefore be read too broadly.

**Replacement for R:92–94 and D:464**

> The explicit order-two upper bound and affinity lower bound have different constants. Their coefficients differ by a factor of at least eight. The imported `dpsgd_remove_reached` theorem identifies the exact worst-case finite-transcript curve through the scalar product pair.

The sentence at D:464 about the lower bound being unusable for estimating a dangerous horizon is also too strong. It gives a sufficient horizon for a specified violation.

For a target \(\delta_0<1\), the example exceeds it as soon as

\[
S_J>
\frac{\log((1+e^\varepsilon)/(1-\delta_0))}{c(\sigma)}.
\]

**Replacement for the final sentence of D:464**

> The lower bound gives a sufficient horizon for the constructed example to exceed a specified budget. The actual crossing can occur earlier.

D:465 correctly gives the threshold for the simple exponential upper bound to fall below one. That threshold is specific to the displayed estimate.

**Replacement for D:957**

> Remaining questions include tractable sharp estimates of the scalar product curve, varying noise schedules, specified model-only release mechanisms, and schedules computed from private cohort sizes. The exact worst-case curve for a finite public schedule and release of all noisy sums is already known.

### 4.8. Earlier work

**R:97–105. D:325,459,935.**

The general attribution to classical product-measure methods is appropriate.

I could not access the full original 1948 article in HTML. The bibliographic reference and the affinity criterion are reproduced in [arXiv 2004.06442v2, Proposition 2.1 and reference 7](https://arxiv.org/html/2004.06442). The criterion concerns independent product measures.

The constructed lower example has independent coordinates. The adaptive upper bound requires the additional dominating-pair argument.

I verified the following precedents.

* [arXiv 1908.10530v1, §3.3, Case I](https://arxiv.org/html/1908.10530) gives the integer-order sampled Gaussian moment calculation. Its order-two specialisation gives \(1+q^2(e^{1/\sigma^2}-1)\).
* [arXiv 2106.08567v3, Theorem 10](https://arxiv.org/html/2106.08567) gives adaptive composition of dominating pairs.
* [arXiv 1909.01502v2, §§4.2–4.3, Theorems 4.2–4.3](https://arxiv.org/html/1909.01502) gives block-level accounting and retirement of exhausted blocks.
* [arXiv 2203.03594v1, Algorithms 1–4, Theorems 1 and 4](https://arxiv.org/html/2203.03594v1) gives continual private model release with output perturbation. The proof of Theorem 1 uses a geometric series. The combined base-model and continual-release algorithms have a stated cost of at most \(2\varepsilon\).
* [arXiv 1803.06416v1, §3.1.2, Theorem 10](https://arxiv.org/html/1803.06416) schedules repeated private analyses on growing databases with decreasing per-epoch budgets.
* [arXiv 2207.12831v1, Definition 3](https://arxiv.org/html/2207.12831) explicitly studies a uniform privacy budget for successive model releases over an indefinitely growing stream of tasks.

I did not find the exact repeated-version criterion with this persistent-patient construction and this \(T_jq_j^2\) schedule in the sources searched.

**Replacement for R:99–105 and D:459,935**

> Finite budgets for continuing model release are partly known. Earlier examples include block composition in arXiv 1909.01502, continual output perturbation in arXiv 2203.03594, growing-database schedules in arXiv 1803.06416 and lifelong privacy in arXiv 2207.12831. The present criterion follows easily from the sampled Gaussian second moment, adaptive composition of dominating pairs and the classical product-affinity argument. We did not find this precise DP-SGD schedule criterion and persistent-patient lower construction in the sources searched.

## 5. Numerical labelling and differences between the texts

### 5.1. Numbers outside Lean

The following numerical or analytic claims need explicit identification.

| Location | Claim | Finding |
|---|---|---|
| I:97–107 | Ratio examples, small-mean example, 0.718 and 0.63 | Already labelled numerical. The small-mean interpretation needs correction. |
| D:243 | 99, 100, 99000 and 3150 | Correctly labelled numerical. |
| D:272–279 | Ratio-rule table and full-batch example | Already labelled numerical. |
| D:288 | Factor of five and zero-contribution claim | Labelled numerical. The latter fails for the full observer. |
| J:38–39 | \(G=1\) and \(G\ge3\) extensions | Correctly identified as outside Lean. Analytic arguments are available. |
| J:43–44 | \(C=0.055,n=128,2nC\approx14\) | Missing an explicit numerical label. Exact arithmetic gives 14.08. |
| J:48–50 | Stabiliser bound and stronger whitening construction | Both outside Lean. The stabiliser bound needs a reward range. The universal whitening construction has an analytic proof. |
| J:283–284 | Singleton equality example | Identified as outside Lean. The displayed witness uses \(G=2\). |
| D:342 | Nine zeros, one added one, mean 0.1 | Missing numerical label. |
| D:364 | Means 0.5 and 0.75 | Intermediate arithmetic for the Lean witness. The theorem explicitly certifies the updates \(C,-2C\) and change \(3C\). |
| D:374–375 | Raw-score illustration and stabiliser formula | The illustration is labelled numerical. The second formula needs the stated range restriction. |
| R:40–41,70–72,92–94 | Asymptotic approximations, example costs and constants | Already identified as numerical or outside Lean. |
| D:446–455,464 | Version costs, 17.2 and constants | Correctly labelled numerical. |
| D:457 | Quadratic planned growth | Correctly identified as a hand calculation. |

**Replacement for D:364**

> Numerical details of the Lean example. The means are 0.5 and 0.75. `centreThenClip_two_prompts` proves that the updates are \(C\) and \(-2C\), with change \(3C\).

I independently checked the sensitivity constructions for \(n=2,3,5,10,128\) and \(G=1,2,3,4,5,8\), where applicable. I also enumerated reward arrays on a five-point grid for the single-rollout calculation through \(n=6\).

The existence of numerical checks does not certify a general formula. The analytic arguments above address the informal universal claims.

### 5.2. Differences between module docstrings and the document

| File | Difference | Assessment |
|---|---|---|
| I:67–73 versus D:270 | The document omits the direction and the exact pattern-moment formula. | Material qualification missing. |
| I:104–105 versus D:237–290 | The document omits the aligned \(N=50000\) example giving 0.63. | Harmless omission. |
| I:60–66 versus D:267–269 | The docstring explicitly permits unrestricted common-record norms. | The document is less precise. |
| J:20–24 versus D:337–351 | The document omits both deviation denominators. | Material difference. |
| J:49–50 versus D:375 | The stronger odd-\(n\) whitening construction appears only in the module. | Harmless omission once the module claim is justified. |
| J:51–55 versus D:358–362 | The document supplies the reward restriction for Gaussian rules (a) and (c). | The module's Gaussian paragraph needs the same qualification. |
| R:26,31 versus D:423–430 | The document omits the finite-universe representation and appears to bound all patient contributions. | The document describes a narrower contribution class and a broader growth model. |
| R:40–41 versus D:464 | The document omits the large-noise approximations. | Harmless omission. |
| R:70–72 versus D:446–455 | The document adds the fixed-epoch costs and the privacy conversion. | All added numbers reproduce. |

### 5.3. Section 7 and publication history

**D:974–977,987–991,995–996,1000.**

I checked the theorem inventory directly against the supplied files.

| Item | Reported lines | Actual lines | Listed theorem names found |
|---|---:|---:|---:|
| I4 | 1352 | 1352 | 17 of 17 |
| J1 | 1075 | 1075 | 19 of 19 |
| J3 | 928 | 928 | 18 of 18 |

The reported build-task count of 9230 and the global theorem count of 21472 are outside the supplied verification facts. I could not independently reproduce those counts.

The statements about previous reviews and their completeness are historical claims. The underlying reports were unavailable. D:39 and D:1000 also contain a time-sensitive statement about audit status.

**Replacement for D:39,991,1000, limited to audit status**

> The audit history records the reviewers, dates and files examined. This document distinguishes formal verification, numerical checks and independent comparison with the cited papers.

**Replacement for D:995–996, limited to the three audited items**

> I4 studies fixed-length Poisson-sampled training with release of all noisy sums. J1 studies one add/remove prompt update with fixed rollout arrays. J3 studies every finite prefix of a public Poisson-sampling schedule, with patient-level add/remove adjacency and release of all noisy sums.

## 6. Lean tests requested

I did not run these tests. The file checks the unrestricted pattern-moment definition, the empty adjacency class at \(N=0\), and the direct specialisation of the imported exact-attainment theorem to version schedules.

```lean
import DPLean.Sampling.PrivateSamplingRate
import DPLean.PostTraining.RewardBaselines
import DPLean.Sampling.RepeatedVersions

open MeasureTheory
open scoped ENNReal NNReal

open DPLean
open DPLean.PrivateRate
open DPLean.RewardBaseline
open DPLean.RepeatedVersions

example (a b : Unit → Bool) (h : a ≠ b) :
    patternMoment (Measure.dirac a) (Measure.dirac b) = 0 := by
  classical
  unfold patternMoment
  refine Finset.sum_eq_zero ?_
  intro z _
  by_cases ha : a = z
  · subst z
    simp [measureReal_def, h, Ne.symm h]
  · simp [measureReal_def, ha, Ne.symm ha]

example :
    Sens
      (AddRemove (BoundedBatch 0))
      (-1 : ℝ)
      (fun a : Batch Unit ℝ 2 =>
        centreThenClip 1 a.prompts a.reward a.score) := by
  simpa using
    (sens_centreThenClip
      (ι := Unit) (E := ℝ) (G := 2)
      (N := 0) (C := 1) zero_le_one)

example (T : ℕ → ℕ) (r : ℕ → ℝ)
    (hr : ∀ j, r j ≤ 1)
    (σ : ℝ≥0) (hσ : σ ≠ 0) (J : ℕ) :
    ∃ (g : ∀ t : ℕ, (Fin t → ℝ) → Unit → ℝ)
      (hg : ∀ t u, Measurable fun h => g t h u)
      (D : Finset Unit) (u : Unit),
      u ∈ D ∧
      (∀ t h v, ‖g t h v‖ ≤ (1 : ℝ)) ∧
      ∀ ε : ℝ,
        hockeyStick ε
          (versionRun T r σ g hg J D)
          (versionRun T r σ g hg J (D.erase u)) =
        removeCurve
          (fun k => ENNReal.ofReal (versionRate T r k))
          (fun _ => 1)
          (fun _ => σ)
          (stepsUpTo T J) ε := by
  exact dpsgd_remove_reached
    (U := Unit) (e := (1 : ℝ))
    (q := fun k => ENNReal.ofReal (versionRate T r k))
    (σ := fun _ => σ)
    (C := fun _ => 1)
    (by simp)
    (fun k => ENNReal.ofReal_le_one.2 (hr (versionOf T k)))
    (fun _ => hσ)
    (fun _ => zero_le_one)
    (stepsUpTo T J)
```

The second test concerns J:955–958. At \(N=0\), `sens_centreThenClip` gives a negative sensitivity bound because there are no adjacent bounded batches. This is a vacuous edge case of the auxiliary theorem. The main GDP equivalence excludes it through \(N\ge2\).

**Replacement for J:955**

> For bounded batches with \(N\ge1\), this theorem gives the sensitivity upper bound \((2N-1)C\). At \(N=0\), the adjacency relation is empty.

## 7. Verification limits

I read the relevant HTML sections of all the arXiv papers explicitly cited for I4, J1 and J3. I could not read the original 1948 article through the available HTML service. I checked its cited criterion through a later HTML exposition.

I did not inspect another copy of the library, its repository, previous audit reports, or external program repositories. I did not independently verify historical claims about which code or reports were read on earlier dates.

The numerical results are independent floating-point computations. They are not interval-certified bounds. The two numerical scripts and their checks are confined to `work/`. No supplied source or document was modified.