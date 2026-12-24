# codex review (lean audit 2), 23 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names (`scan4_*.md`, `scan3_*.md`), the files in `scratch/` and other working files are not in this repository. The findings were applied after the review. The line numbers (M, R, C) refer to working versions of `docs/离散高斯、解码、抽样率与审计.md`, `README.md` and `docs/文献对照.md` at the time of the review; they differ from the line numbers in this repository.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Finding |
|---|---|---|
| 1. Observed averages | PARTLY | M381 is correct. M341 still permits an invalid significance test. |
| 2. Local access and independence | PARTLY | The channel definition and shared mask are correct. M411 overstates necessity. |
| 3. Previously answered questions | PARTLY | Both open questions are corrected. M17 and M280 understate the earlier counterexamples. |
| 4. Positive δ | PARTLY | J3 is correct. M312 and M507 still need boundary qualifications. |
| 5. Monotone payoffs | PARTLY | The counterexample is correct. M359 overstates the hypotheses of the attainment theorem. |
| 6. Selection endpoints | PARTLY | The main statements are correct. The zero-sensitivity case and the two-item tie remain problematic. |
| 7. Large vocabularies | PARTLY | The formula and numerical row are correct. The practical conclusion remains too broad. |
| 8. Two module formulas | RESOLVED | Both the log MGF constant and the derivative formula are correct. |
| 9. Gaussian interpretation and prior art | PARTLY | The attribution is substantially correct. M176 remains too general. |
| 10. Selection scope and sources | PARTLY | The product quantifiers and references are correct. M263 still omits a boundary case. |
| 11. Fixed noise and literature | PARTLY | M330 is correct. R374 and M467 lack essential hypotheses. |
| 12. Audit scope and precedent | PARTLY | The adjacency and precedent are correct. R235 and M391 need corrections. |
| 13. Paper results | PARTLY | The principal formulas agree. M437, M440 and M442 need more precise quantifiers. |
| 14. Numerical corrections | RESOLVED | Both original rounding errors are fixed. All revised numerical tables agree. |
| 15. Provenance and reproducibility | PARTLY | The counts and seven check files agree. The historical H5 test remains unreproducible. |
| G5. Lean statements | RESOLVED | The definition and all nine theorem statements pass independent Lean checks. |
| G5. Exposition | PARTLY | M139, C227 and the Shift header need qualifications. |
| G5. Novelty | RESOLVED | The search claims stay within the earlier Gaussian review. |
| Verification counts | RESOLVED | 204 source files, 4,194 explicit theorem and lemma declarations, 7,948 audited theorems. |

M denotes `docs/离散高斯、解码、抽样率与审计.md`. R denotes `README.md`. C denotes `docs/文献对照.md`. All line numbers refer to the current files.

## G5. Independent statement checks

`Shift.lean` line 36 uses natural-number division. Both subtractions between indices occur in the integers. In particular, the second index can be negative.

The hypotheses and conclusions agree with Section 2.7 and R224.

| Declaration | Checked statement |
|---|---|
| `dgMuShift_one` | \(a>0\). \(\mu(1)=\mu_*\). |
| `dgMuShift_odd` | Every natural \(r\). \(\mu(2r+1)=2g(r)\). |
| `dgMuShift_even` | Every natural \(r\). \(\mu(2r)=g(r)+g(r-1)\). The subtraction is in ℤ. |
| `dgLevel_sub_le_dgMuShift` | Every integer endpoint and every natural window length, including zero. |
| `mul_lt_dgMuShift` | \(n\ge1\). \(na<\mu(n)\). |
| `dgMuShift_lt_mul` | \(n\ge2\). \(\mu(n)<n\mu_*\). |
| `dgMuShift_strictMono` | Strict monotonicity on all natural numbers. |
| `indist_gdp_dgShift_iff_dgMuShift` | \(a>0,\ \mu\ge0,\ D\in\mathbb N,\ D\ge1\). |
| `symIndist_gdp_dgShift_iff_dgMuShift` | \(a>0,\ \mu\ge0,\ D\in\mathbb Z,\ D\ne0\). The parameter uses `D.natAbs`. |

Each declaration has the required positive-\(a\) hypothesis.

For \(D=-n\), translating by \(n\) sends \((X,X-n)\) to \((X+n,X)\). Reversing the pair gives the positive-shift experiment. Translation by \(-n\) proves the converse. Lines 142 to 155 implement both implications correctly.

I also checked each individual direction of the negative-shift equivalence in Lean. Both pass.

The zero-shift parameter is zero by definition. The signed equivalence expressly excludes zero.

### Section 2.8, second table

Independent numerical recomputation gives the following values.

| σ | n | n/σ | μ(n) | nμ* |
|---:|---:|---:|---:|---:|
| 0.5 | 2 | 4 | 4.710450215 | 4.976763808 |
| 0.5 | 3 | 6 | 6.932518525 | 7.465145713 |
| 1 | 2 | 2 | 2.089873285 | 2.091520239 |
| 1 | 3 | 3 | 3.133986450 | 3.137280359 |
| 1 | 4 | 4 | 4.173977975 | 4.183040478 |
| 3 | 2 | 0.666666667 | 0.669782957 | 0.669783458 |

All six rows round correctly.

### Remaining G5 wording

**M139.** At \(n=1\), the upper comparison is equality.

Proposed sentence: “For \(n\ge2\), the exact parameter is strictly between \(n/\sigma\) and \(n\mu_*\). For \(n=1\), it equals \(\mu_*\).”

**C227.** The formula needs a nonnegative shift magnitude. Substituting the signed integer \(n=-1\) directly gives \(-\mu_*\).

Proposed sentence: “For an integer shift \(D\ne0\), put \(n=|D|\). The exact parameter is \(g(\lfloor n/2\rfloor)-g(\lfloor n/2\rfloor-n)\).”

**`Shift.lean` 9 to 17.** The header changes between signed and natural \(D\). The referenced window theorem takes a positive natural number.

Proposed sentence: “Let \(a=1/\sigma>0,\ \mu\ge0\), and \(n=|D|\ge1\). After translation and reversal when necessary, the criterion checks windows of \(n\) cells. Their maximum length is `dgMuShift a n`.”

**Novelty.** M42, M137, M452, R241 and `Shift.lean` 22 to 24 are consistent with `codex_scan4_dgauss_check.md` lines 7, 446 to 478 and 1146 to 1152. The earlier report already proves the formula on paper. It reports no matching statement in the literature searched. The present claims respect that distinction.

## Remaining findings from the first report

### 1. The significance test

**M341, M385.** The probability of the observed value can mean a point probability. That criterion is invalid.

For example, under zero DP with 256 independent fair secrets and a constant guesser, even the largest point probability is approximately 0.0498191. Comparing each observed point probability against 0.05 would reject every time.

The observed cutoff can be used in a prespecified upper-tail test.

Proposed sentence: “Prespecify the statistic, its upper-tail rejection rule and the significance level. For an observed count \(v\), evaluate the null upper bound on \(\Pr(C\ge v)\). Reject when this bound is below the significance level. Inverting these tests gives a confidence bound on ε.”

M381's exact-mean interpretation is correct. The two inversions give approximately 1.00176246 and 0.42634269.

### 2. Shared randomness

**M411, M509.** The example is correct. The conclusion that independent randomness is necessary is too strong.

The mask normalization is

\[
1+4+18+12+9=44.
\]

Changing one user changes the number of zero bits by at most two. I checked all 1,536 ordered neighboring-secret and output comparisons. The maximum likelihood ratio is exactly three.

The success probability is

\[
(18+12+9)/44=39/44.
\]

Shared randomness can also produce mixtures of admissible product channels. Every such mixture satisfies the \(87/100\) bound by linearity. Independence of the correctness counts separately suffices on paper.

Proposed sentence: “The product-channel hypothesis guarantees \(87/100\). Local access alone permits \(39/44\). Shared mixtures also satisfy \(87/100\) whenever each conditional product consists of admissible DP channels.”

**M413.** The new numerical comparison is correct.

\[
\Pr[\operatorname{Bin}(4,3/4)\ge2]
=1-\frac{1+12}{256}
=\frac{243}{256}.
\]

The record-level bound is valid and conservative. The final sentence should describe the existence of a counterexample at \(k=2\). The example alone establishes no universal strict gap for every \(k\ge2\).

### 3. Earlier counterexamples

**M17, M280.** Earlier counterexamples A and B already specialize to \(T=1,\varepsilon=0\), every \(K\ge2\) and every interior rate.

Writing \(q=1-(1-p)^K\), A covers \(p\le\delta<q\). B supplies some \(0<\delta<p\). See `ElsUlsSteps.lean` 89 and `ElsUlsInterior.lean` 337.

The earlier \(K=2\) result gives arbitrarily small positive tolerances at a fixed interior rate. See `ElsUlsInf.lean` 120 and 149.

Proposed sentence: “Earlier general counterexamples already covered part of the one-step TV regime. Two additional TV results treated \(K=2\) at every interior rate and \(p=1/2\) at every \(K\ge2\). J3 determines the complete interval.”

The revised practical open question in M476 and C327 is accurate.

### 4. Noise infima

**M312.** A smallest feasible positive noise need not exist.

Proposed sentence: “The calibrated noise is the infimum of the positive noise levels whose total variation distance is at most δ.”

**M318, M507, `UserSamplingAllRates.lean` 19 to 20.** Empty feasibility at zero tolerance requires positive sampling. At \(p=0\), every positive noise is feasible even for \(\delta=0\).

The preprint writes the infimum formulas. I found no explicit empty-set convention there. The earlier library definitions use extended nonnegative reals.

Proposed sentence: “For \(p>0\) and \(\delta=0\), both feasible sets are empty. Lean's real infimum gives zero. The extended-real convention gives infinity. At \(p=0\), both infima are zero because every positive noise works.”

M35, M314, R407, R409 and C327 state the principal comparison correctly.

### 5. Non-monotone payoffs

**M359 and `UserLevel.lean` 15 to 17.** The example is correct. The three upper-threshold values are \(1/2,1/4,1/2\). Reversed randomized response attains \(3/4\).

The concluding statement about all theorems is too broad. `userAudit_prod_attained` at line 329 accepts arbitrary real payoffs. `userAudit_prod_le` separately requires monotone nonnegative factors.

Proposed sentence: “Monotonicity is essential for the general optimization claim and `thresholdMax_one`. The product upper bound also requires nonnegative factors. The separate attainment theorem accepts arbitrary payoffs.”

### 6. Selection endpoints

**M15, M32, M255, R230.** The dominance claim requires \(0<D\le R\).

At \(D=0\), both exact costs vanish for arbitrary temperatures. For three items, scores \((0,1,1)\), \(A=10\) and \(B=1\), softmax selects the bad item with probability 0.00002270. PF selects it with probability 0.12262648. This violates the stated dominance.

Proposed sentence: “Assume \(R>0,\ 0<D\le R\) and positive temperatures. For \(0<D/R\le1/2\), PF weakly dominates softmax at matched exact parameters.”

**M256, R230.** The equality at \(V=2,\rho=1\) concerns the endpoint vector.

Take \(A=\log3,\ B=\log2\). Both exact costs equal \(\log3\). At score gap \(1/2\), the bad-item probabilities are

\[
\frac1{1+\sqrt3}\approx0.3660254,\qquad
\frac1{2\sqrt2}\approx0.3535534.
\]

`BoxReversal.lean` 221 to 223 confirms the narrower statement.

Proposed sentence: “For two items and \(D=R\), the two mechanisms give equal probabilities on the endpoint vector \((0,1)\).”

**`BoxReversal.lean` 8, 14.** This header still needs the original qualifications.

Proposed sentence: “Assume \(V\ge2\) and \(a=b>0\). The exact parameters differ at a common temperature. Each positive budget is attainable.”

### 7. Large vocabularies

**M232, R231, R251.** The exact softmax gap and the fixed-\(a,b\) asymptotic are correct.

The new row gives

\[
\varepsilon_{\rm SM}=30.819655234,\qquad
\varepsilon_{\rm PF}=30.819726757.
\]

Both round to 30.8197. Their fourth decimal digits differ before rounding.

Temperature alone does not determine the size of the improvement. The score range and allowed change enter through \(a,b\). The displayed exact gap concerns softmax.

Proposed sentence: “The softmax improvement is small when \((e^{2b}-1)/(1+(V-1)e^a)\) is small. At fixed \(a,b\), it tends to zero as \(V\) grows. Large improvements remain possible at \(V=50000\). The last row distinguishes the mechanisms at five decimal places.”

### 9. Gaussian interpretation

**M176.** The distributed mechanism cited at M70 has the described features. The sentence extends them to federated learning with secure aggregation generally.

Proposed sentence: “The distributed discrete Gaussian protocol of arXiv 2102.06387 uses quantization, modular aggregation and sums of independent discrete Gaussian noises. The scalar theorem does not analyze that protocol or its sampled variants.”

**R241.** The known sign concerns the third central moment.

Proposed sentence: “The sign of the third central moment of the tilted truncated normal law was already known.”

### 10. Selection scope

**M263.** The gap condition is correctly transcribed. The closed profile and composition formulas still need the positive-\(b\) qualification. At \(b=0\), the profile vanishes and one displayed branch in the research note becomes undefined.

Proposed sentence: “For \(b>0\), the review proves the closed profile and composition reduction under the stated gap condition. For \(b=0\), the profile is identically zero.”

The other paper results need their separate domains. Hidden best-of-\(n\) uses independent draws from a public law. For \(n\ge2,\ b>0\), the class supremum is unattained by any positive-probability event. Disjoint private top-\(k\) supports require \(D>0,\ V\ge2k\). The sharp nucleus threshold uses even \(V\) and \(b>0\).

### 11. Fixed noise and crossings

**M330.** The revised add-direction statement is correct. For \(K\ge2,\ 0<p<1,\ \sigma>0\), ELS has at least the ULS add divergence for every \(\varepsilon\ge0\). Strictness holds exactly when \(e^{-\varepsilon}>(1-p)^K\).

The remove and symmetric comparisons have the stated unique positive crossing. I recomputed all seven roots. Their range is 0.00008942655 to 0.05765943663.

**R374, `UserSamplingAllRates.lean` 22 to 25.** The unique crossing needs its own domain. The preceding Lean sufficient condition in R371 includes \(K=1\) and \(p=0\). These give equality throughout.

Proposed sentence: “For fixed \(K\ge2,\ 0<p<1,\ \sigma>0\), the one-step remove comparison has a unique positive crossing. For fixed \(K,p\) in this domain, the crossing tends to infinity as σ decreases to zero.”

**M467.** Finite nonnegative shifts and common variance alone are insufficient.

Proposed sentence: “For two finite nonnegative shift mixtures with common Gaussian variance, suppose the difference of their mixing weights is positive at zero and has exactly three nonempty sign blocks \(+,-,+\) in increasing shift order. After the initial equality interval ending at the smaller zero mass, the hockey-stick curves cross exactly once. A positive ε crossing additionally requires the appropriate strict TV comparison.”

See `codex_scan4_cross_check.md` lines 508 to 521, 592 to 634 and 1438 to 1459.

### 12. Audit scope

**R235.** The secret distribution and guessing rule are necessary.

Proposed sentence: “Every user has \(k\) independent fair secret bits. All users' bits are mutually independent. The auditor guesses every bit. The mechanism satisfies pure DP under replacement of one user's whole secret.”

**M391.** The optimized Chernoff expression uses an infimum. The minimum may fail to exist. For \(U=k=v=1\), the bound is \((e^{-\lambda}+e^\varepsilon)/(1+e^\varepsilon)\). Its infimum is approached only as \(\lambda\) tends to infinity.

Proposed sentence: “On paper, the recursion is bounded above by the infimum of the Chernoff bounds over all \(\lambda\ge0\). Equality is possible.”

### 13. Section 6

**M434 and M151.** The stated non-strict cubic inequality gives at most 0.2% at \(\sigma=5\). The earlier proof establishes strictness.

Proposed sentence: “For \(\sigma\ge1\), \(\mu_*<1/\sigma+1/(20\sigma^3)\). Consequently, the relative excess is below 0.2% for every \(\sigma\ge5\).”

**M437.** The schedule result needs the common order and admissible domain.

Proposed sentence: “For Poisson-sampled Gaussian steps at a fixed real order \(\alpha>1\), take \(0<q_t\le1,\ \sigma_t>0\). Fix the step count, total sampling rate and summed remove-direction Rényi budget. The constant schedule minimizes the equally weighted sum \(\sum_t\sigma_t^2/q_t^2\).”

**M440.** The exact cost concerns a worst case over admissible base laws. The score must be measurable on released outputs. Tie handling needs a fixed ordering refinement or independent randomization.

Proposed sentence: “The calculation gives the worst-case pure-DP cost over independent identically distributed base runs, with a fixed measurable output score and a fixed ordering refinement or independent tie breaking. The repetition count is independent of the data and results, with positive probability of a run and a separate failure output for zero runs.”

**M442.** The objective under the changed constraint is missing.

Proposed sentence: “At order two, a jointly constant schedule can fail to minimize summed remove divergence when total sampling rate and total squared signal-to-noise ratio are fixed. At constant sampling rate, uniform noise remains optimal for that criterion.”

M435, M436, M438 and M439 agree with the earlier paper proofs.

### 15. Historical verification

**M259.** The historical 40,000-vector calculation lacks its seed, sampling distributions and precise error statistic. The earlier independent script uses \(V=2,\ldots,5\), with seed 723. Its maximum positive CDF excess was \(5.55\times10^{-17}\). It cannot authenticate the separate historical calculation for \(V=2,\ldots,10\).

Proposed sentence: “The historical 40,000-vector check was supplementary. Its script and complete sampling protocol are unavailable. The H5 guarantee follows from the Lean proof.”

**M511.** There are exactly seven grouped check files. `ThresholdCheck.lean` restates theorem statements only.

Proposed sentence: “Seven grouped check files independently restate selected definitions and principal theorem statements.”

## README English sentence

**R5.** The zero shift has exact cost zero for both Gaussian mechanisms. The selection threshold equivalence needs \(V\ge3\). The sampling statement needs positive δ and interior rates. The auditing result uses product channels with local dependence.

Proposed replacement:

> The evening results of 23 December 2026 give the exact Gaussian-DP parameter for every nonzero integer shift of a scalar discrete Gaussian mechanism. It strictly exceeds the corresponding continuous Gaussian parameter. Awan and Ramasethu had already identified the failure of the unit-shift calibration \(1/\sigma\). We also give exact pure-DP costs for softmax and permute-and-flip on clipped scores. For \(V\ge3\) and \(0<D\le R\), universal PF dominance at matched exact budgets holds precisely when \(D/R\le1/2\). For one step, \(\varepsilon=0,\ K\ge2,\ 0<p<1\) and \(\delta>0\), we determine the exact failure interval of Conjecture 1 in arXiv:2407.07737v1. User-level auditing bounds follow from known results. An exact example shows that product channels using each user's own secrets can underestimate the worst-case tail probability.

## Primary-source checks

| Source | Verification |
|---|---|
| [Almanidis, Qian and Sickles, p. 8](https://www.uh.edu/~cmurray/TCE15/Papers/Almanidis.pdf#page=8) | Confirmed. Equation (7) and the following text give the skewness sign according to the truncation midpoint. |
| [Census TopDown, §6.1](https://arxiv.org/pdf/2204.08986) | Confirmed. The section explicitly describes use of the discrete Gaussian mechanism for TopDown. |
| [Distributed discrete Gaussian aggregation](https://arxiv.org/pdf/2102.06387) | Confirmed. The protocol includes discretization, secure modular summation and independent discrete Gaussian noises. |
| [Ding et al., Theorem 5](https://arxiv.org/pdf/2105.07260) | Confirmed. PF and report-noisy-max with exponential noise have identical output distributions. |
| [Dong, Roth and Su, Corollary 3.3](https://arxiv.org/pdf/1905.02383) | Confirmed. GDP composition gives the square root of the sum of squared parameters. Theorem 3.2 supplies the adaptive hypotheses. |
| [Papernot and Steinke, Proposition 17, Lemma 7 and Appendix D.3](https://arxiv.org/pdf/2110.03620) | Confirmed with qualification. Proposition 17 gives fixed-count worst-case \(n\varepsilon\). The random-count identity requires a deduction from the generating-function bound and tightness construction. |
| [Delbaen, Theorems 3 and 4](https://arxiv.org/pdf/1307.5881) | Confirmed with qualification. The results give extreme densities and the quantile representation on an atomless space. Discrete tied levels require the endpoint argument. |
| [Charles et al., §3, Figures 2 and 9, Appendix B](https://arxiv.org/html/2407.07737v1) | M331 needs qualification. Both figures give \(K=32,T=1000,N=1024\). Appendix B and Figure 9 explicitly give \(\delta=10^{-6}\). Figure 2 omits δ from its caption. The conjecture comparison uses the largest matched groups and equal clipping norms. |

## Verification record

I ran three independent checks under `scratch/night5/codex_lean2/`.

* `Verify.lean` checked G5, both negative-shift directions and all imported DPLean theorem axioms.
* `Count.lean` used Lean's parser to count explicit theorem and lemma declarations.
* `verify_numbers.py` recomputed the numerical comparisons, threshold examples, shared-mask inequalities and fixed-noise crossings.

The parser counted **204 files and 4,194 declarations** under `DPLean/`. The axiom audit counted **7,948 theorems**, with only `propext`, `Classical.choice` and `Quot.sound`.

I used the existing compiled library. I ran no build or dependency operation. All files I created are inside the permitted scratch directory.