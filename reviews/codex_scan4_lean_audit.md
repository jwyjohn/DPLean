# codex review (lean audit), 23 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names (`scan4_*.md`, `scan3_*.md`), the files in `scratch/` and other working files are not in this repository. The findings were applied after the review. The line numbers (M, R, C) refer to working versions of `docs/离散高斯、解码、抽样率与审计.md`, `README.md` and `docs/文献对照.md` at the time of the review; they differ from the line numbers in this repository.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Finding |
|---|---|---|
| G1 to G4, Lean | OK | The scalar law, randomized tests, sharp unit shift and signed bound agree. |
| Gaussian prose | PROBLEM | The exact answer for every integer shift is already in the paper notes. |
| H1 to H3, Lean | OK | Both costs are sharp over the full box. Product sharpness is existential. |
| H4 and H5, Lean | OK | Matched temperatures exist. The quantifiers and stochastic order are correct. |
| Selection prose | PROBLEM | Several endpoint claims and the unrestricted large vocabulary claim fail. |
| J1 to J3, Lean | OK | The noise factor, direction, positive δ domain and strict cutoff are correct. |
| Sampling prose | PROBLEM | The zero boundary and earlier multi-step counterexamples matter. |
| L1 and L2 | OK with remark | The hypotheses on payoffs and the distinction between means and observations matter. |
| L3 | OK with remark | The Lean optimum for independence concerns product guessing channels. |
| Audit prose | PROBLEM | Local access permits shared errors. A sample mean cannot certify ε. |
| Numerical tables | PROBLEM | Two entries round incorrectly. The Gaussian table agrees throughout. |
| Literature and paper results | PROBLEM | Several statements omit hypotheses or overstate the cited evidence. |
| Module documentation | PROBLEM | Two formulas and several domains need corrections. All named targets exist. |
| File map and provenance | OK with remark | The modules resolve. The verification and authorship claims need qualification. |

M denotes `docs/离散高斯、解码、抽样率与审计.md`, R denotes `README.md`, and C denotes `docs/文献对照.md`. Review names refer to `reviews/codex_scan4_*_check.md`. Numbers following these labels are lines.

## High severity

**1. An observed average is insufficient evidence.** M19, 314, 352, 356 and R234 to 237. Even a constant guesser at ε = 0 can guess every bit correctly with positive probability. State the null model, the prespecified statistic and the significance level. Invert `userAudit_tail_le` for a one-run confidence bound. Label M352 as an inversion of a known population expectation. For an exact mean of 2.42 out of four, the user threshold gives ε ≥ 1.00176246 approximately. The record threshold gives log(2.42/1.58) ≈ 0.426343. Rounding that up to a certified lower bound of 0.43 is invalid. A rounded mean loses further information.

**2. Local access does not imply independence.** M37, 372, 379, R238, `UserLevelIndependent.lean` lines 6 to 13 and `UserLevelExample.lean` line 15. Use M477's definition throughout. Conditional on the two secrets, the joint guess law must factor as `P₁(g₁|s₁) P₂(g₂|s₂)`. Each `IsChannel3` requires nonnegative rows summing to one and every ordered singleton inequality with factor three. `indepMech` releases these guesses. Independent local outputs and local postprocessing reduce to this model. Shared mixtures also obey the bound when every conditional product satisfies these DP constraints.

With a hidden common seed, draw a four-bit error mask. Give each mask with c zero bits weight `(1,1,3,3,9)[c]/44`. Each user XORs just their own bits and mask. Changing one user alters c by at most two. Every ratio is at most three. The success probability is `(6·3 + 4·3 + 9)/44 = 39/44`. I checked every ordered neighboring pair and guess exactly. Even local marginals permit this example.

The wider claim about **independent correctness counts** is true on paper. Fix one marginal. The payoff for the other is the increasing function `Pr(C₂ ≥ 2 − c)`. L1 with the unused factor one bounds it by a threshold law. Optimize the second marginal the same way. The distinct laws are `(1,2,1)/4`, `(1,6,3)/10` and `(1,2,3)/6`. The middle law twice gives the maximum 87/100. See new 234 to 256. Identify 0.87 as the unsafe calibration for unrestricted mechanisms. The optimizing count law is nonbinomial. Independent record randomized response gives a conservative `Bin(4,3/4)` tail of 243/256 here.

**3. Two open questions have existing answers.**

* M126, 404, 442, C227 and R548. Put the exact scalar answer in the paper results. For n = |D|, let `W(j) = g(j) − g(j−n)`. Its increment is `d(j+1) − d(j−n+1)`. G2 puts the maximum at j = r for n = 2r+1 and at r−1 and r for n = 2r > 0. Hence `μ(2r+1) = 2g(r)` and `μ(2r) = g(r)+g(r−1)`. For n ≥ 2, `n/σ < μ(n) < nμ*` always. The zero shift costs zero. See `scan4_discrete_gaussian.md` lines 107 to 112 and dgauss 446 to 478. Lean gives the window criterion, the unit optimum and the general upper bound. Specify those in R548. Separate sharp vector, sum and sampling questions.
* M17, 253, 304 to 305, 445, R408 and C327. `DPLean.Literature.conjecture_one_fails_steps_small_delta_nondegenerate` allows every K ≥ 2, T ≥ 1, ε ≥ 0 and arbitrarily small positive δ by choosing p. Both infima are positive and finite. `conjecture_one_fails_steps_nondegenerate` gives some δ for each fixed interior p. See `ElsUlsInterior.lean` lines 337 and 377. Describe M253 as two earlier TV cases. Use R377's combined practical conditions for the remaining question. They include a fixed ordinary rate, many steps, δ far below `1−(1−p)^T`, moderate ε and appreciable noise.

**4. J3 requires positive δ.** M17, 32 to 34, 285 to 299, 475 and `UserSamplingAllRates.lean` lines 15 to 20. Keep M287's K ≥ 2, 0 < p < 1 and δ > 0 everywhere. Write q = 1−(1−p)^K. `tvNoise` is the real infimum over positive feasible noise. Feasibility for δ > 0 follows from continuity and the zero limit at infinite noise. For δ = 0 both sets are empty. Lean's real infima are then zero, so strict comparison fails despite δ < q. The older extended-real convention gives infinity on empty sets.

For 0 < δ < p both infima are positive and finite. For p ≤ δ < q only ULS has infimum zero. For δ ≥ q both are zero. Every positive noise works in the zero-infimum cases here. Zero itself lies outside the defining set. For K = 1 or p equal to zero or one the scaled comparison is equality for positive δ. R408 and C327 state the new iff correctly. In R406 confine the half-rate restriction to `tvNoise_binomial_gt`. Its interval follows since q > 1/2 at p = 1/2. At small p only the portion with δ ≥ q loses strictness.

**5. Threshold optimization requires monotonicity.** M35, 326 to 340 and `UserLevel.lean` lines 12 to 20. Require ε ≥ 0 and nondecreasing h for the optimization and `thresholdMax_one`. Require nonnegative factors for the product bound. For k = 1, exp ε = 3 and h(c) = 1[c = 0], the best upper threshold gives 1/2. Flipped randomized response gives 3/4. Specify that the maximum density relative to the fair binomial is at most exp ε times the minimum.

**6. Selection endpoints change the conclusions.** M15, 27 to 31, 159 to 175, 209 to 229, R225 to 229 and the five `Box*` headers. State a fixed nonempty finite candidate set, τ > 0 and 0 ≤ D ≤ R. Require V ≥ 2 for `pfLaw_box_iff` and positive-budget existence. Use b > 0 for strict improvement over 2b and V ≥ 2 as well for H3. At V = 1 both laws are constant. At D = 0 both costs vanish and matching them leaves temperatures arbitrary. Use R > 0, 0 < ρ ≤ 1 and positive A,B for H4 and H5.

At V = 2 the one-good and one-bad vectors coincide up to relabeling. Softmax wins for 1/2 < ρ < 1. At ρ = 1 the endpoint probabilities tie. Restore M219's exceptions in R229. For V ≥ 3, H4 disproves universal PF dominance above half. The opposite witness in M229 has a paper proof at ρ = 1 only (decode 903 to 927). Label the other one-good comparisons numerical. Use weak dominance below and at half. Constant scores tie.

## Medium severity

**7. Large vocabularies.** M205, R230 and R250. The exact gap is `2b − ε_SM = log(1 + (exp(2b)−1)/(1+(V−1)exp(a)))`. The approximation holds as V grows at fixed a,b. Require the fraction to be small and the denominator to be dominated by its second term. At V = 50000 and a = b = 20, the costs are 30.819655 and 30.819727 against 40. Remove the claim that only small candidate sets can benefit.

**8. Two module formulas.**

* `Cell.lean` lines 6 to 14, M101 to 106 and 424. Require δ > 0. K(c) is the truncated normal log MGF **plus** log cellMass(0,δ). At zero the log MGF vanishes. Specify the third **central** moment under tilting. Cite [Almanidis, Qian and Sickles, p. 8](https://www.uh.edu/~cmurray/TCE15/Papers/Almanidis.pdf#page=8) for the sign. The GHS analogy alone gives no strictness here. The counterexample shows that symmetry and log concavity are insufficient. It does not establish necessity of a quadratic proof.
* `BinomialTVRatio.lean` lines 16 to 19 and 486 to 487, M271. For h equal to the actual shift gain, the derivative is `−E[D(J)]/p²`. Delete κ or define a normalized h. State the multiplier for the relevant threshold in [a/(2K), a/2]. Line 192 uses one formula. Lines 196, 203 and 216 still split cases in J. Say that one choice works throughout.

**9. Gaussian interpretation and prior art.** M13, 41, 61, 69 to 73, 82, 114 to 120, 143 to 151, 421 to 425, R219 to 222, 240, 250, C227 and the `Basic`, `Tradeoff` and `Centre` headers.

* Restrict underestimation to the sharp scalar GDP parameter. [Canonne, Kamath and Steinke, Theorem 4](https://arxiv.org/pdf/2004.00010) give the shared zCDP guarantee. [Census TopDown §6.1](https://arxiv.org/pdf/2204.08986) supports actual use. [Distributed discrete Gaussian aggregation](https://arxiv.org/pdf/2102.06387) uses modular arithmetic, quantization and sums. Avoid universal claims about secure aggregation, typical LLM scales or widespread use of an invalid GDP calibration. Equal-width cells describe rounding a continuous Gaussian. For general exactness, witnesses against every smaller parameter suffice. A single attaining pair is stronger.
* [Awan and Ramasethu, Examples 8 and 10](https://www.jmlr.org/papers/volume25/23-1624/23-1624.pdf) state the failure and identify the central test. Their numerical check is at σ = 1. Reserve the all-scale proof and every-cell strengthening for G3. [Su, Su and Wang, Theorem A.7](https://arxiv.org/html/2410.09296v4) supplies positive-shift tradeoff knots and interpolation. G4's reduction follows.
* [Chen, Pandey and Awan §4](https://arxiv.org/pdf/2611.01218) identify a direct guarantee as unavailable to their knowledge. Describe a research direction. They did not formulate G1 to G3 individually. Their Theorem 7 yields an indirect strict bound below 2/σ via zCDP. [Guo et al., Appendix A.4, Lemma 4](https://arxiv.org/html/2507.19116v3) **state** 3/σ in this specialization. Flag the proof limitations in dgauss 966 to 992. Equation (47) fails at zero since F(0) > 1/2. Intermediate test sizes require randomization. Avoid calling both bounds established direct analyses.

**10. Selection scope and sources.** M177 to 190, 236, 426 to 430, 473, R227, 240 and `BoxSoftmax`, `BoxPermuteFlip`.

* `prod_softmax_le` bounds each fixed token path given adjacent score pairs along its common prefixes. `prod_softmax_attains` constructs score arrays for a constant path at any chosen item. Specify the existential choice of arrays. No joint decoder law or attainment for every fixed decoder follows.
* [SynTF, Theorem 3.4](https://arxiv.org/pdf/1805.00904) gives the full-range upper bound. [McKenna and Sheldon, Proposition 2 and discussion after Theorem 1](https://arxiv.org/pdf/2010.12603) essentially give the first PF branch. At D = R the opposite corners also give the answer readily. Limit the search claim to the general second branch. Cite [Ding et al., Theorem 5](https://arxiv.org/pdf/2105.07260) for the exponential noisy maximum representation behind the integral. Use scaled sᵢ = scoreᵢ/τ there. McKenna and Sheldon Theorem 2 and [Zhao, Li and Wang](https://arxiv.org/html/2402.05864v3) compare at common temperature.
* Replace M236's blanket endorsement with the domains in decode B, E, F and G. The closed envelope and composition reduction require V = 2 or `2(a−b) ≥ log(2(V−1)/(V−2))` for V > 2. Handle b = 0 separately. Keep distinct tail labels at V = 2, a = b. Hidden best of n uses independent draws from a public law and private clipped rewards. At n ≥ 2 and b > 0 no positive event attains the class supremum. Disjoint private top-k supports use D > 0 and V ≥ 2k. The nucleus cutoff `1/(1+exp(−b))` is sharp for even V and b > 0. Overlap alone cannot ensure pure DP.

**11. Fixed noise and literature limits.** M295, 299 to 306, 407, 431 to 436, R373, 408 and `UserSamplingAllRates.lean` lines 19 to 20.

* J1 extends strictness below half. `stepTV_lt_elsTV_of_half_le` handles higher rates directly. M302 to 305 retain the main limits required by cross 686 to 753. Explicitly compare one-step δ at ELS noise Kσ and ULS noise σ. The unique positive crossing applies to remove and the symmetric maximum. ELS remains weakly worse for add alone. Positive-ε calibration in general remains unresolved. Label R373 as the scope of the Lean sufficient condition. For fixed K,p the crossing diverges as σ decreases to zero.
* [Charles et al. §3, Figures 2 and 9](https://arxiv.org/html/2407.07737v1) support the comparison at matched maximal groups and equal clipping norms. Give K = 32, T = 1000, N = 1024 and δ = 10⁻⁶. Keep the preprint qualification in R395. M306 should distinguish the scout's access from cross 1330 to 1342. The latter checked the abstract and published excerpts. [Jiang et al., Theorem 4.1](https://arxiv.org/pdf/2408.09943) concerns Rényi accounting. Neither this nor [Ganesh](https://arxiv.org/html/2401.10294v2) establishes J1 in the passages checked.
* M436 needs the hypotheses of cross 508 to 521 and 1418 to 1459. For finite nonnegative shifts with common Gaussian variance, the weight difference starts positive at zero and has exactly three nonempty sign blocks +, −, +. Remove the initial equality interval through the smaller zero mass before applying [Continuable Intelligence, Lemma 11](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/blob/main/problems/subsampled-gaussian-privacy/lean/SubsampledGaussian/Crossing.lean). Arbitrary privacy curves have no such guarantee.

**12. Audit scope and precedent.** M19, 316 to 324, 338, 362, 382 to 392, 433 to 434, 446, R234 to 240 and `UserLevel.lean`.

* Specify pure replacement of one whole user, independent fair bits and guessing all bits. Do not equate this adjacency with unrestricted user insertion or deletion. Improvement over record accounting can be weak. At k = 1 the record statement is correct. Independent randomized response attains the bound. [Steinke, Nasr and Jagielski, Proposition 5.1](https://arxiv.org/pdf/2305.08846) condition on output and earlier secrets. Their paper also covers extensions. Avoid characterizing all previous audits as record-only.
* Cite [Delbaen, Theorems 3 and 4](https://arxiv.org/pdf/1307.5881) in the module. For a discrete tied level the fractional objective has an endpoint optimum. [Mahloujifar, Melis and Chaudhuri, Theorem 9](https://arxiv.org/pdf/2410.22235) scores exact bucket guesses. The Hamming payoff distinction is sound. L1 and L2 are short deductions with this background.
* `userAudit_prod_attained` asserts existence. Independence belongs to its construction, as M338 says. `userAudit_tail_le_chernoff` holds separately for each λ ≥ 0. The optimized infimum and the recursion's weak advantage are paper deductions. Equality is possible. Describe the open tail problem as a general formula or efficient characterization. A finite linear program already gives the optimum for fixed pure-DP parameters.

**13. Paper results need precise statements.** M148 to 149 and 399 to 411. Keep the paper-only label for the extensions.

* M403 to 404. Both scalar bounds hold. For independent equal-scale coordinates and integer queries with ℓ₂ sensitivity Δ, the bound is Δμ*. Adaptive composition gives `√(Σ Δₜ² μ*(σₜ)²)` with deterministic bounds valid at every history. Credit [Dong, Roth and Su, Corollary 3.3](https://arxiv.org/pdf/1905.02383) for composition. Limit the novelty claim to the constant.
* M405. Use the remove direction for Poisson-sampled Gaussian noise at fixed real order α > 1. The log moment satisfies `F(rq,s/r) ≤ rF(q,s)` for s = 1/σ², r ≥ 1 and rq ≤ 1. Actual step counts must be integral. This fixes expected epochs. C5 covers integer ratios.
* M406 and 411. In optim 662 to 755 and 877 to 1094, fix T, total sampling rate and summed remove Rényi budget. Minimize equally weighted normalized variance `Σ σₜ²/qₜ²`. The counterexample fixes total **squared** signal-to-noise ratio `Σ qₜ²/σₜ²` while jointly varying rates and noise. At constant rate uniform noise still works for that criterion.
* M408. State that the circular third likelihood moment is at most the nested one in the remove direction for T = bM, identity covariance structure, aligned unit inputs, independent sampler replicas and 1 ≤ K ≤ M/2. See cross 755 onward.
* M409. [Papernot and Steinke, Proposition 17](https://arxiv.org/pdf/2110.03620) already give worst-case nε for fixed positive n. The random-count result follows readily from Lemma 7 and Appendix D.3. Specify independent identically distributed pure-DP runs, fixed scoring and tie handling, K independent of data and results, positive probability of K > 0 and a separate failure symbol for zero runs.

## Numerical and documentation corrections

**14. Recomputed values.** M132 to 138, 198 to 205, 303, 346 to 352, 364, 376 and R222, 236.

* All Gaussian entries agree. In row order μ* is approximately 2.488381904, 1.045760120, 0.505325436, 0.200334505 and 0.100041703. The first excess is 24.419%. Cite the strict cubic paper bound in dgauss 671 to 724 for the uniform claim below 0.2% at σ ≥ 5.
* M201. Replace softmax 3.609 with **3.608**. The value is 3.608459823. M203's apparent tie is rounding. Softmax is 3.999854934.
* M349. Replace the record value 5.849 with **5.848**. The value is 5.848468629. Other table entries agree. R236's 2.42 and 2.92 are approximations to 2.419239537 and 2.924234315. M364 gives 0.041566753 and 0.195339709 at λ ≈ 0.183902 for the latter. M376 rounds correctly.
* All seven fixed-noise roots agree with cross 722 to 734. The range is approximately 0.00008942655 to 0.05765944. Use this range in the sampling header. M303 is a coarse approximation. R360 to 362 also checks out. The respective remove values are 0.499633205 and 0.651889461.

**15. Provenance and reproducibility.** M41 to 43, 232, 271, 406, 479 to 481 and R250. Keep search and publication-risk assessments explicitly qualitative. The reports record additional partial access beyond the four named services. Credit the original ρ = 1 reversal to scouting, the interior reversal and H5 paper argument to decode, and the all-real-order schedule proof to optim. The L3 values appear in `scan3_auditing.md` and `scan4_new_areas.md` line 142. The rational argument appears in new 173 to 256. The files alone cannot authenticate the model version or division of Lean authorship.

M479 has six grouped `*Check.lean` files under `scratch/night5/check/`. Say so. Specify finite grids for exhaustive tests. Decode 388 gives 401, 101 and 41 points per coordinate. I could not reproduce the historical 40000-case maximum of 5 × 10⁻¹⁴ or identify the 80000-case protocol. Give the seeds, parameter grids and error metric. My separate 40000-vector recursive PF test found a maximum positive H5 CDF excess of 5.55 × 10⁻¹⁷.

R546 to 549 and 618 to 624 resolve. Add the unit-shift and one-step TV qualifiers to R548 to 549. Outside those rows, R5, 24 and 522's 4195 is reproducible as a line count that includes 11 prose matches, including `Literature/Audit.lean` line 281. Use a declaration count before labeling it a theorem count.

## Statement checks

**Gaussian.** M23 to 26, 88 to 124 and 471. For a = 1/σ > 0, `dgWeight`, `dgNorm` and `dgMass` normalize exp(−(ak)²/2) over the integers. `dgCDF` includes j and lies strictly inside (0,1). `dgLevel`, `dgStep` and `dgMuStar` use the correct probit, consecutive difference and central length. `dgMeasure` sums the point masses. `dgShift` maps x to x+D. Translate away the common query value. Exactness for a particular query requires a realized shift.

`Indist` bounds Q(S) by the Gaussian power curve at P(S). `indist_gdp_iff_test` includes every measurable randomized test for μ ≥ 0. `Indist.gdp_symm` gives reversal for probability laws. `SymIndist` explicitly requires both directions. In M90 and `Tradeoff.lean` lines 8 to 14 specify μ ≥ 0 and natural D ≥ 1 cast to integers. `indist_gdp_dgShift_iff` and its primed reverse give the same windows. The central tight tests are output > 0 forward and ≤ 0 reverse. Both unit iff statements even allow arbitrary real μ. G2 and G3 have the stated strictness. `symIndist_gdp_dgShift` uses the absolute real cast of nonzero signed D. Correct M26 accordingly.

**Selection.** `softmax_eq_expMech`, symmetric `BoxAdj`, `pfAccept` and recursive `pfLaw` implement the stated mechanisms. A maximizer accepts surely. Singleton inequalities sum to events and swapping inputs gives both directions. `boxEps` and `pfEps` match the formulas. Exactness concerns the full box. For ρ = D/R and s in [0,1], compare scores As and Bs at costs `boxEps V A (ρ*A)` and `pfEps V B (ρ*B)`. Both existence lemmas give positive scales for every positive budget. `pf_dominates_iff` quantifies over every matched pair and every s for V ≥ 3. No uniqueness is needed. The lower-tail inequality for every real cutoff is precisely usual stochastic dominance, including ties. The expectation theorem uses the common unscaled scores.

**Sampling.** M257 to 279 and R282 to 292. `binomWeight` mixes the normalized shifts j/(Kσ). `mixTV` integrates half the absolute likelihood-ratio difference from one. At ε = 0 add and remove coincide. The ELS raw shift is j ≤ K with noise Kσ. ULS uses a Bernoulli unit shift with noise σ. This matches Conjecture 1 with equal maximal groups K and equal rates. J1 and `mul_le_elsTV` include p = 1. J2 gives strict separation for interior rates and finite a > 0, and convergence to q as a tends to infinity. J3 places K on the ULS infimum.

**Auditing.** `userCorrect` counts matches. `UserSecretDP` tests every replacement and measurable event. `auditMean` averages over uniform secret arrays and measurable guess fibers. `thresholdVal` normalizes the tilt, `thresholdMax` includes thresholds 0 through k+1, and `auditRec` uses the correct terminal indicator. `userAudit_tail_two_le` covers arbitrary measurable outputs. Its attainment theorem gives 39/44. `userSecretDP_indepMech`, `indep_tail_two_le` and `indep_tail_two_attained` validate the product optimum. `auditRec_two` and `userAudit_tail_two_lt_auditRec` give the strict gap to 89/100.

All fourteen modules and M454 to 467's theorem names resolve. I ran `Statements.lean`, `numerical_audit.py` and `finite_checks.py` under `scratch/night5/codex_lean/`. I relied on the supplied build and axiom audit. I found no vacuous advertised Lean result.