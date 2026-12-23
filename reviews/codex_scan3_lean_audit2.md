# codex review (lean audit 2), 23 December 2026

> Note for this repository: this is the original text of the review. The files in `scratch/` and other working files that it names are not in this repository. Links to them were removed. The findings were applied after the review. The line numbers refer to the version of `docs/提取风险与凸序定理.md` at the time of the review.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Finding |
|---|---|---|
| Frustrated.lean, E1 | OK | The scalar policy beats every fixed triple in every finite dimension. |
| SamplerOrder.lean, law and families | OK with remark | The probability interpretation requires a nonempty family. |
| SamplerOrder.lean, E3 | OK | Both polynomials and all four strict comparisons match K3. |
| CircularNested.lean, E2 | OK | The counts, weak order, strict range and bound transfer match K2. |
| Maximum.lean, A1 | OK | The risk maximum is attained for each depth. |
| Maximum.lean, B1′ and B3 | OK | Short lists are covered. Discovery gives a law and exact membership. |
| ConvexOrderKL.lean | OK with remark | The KL forms cover C2, upper C3, D1 and the floor. |
| FixedEpochs.lean, C5 | OK with remark | The scaling is correct. Order one gives equality of first moments. |
| Document §§0 to 3 | PROBLEM | The fixed background, uniform sharpness and discovery claims need limits. |
| Document §§4 and 5 | PROBLEM | C5 overstates the divergence result. The exclusivity claim about D2 is false. |
| Document §6 | PROBLEM | E1 uses rounded numbers as exact values. The banded noise cutoff is wrong. |
| Document §7 | PROBLEM | Several sources establish related results with different hypotheses. |
| Document §§8 and 9 | OK with remark | Separate paper deductions, numerical checks and formal statements. |

## High severity

### 1. D2 does not characterize the rates

Lines 34, 341 to 347, 360, 488. Also `UserSamplingConjecture.lean` lines 14 to 19. `tvNoise_binomial_gt` proves the full interval at `p = 1/2`. Line 347 claims exclusivity. In fact every `1/2 ≤ p < 1` works for every `K ≥ 2` and `0 < δ < 1/2`.

Here is a paper check. Set `a = 1/σ > 0`, `X = Binomial(K,p)/K` and `h(x) = Φ(a(x − 1/2))`. At the standardized threshold `a/2`, ELS has tail probability `E h(X)`. ULS has the value at p of the chord joining the endpoints of h. Both null tails are identical.

The difference between h and its chord is antisymmetric about 1/2. It is nonnegative on the upper half by concavity there. Each upper binomial atom has at least the mass of its reflection. Thus ELS matches or beats the optimal ULS test at this threshold. The ELS likelihood there is `E exp(a² X(1−X)/2) > 1`. Lowering the threshold slightly strictly improves ELS. The strict TV comparison holds at every positive scale. ULS TV decreases continuously from p to zero. The continuity and feasibility argument of line 354 now gives the strict infimum gap for every `0 < δ < p`.

**Fix.** State the proved rate and drop exclusivity. For the small-rate example specify `K = 2`. The two TV bounds are 0.01 and 0.0199. At `K = 11`, ELS TV tends to `1 − 0.99¹¹ > 0.1` as noise vanishes. The example needs K. Keep line 345's distinction between fixed scales, local intervals and arbitrarily small budgets. Repeat it in line 34. Line 360 can rule out a small-δ restriction alone. D2 supplies no universal exclusion zone near zero ε. With variable p, `DPLean.Literature.conjecture_one_fails_steps_small_delta_nondegenerate` even allows any fixed positive ε.

### 2. C5 compares moments. The training interpretation needs conditions

Lines 32, 276 to 285, 490, 520. Also `FixedEpochs.lean` lines 6 to 13, 180 to 186 and 218 to 222.

`mixMoment_rotate_le` takes product weights and `c²+d²=1`. Normalize both weight lists for independent shifts. `binomial_mixMoment_sqrt_le` bounds the moment of the normalized sum with shift `a J/√r`, where `J ∼ Binomial(r,q)`. Its `r=0` case is algebraic. Lean defines division by zero as zero. The normalized sum interpretation requires positive r.

`stepMoment_fixed_epochs` gives `stepMoment (a/√r) α (rq) ≤ (stepMoment a α q)^r`. `stepMoment_pow_fixed_epochs` compares powers T and rT. With `a=1/σ` the new noise is exactly `√r σ`. Use integer `r ≥ 1`, natural T, `0 ≤ q ≤ 1/r` and `σ > 0`. The cases `r=1`, `q=0` or `T=0` give equality in the power comparison.

**Fix.** State independent repetitions under both hypotheses. The moment claim holds for real `α ≥ 1`. Taking logs gives the remove-direction divergence claim for `α > 1`. At one the comparison is `1 ≤ 1`. A KL conclusion needs separate reasoning, such as KL data processing for the sum and the count convex order. These files contain no C5 entropy theorem. Line 520 correctly flags independence. Put it in §4.3 too.

Equal epochs means equal expected participation `rTq`. For fixed population, clipping and constant learning rate η, let `B > 0` be the expected small batch. Divide noisy sums by B and rB respectively. With independent noise and learning rate rη, cumulative injected variance per coordinate is `rT(ησ/B)² = T(rη√r σ/(rB))²` in unit clipping scale. This calculation says nothing about noise propagated through later gradients or an optimizer. At zero rate the averaging interpretation is undefined.

Restrict line 490 to real `r > 1` and specify compatible step counts or a per-epoch inequality. At `r=1/2, T=2, q=σ=1, α=2`, the proposed extension would require `(1+(e²−1)/4)² ≤ e`, which is false.

### 3. A fixed public background preserves the optimum

Lines 13, 23, 41, 56 to 64, 104 to 119, 147, 162 to 166, 518. `DPLean.Extraction.ext` adds k copies to a common multiset. Existing copies may already be present. `exists_mechanism` uses empty background and one mechanism per feasible allocation for all z and k. `IsTradeoff.continuousOn` covers both endpoints. `exists_isGreatest_ext` gives a feasible value with membership and maximality over mechanisms and backgrounds. Together with `exists_mechanism` this gives both maxima. The optimizer may depend on k.

Line 165 is false for the stated public multiset model. For any prescribed B apply the empty-background witness to `D − B`, using truncated multiset subtraction. One insertion changes the residual by at most one insertion. Identical residuals satisfy privacy since `g(t) ≥ t`. On `B + replicate k z` the residual is exactly the planted multiset.

**Fix.** Reserve possible loss for restrictions such as an unknown random background or restricted releases. State the public prefix, conditional prior and a common attack with no access to the secret. A release may encode the list for exact queries. This is the reduction connecting the finite game to Definition 3.3. Shared records and patient examples require a common null reachable in k edits for the upper bound. Attainment needs distinguishable plantings. `measure_ext_le` assumes the supplied `Indist c Q (P z)`, measurable list fibers and a pointwise budget. Supply the iterated curve and include attack randomness in the experiment.

### 4. B3 counts disjoint outcomes under one law

Lines 27, 202 to 209, 464. `Discoverable` uses `p ≤ 1−(1−q(z))^n`. Condition on one released model. Fix one prompt and sampling rule. Draw independently n times. Count mutually exclusive exact completions. With different prompts a model can deterministically supply many secrets even for `n=p=1`. Overlapping matches also break the count.

**Fix.** State these conditions and `n ≥ 1`, `0 < p ≤ 1`. The cap is `min(N,⌊1/q₀⌋)`. `card_discoverable_mul_le` bounds any qualifying set. `discoverable_uniform_iff` gives `IsLaw` and the equivalence for every z for each nonempty set within the cap. Equality of optimal risks remains a paper deduction. It needs exact probability access and permission to release and reuse the uniform law on a padded attack list. [Hayes et al., Definition 3.1](https://arxiv.org/html/2410.19482v3) gives the independent sampling experiment.

## Medium severity

### 5. E1 has the correct experiment and a strict gap

Lines 19, 35, 42, 368 to 376, 382 to 412, 522. `meanKernel`, `meanRun` and `adaptiveRun` append fresh standard Gaussian noise at scale one. `frusWith` mixes three complete runs with weights 1/3. The schedule is hidden and independent of the noises. `frusWithout` has zero means. The conditional shifts of `frusMean₁`, `frusMean₂`, `frusMean₃` are respectively

`(x₁,−x₁,x₁/2)`, `(0,x₂(y₁),x₂(y₁)/2)`, `(0,0,x₃(y₁,y₂))`.

The second input uses the same history coordinate twice. The third is jointly measurable. `frusWith` itself imposes measurability only. `frusFixed` uses constants. `frus_fixed_renyi` imposes all three norm bounds. `frusAdapt` uses 1, −1 and `frusPolicy`, whose absolute value is one and whose tie at 1/2 selects +1. It ignores the second output. The scalar comparison is fair since the fixed theorem includes ℝ. In any positive dimension the scalar example also embeds along one axis with independent unused noise. That embedding is a paper observation.

`frus_fixed_moment`, `frus_fixed_le`, `frusFixedBound_lt_adaptValue` and `frus_adapt_moment` give a direct strict comparison. The private lemma `frusWith_ac` supplies absolute continuity. Thus `frus_adapt_not_renyi` witnesses a violation of the moment bound itself at `ε = log frusFixedBound`. The formulas on lines 401 and 403 match the earlier report.

**Fix.** Write `frusFixedBound ≈ 2.753933862561` and `frusAdaptValue ≈ 2.804336226035`. Use `≤ 2.754` for a decimal upper bound. Line 394 rounds down. The literal inequality follows from the sharper paper result, beyond the displayed Lean bound. Line 395 needs approximation. The paper maximum in positive dimensions is `(D+2(exp(3/4)+2 cosh(1/2)))/9 ≈ 2.715651612926`. Line 412 needs approximation too. In `Frustrated.lean` line 569 write `Φ(1/2) ≈ 0.6915`.

On line 405 the sign favors the cross term with component 1 or 2. The third input acts only in component 3. On lines 42 and 409 say the fixed supremum can underestimate the adaptive remove-direction second moment. Loose upper bounds can still work. Mixed signs alone do not force a gap.

### 6. E3 has a truncated column and an exact crossover

Lines 37, 433 to 445. `pairMoment_linFam_four` and `pairMoment_nestedFam_four` give `(3t²+4t+2)/9` and `(t²+1)/2`. Nested minus linear is `(3t−5)(t−1)/18`. The strict ranges of `nested_lt_lin_four` and `lin_lt_nested_four` are correct. There is a tie at 5/3.

`bandC` is the identity plus the first lower diagonal. Column nine has just one 1. There is no wrap. `gramMoment_band_circ` and `gramMoment_band_nested` have coefficient lists in ascending powers `(32,130,102,46,14)/324` and `(4,38,30,2,7)/81`. Circular minus Nested is `(t−1)²(8+5t−7t²)/162`. At `t=5/4` the values are `61171/41472` and `30559/20736`. The gap is `53/41472`.

**Fix.** Correct line 439's last column. On line 443 use `t₀=(5+√249)/14 ≈ 1.484266702719`. For `t=exp(1/σ²)`, `band_nested_lt_circ` applies exactly on `1<t<t₀`, equivalently `σ>1/√ln(t₀) ≈ 1.591274011097`. At equality the moments tie. Above t₀, `band_circ_lt_nested` applies. The condition `t<1.484` suffices in the physical range. It is stricter than the exact cutoff. At `σ=1.591`, t is about 1.484469 and the order reverses. Correct the equivalence in `SamplerOrder.lean` line 307 too.

### 7. B1′ can coincide with B1

Lines 25, 174 to 186, 486. `replace_ext_le` bounds every supported list in every row, including zero-prior rows. At `κ=m/N` the general condition uses N. `replace_uniform_le_of_budget` uses N−1 and allows at most m entries. `replace_uniform_iff` gives both directions for `IsTradeoff g`, `1 ≤ m < N` and `m/N ≤ x ≤ 1`. The baseline is feasible. The necessity lemma alone allows `N=1,m=0`. Its divisions then yield zero in Lean. This case is outside the equivalence.

**Fix.** Say “can be strictly stronger” on line 186 and in `Replace.lean` lines 8 to 12. The 3/4 versus 5/8 example is correct. For the identity curve both bounds give `x ≤ m/N`. Give the domains in `Maximum.lean` lines 169 to 170 too. In line 486 the paper threshold concerns all priors with baseline at most `κ₀`, variable alphabets and budgets. For interior `κ₀,τ`, universal safety at τ requires and suffices that `τ(1−κ₀) ≥ g(κ₀(1−τ))`. Equality is safe. A fixed nonuniform prior is a different question. B2 already covers one guess under approximate DP.

### 8. Literature attributions

* Lines 42, 368 to 378, 410. Describe `CG+Z` as the strategy transcript. Its Z has independent entries. For invertible C, `G+C⁻¹Z` exhibits correlated noise. [Denisov et al., Theorem 2.1](https://arxiv.org/pdf/2202.08312) transfers approximate DP, zCDP and GDP under a full-rank lower triangular query, Gaussian factorization and neighboring-stream sensitivity bound. [Choquette-Choo et al., Lemma 4.5](https://arxiv.org/html/2310.15526v2) gives domination by fixed row norm bounds. For nonnegative C use `C1_S`. `adaptive_mixture_le` gives both hockey-stick inequalities. [Che and Xu](https://arxiv.org/abs/2609.01944), Lemma 2.1, use the entrywise product of the noise-scaled strategy Gram and the input Gram. Mention both. The full-feedback extension is the question after that lemma.
* Lines 411 and 473. Attribute the comparison against every fixed strategy to the finite-alphabet report by Vats. The earlier referee report supports posterior sign switching against specific shuffle comparators for Mausberg and Shmalo. Narrow line 411 accordingly. Keep the Zenodo reading limit. Lines 474 to 476 match the earlier K2 and K3 verdicts. Cite Che and Xu, Lemma 3.1, for the moment identity.
* Lines 455 to 458. Separate the common-reference upper bound from the simultaneous construction. Kurri et al. give the allocation objective after choosing the gain. [Dobriban et al., §3.1](https://arxiv.org/pdf/1504.02935) optimize an unweighted sum of powers with varying means. A2 has prior weights and a common mean. Call this a related optimization.
* Lines 460 to 464. [Theorem 5.1 of arXiv 2603.12142](https://arxiv.org/pdf/2603.12142) bounds reconstruction advantage. Its proof supplies a pair argument. For the uniform one-guess upper bound cite [Lemma 11 of arXiv 2410.22235](https://arxiv.org/pdf/2410.22235) with the whole output space. Its upper endpoint gives B1′ at `m=1`. Remark 5.4 concerns the universal replacement threshold. Limit the B2 search claim to the general positive-δ formula and B3 to the cap and converse. The earlier extraction report identifies a binary precedent for B2 and the published sampling calculation for B3.
* Lines 44, 274, 465 to 471. The integer moment identity is published. Replacing independent copies one at a time yields the convex-order deduction. [Birrell et al., Theorem 3.1 and Corollary 3.2](https://arxiv.org/pdf/2007.03814) exclude order one. Use the KL variational formula there. [Räisä et al., §§5 and 6](https://arxiv.org/html/2402.03990v3) give conditional one-step calibration and an asymptotic calibrated ratio tending to one. [Kalinin](https://arxiv.org/html/2409.04636v1) proves their sufficient condition. [Fontana and Semeraro, §5](https://arxiv.org/pdf/2205.12744) cover the count extrema. [Hoeffding's 1956 comparison](https://arxiv.org/pdf/1908.10024) assumes independent trials. Cite it for the C5 count step.

## Lower severity and scope

### 9. Sampler laws and E2 endpoints

Lines 36, 416 to 429, 445, 523. For nonempty F, `samplerMix C F a` averages product normals with mean `a C1_S` and identity covariance. Use a hidden uniform S, aligned unit scalar contributions, zero background and `a=1/σ` for finite `σ>0`. The formula permits any real matrix. Causality requires a lower triangular one. `samplerRatio` averages products of shifted densities relative to noise. `samplerMix_eq_withDensity` gives absolute continuity. `lintegral_rnDeriv_samplerMix_sq` gives `gramMoment` for independent ordered pairs. Line 523 also needs `gramMoment_one` for `pairMoment` at `C=I`.

**Fix.** Qualify the sampler descriptions in `SamplerOrder.lean` lines 7 to 13, 27 to 42 and 189 with `F.Nonempty`. For empty F the measure, ratio and both moments are zero. `renyiLE_two_samplerMix_iff` still holds for every ε because `RenyiLE` checks absolute continuity and the bound `M₂ ≤ exp ε` without checking mass. A family containing just the empty schedule instead gives pure noise and moment one.

`linFam` tests the forward gap. `circFam` also tests the complementary gap. The guard `i<j` makes subtraction safe. For `T=bM`, `b≥1`, `1≤K≤M`, every Nested set identifies its residue uniquely. Each has probability `1/(b choose(M,K))` under either description. This matches [McKenna and Ganesh](https://arxiv.org/abs/2610.12712), Algorithms 1 and 2 and Appendix B.2. Use retention one in the generalized version. Unequal class sizes can invalidate the equivalence.

**Fix.** Print those integer domains and positive noise on lines 416 to 425. Put `A=T−K(b−1)`. With `Kb≤T`, `A≥K`. `card_circFam_mul` gives `K·card=T·choose(A−1,K−1)`. Divide after multiplication. `card_circFam_superset_le` gives the upper bound `choose(A−j,K−j)` for `1≤j≤K`. Empty J has inclusion probability one. Sets larger than K have probability zero. No relevant natural subtraction truncates.

`pairMoment_circ_le_nested` allows `t≥1`. `pairMoment_circ_lt_nested` requires `t>1, b≥2, 2≤K<M`. This is exact. With `K=1` both laws are uniform on singletons. With `K=M` every gap is b. With `b=1` all K-subsets qualify. At `t=1` both moments are one. `renyiLE_two_circ_of_nested` transfers a weak remove-direction bound, including at zero signal. The strict statement is about moments.

### 10. Extraction details

* Lines 24, 64, 83 to 96, 129 to 137. Take the top `min(m,N)` masses. For uniform sharpness require positive m. Use `μ≥0` and GDP endpoint values 0 and 1. Use the quantile only inside the interval. Add `μ>0`, positive prior masses, `k≥1`, `1≤m<N` and the level equation to the A2 overview. The body has the correct signs and `kμ`. Include positive m in the comment on `exists_gdp_level`.
* Lines 123 to 125, 164. Finish the one-fractional-coordinate case by Bernoulli inclusion. For a null hit use `condIn` concentrated on the singleton. For a null miss use `condOut` concentrated on the empty list. Use `R_z(a_z)=Q`. Different positive leaders cannot be adjacent. `two_point_curveClose` correctly uses consecutive weights b and `g(b)`. At `m=0` the formula fails precisely when `k>0` and `g(0)>0` for a probability prior. Qualify `Attain.lean` line 11 too.
* Lines 26, 190 to 198, 501 to 506. Restrict S to nonempty sets in the overview. `oneGuess_le`, `exists_oneGuess` and `isGreatest_oneGuess` jointly justify the maximum, including δ equal to one. B1 and B2 use pairwise private channels. For identifiable planted inputs, assigning one permitted row elsewhere extends them globally. The comment on `alloc_le_of_slope` needs feasibility of the proposed optimizer.

### 11. Convex order, KL and calibration

* Lines 15, 17, 28 to 33, 217 to 254, 519 to 520. Use weak inequalities for finite scalar shifts with independent standard Gaussian noise. Use real orders above one and separate KL. The comparison concerns the shifted mixture against pure noise. An arbitrary training transcript requires a reduction. For probability weights `mixRatio` is the positive density L of `mixGauss` relative to Q. `mixEntropy` integrates `L log L` under Q. The integrability estimates in `mixEntropy_le_of_convexLE` justify KL in this direction. There is no separate KL predicate identification here. `ConvexLE` alone does not enforce probability weights. The numerical reversals illustrate failure of general extensions.
* Lines 258 to 264, 302 to 304. Require `c>0`, fixed population and clipping, and expected batch normalization. `convexLE_rate` orders larger rate below smaller rate. `stepEntropy a q` uses shifts 0 and a with weights `1−q` and q. `stepEntropy_le_of_rate_le` gives the Bernoulli KL comparison. Independent KL adds by the log likelihood product rule. First moments alone cannot give it. Cite the entropy theorem alongside `stepMoment_le_of_rate_le` in `ConvexOrderLimits.lean` lines 13 to 15. C4 correctly concerns one step at zero ε.
* Lines 30, 287 to 296. Use distinct records, hidden count J, common scalar contribution and fixed reference noise. Remove the unrestricted worst-gradient claim. Realize each count law by a uniform subset conditional on J. Each marginal is `E[J]/k=p`. At integral kp the minimizing count is constant. `mixEntropy_le_all_together` gives upper C3. The lower `two_point_le_mixMoment` has no entropy counterpart here. Qualify `ConvexOrderKL.lean` line 13 accordingly. `mixEntropy_unit` and `sq_div_two_le_mixEntropy` give the floor at fixed mean. Uniqueness is a paper claim up to almost sure equality.
* Lines 317 to 337, 349 to 354, 521. [Charles et al., §3](https://arxiv.org/html/2407.07737v1) use independent product pairs for calibration. Lemma 1 compares one step in the remove direction. Standardizing by Kσ and σ gives shifts `aj/K` and `a Bernoulli(p)`. `convexLE_binomial` and `binomial_mixEntropy_le` cover positive integer K and both rate endpoints. Cite the latter for KL in `UserSamplingConjecture.lean` line 14. For D2 the units are correct. Add that ELS TV tends to zero at large noise. Scaling preserves both event suprema. At zero ε both equal TV. This identifies the nonempty positive-scale infima mathematically. `tvNoise` uses real `sInf`, which gives zero on the empty set.

### 12. Status and verification

Lines 39, 48, 323, 451, 472 to 480, 489 to 493, 525. Limit Lean status to the indicated declarations. The conference-version statement comes from the December 21 reading recorded in README §4.8. The search reports support scoped negative findings. They do not certify priority. The vector argument assumes bounded shifts and positive definite noise covariance. Sign balance concerns hidden exogenous schedules and remove moments at integer orders at least two. O7(b) compares fixed allocation with fixed Poisson sampling. The earlier order-three and order-four grid is accurately described.

Earlier findings 1 and 6 are closed. Finding 2 is closed formally, with the sharpness qualification in §7 above. Finding 3's nonempty converse is closed. Its experiment needs §4 above. Finding 4's independent noise and equal contributions are explicit. The remaining limits are in §11. Finding 5 remains open in the prose on lines 34 and 347. Finding 7's two-point step is correct. Its boundary cases need §10. Finding 8's denominator and advertised KL specializations are covered, subject to §§2 and 11. Finding 9's floor and independent-product caveat are present. Finding 10's units and strict infimum argument are correct. The remaining calibration details are in §11.

Line numbers refer to the 525-line document. I checked the six sources, their supporting definitions, the earlier reports and the local texts of arXiv 2608.27782, 2609.01944 and 2610.12712. `Checks.lean` passed against the existing compiled modules. `check_examples.py` checked the E1 values, 84 E2 triples with 30 strict cases, and the E3 coefficients and cutoffs. The earlier `check_tables.py` reproduced the other numerical examples to their displayed precision. Decimal checks are numerical. I used the supplied build and axiom results.