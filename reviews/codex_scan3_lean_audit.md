# codex review (lean audit), 23 December 2026

> Note for this repository: this is the original text of the review. The files in `scratch/` and other working files that it names are not in this repository. Links to them were removed. The findings were applied after the review. The line numbers refer to the version of `docs/提取风险与凸序定理.md` at the time of the review.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

## Summary (final message of the reviewer)

English audit report · Scratch copy

The report covers all 12 requested checks, with severity-ranked findings, counterexamples, exact Lean names and proposed fixes.

**D2 is a valid refutation** of the preprint’s Conjecture 1. Both noise infima are well-defined in the stated range.

The Lean checks and numerical checks passed. All eight audited source files remain unchanged.

## Full report

| Item | Verdict | Finding |
|---|---|---|
| 1. Trade-off class and curves | OK | The five fields imply continuity and generalized inverse symmetry. Both curves have the correct endpoints. |
| 2. A1 game and simultaneous attainment | OK with remark | One allocation works for all secrets and depths on the planted inputs. The background is part of the optimization. |
| 2. A1 as stated in the document | PROBLEM | Section 1.2 omits symmetry. Equality of upper bounds also needs an existence argument to give a maximum. |
| 3. A2 Gaussian optimum | OK with remark | The signs, level equation and factor kμ are correct. The comparison for repeated copies needs the iterated curve. |
| 4. B1 general and pure bounds | OK with remark | The prior is normalized. The support condition covers every row. The upper bound on list mass must be at most one. |
| 4. B1 uniform sharpness | PROBLEM | The sharp uniform constraint differs from the general bound. The necessity lemma assumes exact list size. |
| 5. B2 one guess | OK with remark | The three theorems together prove the maximum over nonempty sets. |
| 6. B3 discovery | PROBLEM | The converse proves inclusion for nonempty lists. The empty-list assertion can fail. The game reduction is unstated in Lean. |
| 7. C1 convex order, likelihood and entropy | OK with remark | The normalized scalar mixture gives the remove direction. KL has its own theorem. |
| 7. C1 prose and normalization | PROBLEM | Independence is essential. One module omits the factor 1/(α − 1). The proof sketch misses the KL argument. |
| 8. C2 at fixed σ/q | PROBLEM | The moment comparison and scaling are correct. The advertised KL and independent product conclusions need extra steps. |
| 9. C3 extremal counts | PROBLEM | The bounds concern equal scalar contributions. Marginal inclusion rates alone do not order general gradients. |
| 9. Deterministic floor | PROBLEM | The weak moment bound omits the KL value and the equality criterion. |
| 9. D1 binomial comparison | OK | The direction and both noise scales match Lemma 1 at every real α > 1. |
| 9. D1 at α = 1 | PROBLEM | The cited moment theorem gives 1 ≤ 1. KL needs a separate specialization. |
| 10. C4 total variation | OK with remark | The formula and strict increase hold at zero ε. A positive neighborhood needs a continuity argument. |
| 11. D2 calibrated noise | OK | The strict inequality refutes Conjecture 1 of the preprint. Both feasible sets are nonempty and bounded below. |
| 11. D2 discussion | PROBLEM | The proof sketch mixes units. The earlier arbitrary-rate result has different δ quantifiers. |
| 12. Numerical examples and scope | OK with remark | Two table entries need rounding changes. The computation and the claims about practical regimes are outside the Lean statements. |

## High severity

### 1. A1 needs the full curve hypothesis

Document lines 63, 89 to 98 and 103. `Basic.lean` lines 26 to 33. `Attain.lean` lines 405 to 474.

Take `g(t) = min(2t,1)`. This curve is concave, takes values in [0,1] and has `g(1)=1`. Take two uniform secrets and `m=k=1`. The allocation (1/2,1/2) gives value one. Perfect success forces each planted miss probability to be zero. The reverse inequality on misses then forces both null miss probabilities to be at most `g(0)=0`. A single guess cannot contain both secrets. This violates the claimed attainment.

**Fix.** Require `DPLean.Extraction.IsTradeoff g` in A1 and in the uniform construction of B1. State concavity on [0,1], `0 ≤ g(0)`, `g ≤ 1` there, `g(1)=1`, and `1−b ≤ g(1−g(b))` there. The two event inequalities alone do not impose symmetry on the function.

The five Lean conditions are sufficient and necessary on the unit interval. `IsTradeoff.le_self`, `IsTradeoff.monotoneOn` and `IsTradeoff.mapsTo` give the remaining order and range properties. Set `f=1−g`. It is convex, decreasing in the weak sense, and bounded by `1−x`. The field `IsTradeoff.symm` says `f(f(x)) ≤ x`. Antitonicity gives

`f(x) ≤ y  ↔  f(y) ≤ x`.

Thus each sublevel set on [0,1] is the closed interval [f(y),1]. Its infimum gives the generalized inverse. Closedness gives lower semicontinuity of f at zero. Monotonicity supplies the other inequality there. The bound by `1−x` gives continuity at one. Convexity gives interior continuity. Conversely, a symmetric trade-off function satisfies all five fields. Positive `g(0)` is allowed. Requiring an involution everywhere would lose valid flat portions. See [Dong, Roth and Su, Proposition 2.2 and equation (4)](https://arxiv.org/pdf/1905.02383) and Che, Xu and Yuan, Appendix C.1.

### 2. B1 has two different bounds

Document lines 23, 154 to 160, 323 and 359. `Replace.lean` lines 6 to 9, 231 to 237, 283 to 290 and 378 to 390.

`replace_ext_le` gives `x(1−κ) ≤ g(κ(1−x))`. At `κ=m/N` the denominators after expansion are N. `replace_uniform_le` and `exists_replace_uniform` use N−1. The sharper necessary condition comes from averaging over distinct ordered pairs.

For `N=2, m=1, ε=0, δ=1/4`, use `approxCurve 0 (1/4)`. The general bound allows `x=3/4`. The sharp condition is `x ≤ 1−x+1/4`, giving a maximum of 5/8. Thus the uniform claim beside the general inequality is false.

`replace_uniform_le` requires `S.card = m` whenever `P z S ≠ 0`. `Budget` only requires `S.card ≤ m`. To transfer necessity, pad every shorter list to m by a fixed rule. This preserves privacy and can only increase success. The left side increases with x and the right side decreases weakly. The padded inequality therefore implies the original one.

`exists_replace_uniform` requires `1 ≤ m < N` and `m/N ≤ x ≤ 1`. It gives exact size m and hit rate x for every secret. The feasible interval contains `m/N` since `g(t) ≥ t`. Continuity gives a largest feasible x. These facts make the result nonvacuous. At `m=0` only zero success is possible. For `N>1` the displayed constraint can allow positive success when `g(0)>0`. For `N=1`, necessity forces `m=0` by its hypotheses. Lean reduces both divisions by zero to zero. The conclusion then reads `0 ≤ g(0)`. The construction excludes this case.

**Fix.** Attribute uniform attainment only to the distinct-pair inequality. Print its domains. Include the padding argument or generalize the hypothesis of `replace_uniform_le`. Add that theorem to Section 8. In `unifLaw` and `common` at lines 190 to 196, restrict the mass descriptions to size-m lists. All other lists have mass zero.

### 3. B3 does not realize every list

Document lines 25, 176 to 180, 326 and 359. `Replace.lean` lines 11 to 12 and 474 to 501.

`Discoverable n p q z` tests `p ≤ 1−(1−q(z))^n`. This is the probability of at least one exact hit in n independent draws from the same released law. It includes ties. The predicate itself accepts arbitrary real functions. `card_discoverable_mul_le` adds `IsLaw q`, `n>0` and `0<p≤1`. It bounds any set of qualifying secrets by `card(S) q₀ ≤ 1`. Here `q₀=1−(1−p)^(1/n)>0`. Take all qualifying secrets to get the cap `min(N,⌊1/q₀⌋)`. At p=1 the cap is one for a nonempty alphabet. At p=0 the reciprocal is undefined. At n=0 positive thresholds cannot be met.

`discoverable_uniform` assumes `S.Nonempty`. It concludes only that members qualify. The vector sums to one and outsiders have zero hit probability, so exact equality follows for nonempty S. Neither fact is in its conclusion. The empty set cannot always be realized. On a singleton alphabet with `n=p=1`, every probability law discovers the only symbol.

**Fix.** Restrict exact realization to nonempty lists. Conclude `IsLaw` and an equivalence for every z. Use disjoint completions of a fixed public prompt. Overlapping prefix events can invalidate the count. If other completions are possible, include a residual symbol or allow a subprobability on secrets.

State a separate result about optimal risk. With exact probability access, list the discoverable set of the released model. In the opposite direction run the attack once. Pad to the cap on a nonempty alphabet. Release the uniform law on that list and reuse it for every draw. This can only improve hit probability. Both transformations need permitted post-processing and the same public information. They give equal suprema. Existence of a maximum needs its own argument. The two Lean lemmas contain no optimization over private models or attackers.

### 4. C1 needs independent noise. C3 needs a count model

Document lines 15, 26, 28, 188 to 204, 241 to 248 and 368. `ConvexOrder.lean` lines 6 to 16, 31 to 42 and 440 to 479.

`mixGauss w v` describes independent Gaussian noise added to a finite scalar shift. The shift law alone cannot determine the output if dependence is allowed. Take `V=sign(Z)` and W an independent uniform sign. They have the same law. The first output lies outside (−1,1) almost surely. Its KL divergence from the noise is at least `−log Pr(|Z|≥1)>1` by testing that event. The second has KL at most 1/2 by convexity in the mixture. C1 would fail.

`mixMoment_le_all_together` and `two_point_le_mixMoment` compare `a J + Z` against Z. Every selected record contributes the same scalar a. For two records with contributions +1 and −1 and marginal probability 1/2, joint selection gives zero shift. Selecting exactly one gives a nonconstant shift and positive divergence. The claimed ranking reverses for these gradients.

**Fix.** Specify independent standard Gaussian noise for each law. V and W need no joint coupling with one another. Limit C3 to a hidden count of distinct selected records with a common contribution. Hold the reference distribution and noise fixed. Exclude releasing the count and changes in background law. Describe the Gaussian pairs as the objects of the privacy calculation. An arbitrary training transcript needs a separate reduction.

### 5. D2 has a different range from the earlier result

Document lines 31, 295, 307, 333 and 344 to 345. `DPLean.tvNoise_binomial_gt` fixes p=1/2 and proves the conclusion for **every** δ in (0,1/2).

`DPLean.Literature.conjecture_one_fails_tv` handles K=2 at every positive fixed noise and every interior p. `DPLean.Literature.conjecture_one_inf_fails_tv` gives an interval just above each ULS total variation. `DPLean.Literature.conjecture_one_inf_fails_small_delta` gives arbitrarily small δ. These statements have different quantifiers from D2.

Keeping D2's entire δ interval at arbitrary p is false. Take `p=0.01, δ=0.1`. At every positive noise, ULS total variation is at most 0.01. ELS total variation is at most `1−(1−p)^K`, by removing the common zero-shift component. This is 0.0199 at K=2 and below 0.05 at K=5. Both infima equal zero.

The proposed restriction to small δ and noise bounded away from zero also fails if ε=0 remains allowed. D2 has `σ_ULS = 1/(2 Φ⁻¹(δ+1/2))`, which tends to infinity as δ decreases to zero. ELS requires even more noise. For fixed positive ε and variable p, `DPLean.Literature.conjecture_one_fails_steps_small_delta_nondegenerate` already gives arbitrarily small δ with positive finite noise.

**Fix.** Give the old fixed-noise and calibrated results separately. For other rates, distinguish the nondegenerate interval `0<δ<p` from D2's interval. State the tested δ or noise range for K=5. Specify all quantifiers for any restricted conjecture, including a restriction on ε that excludes the D2 examples.

## Medium severity

### 6. A1 proves equality of upper bounds and pointwise attainability

Document lines 13, 21, 33, 35, 85 to 104, 141 to 144, 319 and 357. `Attain.lean` lines 6 to 9, 405 to 409 and 469 to 474.

`upperBounds_ext_eq` compares sets of upper bounds. The allocations include zero and the objectives are bounded by the sum of the weights. The risk set includes each allocation value by `exists_mechanism`. Equal suprema follow. A greatest element does not follow from equality of upper bounds alone.

**Fix.** Use continuity from finding 1. The iterate is continuous on the unit interval. `Feasible m` is a nonempty compact subset of a finite cube. The weighted objective therefore attains its maximum. It is concave since g is nondecreasing and concave. Apply `exists_mechanism` at a maximizer. State this argument separately or add an `IsGreatest` theorem. Reserve the Lean status for the statements actually proved.

`exists_mechanism` has the right quantifier order. It fixes g, positive m and one feasible a. Then one M satisfies privacy and budget on **all** datasets. Its null marginals are a. The simultaneous equalities hold on `Multiset.replicate k z` for every k and z. The witness has empty background. The optimal a can depend on k. For two unequal positive masses, GDP, kμ>0 and m=1, the optimal first marginal is `Φ(log(π₁/π₂)/(2kμ))`.

**Fix.** Say “one mechanism per allocation, simultaneously at every planted depth.” Maximize separately for each k. Restrict “each list budget” in the module and Section 6 to positive budgets. The fixed-profile question in Che et al. Section 9 concerns the extremum. Remark C.6 also discusses when the coarser scalar bound itself is attainable. A1 gives the optimization problem. It does not assert equality with that scalar bound.

### 7. The two-point proof needs a lower bound too

Document lines 102 to 104. `Attain.lean` lines 110 to 188, 202 to 245 and 381 to 391.

The implication from `b' ≤ g(b)` alone is false. Take the identity curve, b=1/2, b'=0 and distinct point masses for the two components. Identity privacy requires the laws to coincide. `two_point_curveLE` also assumes `1−b' ≤ g(1−b)`. `two_point_curveClose` uses exactly `b'=g(b)`.

**Fix.** Use that exact pair at consecutive depths. For the more general assertion supply `0 ≤ b ≤ b' ≤ g(b)` with b in [0,1]. In `condIn` use the singleton hit at `a(z)=0`. In `condOut` use the empty miss at `a(z)=1`. These are choices on null events. State that `mixAt` and `mech` use valid Q with marginals a and valid mixing weights. The singleton explains the positive budget requirement when `g(0)>0`.

For `exists_lists`, move in both directions and mix the endpoints to recover the original marginals. A single remaining fractional coordinate is a Bernoulli inclusion. Integrality of m leaves room for it. In the count step, positive margins for two distinct labels cannot be adjacent. The old leader must pass through zero before a different one takes over. At zero every family gives Q.

### 8. The Rényi formula has a separate order-one case

Document lines 15 to 17, 26 to 30, 33, 36, 200 to 221, 225 to 248, 279 to 287, 332, 361 and 368. `ConvexOrder.lean` lines 8 to 16, 339 to 365 and 399 to 515. `ConvexOrderLimits.lean` lines 8 to 14 and 105 to 130. `UserSamplingConjecture.lean` line 13.

For probability weights write M for `mixMoment w v α`. For `α>1` the divergence is `log(M)/(α−1)`. The opening of `ConvexOrderLimits.lean` drops the denominator. For example, a unit shift at order three has log moment 3 and divergence 3/2.

At `α=1` the normalized moment is always one. Its log divided by zero in Lean gives zero. Even a unit shift has KL equal to 1/2. `mixEntropy_le_of_convexLE` correctly compares the integrals of `L log L`. The measure link `renyiLE_mixGauss_iff` requires `1<α`. There is no corresponding identification with a separate KL predicate in these files.

**Fix.** Print the denominator and restrict that formula to `α>1`. For the sketch at line 209 the integrated right side is `α(E G(W)−E G(V))` with the displayed G. At order one apply the tangent to `x log x` with slope `1+log L_V`. Convexity of that slope gives the entropy comparison. The power tangent alone gives equality of first moments.

The specialized C2, C3, D1 and floor statements compare moments. Their order-one instances give no KL bound. The intended KL conclusions follow mathematically by applying `mixEntropy_le_of_convexLE` to the same convex orders. For the rate and count comparisons those orders are proved inside the moment proofs. The floor uses the separate theorem `convexLE_mean`. None of these corollaries states the entropy specialization.

**Fix.** State the convex-order comparisons independently and apply both C1 theorems. Mark these KL applications as deductions until stated in Lean. Use “real orders at least one” wherever the text says every real order. Restrict the statements of failure below one or in reverse to failure of a general extension. The examples at lines 213 to 221 are numerical illustrations. No strictness theorem for distinct laws appears here.

### 9. C2 concerns independent products. The floor lacks equality conditions

Document lines 27, 225 to 229, 239, 248 and 361. `ConvexOrder.lean` lines 386 to 436.

`stepMoment_le_of_rate_le` assumes `c>0` and `0<q₁≤q₂≤1`. A unit signal divided by `σ=cq` has size `1/(cq)`. The mean shift is `1/c`. Conditional on a nonzero large-rate shift, keep it with probability `q₁/q₂` and multiply a kept value by `q₂/q₁`. This gives the small-rate law. Its conditional mean is the original large-rate shift. Thinning alone misses the rescaling.

`stepMoment_pow_le_of_rate_le` transfers an arbitrary bound B on the smaller-rate moment raised to T. Taking B equal to that power gives exactly the weak power comparison for natural T, including zero. The statement contains no product measures. Under independent repetition the likelihood ratios multiply, so moments multiply and divergences add. KL adds separately. This interpretation requires independent identical experiments, or a separate accounting argument for other training processes.

**Fix.** State the rate domain, independence and weak inequality. Identify the batch with the expected batch at fixed population size. The comment on averaged noise assumes fixed clipping and division by expected batch size. Separate any claim about a least calibrated ratio from transfer at a given c.

`exp_le_mixMoment` gives `exp(α(α−1)(E V)²/2) ≤ M`. Taking logs gives the claimed floor for `α>1`. For KL use `convexLE_mean`, `mixEntropy_le_of_convexLE` and the constant-shift entropy `(E V)²/2`. `mixMoment_unit` evaluates a moment. It supplies no uniqueness statement.

**Fix.** Label necessity of an almost surely constant shift as a separate deduction. Equality forces equality in the strictly convex tangent inequality for powers above one or for entropy. Thus the likelihoods agree almost everywhere. Equal output laws have equal variances. Independence then gives `Var(V)=0`. Zero-weight atoms may differ. The floor fixes the mean and noise, and concerns the remove direction.

### 10. D2 needs separate standardization and a strict infimum argument

Document lines 264 to 273, 291 to 301, 363 and 369. `UserSamplingConjecture.lean` lines 6 to 17, 117 to 154, 191 to 195 and 243 to 358.

[Charles et al., Section 2 and Section 3 after equation (6)](https://arxiv.org/html/2407.07737v1) use the maximum of the two directed hockey-stick divergences. Their Theorems 1 and 2 include ε=0. Conjecture 1 sets both group sizes to K and p=q. Its universal quantifier includes T=1 and p=1/2. The displayed infima leave the domain of σ implicit. A noise multiplier is a nonnegative scale. Allowing signed σ would make the feasible scales unbounded below whenever arbitrarily large noise works. At zero scale the actual distances are 1/2 for ULS and `1−2^(−K)` for ELS. Neither meets a D2 budget. Restricting to positive σ preserves both infima here.

For σ>0 the measurable bijection `y ↦ y/σ` turns the pair with variance σ² into the standard noise and the mixture with shifts `x(i)/σ`. It preserves the event suprema in both directions. `mixTV` integrates half the absolute density difference. `mixGauss_sub_le_mixTV` and `gaussian_sub_mixGauss_le_mixTV` bound the two signed event differences for probability weights. `exists_mixGauss_sub_eq_mixTV` attains the forward bound. The complement attains the reverse bound. At ε=0 the multiplier is one. Both directed divergences and their maximum are therefore exactly this TV.

`binomWeight` uses indices 0 through K, the binomial coefficient and powers j and K−j. At p=1/2 the weights sum to one and are symmetric. `stepTV_lt_binomial_mixTV` compares ULS shift a with ELS shifts `a j/K`, for `a>0` and `K≥2`. The common threshold a/2 is in **each pair's own standard units**. With `a=1/σ`, the raw thresholds are 1/2 for ULS and K/2 for ELS. At the standardized threshold the ELS likelihood exceeds one. Continuity yields a whole interval of improvement.

The proof of `tvNoise_binomial_gt` checks both infima. Write `s = 1/(2 Φ⁻¹(δ+1/2)) > 0`. The ULS feasible set is [s,∞) by `hset` and `huser`. The ELS distance exceeds δ for every positive scale through Ks by `hsmall`. Continuity gives a larger lower bound u>Ks on feasible ELS scales. The distance tends to zero as noise grows. The local fact `hne` proves nonemptiness, and `le_csInf` gives the strict result. A comparison at just one scale would leave the infimum unresolved.

**Fix.** Use `H^sym` in the module's general calibration formula. Specify independent product pairs and the common group size and rate. Correct the units at line 299. Include both the continuity and feasibility arguments at line 301. Call the calibrated value an infimum. Limit the identification in Section 8 to positive scales and nonempty feasible sets.

`tvNoise` uses real `sInf`. Its domain supplies the lower bound zero. `Real.sInf_empty` gives zero, as does `csInf_of_not_bddBelow` followed by that lemma. For instance a deterministic unit shift at δ=0 has no feasible finite scale, yet `tvNoise` returns zero. In contrast, `DPLean.Literature.sigmaELS` and `DPLean.Literature.sigmaULS` use extended nonnegative reals and give infinity on an empty family. No theorem in these eight files equates the two encodings. The scaling and event argument above identifies them in the D2 range. For unrestricted calibration, require feasibility or use extended values.

## Lower severity and scope remarks

### A1. The game and the general upper bound

Document lines 47 to 55, 75 to 77, 85 to 89, 126, 141 to 144 and 367. `Basic.lean` lines 7 to 14, 35 to 62 and 206 to 230.

Che, Xu and Yuan, Definition 3.3 and Appendix C, fix a public prefix and a secret-oblivious protocol. The prior conditions on side information. The target is planted. `IsMechanism.law` and `IsMechanism.budget` apply everywhere. `IsMechanism.close` checks `CurveClose` on every insertion. Every deletion reverses such an edge. For finite outputs, all randomized tests follow from the event inequalities by mixing threshold events and applying concavity. Deduplicating guesses preserves every hit.

An arbitrary model can depend on records outside the prefix. The multiset model freezes or ignores that background. After fixing it, map each label to its record, train, and run the same attack with its independent randomness. This gives the list laws. Conversely a private list can be encoded in an exact conditional distribution at the public prefix. A secret-oblivious oracle reader can recover the list. This justifies the extremum for unrestricted releases and exact queries. The Lean statements do not model a restricted architecture, sampled-only access, private side channels or training observations.

`ext` adds k copies to one common `D₀`. The total multiplicity is `D₀.count z + k`. There is no condition on existing occurrences. `hit_replicate_le` and `ext_le` work for every such background. The equality optimizes over both M and the common background. For a known fixed multiset B one can apply the witness to the excess multiplicities above B. This is an extra construction. Independent random remainders permit conditional upper bounds and averaging. A varying conditional prior must be treated conditionally.

A prescribed hidden remainder can prevent attainment. Take two uniform secrets and an independent uniform background record of the same prefix. In the mixed unordered pair the target is ambiguous. Even disclosure of the pair succeeds at most 3/4 of the time with one guess. With one planted record and pure DP at `exp(ε)=4`, the empty-background optimum is `g(1/2)=7/8`.

The finite upper statement has a narrower signature than a general release theorem. `measure_ext_le` proves the event bound and the sum constraint on a measurable space. `Indist c Q (P z)` means `P_z(A) ≤ c(Q(A))`. Only Q has a probability instance. The weights are arbitrary extended nonnegative reals. Λ has measurable fibers and obeys the budget pointwise. For a randomized attacker include the coins in the experiment or pass to the attacked law. For k edits supply the composed bound, using `Indist.trans` and `Curve.pow_apply`. The theorem takes c as input. It supplies no conversion of `IsTradeoff` into that curve. In particular `Curve.approx` alone is the affine bound, whereas `approxCurve` includes the complement constraint.

**Fix.** Specify a common null after deleting all k planted records. Allow distinct records for attainment only with a fixed disjoint assignment to secrets. Shared records still allow a path upper bound when a common null exists. State the reduction to attacked laws and condition on the public context. Restrict the claim of exactness to the optimization described above. The general output lemma supports the same numerical upper bound with these inputs.

### A1 and A2. Parameter domains and endpoints

Document lines 22, 55, 63 to 66, 108 to 116, 130 to 143. `Basic.lean` lines 97 to 148 and 254 to 259. `Gaussian.lean` lines 7 to 10, 21 to 32, 148 to 168, 185 to 187 and 216 to 243.

* For ε≥0 and 0≤δ≤1, `approxCurve` has endpoints δ and 1. `isTradeoff_approxCurve` and `curveClose_approxCurve_iff` give the expected symmetric guarantee. For μ≥0, `isTradeoff_gdpCurve` covers `gdpCurve`. The endpoint branches give 0 and 1. Only interior arguments use `probit`, which is `Function.invFun Phi` and has no quantile interpretation outside (0,1).
* `ext_le` and `upperBounds_ext_eq` need only nonnegative weights. The Gaussian optimum needs strictly positive weights. Without normalization these are weighted scores. On an empty alphabet both A1 sums are zero and there is no prior law. A singleton gives optimum one for m≥1. More generally, covering the prior support gives one. At k=0 the optimum is the baseline mass of the top `min(m,N)` candidates. At m=0 actual risk is zero. The program gives `g^[k] 0` for a probability prior. It agrees when k=0 or `g(0)=0`.
* Put `ν=kμ>0`. `gdpCurve_iterate` shifts by ν. In `gdp_alloc_le` the allocation uses `t_z=log(π_z)/ν−L−ν/2`. By `gdpCurve_le_tangent` the weighted tangent slope is `exp(νL)`. Success uses `t_z+ν`, giving the plus sign in `isGreatest_ext_gdp`. The sum of the levels `Φ(t_z)` decreases continuously from N to zero as L increases. `exists_gdp_level` at ν supplies `hL` for `1≤m<N`. A finite solution with positive m forces `m<N`. The optimum theorem is an actual `IsGreatest` statement.
* `exists_gdp_level` itself permits arbitrary real π. Lean has `Real.log 0 = 0` and takes the log of the absolute value on negative inputs. These formal levels do not describe zero or negative prior masses. The optimum theorem excludes both. `isGreatest_ext_gdp_uniform` explicitly guards `0<m/N<1`. For μ=0 the curve is the identity. The positive-parameter optimizer formula does not apply.
* `alloc_le_of_slope` compares objectives against a candidate with the required sum and supporting slopes. It does not require the candidate coordinates to be in the box. Feasibility must also be proved to call it an optimizer. The Gaussian application supplies that fact.

**Fix.** Use `IsLaw π` for probability interpretations. Include positivity, the interior budget and the defining equation for L in the Gaussian overview and theorem comments. Restrict `exists_gdp_level`'s description to positive budgets. Use `g^[k] κ` at lines 116 and 130. `alloc_le_baseline` uses a single application of g. The one-record bound agrees as written only for a single copy or coincident values. At line 137 a large gap is possible, with no uniform lower bound on its size. Near-uniform priors can give arbitrarily small gaps. State candidate feasibility in the slope comment. Label the DP-SGD approximation at line 66 as external motivation.

### B1 and B2. Replacement channels

Document lines 23 to 24, 152 to 168, 343 and 359 to 360. `Replace.lean` lines 231 to 237 and 457 to 460. `OneGuess.lean` lines 6 to 27, 97 to 101, 151 to 155 and 248 to 252.

`replace_ext_le` requires concavity and monotonicity. All ordered pairs satisfy `CurveLE`, including the diagonal. Both π and every row are laws. The assumption `hκ` ranges over every row z and every S with positive conditional mass, including rows with zero prior. A bound only on the prior mixture's support requires first restricting to positive-prior rows. The usual top-m mass works for all rows under the budget. The hypotheses imply κ≥0 and require κ≤1. The case κ=1 is uninformative. `replace_ext_le_pure` gives the stated fraction for ε≥0 with strictly positive denominator.

`ReplaceDP` tests all events for every ordered row pair. Row normalization is a separate premise. A secret-oblivious randomized guess is post-processing. Any abstention can be filled with a fixed guess without lowering success. Conversely the channel can release the guess directly. The same reasoning works for list rows. To extend pairwise private rows globally, use the designated row on each planted input and any one fixed row elsewhere. Every possible replacement then compares two allowed rows. This uses distinct identifiable inputs and an unrestricted release space.

`rrValue` has positive denominator on nonempty S. At fixed cardinality the optimal set consists of the largest prior masses. `oneGuess_le` bounds any channel by some set's value. `exists_oneGuess` realizes every nonempty set's corresponding value. `isGreatest_oneGuess` exhibits a greatest risk with a nonempty witness S. It does not export a separate assertion that S maximizes `rrValue`. The two other results imply the displayed maximum formula, including δ=1 when all transformed values equal one. Zero prior entries are allowed. A prior law already excludes the empty type.

**Fix.** Specify `0≤κ≤1`, the support quantifier, `ε≥0` and `0≤δ≤1`. Describe B1 and B2 as pairwise channel results and give the extension argument. In the B2 overview say each nonempty S realizes its own value. A maximizing set realizes the optimum. The variable-alphabet, variable-budget threshold in Section 7 remains a separate argument. B1 does not establish sharpness for every fixed nonuniform prior.

### C1, C3 and D1. Weights, direction and scaling

Document lines 190 to 204, 241 to 248, 281 to 287 and 368. `ConvexOrder.lean` lines 25 to 42 and 440 to 515. `ConvexOrderLimits.lean` lines 24 to 28 and 105 to 130.

`ConvexLE` tests every real-valued convex function on the line. Constants ±1 force equal total mass. The functions x and −x force equal first moments. This leaves normalization and nonnegativity open. `mixMoment_le_of_convexLE` imposes nonnegativity on both sides. It also works for equal finite masses other than one. `mixEntropy_le_of_convexLE` requires two probability laws. Negative weights would be clipped by `ENNReal.ofReal` in `mixGauss` and retained by `mixRatio`. The comparison hypotheses avoid this mismatch.

`stepRatio a z = exp(a z−a²/2)` is the shifted density divided by the noise density. `mixRatio` sums those ratios with their weights. `isProbabilityMeasure_mixGauss` and the private `mixGauss_eq_withDensity` justify the probability and density interpretations. `mixMoment` integrates the power against standard noise. The integrability bounds cover the stated orders. `RenyiLE` requires absolute continuity and bounds the integral of `(dP/dQ)^α` under Q. `renyiLE_mixGauss_iff` gives the bound `M ≤ exp((α−1)ε)` in exactly that order. `renyiLE_mixGauss_of_convexLE` transfers the bound from the more dispersed shift. This is the remove direction only.

For C3 the upper comparison even allows real counts in [0,k] with k>0 and mean kp. The lower comparison allows any integer-valued J with mean n+θ. Set `n=⌊kp⌋` and `θ=kp−n`. At integral kp the minimizing count is constant. For k positive and integral, choose a uniform subset conditional on J. Each inclusion probability is then `E[J]/k=p`. This realizes both extreme count laws. No joint sampler or uniqueness result occurs in the statements.

[Charles et al., Lemma 1](https://arxiv.org/html/2407.07737v1) uses the same orientation. Set `a=1/σ` with σ>0. The left shifts of `binomial_mixMoment_le` are `j/(Kσ)` with binomial weights. Dividing both ELS outputs by Kσ gives exactly this pair. The right side is `stepMoment a α p` by `mixMoment_bool`. Dividing both ULS outputs by σ gives the Bernoulli pair. Hence the original variances are (Kσ)² and σ² respectively. The measurable changes of scale preserve divergence. The standardized laws coincide whenever K=1 or p is either zero or one.

`stepMoment_le_binomial_mixMoment` uses the same noise on both sides. For Kp≤1 it compares a single signal with probability Kp to a binomial count times that signal. Uniformly choosing the one record on success gives marginal p for K≥1. For K=0 the statement reduces to equality even if p>1. That branch has no sampling-rate interpretation outside [0,1].

**Fix.** Require probability weights for all probability descriptions, including `mixTV`, `gapFun` and `tvNoise`. Give σ>0, positive integer K and independent Bernoulli selections for the binomial interpretation. Use weak inequalities in the sampler docstrings. Add the subset argument and explicit change of scale. Keep any claim about calibrated Rényi budgets conditional on the product and scaling steps. The paper's comparison is one-sided.

### C4. Zero epsilon

Document lines 29 and 254 to 256. `ConvexOrderLimits.lean` lines 11 to 14, 132 to 133, 166 and 197 to 200.

`stepTV_eq_mixTV` identifies `stepTV` with the Bernoulli mixture. `stepTV_eq` gives `r(2Φ(a/2)−1)` for a,r≥0. `stepTV_lt_of_rate_lt` assumes `c>0` and `0<q₁<q₂`. It proves strict increase after substituting `a=1/(cq)`. The algebra extends past rate one. The probability interpretation requires rates at most one.

**Fix.** Say “least δ for one step at ε=0” with `0<q≤1`. For a fixed pair of rates, continuity in the hockey-stick multiplier extends the strict gap to sufficiently small positive ε. Each directed event supremum is 1-Lipschitz in the multiplier. The neighborhood can depend on the pair. The Lean result only tests ε=0.

### Examples and verification scope

* Document line 133. For the normalized reciprocal-rank prior, κ is 0.3912871092. At μ=k=1 the bound from `gdpCurve` is 0.7654775842. Round to **0.765** at three decimals.
* Line 236. At `α=16, q=0.16, σ=16`, expanding the integer power in `stepMoment` gives divergence 0.000807486684318. Round to **8.07e−4** at three significant digits.
* Lines 36 and 306. At T=1, K=2, p=1/2, ε=1 and noise scales 2 and 1, the two symmetric discrepancies are approximately 0.017233 and 0.028868. State the ELS scale explicitly. Limit the empirical observation to the points tested. Neither practical utility nor a parameter region follows from `tvNoise_binomial_gt`.
* Lines 33, 346 to 347 and 371. Distinguish checked declarations, mathematical deductions and numerical examples. The eight files do not establish the vector comparison or fixed-epoch claim. The latter needs integer regrouping, `rq≤1`, independent steps and compatible step counts. The prior-art and release-history statements are outside this statement audit.

The line numbers refer to the 371-line `docs/提取风险与凸序定理.md` of 23 December 2026. Extraction names are in `DPLean.Extraction`. Sampling names are in `DPLean`. I checked the eight source files, the two claim sheets, both referee reports, the project definitions used above and the relevant text of both preprints. For Che et al. I used the local v1 text in `scratch/codex_night2b/sources/2608.27782.txt`, especially Definition 3.3, Section 5, Section 9 and Appendix C.

`scratch/night4/codex_lean/Checks.lean` passed against the existing compiled modules. It checks signatures, symmetry, the two B1 inequalities, singleton discovery, first moments, a binomial weight and the empty-infimum case. `scratch/night4/codex_lean/check_tables.py` recomputes the examples and compares both TV directions at 20 scale and count pairs. These numerical checks have no certified error bounds. I did not rebuild the library or repeat the proof and axiom audit.
