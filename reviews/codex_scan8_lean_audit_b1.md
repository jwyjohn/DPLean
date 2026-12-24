# codex review (lean audit b1: product decoder, limited-domain vote, keyword stability), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review; they differ from the line numbers in this repository. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Finding |
|---|---|---|
| All three files, axioms | OK | All 58 checks passed. Only the three standard Lean axioms occur. |
| A1, `ProductGuarantee` | OK | Faithful to the unamplified mathematical decoder under the stated interpretation of B.3. |
| A1, `IsLogitProjection` | PROBLEM | The definition is faithful. The prose omits the existence issue for uncapped identical laws and the hypotheses for strict increase. |
| A1, rational counterexample | OK | Both directional violations are exact. All projection constraints hold. |
| A1, no universal constant | OK | The result allows arbitrarily small positive radii. The vocabulary grows with the family. |
| A1, experimental parameters | OK | The capped example matches the first SAMSum row of Table 5. |
| A1, experimental wording | PROBLEM | The numerical substitution into Theorem A.4 needs explicit identification. |
| A1, sharp repair | PROBLEM | Both `IsLUB` statements are correct. The module docstring omits restrictions on sharpness and attainment. |
| A1, prior art | PROBLEM | The nearest-source claim needs qualification. |
| A2, source of noise scale | OK | The opening identifies the public code immediately and makes the interpretation conditional. |
| A2, attribution of failure | PROBLEM | The paper prints a whole-answer guarantee. The opening calls the per-token premise a printed inequality. |
| A2, vote transfer and candidate changes | OK | At most one departing candidate is a valid strengthening of the reference proof. |
| A2, vocabulary size | OK | `V ≥ 52` ensures the implementation threshold uses `d_* = 2`. |
| A2, Gumbel interpretation | OK | Lean proves the winner integral. The independent-noise product measure remains informal. |
| A2, five-token event | PROBLEM | The probability inequality is proved. Its interpretation as a stopped transcript requires additional assumptions. |
| A2, both repairs and second counterexample | PROBLEM | The mathematical results are correct. Several parameter restrictions are missing from the prose. |
| A2, prior art | PROBLEM | The survey specifically names DPSparseVoteRAG. The novelty verdict needs separate treatment for each result. |
| A3, stability and sharpness | OK | The maximum unstable gap is attained by actual document collections. |
| A3, threshold-two failure | PROBLEM | The prose omits the document-count restriction. Deterministic instability and privacy failure need separate statements. |
| A3, printed Gaussian test | PROBLEM | The paper prints `Φ`. The proof supports interpreting it as an inverse CDF. |
| A3, `ApproxRenyiLE` | OK | This is the fixed-order conditional-event formulation of approximate RDP. |
| A3, maximum of failure terms | OK | The two privacy arguments apply to mutually exclusive classes of neighbouring pairs. |
| A3, clinical interpretation | PROBLEM | The bound must cover all affected responses, including retrieval replacements. |
| A3, prior art | OK | The reference correctly classifies the extension as following easily from known mechanisms. |
| Numerical calculations | OK | All displayed numerical approximations and exact numerical comparisons were reproduced. |
| Numerical labelling | PROBLEM | The five-token total budget needs explicit identification as a selected target. |

## 1. Verification performed

I audited the three source files against Sections 2, 3 and 4 of `reviews/codex_scan8_infer_check.md`.

I read the HTML versions of the three principal papers. I also checked the relevant earlier mechanisms and the cited survey.

I imported all three compiled modules together. I ran `#print axioms` on 58 declarations. The Lean invocation completed successfully with both implicit-variable options disabled.

Every declaration returned exactly these axioms.

- `propext`
- `Classical.choice`
- `Quot.sound`

There was no `sorryAx` or additional axiom.

The checks cover the following declarations.

| File | Checked declarations |
|---|---|
| `ProductDecoder.lean` | `logitMix_moments_lt`, `isLogitProjection_of_tight`, `isLogitProjection_capped`, `IsLogitProjection.unique`, `mozo_output_moments`, `mozo_printed_bound_fails`, `mozo_not_productGuarantee`, `famBeta_bounds`, `fam_output_moment`, `fam_output_div`, `product_no_universal_constant`, `no_productGuarantee`, `mozo_not_productGuarantee_order14`, `productDecoder_logOsc_bound`, `isLUB_finMaxDiv_reweight`, `isLUB_productDecoder`, `finMaxDiv_reweight_lt`, `productDecoder_logOsc_lt`, `logOsc_self`, `productDecoder_repair` |
| `LimitedDomainVote.lean` | `voteHist_moved`, `card_limitedDomain_sdiff_le_one`, `sum_ldLaw`, `ld_repair_of_one_le`, `nullScore_repair`, `ld_repair_private`, `ld_repair_general`, `VoteMoveDP.mixture`, `ldLaw_second_token`, `ld_scale_one_event`, `ld_scale_one_not_private`, `ld_scale_one_not_private_one`, `ld_scale_one_not_private_five`, `exists_votes_example`, `ld_scale_one_five_steps`, `ld_scale_two_small_domain`, `ld_scale_two_not_private`, `ld_scale_two_example`, `integral_gumbel_win`, `ldLaw_eq_integral` |
| `KeywordStability.lean` | `card_topKw`, `kwGap_le_add`, `topKw_eq_of_gap`, `keywords_stable`, `exists_unstable`, `isGreatest_unstable_gap`, `stable_threshold_iff`, `threshold_two_fails`, `threshold_two_fails_explicit`, `kwPTR_release`, `kwPTR_other`, `kwPTR_dp`, `kwPTR_approxRenyi`, `kwPTR_two_leak`, `kwPTR_two_delta_ge` |
| Imported results | `pmixed_fixed_order_triangle_fails`, `softmax_vote_iff`, `voteEps_lt_two_mul` |

I also compiled seven additional Lean checks for boundary cases. I independently recomputed the numerical examples using rational arithmetic and high-precision decimal arithmetic.

All audit files are under `scratch/night8/codex_l8_b1/`. I made no changes to the audited files. I did not run `lake build`.

## 2. A1. `DPLean/Prediction/ProductDecoder.lean`

### 2.1. The printed theorem and the Lean definition

**Lines 8 to 16, 120 to 143. Verdict OK, with a scope qualification.**

I checked [arXiv 2501.19287v1](https://arxiv.org/html/2501.19287v1), including Definitions 3.1 to 3.3, Algorithm 1, Equations (1) to (3), Appendix B and Tables 4 and 5.

The [version history](https://arxiv.org/abs/2501.19287) confirms 31 January 2025 and one version.

The mathematical correspondence is as follows.

| Paper | Lean | Verdict |
|---|---|---|
| Fixed query and preceding transcript | Fixed input laws | OK |
| One replaced demonstration | `∀ i, i ≠ j → p i = p' i` | OK |
| Public zero-shot law | `p₀` | OK |
| One-shot laws | `p`, `p'` | OK |
| Logit interpolation | `logitMix` | OK |
| Largest feasible coefficient | `IsGreatest` inside `IsLogitProjection` | OK |
| Two-sided order-\(\alpha\) radius \(\alpha\beta\) | `RenyiBall α (α * β)` | OK |
| Normalized pointwise product | `productDecoder` | OK |
| Theorem B.3 bound | `FinRenyiLE α (c * β * α)` with `c = 4` | OK |

`FixedOrderMixing.lean`, lines 86 to 98, defines the moment, the divergence, the support condition and the two-sided ball correctly.

`ProductGuarantee` quantifies over both complete families of one-shot laws and both complete families of projected laws. It assumes valid projections for every factor.

The unchanged projected laws are necessarily equal. This follows from `IsLogitProjection.unique`, lines 333 to 337.

The output inequality appears in one direction. Interchanging the two universally quantified families gives the reverse inequality.

The mathematical model uses a common finite support with positive probabilities. This makes the support conditions automatic. It also permits arbitrary finite logits through logarithms of the probabilities.

There are three qualifications.

1. The predicate describes the conditional, unamplified decoder. It contains no random subsampling operation.
2. The predicate takes \(\alpha,\beta,\Lambda\) as unrestricted arguments. Its intended interpretation requires \(\alpha>1\), a nonnegative radius and the appropriate coefficient set.
3. Projection existence is an antecedent. The predicate supplies no general existence theorem.

The paper introduces amplification after proving B.3. Sampling four demonstrations from a collection of four is permitted. This gives a direct instance of the printed algorithm with sampling probability one.

**Replacement for lines 8 to 16**

> We study the unamplified single-token inequality in Theorem B.3 of arXiv 2501.19287v1. Fix the query and preceding transcript. Assume a common finite public support, positive laws, \(\alpha>1\) and \(\beta\ge0\). For each demonstration, assume that a largest permitted coefficient exists in Equation (3). The decoder samples from the normalized pointwise product of the projected laws. Theorem B.3 gives the bound \(D_\alpha\le4\beta\alpha\) for replacement of one demonstration. `ProductGuarantee` expresses this inequality with a general constant \(c\). The results concern mathematical laws and do not require a particular trained language model.

### 2.2. Projection existence and maximality

**Lines 60 to 61, 78 to 79, 123 to 127, 266 to 319. PROBLEM.**

The projection definition is faithful to the optimization problem.

For positive laws,

\[
p_\lambda(y)=
\frac{p_0(y)^{1-\lambda}p_1(y)^\lambda}
{\sum_xp_0(x)^{1-\lambda}p_1(x)^\lambda}.
\]

The feasible set is exactly

\[
\{\lambda\in\Lambda:
D_\alpha(p_\lambda\Vert p_0)\le r,\ 
D_\alpha(p_0\Vert p_\lambda)\le r\}.
\]

`IsGreatest` requires membership and maximality. The definition cannot accept an empty feasible set.

For the intended coefficient sets and nonnegative radius, zero is feasible. Existence of a greatest element needs additional care.

I proved in scratch Lean that for any positive probability law \(p\),

\[
\neg\operatorname{IsLogitProjection}
([0,\infty),\alpha,r,p,p,U).
\]

Every coefficient produces the same law. Whenever one coefficient is feasible, every larger coefficient is feasible.

I also proved that `ProductGuarantee ∅ α β c (Fin 4) (Fin 100)` holds for arbitrary parameters. Its projection premises are impossible.

Neither issue affects the counterexamples. Their projections are constructed explicitly.

`isLogitProjection_of_tight` requires all of the following.

- \(1\in\Lambda\).
- \(\alpha>1\).
- Positive normalized laws.
- \(p_1\ne p_0\).
- Feasibility in both directions.
- Equality in at least one direction.

The docstring omits several of these conditions.

The order-14 example uses a different construction. It selects the cap \(3/2\).

**Replacement for lines 60 to 61**

> For distinct positive probability laws, \(\alpha>1\) and \(1\in\Lambda\), feasibility at coefficient one with equality in either direction makes one the largest feasible coefficient. This proves maximality for the rational example and the family. The order-14 example uses `isLogitProjection_capped` and selects \(3/2\).

**Replacement for lines 78 to 79**

> For distinct positive laws, the logarithm of the normalizing constant is strictly convex in the mixing coefficient. At order \(\alpha>1\), both directional moments increase strictly for positive coefficients.

**Additional sentence for the modelling choices**

> Under the uncapped reading, equal public and one-shot laws have no largest feasible coefficient at a nonnegative radius. The counterexamples all admit explicit maximizers.

### 2.3. Modelling-choice table

**Lines 18 to 36. PROBLEM.**

The table includes every row from Section 2.3 of the reference report.

The following distinctions need to be made explicit for publication.

- Algorithm 1 imposes \(\lambda\ge0\). The implementation paragraph imposes the additional cap \(1.5\).
- Equation (3) describes an exact optimization. The implementation uses numerical bisection.
- Algorithm 1, lines 7 and 10, assigns negative infinity to indices in \(K\). The explanatory text describes public top-\(k\) truncation.
- The formal model operates directly on the retained support.
- The 100-token examples use 100 retained candidates. The unbounded family uses \(t^2+2\) candidates.

These distinctions matter when interpreting the experimental example.

**Replacement for lines 25 to 27**

> The examples use a common public support with positive probabilities. The two finite examples retain 100 candidates, consistent with the experimental top-100 interpretation. Algorithm 1 masks indices in \(K\), while the accompanying text describes top-\(k\) truncation. The common-support construction can be embedded under either consistent masking convention.

**Replacement for lines 31 to 32**

> Equation (3) selects the largest feasible coefficient. Algorithm 1 permits nonnegative coefficients. The implementation text imposes \(0\le\lambda\le1.5\) and describes numerical bisection. Lean models exact maximization. The rational example selects one under both coefficient ranges.

### 2.4. Exact rational counterexample

**Lines 51 to 54, 418 to 523. OK.**

The public law has masses \(1/30,1/30\) and \(1/105\) on each remaining token.

The private laws have masses \(1/20,1/30\) and \(11/1176\) on each remaining token. The second private law exchanges the first two coordinates.

All three laws sum to one.

I independently obtained

\[
M_2(A,p_0)=\frac{3389}{3360},
\qquad
M_2(p_0,A)=\frac{4979}{4950}.
\]

The same values hold for \(B\).

The first moment is larger. It determines the radius.

The collections \((A,A,B,B)\) and \((A,B,B,B)\) differ at index one under zero-based indexing.

My exact reconstruction gives

\[
M_2(P,Q)=
\frac{6816748210087201}{5916140126769601},
\]

\[
M_2(Q,P)=
\frac{7725968788449801}{6816748210087201}.
\]

The printed moment bound is

\[
\left(\frac{3389}{3360}\right)^4
=\frac{131912598473041}{127455068160000}.
\]

Both output moments exceed it.

| Quantity | Independent numerical value | Docstring |
|---|---:|---:|
| \(D_2(P\Vert Q)\) | 0.141698325474559 | 0.1417 |
| \(D_2(Q\Vert P)\) | 0.125204668319626 | 0.1252 |
| \(4\beta\alpha\) | 0.034375674599206 | 0.0344 |

All rounded values are correct. Line 54 identifies them as rounded script results.

`mozo_printed_bound_fails` establishes positivity, normalization, cardinality, adjacency, maximal projections and both strict divergence inequalities.

There is no hidden feasibility assumption in this counterexample.

The inequality as printed fails for these parameters.

### 2.5. No universal constant

**Lines 55 to 57, 527 to 756. OK.**

The Lean result is stronger than the reference statement in Section 2.6.

For every real \(C\) and every \(\eta>0\), it supplies a positive \(\beta<\eta\) and a counterexample at order two with two factors.

The vocabulary has \(t^2+2\) tokens.

Writing \(x=1/t\), the larger directional input moment is

\[
1+x+\frac{x^2}{1-2x}.
\]

The other moment is

\[
1+\frac{x}{2}+\frac{x^2}{1-3x}.
\]

The first dominates for \(0<x\le1/4\). They agree at \(t=4\).

The bound

\[
0<\beta_t\le\frac{3}{4t}
\]

follows directly.

The output moment is

\[
\left(
\frac{5+(1-3/t)^2}
{4+(1-3/t)^2}
\right)^2.
\]

It exceeds \(36/25\) for every finite \(t\ge4\). Its limit is \(36/25\).

`fam_output_div` proves the strict finite-\(t\) inequality. `product_no_universal_constant` constructs the witness. `no_productGuarantee` converts it into failure of the general predicate.

The theorem does not establish impossibility of a constant depending on vocabulary size. The docstring correctly refers to a universal constant.

The simultaneous-all-orders strengthening from the reference report is explicitly excluded at lines 92 to 93. That exclusion is correct.

**Replacement for lines 73 to 76**

> In the family, the public law assigns total mass \(1-2/t\) to \(t^2\) ordinary tokens. The two private laws exchange the masses of two distinguished tokens. Their directional order-two divergences from the public law tend to zero. Normalizing the product increases the relative importance of the distinguished tokens. The output divergence stays above \(\log(36/25)\).

### 2.6. Experimental order and radius

**Lines 45 to 47, 58 to 59, 84 to 93, 763 to 846. OK for the theorem. PROBLEM for parts of the wording.**

The first SAMSum row of [Table 5](https://arxiv.org/html/2501.19287v1) reports the following values.

| Parameter | Paper | Lean or reference |
|---|---:|---:|
| Approximate DP epsilon | 1.0 | Context only |
| Converted total RDP budget | 0.539 | Context only |
| Rényi order | 14 | 14 |
| Maximum token positions | 5000 | Context only |
| Leakage parameter \(\beta\) | 0.081 | 0.081 |
| Projection radius \(\alpha\beta\) | 1.134 | 1.134 |
| Printed B.3 bound | 4.536 | 4.536 |

Table 4 gives four shots and truncation parameter 100. Section 4.1 specifies the cap \(1.5\).

The cap, order, leakage parameter and candidate count match.

The word *radius* should refer to \(1.134\). The value \(0.081\) is \(\beta\).

The laws in `expPublic` and `expMixed` reproduce the three-group construction from Section 2.7.

My independent numerical calculations give the following values.

| Law | \(D_{14}(p\Vert p_0)\) | \(D_{14}(p_0\Vert p)\) |
|---|---:|---:|
| \(A\) | 1.1114232682 | 1.1322114046 |
| \(B\) | 1.1086407288 | 1.1154335564 |
| \(W\) | 1.0063365685 | 0.2660642474 |

All six values are below \(1.134\).

The output divergences are numerically

\[
D_{14}(AW^3\Vert BW^3)=4.778113958593,
\]

\[
D_{14}(BW^3\Vert AW^3)=0.001129067299.
\]

The first direction violates \(4.536\). The reverse direction satisfies it.

Lean proves the necessary strict inequality through rational moment comparisons. I also verified

\[
3.105<e^{1.134}<3.11,
\qquad
3.11^4<110.
\]

The one-shot laws are proportional to \(p_0^{1/3}p^{2/3}\). Coefficient \(3/2\) gives exactly the desired mixed laws. Membership of the cap in the feasible set proves maximality.

This is a genuine counterexample for the capped mathematical decoder.

The uncapped order-14 example in Section 2.7 remains numerical. The Lean theorem covers the capped example.

#### Subsampling and totals

I independently reproduced the three numerical comparisons from Section 2.8.

| Setting | Substitution into A.4 | Actual mixture divergence |
|---|---:|---:|
| SAMSum, \(\epsilon=1\) | \(1.889820939\times10^{-6}\) | \(2.019561838\times10^{-6}\) |
| SAMSum, \(\epsilon=2\) | \(2.493551764\times10^{-6}\) | \(3.647910691\times10^{-6}\) |
| E2E, \(\epsilon=1\) | \(3.412970214\times10^{-7}\) | \(1.199034516\times10^{-6}\) |

These calculations insert \(4\beta j\) as the input RDP cost at each required order \(j\) in Theorem A.4.

The theorem requires valid input guarantees. Equation (3) checks the selected order. The B.3 counterexample invalidates the proposed general justification for this substitution.

The calculations do not refute the subsampling theorem.

I also reproduced the two smaller-radius numerical examples.

| Candidates | \(\beta\) | Printed bound | Actual divergence |
|---:|---:|---:|---:|
| 100 | 0.01 | 0.08 | 0.8982017274 |
| 50000 | 0.0001 | 0.0008 | 0.9129123291 |

The first SAMSum row's equal per-token allocation is

\[
0.539/5000=0.0001078.
\]

The numerical subsampled counterexample is below that allocation.

The initial two-level search and the later three-level example are correctly distinguished.

**Replacement for lines 44 to 47**

> The two-level examples at small \(\beta\) were verified numerically. The capped three-level example at the first SAMSum order and radius is proved in Lean. A tensor-product interpretation permits the additivity step, while the fixed-order triangle step still requires additional hypotheses. We found no violation of the reported total experimental privacy budgets.

**Replacement for lines 58 to 59**

> At \(\alpha=14\) and \(\beta=0.081\), the projection radius is \(1.134\). These are the order and radius of the first SAMSum row in Table 5. For four demonstrations, 100 retained tokens and coefficient cap \(3/2\), the inequality as printed fails for these parameters.

**Replacement for lines 84 to 91**

> The order-14 counterexample concerns one token before subsampling. The initial numerical search over two-level laws found no B.3 violation at the experimental parameters. The three-level construction proves a violation at one experimental order and radius. We also found numerical violations of the per-token expression obtained by substituting \(4\beta j\) into Theorem A.4. These numerical comparisons are outside the Lean development. We found no violation of the reported total experimental privacy budgets. Public truncation, post-processing, adaptive composition and subsampling retain their usual guarantees under their respective hypotheses. The utility measurements remain observations about the tested models.

### 2.7. Sharp repair and the two least upper bounds

**Lines 62 to 68, 945 to 1043, 1081 to 1174. PROBLEM in the prose.**

Both `IsLUB` statements quantify over the intended sets.

#### `isLUB_finMaxDiv_reweight`, lines 990 to 991

The set consists of

\[
D_\infty(P_w\Vert Q_w)
\]

for every strictly positive probability law \(w\).

The assumptions require a nonempty finite vocabulary and positive \(p,q\).

The set is nonempty. Uniform weights are admissible.

Restricting \(w\) to probability laws preserves the attainable values. Any positive weight vector can be divided by its sum without changing either reweighted output.

The proof concentrates the second output law near a coordinate with minimum likelihood ratio.

#### `isLUB_productDecoder`, lines 1098 to 1101

The set quantifies over all families of positive probability laws satisfying \(u_j=p\). It compares their decoder with the decoder obtained by replacing coordinate \(j\) by \(q\).

The assumption \(k\ne j\) supplies a second factor. This factor can implement any positive weight law. All other factors can be uniform.

The set is nonempty.

The theorem requires `IsLaw p` and positivity of \(q\). It permits unnormalized positive \(q\), since the decoder normalizes the product. The usual probability-law specialization follows immediately.

Neither least upper bound restricts the shared factors to a particular Rényi ball. This is important for the sharpness claim.

The strictness proofs are correct. For a nonconstant ratio \(p/q\), positive weights give a strict inequality. For a constant ratio, the bound is attained. For normalized laws, a constant ratio means \(p=q\).

The unconditional phrase “a supremum and not a maximum” at line 65 is too strong.

#### `productDecoder_repair`, lines 1166 to 1174

The theorem assumes the pointwise uniform bound on **both** laws at the replacement position.

The reference order \(\alpha_0\) is fixed. The conclusion holds for every evaluation order \(\alpha>1\).

The pure inequality is pointwise. Summation gives the corresponding event inequality. The reverse direction follows by exchanging the two families and using `logOsc_comm`.

**Replacement for lines 62 to 68**

> For a replacement of a positive factor \(p\) by \(q\), the log-likelihood oscillation bounds the pure privacy loss in both directions. It also bounds every finite-order Rényi divergence with order above one. With at least one other factor, the oscillation is the least upper bound of the infinite-order divergence over arbitrary positive shared factors. These factors are unrestricted by the projection ball. The supremum is unattained when \(p/q\) is nonconstant. When the two probability laws agree, the value zero is attained. If both replacement laws satisfy \(|\log(u/p_0)|\le\alpha_0\beta\) pointwise, the pure privacy bound is \(4\alpha_0\beta\). The same bound holds at every order above one.

### 2.8. Published proof and prior art

**Lines 72 to 80, 96 to 105. PROBLEM in the qualification of prior art.**

Equation (6) uses additivity for independent product measures. The decoder normalizes a pointwise product on one vocabulary. The normalization depends on the other factors.

Equation (7) invokes the triangle-like inequality under insufficient fixed-order hypotheses. The existing theorem `pmixed_fixed_order_triangle_fails`, `FixedOrderMixing.lean:346 to 350`, verifies the relevant failure.

The reference report's two proof objections are correct.

[Private PoEtry, Theorem 3.1](https://arxiv.org/html/2602.05012v1) uses clipped log probabilities and the exponential mechanism. Its clipping argument is a relevant precedent.

[Bounded-range mechanisms, Definition 2.2](https://arxiv.org/html/1909.13830) gives the relevant likelihood-ratio interpretation. The June 2020 date is the revision date of version two.

The reference verdict for the oscillation repair is **FOLLOWS EASILY**. The counterexample and the family have the narrower verdict **NOT FOUND**.

**Replacement for lines 98 to 105**

> The nearest precedent we found is Private PoEtry, arXiv 2602.05012v1, Theorem 3.1. It uses clipped log probabilities and the exponential mechanism. The oscillation bound follows easily from the bounded-range formulation in arXiv 1909.13830v2, Definition 2.2. The normalizing constant cancels when two privacy losses are subtracted. We did not find an earlier report of the B.3 counterexample or the family with an unbounded multiplicative factor in the sources examined.

## 3. A2. `DPLean/Selection/LimitedDomainVote.lean`

### 3.1. The paper, the implementation and the opening verdict

**Lines 7 to 13, 70 to 80, 132 to 134. PROBLEM in attribution.**

I checked the following versions.

| Version | Published statement | Result of comparison |
|---|---|---|
| [2412.04697v1](https://arxiv.org/html/2412.04697v1) | Algorithm 1, Theorem 1 | Whole-answer DP. The scale is unspecified. The corpus is partitioned before retrieval. |
| [2412.04697v2](https://arxiv.org/html/2412.04697v2) | Algorithm 1, Theorem 1 | Whole-answer DP. The scale is unspecified. Retrieval precedes uniform partition. |
| [2412.04697v3](https://arxiv.org/html/2412.04697v3) | Algorithm 2, Theorem 2 | Whole-answer DP. The scale is unspecified. The proof allows one changed voter. |

The [version history](https://arxiv.org/abs/2412.04697) confirms the date of v3 as 11 November 2025.

The v3 theorem concerns the complete answer with respect to the external corpus. Algorithm 2 invokes `LimitedDomain` with per-token parameters. The paper gives no explicit Gumbel scale or null-score formula for that invocation.

The opening correctly states this immediately. It explicitly attributes scale \(1/\epsilon\) to the public code.

The exact implementation details agree with the source inspection recorded in the reference report, lines 594 to 613. I used that inspection for the commit-specific findings. I did not independently retrieve the repository or execute its model environment.

The implementation-scale verdict is conditional. The phrase at lines 9 to 10 incorrectly describes the per-token premise as a printed inequality.

The cleanest attribution separates the per-token result from the complete-answer result.

**Replacement for lines 7 to 13**

> DPVoteRAG, arXiv 2412.04697v3, Algorithm 2 and Theorem 2, leaves the Gumbel scale and null-score formula unspecified. The public source at commit `28c79e5c6c0b01f9fb5f4ad1091824ea316bf315` uses scale \(1/\epsilon\) in `utils/dp.py`. Our negative verdict depends on this interpretation. With 50 voters, 50 candidates, \(V\ge52\), \(\delta=10^{-5}\) and \(\epsilon\in\{1,2,5\}\), the per-token privacy inequality assumed by the proof fails. Theorem 2 concerns the complete answer. Under the same implementation-scale interpretation, the inequality as printed fails for the five-token parameters described below. With scale \(2/\epsilon\) and the corresponding calibrated null score, the experimental limited-domain size admits a valid per-token guarantee.

**Replacement for lines 77 to 80**

> The mathematical mechanism corresponding to the public code's scale violates the proposed per-token guarantee. The five-token conclusion for Theorem 2 depends on the implementation-scale reading. The calibrated scale-two mechanism satisfies the per-token guarantee for \(\bar k=m\). A separate counterexample applies to the generalized mechanism with \(\bar k<m\) and offset one.

### 3.2. Adjacency and the modelling-choice table

**Lines 17 to 25, 82 to 100, 147 to 203. PROBLEM in the table's classifications.**

Section II-B of v3 uses equal-size corpora differing in one individual's data. Section II-C assigns one record to each individual.

The proof of Theorem 2 assumes that the retrieved collections differ by at most one document after matching common documents.

Uniform partition permits a coupling in which at most one group differs.

`VoteMoved` describes precisely one transfer between distinct tokens. The total stays fixed. `voteHist_moved` includes the additional possibility that the histogram remains unchanged.

`VoteMoveDP` quantifies over all finite output events. The relation is symmetric. This gives both ordered privacy inequalities.

An unchanged histogram automatically satisfies the desired inequality for the positive privacy parameters used in the repairs.

The modelling table includes all rows of Section 3.4 of the reference report. A few classifications overstate what the paper itself specifies.

| Lines | Finding |
|---|---|
| 86 to 88 | The corpus relation and the proof's retrieval assumption are represented correctly. |
| 89 to 92 | The experimental choices and the two-positive-count construction are compatible. |
| 93 | Padding with zero-count candidates is an implementation detail. |
| 94 | The paper describes stopping. Lean formalizes the output law and a product inequality. |
| 95 to 96 | Both scale classifications are correct. |
| 97 | The precise null threshold comes from the implementation and the cited mechanism. |
| 98 to 100 | The qualifications are correct. |

The table also needs the tie-order convention, vocabulary restriction and independent-noise convention.

**Replacement for lines 93 to 97**

> The public code supplies additional Gumbel samples for missing zero-count candidates. Our model gives these candidates distinct token identities using a fixed public priority order. The paper treats null as termination. Lean includes the null output and proves a five-factor probability inequality. The Gumbel scale and exact null-score formula depend on the chosen implementation. For the public-code threshold with 50 candidates, \(V\ge52\) gives \(d_*=2\).

**Additional modelling sentence**

> We assume an injective public tie order, independent Gumbel noise across candidates and fresh noise across generation steps. The five-token example uses distinguishable ordinary tokens and a generator whose votes are independent of the previous transcript.

### 3.3. Candidate changes and vocabulary restrictions

**Lines 252 to 352, 518 to 546, 679 to 734. OK.**

The reference proof bounds the number of departing candidates by two. Lean proves the stronger bound of one.

Let \(x\) receive the vote and \(y\) lose it.

For any departing candidate \(i\) and entering candidate \(j\), one of the following holds.

\[
i=y \quad\text{or}\quad j=x.
\]

Otherwise, the departing candidate's count cannot decrease and the entering candidate's count cannot increase. Their relative priority cannot reverse.

If two candidates departed, two would enter. One could then choose a departing candidate different from \(y\) and an entering candidate different from \(x\). This contradicts the preceding condition.

The proof at lines 319 to 352 implements this argument.

The result needs the same injective priority order on both inputs.

It justifies \(d=1\) for the repairs under vote-transfer adjacency.

The vocabulary restriction is also correct.

I verified these cases in Lean.

| Vocabulary | `ldStar V 50` |
|---:|---:|
| 50 | 0 |
| 51 | 1 |
| 52 | 2 |
| At least 52 | 2 |

`ld_scale_one_event` assumes a fixed \(d=2\). It works for \(V\ge50\).

The three named nonprivacy theorems use `ldStar`. They require \(V\ge52\).

This restriction preserves the experimental claim. The paper explicitly discusses vocabularies much larger than 52.

At \(V=50\), the formula with \(d_*=0\) needs separate interpretation. Lean's total real logarithm would assign a value to \(\log0\). The named implementation counterexamples avoid this case.

For \(V<2\) or zero voters, a general `VoteMoveDP` statement can be vacuous because there is no transfer. I verified the single-token-vocabulary case in scratch Lean. The substantive examples all have valid neighbours.

### 3.4. Gumbel law and integral

**Lines 27 to 29, 165 to 174, 387 to 408, 883 to 969, 119 to 121. OK.**

The closed-form law is normalized and nonnegative.

For \(s>0\), the file defines the correct CDF and density,

\[
F_s(x)=\exp(-\exp(-x/s)),
\]

\[
f_s(x)=s^{-1}\exp(-x/s)F_s(x).
\]

`hasDerivAt_gumbelCDF` proves the derivative identity.

`integral_gumbel_win` proves

\[
\int_{\mathbb R}
f_s(x-a_i)
\prod_{j\ne i}F_s(x-a_j)\,dx
=
\frac{e^{a_i/s}}{\sum_j e^{a_j/s}}.
\]

The proof establishes integrability and the limiting values of an antiderivative.

`ldLaw_eq_integral` instantiates the identity with exactly the selected tokens and the null candidate. Its membership hypothesis identifies an available output.

Unavailable tokens have probability zero directly from `ldWeight`.

Consequently, the Gumbel interpretation has substantial formal content.

The remaining informal step identifies the integral with the probability of the argmax event under an independent product of Gumbel measures. There is no formal random vector, independence theorem or measurable argmax construction in this file.

Lines 119 to 120 already disclose this limitation accurately.

**Replacement for lines 27 to 29**

> `ldLaw` is the normalized exponential-weight law. For positive scale, `integral_gumbel_win` proves the standard Gumbel winner integral. `ldLaw_eq_integral` specializes that integral to the selected tokens and the null score. The interpretation of the integral through independent Gumbel draws uses the usual conditioning argument outside Lean.

### 3.5. Scale-one counterexample

**Lines 35 to 40, 61 to 63, 636 to 772. OK.**

The two vote histograms are

\[
(25,25,0,\ldots),\qquad(26,24,0,\ldots).
\]

The event is release of the second ordinary token.

`exists_votes_example` constructs 50 actual votes that differ at one position.

There are 48 retained zero-count candidates. The next count is zero. The null weight is

\[
B=200000e^\epsilon.
\]

The event probabilities are exactly

\[
P=\frac{e^{25\epsilon}}{2e^{25\epsilon}+48+B},
\]

\[
Q=\frac{e^{24\epsilon}}{e^{26\epsilon}+e^{24\epsilon}+48+B}.
\]

My independent results are as follows.

| \(\epsilon\) | Numerical \(P-e^\epsilon Q\) | Numerical value of Lean's analytic lower bound | Proved nonprivacy cutoff |
|---:|---:|---:|---:|
| 1 | 0.175971768239130 | 0.175962863168057 | 0.17 |
| 2 | 0.367098885582960 | 0.367088885582960 | 0.36 |
| 5 | 0.493262358889348 | 0.493252358889348 | 0.49 |

The docstring's values `0.17597`, `0.36710` and `0.49326` are correctly rounded and explicitly attributed to a script.

The lower bounds `0.17`, `0.36` and `0.49` are exact Lean results.

The general lower bound holds for all \(\epsilon\ge1\).

The proof requires no hypothesis asserting the privacy failure itself.

The construction also survives uniform partition in the reference report's singleton-group example. A deterministic generator assigns an ordinary token to each retrieved document. Permuting singleton groups preserves the histogram.

The formalization stops at the vote-list representation.

### 3.6. Five-token answer

**Lines 41 to 42, 78, 94, 116 to 117, 774 to 779. PROBLEM.**

`ld_scale_one_five_steps` proves exactly

\[
P^5-e^{10}Q^5>\frac{31}{1000}.
\]

My independent numerical reconstruction gives

\[
0.0312085386810797.
\]

The theorem uses \(\epsilon_{\rm token}=2\), \(\delta_{\rm token}=10^{-5}\), five equal factors and total epsilon ten.

The reference report selects total delta \(10^{-4}\). The paper's experimental section also specifies this total delta. Table I includes total epsilon ten.

The number \(10^{-4}\) does not occur in the Lean theorem. The comparison follows immediately from \(0.031>10^{-4}\).

Five repetitions have nominal sequential costs

\[
5\cdot2=10,\qquad
5\cdot10^{-5}=5\cdot10^{-5}.
\]

The target \(10^{-4}\) allows additional slack.

The stopped-transcript interpretation is correct under the reference construction. The event consists of exactly five occurrences of the second ordinary token. Early termination, EOS, null and other tokens all exclude the event.

Lean establishes the product inequality. The derivation of the transcript probability and the choice of generation length remain outside the theorem.

**Replacement for lines 41 to 42**

> For per-token parameters \((2,10^{-5})\), the reference example selects the total target \((10,10^{-4})\) and five generation steps. With prefix-independent votes and fresh independent noise, the event that all five outputs are the second ordinary token has probability \(P^5\) or \(Q^5\). Early termination excludes this event. Lean proves \(P^5-e^{10}Q^5>0.031\). This exceeds the selected total delta.

**Replacement for line 78**

> Under the public-code interpretation, the five-token event violates the complete-answer inequality for the selected target \((10,10^{-4})\). The stopped-transcript interpretation is given in Section 3.7 of the reference report.

### 3.7. Scale-two repairs

**Lines 46 to 53, 65 to 68, 518 to 591. PROBLEM in parameter coverage.**

[DP-OPT, Algorithm 4](https://arxiv.org/html/2312.03724v2) prints Gumbel scale \(2\Delta_\infty/\epsilon_0\).

For one vote transfer, \(\Delta_\infty=1\) and \(\Delta_0=2\).

The printed null score specializes to

\[
h_{(\bar k+1)}+1+
\frac2\epsilon
\log\frac{\min(2,\bar k,V-\bar k)}{\delta}.
\]

This agrees with the Lean repair.

The published algorithm assumes \(\bar k<V\). The generalized Lean repair also permits \(\bar k=V\) with a separately supplied positive \(d\).

The three repair theorems have these exact scopes.

| Theorem | Conditions | Offset |
|---|---|---:|
| `ld_repair_private` | \(1\le m<V,\ k=m,\ d=d_*\) | 1 |
| `ld_repair_of_one_le` | \(m\le k\le V,\ d\in\mathbb N,\ d\ge1\) | 1 |
| `ld_repair_general` | \(k\le V,\ d\in\mathbb N,\ d\ge1\) | 2 |

Each assumes an injective priority order, \(\epsilon>0\) and \(\delta>0\).

The usual informative privacy range is \(0<\delta<1\). The formal inequalities also hold for larger positive delta.

The generalized offset-two repair is valid. Its proof establishes the required bound on unmatched counts,

\[
h_i\le h_{(k+1)}+2.
\]

The proof at lines 430 to 513 bounds the null weight, the normalizer, all common-output probabilities and the lost mass.

Line 65 says each weight changes by a multiplicative factor of at most \(e^\eta\). This is false for a departing candidate. Its weight becomes zero.

The argument applies the multiplicative bound to common outputs. The unmatched mass is handled separately.

`VoteMoveDP.mixture` proves preservation under a finite mixture with nonnegative data-independent weights summing to one.

**Replacement for lines 46 to 48**

> Assume \(\epsilon>0\), \(0<\delta<1\) and a fixed injective public priority order. At scale \(2/\epsilon\), offset one and \(k=m<V\) with \(m\ge1\), the calibrated threshold with \(d=d_*\) gives \((\epsilon,\delta)\)-DP. More generally, the same guarantee holds for \(m\le k\le V\) and every positive integer \(d\). At most one candidate can leave the domain, so \(d=1\) suffices.

**Replacement for lines 52 to 53**

> At scale \(2/\epsilon\), offset two gives the guarantee for every \(k\le V\), every vote total \(m\) and every positive integer \(d\). A finite data-independent random choice of public priority order preserves these guarantees.

**Replacement for lines 65 to 68**

> Put \(\eta=\epsilon/2\). Each common candidate weight and the null weight change by a factor of at most \(e^\eta\). Comparing the ordered counts gives the same bound for the normalizers. Each common output therefore has a probability ratio at most \(e^\epsilon\). The calibrated null weight bounds the probability of a departing candidate by \(\delta\). At most one candidate departs.

### 3.8. Second counterexample

**Lines 49 to 51, 806 to 881. PROBLEM in the description of the parameters.**

For \(V\ge2\), \(m=2\), \(k=1\), \(d_*=1\) and offset one, consider

\[
h=(2,0),\qquad h'=(1,1).
\]

The public priority order favors the second token in a tie.

The first token leaves the selected domain.

For every positive epsilon and delta, its original probability is

\[
p=\frac{e^{\epsilon/2}}
{e^{\epsilon/2}+1/\delta}.
\]

Its neighbouring probability is zero.

The strict inequality \(p>\delta\) is equivalent to

\[
0<\delta<1-e^{-\epsilon/2}.
\]

This is exactly the restriction in `ld_scale_two_not_private`.

At \(\epsilon=2,\delta=10^{-5}\), I obtained

\[
p=0.0000271820793990656.
\]

The Lean lower bound \(2.7\times10^{-5}\) is correct.

The result applies to a generalized limited-domain mechanism. It has no adverse consequence for the proved \(\bar k=m\) repair.

It also leaves the original add/remove guarantee intact.

**Replacement for lines 49 to 51**

> Scale \(2/\epsilon\) with offset one can fail when \(k<m\). Take \(V\ge2\), \(m=2\), \(k=1\), \(d=d_*=1\) and neighbouring histograms \((2,0)\) and \((1,1)\). Give the second token priority in a tie. For every \(\epsilon>0\) and \(0<\delta<1-e^{-\epsilon/2}\), the first token has probability greater than \(\delta\) on the first input and zero on the second. At \(\epsilon=2,\delta=10^{-5}\), Lean proves a probability greater than \(2.7\times10^{-5}\).

### 3.9. Full-domain pure privacy

**Lines 55 to 57. PROBLEM in the omitted hypotheses.**

I checked `DPLean/Selection/VoteSoftmax.lean`, lines 37 to 39, 64 to 65, 105, 391 to 399 and 422 to 424.

For \(V\ge2\), \(m\ge1\) and \(s>0\), the exact parameter is

\[
\frac1s+
\log
\frac{e^{m/s}+V-1}
{e^{(m-1)/s}+e^{1/s}+V-2}.
\]

It is strictly below \(2/s\).

`softmax_vote_iff` is stated for nonnegative real score vectors of fixed mass. The attaining vectors correspond to integer vote histograms after scaling. The exact result therefore specializes to one vote transfer.

**Replacement for lines 55 to 57**

> With \(V\ge2\), \(m\ge1\), \(s>0\), all tokens available and no null output, the mechanism is softmax on the scaled counts. `softmax_vote_iff` gives its exact pure privacy parameter with \(a=m/s\) and \(b=1/s\). The attaining score vectors correspond to a single integer vote transfer. `voteEps_lt_two_mul` places the parameter strictly below \(2/s\).

### 3.10. Prior art and unaffected results

**Lines 102 to 134. PROBLEM in attribution and novelty classification.**

The following precedents are relevant.

- [Durfee and Rogers, Section 2 and Algorithm 1](https://arxiv.org/html/1905.04273v2) use addition or deletion of one user's contributions. Lemmas 4.1 and 4.3 distinguish monotonic score changes from general changes.
- [DP-OPT, Algorithm 4](https://arxiv.org/html/2312.03724v2) prints the scale-two mechanism and its calibrated threshold.
- [The October 2026 survey, Table 1](https://arxiv.org/html/2610.21245v2) identifies fixed-size replacement for DPSparseVoteRAG. It gives the group-privacy conversion from add/remove to replacement.
- [MuRAG, Algorithm 7](https://arxiv.org/html/2511.07637v2) replaces the limited-domain step with the exponential mechanism.
- [SparsePay-RAG](https://arxiv.org/html/2609.27406v1) explicitly accounts for a swap induced by top-\(K\) retrieval.

The survey's named algorithm is DPSparseVoteRAG. The docstring attributes the survey's statement directly to DPVoteRAG. Both algorithms share the original paper's replacement model. The citation should identify the algorithm actually named in the survey.

The reference report gives four distinct novelty verdicts.

| Result | Reference verdict |
|---|---|
| Implementation-scale failure | Partly known |
| Scale-two repair for \(k=m\) | Follows easily |
| Offset-one failure for unrestricted \(k<m\) | No earlier explicit report found |
| Exact pure cost without truncation or null | Known within the library |

The single label at line 125 obscures these distinctions.

The experimental grid is accurately described. The paper includes 50 voters, one retrieved document per voter, \(\bar k=m\), token epsilon \(1,2,5\) and token delta \(10^{-5}\).

The statements concerning uniform partition, composition, empirical accuracy and the absence of a complete DPSparseVoteRAG counterexample agree with the reference report.

**Replacement for lines 125 to 130**

> The sensitivity issue is partly known. Durfee and Rogers distinguish monotonic and general score changes in Lemmas 4.1 and 4.3 of arXiv 1905.04273v2. DP-OPT, arXiv 2312.03724v2, Algorithm 4, gives the scale-two calibration. The experimental-domain repair follows easily from these precedents and the vote-transfer argument. The survey arXiv 2610.21245v2 identifies fixed-size replacement for DPSparseVoteRAG and gives the generic group conversion. Both voting algorithms in arXiv 2412.04697v3 use the same replacement model. MuRAG uses an exponential mechanism, and SparsePay-RAG accounts for a retrieval-induced swap. We did not find an earlier explicit report of either counterexample in the sources examined. The full-domain pure privacy parameter was already available in `VoteSoftmax`.

## 4. A3. `DPLean/Selection/KeywordStability.lean`

### 4.1. Model and deterministic stability

**Lines 13 to 25, 82 to 95, 145 to 272. OK.**

The file represents a response as a finite set of keywords. This ensures that one response contributes at most one count to each keyword.

`kwCount` counts response membership. Repeated occurrences within a response have no additional effect.

`KwBeats` compares counts and then uses a fixed linear order. `topKw` selects the unordered set of the first \(k\) keywords.

`card_topKw` proves its cardinality.

`kthCount` implements the order statistic through its counting characterization. `kwGap` uses natural-number subtraction. The order-statistic inequality prevents unwanted truncation.

`ReplaceDocs r` is Hamming distance at most \(r\) on fixed-length response lists.

`ReplaceDocs.count` proves both directional count inequalities. The sensitivity assumption in `topKw_eq_of_gap` is therefore discharged by the document model in `keywords_stable`.

The deterministic argument gives

\[
H'_i-H'_j\ge d_k(H)-2r
\]

for every originally selected \(i\) and unselected \(j\).

The strict inequality \(d_k>2r\) proves stability.

This is faithful to Section 4.1 of the reference report.

One modelling qualification remains. The formalization has no patient identifiers or retrieval operation. Patient-level interpretation depends on a bound on the number of affected responses.

### 4.2. Greatest unstable gap and least safe threshold

**Lines 24 to 26, 289 to 426. OK, with an important boundary qualification.**

`isGreatest_unstable_gap` uses the set

\[
\left\{
g:
\exists R,R',\
\operatorname{ReplaceDocs}_r(R,R')
\land K(R)\ne K(R')
\land d_k(R)=g
\right\}.
\]

The quantifiers range over actual response collections.

The parameters \(N,r,k\), the vocabulary and the public order are fixed.

The gap belongs to the first collection. Symmetry allows either endpoint to be considered.

The assumptions are

\[
1\le k<V,\qquad 1\le r\le N.
\]

`exists_unstable` supplies membership of \(\min(N,2r)\). The upper bound follows from the document count and stability.

The nonemptiness proof is constructive. It works with an arbitrary fixed public order.

The Lean construction places the \(k-1\) additional keywords in every document. Their counts are \(N\). Section 4.2 of the reference uses counts \(2r\) in the large-\(N\) example. Both constructions are valid.

There is no separate `IsLeast` declaration in the three files. `stable_threshold_iff` establishes the corresponding least-threshold characterization over natural numbers.

For \(N\ge2r\),

\[
\bigl(\forall R,R',\
R\sim R'\land d_k(R)>T
\Rightarrow K(R)=K(R')\bigr)
\iff T\ge2r.
\]

This is exactly the intended deterministic result.

There is an important boundary case. I verified in Lean that

\[
N\le2r\implies d_k(R)\le2r
\]

for every response collection.

At \(N=2r\), the least safe strict threshold is correct, but the deterministic test cannot pass.

For \(N<2r\), the greatest unstable gap is \(N\). The threshold \(N\) is safe because no gap exceeds it.

The randomized PTR test can still release a set in these cases.

**Replacement for lines 23 to 26**

> Fix \(1\le k<V\) and \(1\le r\le N\). A gap greater than \(2r\) guarantees the same unordered top-\(k\) set for every neighbour. The largest attainable unstable gap is \(\min(N,2r)\). For \(N\ge2r\), the strict deterministic test \(d_k>T\) is universally safe exactly when the natural-number threshold satisfies \(T\ge2r\). When \(N\le2r\), the strict test \(d_k>2r\) cannot pass.

### 4.3. Threshold two and the explicit witness

**Lines 27 to 28, 428 to 442. PROBLEM.**

`threshold_two_fails` assumes

\[
r\ge2,\qquad N\ge2r.
\]

The docstring says that threshold two is insufficient for every \(r\ge2\), without stating the condition on \(N\).

At \(N=r=2\), every gap is at most two. The strict test cannot pass. The unrestricted interpretation is therefore false.

The sharp maximum theorem gives a slightly stronger general characterization. For \(1\le r\le N\), threshold two fails exactly when

\[
\min(N,2r)>2.
\]

In particular, \(N=3,r=2\) already permits failure. I verified this instance in Lean.

`threshold_two_fails_explicit` proves a statement about count vectors. The explicit values are correct.

| Quantity | First input | Second input |
|---|---:|---:|
| Counts | \((0,4)\) | \((2,2)\) |
| Selected keyword | 1 | 0 |
| Gap | 4 | 0 |
| Maximum coordinate change | 2 | 2 |

I additionally proved in scratch Lean that these exact vectors arise from two collections of four documents differing in two positions.

**`threshold_two_fails` is a deterministic instability statement.** It contains no Gaussian mechanism and no privacy parameter.

The actual patient-level privacy lower bound appears in `kwPTR_two_leak` and `kwPTR_two_delta_ge`.

**Replacement for lines 27 to 28**

> Threshold two guarantees deterministic stability for one changed response. For every \(r\ge2\) and \(N\ge2r\), there are neighbouring response collections with a gap greater than two and different selected sets. For \(r=2\), \(N=4\), \(k=1\) and two keywords, the count vectors \((0,4)\) and \((2,2)\) give an explicit example.

### 4.4. The printed Gaussian test

**Lines 50 to 57, 457 to 462. PROBLEM.**

I checked [arXiv 2602.14374v1, Algorithm 2 and Theorem A.10](https://arxiv.org/html/2602.14374v1).

Algorithm 2 prints

\[
\widehat d_k
=
\max(2,d_k)
+\mathcal N(0,4\sigma^2)
-\Phi(1-\delta;0,2\sigma).
\]

It releases the exact top-\(k\) tokens when \(\widehat d_k>2\).

The printed expression contains \(\Phi\), without the inverse symbol.

The proof of Theorem A.10 evaluates the corresponding Gaussian upper-tail probability as \(\delta\). This determines the intended shift as the \(1-\delta\) quantile.

The earlier [arXiv 2511.04332v1, Theorem 7](https://arxiv.org/html/2511.04332v1) explicitly writes \(\Phi^{-1}\) and defines it as the Gaussian inverse CDF.

Under this reading,

\[
\Phi^{-1}(1-\delta_1;0,2\sigma)
=2\sigma z_{1-\delta_1}.
\]

The Lean definition is faithful to this interpretation.

The distinction changes the mathematics. For example, at \(\sigma=2,\delta_1=10^{-6}\), a literal CDF interpretation gives a numerical release probability of approximately \(0.4405099022\) at an unstable gap. I independently reproduced that value.

The reference report explicitly discusses the ambiguity at lines 1446 to 1460. The module docstring should preserve it.

Theorem A.10 concerns the top-\(k\) primitive. The proof of A.12 applies it to a histogram differing in one response after retrieval. The paper makes no multi-document patient-level claim here.

**Replacement for lines 52 to 57**

> Algorithm 2 of arXiv 2602.14374v1 prints the shift \(\Phi(1-\delta;0,2\sigma)\). The proof of Theorem A.10 assigns upper-tail probability \(\delta\) to this shift. We therefore interpret it as the Gaussian quantile \(2\sigma z_{1-\delta}\), consistent with the explicit inverse CDF in Theorem 7 of arXiv 2511.04332v1. Under this reading, `kwPTR 2 σ z k` models the test for a fixed public \(k\) and an unordered output set. The single-response approximate RDP guarantee remains valid for orders above one. The patient-level results concern the additional adjacency model studied here.

### 4.5. The repaired PTR mechanism

**Lines 29 to 30, 44 to 48, 460 to 462, 533 to 614. OK mathematically. PROBLEM in the omitted parameters.**

`kwPTR` is a pushforward of the standard Gaussian probability measure.

It releases a set precisely when

\[
\max(u,d_k)+u\sigma Z-u\sigma z>u,
\qquad Z\sim N(0,1).
\]

For \(u=2r\), its noise variance is

\[
(2r\sigma)^2=4r^2\sigma^2.
\]

The release probability proved by `kwPTR_release` is

\[
\Phi\left(
\frac{\max(u,d_k)-u}{u\sigma}-z
\right).
\]

`kwPTR_other` proves that any other set has probability zero.

The defining calibration hypothesis is

\[
\Phi(-z)=\delta_1.
\]

This is the standard normal quantile condition. A finite real \(z\) implies \(0<\delta_1<1\).

`kwPTR_dp` assumes \(r\ge1\), \(1\le k<V\), \(\sigma>0\) and \(\epsilon\ge0\).

It does not require \(N\ge2r\). The privacy upper bound holds for every \(N\).

The gap has sensitivity at most \(2r\). Taking its maximum with \(2r\) preserves that bound. Dividing by the Gaussian standard deviation gives standardized sensitivity \(1/\sigma\).

#### Why the maximum is valid

For a fixed neighbouring pair, there are exactly two cases.

**Case 1. The selected sets agree.**

Both outputs are a common post-processing of Gaussian measurements with standardized sensitivity at most \(1/\sigma\).

The Gaussian profile gives

\[
\delta_G(\epsilon;\mu)
=
\Phi\left(-\frac{\epsilon}{\mu}+\frac{\mu}{2}\right)
-
e^\epsilon
\Phi\left(-\frac{\epsilon}{\mu}-\frac{\mu}{2}\right),
\qquad \mu=1/\sigma.
\]

The implementation matches `GaussianProfile.lean`, lines 28 to 30.

**Case 2. The selected sets differ.**

Stability implies that both gaps are at most \(2r\). Both release probabilities equal \(\delta_1\).

The common failure outcome has probability \(1-\delta_1\) under both inputs. Each input has a distinct set with probability \(\delta_1\).

For every \(\epsilon\ge0\), the required event inequality holds with additive term \(\delta_1\).

Every neighbouring pair belongs to one of these cases. Consequently,

\[
\boxed{\delta=
\max\{\delta_1,\delta_G(\epsilon;1/\sigma)\}}
\]

is a valid uniform bound.

Adding the two terms is unnecessary.

The proof at lines 597 to 614 implements precisely this case distinction.

The docstring correctly declines to claim that the resulting delta is optimal.

**Replacement for lines 29 to 30**

> For \(r\ge1\), \(1\le k<V\), \(\sigma>0\) and \(\Phi(-z)=\delta_1\), the mechanism uses threshold \(2r\) and Gaussian standard deviation \(2r\sigma\). For every \(\epsilon\ge0\), it satisfies \((\epsilon,\max\{\delta_1,\delta_G(\epsilon;1/\sigma)\})\)-DP, where \(\delta_G\) is the Gaussian privacy profile. For every \(\alpha>1\), it also satisfies \(\delta_1\)-approximate \((\alpha,\alpha/(2\sigma^2))\)-RDP.

### 4.6. `ApproxRenyiLE`

**Lines 616 to 619, 642 to 718. OK, with a definition-level qualification.**

This is a recognized conditional-event formulation of approximate Rényi differential privacy.

The direct source is [arXiv 2602.14374v1, Definition A.5](https://arxiv.org/html/2602.14374v1). That definition credits Bun and Steinke (2016) and Zhu and Wang (2022).

The Lean predicate requires measurable events \(E,E'\) such that

\[
P(E)\ge1-\delta,\qquad Q(E')\ge1-\delta,
\]

and

\[
D_\alpha(P\mid E\Vert Q\mid E')\le\epsilon.
\]

`RenyiLE`, `DPLean/Renyi/Basic.lean:20 to 21`, uses absolute continuity and the correct exponential moment inequality.

There are two logical qualifications.

1. `ApproxRenyiLE` is parameterized by one order. Definition A.5 writes the events before the universal order quantifier.
2. The Lean theorem assumes \(\alpha>1\). The paper's definition writes \(\alpha\ge1\).

For the first qualification, the proof itself chooses events independent of the order.

- Equal selected sets use the entire output space.
- Different selected sets use the failure event on both sides.

Thus the mathematical argument supplies common events for all \(\alpha>1\). The public Lean theorem exposes the fixed-order formulation.

For the second qualification, the order-one KL endpoint is outside the theorem.

There is no zero-probability conditioning loophole. Lines 711 to 715 explicitly prove positive failure mass before simplifying the conditional measures.

**Additional sentence for lines 29 to 30 or 52 to 55**

> We use the conditional-event definition of approximate RDP from Definition A.5 of arXiv 2602.14374v1, attributed there to Bun and Steinke and to Zhu and Wang. The Lean statement is for each fixed order \(\alpha>1\). Its proof chooses the same conditioning events for every such order.

### 4.7. Patient-level privacy lower bound

**Lines 31 to 33, 722 to 746. PROBLEM in the missing restriction on \(N\).**

The theorem requires

\[
1\le k<V,\qquad r\ge1,\qquad N\ge2r,\qquad\sigma>0.
\]

At the attained unstable gap \(2r\), the threshold-two mechanism releases the original set with probability

\[
\Phi\left(
\frac{2r-2}{2\sigma}-z
\right)
=
\Phi\left(\frac{r-1}{\sigma}-z\right).
\]

The neighbour assigns probability zero to that set.

The event inequality therefore forces

\[
\delta\ge
\Phi\left(\frac{r-1}{\sigma}-z\right)
\]

for every epsilon.

At \(r=1\), this is \(\Phi(-z)=\delta_1\).

For \(r\ge2\), it is strictly larger than \(\delta_1\).

The result concerns the patient-level reuse of the threshold-two mechanism. It establishes a lower bound on the required approximate-DP delta. It does not establish failure of every possible privacy guarantee.

I independently reproduced the numerical examples from Section 4.4 of the reference report using \(\sigma=1,\delta_1=10^{-6}\).

| \(r\) | Numerical release probability |
|---:|---:|
| 1 | 0.000001 |
| 2 | 0.00008721761014 |
| 5 | 0.22559748985 |
| 10 | 0.999989146876 |

These values are outside the module docstring and outside its Lean theorems. The symbolic probability formula is proved.

**Replacement for lines 31 to 33**

> Suppose \(N\ge2r\), \(r\ge1\) and \(\sigma>0\). Applying the single-response test with threshold two and Gaussian standard deviation \(2\sigma\) to the patient-level adjacency relation gives an attainable event with probability \(\Phi((r-1)/\sigma-z)\) on one input and zero on its neighbour. Every approximate-DP guarantee for this mechanism under that relation requires delta at least this large. The value equals \(\delta_1\) for \(r=1\) and exceeds it for \(r\ge2\).

### 4.8. Clinical interpretation and limits

**Lines 35 to 40, 59 to 64. PROBLEM.**

The sentence that a test calibrated for one note “does not protect this patient” is too broad.

The proof establishes a specific lower bound. Its consequences depend on the chosen privacy parameters and the allowed number of affected responses.

Grouping notes by patient gives \(r=1\) only when changing one patient can affect at most one response after retrieval, matching and generation.

Likewise, the number of retrieved notes belonging to a patient may be insufficient to determine the sensitivity of the entire retrieval pipeline.

The reference report, line 1081, correctly identifies the necessary quantity as the number of responses the patient can affect.

The ranked-output qualification is substantively correct. The phrase concerning stable internal gaps is imprecise. The required property concerns the relative ordering of the selected keywords.

**Replacement for lines 37 to 40**

> A patient-level analysis requires a bound \(r\) on all response sets that can change when one patient's data changes. This includes replacements caused by retrieval. Grouping records by patient gives the single-response model when the resulting retrieval and generation procedure changes at most one response. For a bound of \(r\) affected responses, the threshold \(2r\) and Gaussian standard deviation \(2r\sigma\) give the guarantees proved here. Reusing the single-response calibration can require a larger delta.

**Replacement for lines 61 to 62**

> These results concern an unordered set. Releasing a ranked list also requires control of changes in the relative order of the selected keywords. The boundary gap alone does not provide that control.

### 4.9. Prior art

**Lines 8 to 9, 66 to 70. OK.**

The reference classification **FOLLOWS EASILY** is justified.

I verified the relevant antecedents.

- [arXiv 2305.01639v2, Appendix A.3.2 and Algorithm 5](https://arxiv.org/html/2305.01639v2) contains keyword selection through PTR and the threshold-two stability argument.
- [arXiv 2511.04332v1, Theorem 7](https://arxiv.org/html/2511.04332v1) gives the Gaussian test with an explicit inverse CDF.
- [arXiv 2602.14374v1, Algorithm 2 and Theorem A.10](https://arxiv.org/html/2602.14374v1) applies the primitive to response histograms.

The patient-level extension uses coordinate sensitivity \(r\), gap sensitivity \(2r\), and the corresponding Gaussian rescaling.

The exact finite-\(N\) maximum and the attained leakage event are useful explicit characterizations. The reference report gives no basis for a broad novelty claim.

**Publication wording for lines 66 to 70**

> Private top-\(k\) keyword selection through propose-test-release is known. Relevant precedents include Algorithm 5 of arXiv 2305.01639v2, Theorem 7 of arXiv 2511.04332v1 and Theorem A.10 of arXiv 2602.14374v1. The patient-level calibration follows easily by bounding the change of each count by \(r\) and the change of the boundary gap by \(2r\). We give the exact largest unstable gap for fixed \(N\) and an explicit patient-level leakage event for the single-response calibration.

## 5. Numerical and publication-status inventory

The following inventory distinguishes proved quantities, numerical evaluations and externally sourced parameters.

| File and lines | Quantity | Status |
|---|---|---|
| A1, 8 and 98 | 31 January 2025, v1 | Verified publication metadata |
| A1, 26 to 32 | 100 candidates, four shots, cap 1.5 | Verified paper parameters and exact Lean examples |
| A1, 42 to 45 | Two-level small-radius examples | Numerical, explicitly identified |
| A1, 51 to 54 | Order 2, \(2\beta=\log(3389/3360)\), both moment fractions and fourth-power bound | Exact Lean results |
| A1, 54 | 0.1417, 0.1252, 0.0344 | Correct numerical rounding, explicitly labelled |
| A1, 55 to 57 | Two shots, \(t\ge4\), \(3/(4t)\), \(\log(36/25)\) | Exact Lean results |
| A1, 58 to 59 | Order 14, 0.081, four shots, 100 tokens, \(3/2\) | Exact Lean counterexample and verified paper parameters |
| A1, 67 to 68 | \(4\beta\alpha_0\) | Exact Lean bound under both pointwise hypotheses |
| A1, 84 to 88 | Experimental subsampling violations | Numerical, explicitly identified |
| A1, 99 to 101 | February 2026, June 2020 | Verified publication and revision dates |
| A2, 7 to 13 | Commit identifier and implementation scale | Source inspection recorded in reference Section 3.3 |
| A2, 10 to 12 | 50 votes, epsilon 1, 2, 5, delta \(10^{-5}\) | Exact Lean instances and verified experimental grid |
| A2, 23 to 24 | Offset 1 and \(d_*=\min(2,k,V-k)\) | Exact definitions, implementation attribution from reference |
| A2, 35 to 36 | 50 candidates, \(V\ge50\), 25/25 and 26/24, analytic event bound | Exact Lean result |
| A2, 37 to 39 | \(V\ge52\), 0.36, 0.17, 0.49 | Exact Lean results |
| A2, 38 to 39 | 0.36710, 0.17597, 0.49326 | Correct numerical rounding, explicitly attributed to script |
| A2, 41 to 42 | Five steps, epsilon 2, total epsilon 10, advantage above 0.031 | Exact Lean result |
| A2, 42 and 776 | Total delta \(10^{-4}\) | **External target. Its status requires explicit identification.** |
| A2, 46 to 53 | Scale 2, offsets 1 and 2, \(d\ge1\), candidate-loss bound 1 | Exact Lean results with the stated hypotheses |
| A2, 49 to 51 | Two voters, one candidate, \(2.7\times10^{-5}\) | Exact Lean example |
| A2, 55 to 57 | \(a=m/s,\ b=1/s,\ 2/s\) | Exact imported result after specialization |
| A2, 61 to 63 | 48 zero counts, null weight \(200000e^\epsilon\) | Exact Lean calculation |
| A3, 23 to 28 | \(2r,\min(N,2r)\), count vectors \((0,4),(2,2)\) | Exact Lean results |
| A3, 29 to 33 | Gaussian variance, maximum of failure terms, RDP cost and attained probability | Exact Lean results |
| A3, 52 to 55 | \(2\sigma z\) | Exact mathematical interpretation of the printed quantile notation |

The numerical approximations appearing in the module docstrings are accurate. The principal outstanding labelling issue is A2's selected total delta. The remaining numerical issues concern hypotheses and the distinction between externally sourced parameters and proved inequalities.