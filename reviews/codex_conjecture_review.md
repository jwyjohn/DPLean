MAJOR

1. docs/文献对照.md:208,220,222,254. ElsUlsDefs.lean:20–26. Status of Conjecture 1.

“The literal statement is false” is justified. The attribution needs a precise version identifier.

I checked [Charles et al., arXiv 2407.07737v1, Section 3](https://arxiv.org/html/2407.07737v1). The authors explicitly define both multipliers as infima, use symmetric hockey-stick divergence, and quantify over all five parameters. Their Theorems 1 and 2 allow ε = 0. Their Lemma 1 covers one direction of integer-order Rényi divergence.

The [SaTML 2025 proceedings listing](https://satml.org/2025/accepted-papers/) confirms the retitled publication. I could not verify the conjecture in the IEEE full text.

Line 208 still labels the conjecture open despite the counterexamples. Line 222 overstates the literature search. The notes describe 54 and 6 citation records, inspection of citation contexts and selected full texts. They establish neither 60 distinct papers nor exhaustive coverage.

Exact replacement for the central claim:

“Charles 等人在 arXiv:2407.07737v1 第 3 节提出的猜想 1，按照原文对噪声下确界和双向隐私保证的定义，其全称陈述不成立。我们在 Lean 中证明了反例。对任意固定的 0 < p < 1，在 T = 1、K = 2 时，反例可以同时满足 ε > 0 和任意小的正 δ。这里 ε 可以依赖于 δ。对于本文考察的多步训练参数，数值检验提供了支持猜想的证据，尚无一般性证明。”

Line 208. Replace “公开” with “arXiv v1 的全称陈述已有反例，见第 4.2 节。”

Line 222. Replace the search claim with “本次检查在两个版本的引用记录和选读的相关论文中，未找到独立的证明或反例。”

2. docs/文献对照.md:230,234,242,256,259,272,293. ElsUlsRefute.lean:35–41. ElsUlsInf.lean:10–11. ElsUlsSteps.lean:27–29.

The description “large δ” is mathematically misleading. The assertion that there are no results for small δ and T ≥ 2 is false without a restriction on p.

Write

a_T = 1 − (1−p)^T.

The product counterexample covers the entire interval

a_T ≤ δ < a_KT.

This interval is nonempty for every K ≥ 2, T ≥ 1 and 0 < p < 1. Since a_T ≤ Tp, choosing 0 < p < η/T gives a counterexample with δ < η for any fixed T, K and ε ≥ 0.

For example, T = 1000, K = 2, p = 10⁻¹⁰, ε = 1 and δ = a_T < 10⁻⁷ satisfy S4.

The distinctive feature of this family is that δ permits disclosure whenever ULS samples the user. Its ULS infimum is zero.

Exact replacements:

Lines 230,234,256,272. “这类反例满足 δ ≥ 1 − (1−p)^T，因此 ULS 的噪声下确界为零。固定 T 时，减小 p 可以使这个 δ 任意小。”

Lines 242,259,293. “对于 T ≥ 2 且 0 < δ < 1 − (1−p)^T 的一般情形，本文尚未证明两个噪声下确界之间的比较关系。”

Line 242, K > 2. Specify “固定 p、δ < p、一步、K > 2 时的任意小 δ 反例”.

There is also a mathematical strengthening beyond the current S statements. At every positive noise scale the ULS product has TV strictly below a_T, because its sampled component overlaps the Gaussian product. Choose sufficiently small σ so that ELS at Kσ has hockey-stick divergence greater than a_T. A δ strictly between the ULS divergence and a_T then gives a counterexample below a_T. Continuity and noise monotonicity give strict separation of two positive finite infima. This strengthening applies to arbitrary fixed T and ε ≥ 0. It is not currently stated in Lean.

3. docs/文献对照.md:233,242,257,259. ElsUlsInf.lean:31–36.

“ε 必须很接近 0” is unsupported. J2 gives a sufficient interval starting at zero. It establishes no necessary upper bound on ε.

The six numerical comparisons at ε = 0.05 cannot determine ε₀. J2 chooses ε₀ after σ, p and δ. Any smaller positive ε₀ is also a valid witness.

A concrete counterexample with moderate ε and positive finite multipliers is

K = 2, T = 1, p = 0.5, ε = 1, δ = 0.4999.

ULS at noise 0.14 has TV approximately 0.49982248. ELS at noise 0.30 has add-direction hockey-stick divergence at least

0.75 Φ(5/3) − e Φ(−5/3) ≈ 0.58424959.

Thus σ_ELS ≥ 0.30 > 2σ_ULS. Both infima are positive because δ < p.

Exact replacement:

“对于每个满足定理条件的 δ，存在 ε₀ > 0，使得所有 0 ≤ ε < ε₀ 都产生反例。定理没有给出 ε₀ 的数值，也没有确定反例所允许的最大 ε。”

Line 242. Replace the proposed interval between ε₀ and the positive theorem's thresholds with “一步、0 < δ < p 时的完整成立范围尚未确定。”

4. docs/文献对照.md:239. ElsUlsPositive.lean:155–161,475–481.

The sentence “这两个阈值不是最好的” is too strong.

The pure reverse threshold is exact. For s > 0, the density ratio elsOut/gaussR tends to (1−p)^K as x tends to negative infinity. Consequently

gaussR ≤ e^ε elsOut

requires ε ≥ −K log(1−p).

The first threshold is a sufficient condition arising from the density split at 1+σ. The combined sufficient conditions need not characterize the optimal approximate-DP comparison.

The statement about practical per-step ε also lacks a specified accountant and per-step δ.

Exact replacement:

“这两个条件足以保证逐点形式成立。第二个条件是删除方向满足纯 DP 的精确阈值。本文没有确定双向近似 DP 比较的最优阈值。”

The theorem is pointwise at a specified σ. An infimum inequality follows when its conditions hold at the positive ULS optimum or along a feasible sequence converging to that optimum. A large ε alone supplies no unconditional infimum theorem.

5. docs/文献对照.md:244,249–250,259. Numerical evidence.

The numerical ratios compare privacy profiles at fixed noise. A ratio greater than one, with positive denominator and controlled numerical error, establishes pointwise failure at δ equal to the ULS profile. Passing to the infimum requires the additional continuity and monotonicity argument.

Line 249 needs the tested K values and a finite grid qualification. As written it includes K = 1, where the ratio is exactly one. The assertion that all values below 10⁻¹⁵ are rounding errors is unsupported.

Line 250 needs the six actual parameter tuples.

I independently reproduced the reported one-step TV ratio range, approximately 1.000871 to 1.465300, and the low-noise T = 2 ratios 1.7543 and 1.0501.

I also obtained a numerical counterexample at

T = 2, K = 2, p = 0.75, σ = 1, ε = 0.05.

The symmetric divergences are approximately 0.383433 for ELS and 0.382247 for ULS. I evaluated both positive-part integrals under the independent Gaussian product. This is numerical evidence only. It excludes a general interpretation based solely on multiple steps and moderate noise.

Exact replacement:

“表中的数值只描述列出的测试点。比值大于 1 表示这些噪声尺度下的逐点比较可能失败。两个隐私损失都低于数值精度阈值的测试点不参与比值比较。”

6. ReplaceSampling.lean:6–24,162–171. docs/文献对照.md:111,168–171,290.

The mathematics of advanced joint convexity is correct. The attribution and scope need qualification.

[Balle, Barthe and Gaboardi, NeurIPS 2018, Theorem 2, page 5](https://proceedings.neurips.cc/paper_files/paper/2018/file/3b5020bb891119b9f5130f1fea9bd773-Paper.pdf#page=5) gives an equality involving a divergence against a mixture. The weighted inequality immediately following it uses ordinary joint convexity.

Indist.mix_amplify_replace formalizes that resulting inequality. It does not formalize the stronger equality.

The Gaussian application states one Indist direction for fixed b, v and v′. Swapping v and v′ supplies the reverse. The distances are bounded above by C and 2C. There is no implemented record-level sampling mechanism or quantification over neighboring datasets in B3.

Amplification is strict for ε > 0 and q < 1. At q = 1 or ε = 0 the new ε equals the old one.

Delete “最好的已知工具”, the assertion that amplification decreases only when the unsampled distribution is distant, and the unqualified comparison with both U5 bounds.

Exact replacement:

“设 ε ≥ 0。高级联合凸性和普通联合凸性给出下列替换相邻的混合分布上界。user_sampling_record_amplified 证明一个方向，交换 v 和 v′ 得到另一个方向。当 ε > 0 且 q < 1 时，放大后的 ε 严格减小。”

Line 290. [Schuchardt et al., Theorem 3.8](https://arxiv.org/pdf/2403.04867) gives a tight mechanism-specific worst-case Gaussian mixture bound under insertion and deletion sensitivity constraints. Specify the specialization K₊ = K₋ = 1 and sensitivity C. Exactness for every individual pair b,v,v′ would be a stronger claim.

7. docs/文献对照.md:77–78,148,152–155. MatrixMechanism.lean:371,398,532,635,694.

The G3 heading presents a single group's GDP contribution as the parameter of a grouping. The adaptive statement omits substantive hypotheses.

Exact fixes:

Line 77. “任意方阵 C 有使用逐项绝对值的组合上界。C 逐项非负时，上界可以写成 B/σ。”

Lines 78,148. “在 G3 的精确性条件下，一个分组的最优 GDP 参数为各组 ‖CW_u‖₂/σ 的最大值。”

Lines 152–153. Require unrestricted vector records at every step, a nontrivial finite-dimensional real inner-product space, Borel structure and isotropic Gaussian noise.

Line 154. Require nonnegative weights, positive C₀ and σ, zero gradients on null records, measurable updates, a common initial probability law and the common B bound. The theorem protects the final state. Historical gradient consistency is an additional modeling condition.

Line 155. “example_order 计算平方范数。在 corr_gdp_iff 的条件下，两个组分别贡献 √2/σ 和 1/σ。”

8. docs/文献对照.md:124,185,187,189–190. Alignment.lean:633,655,674,724,761,840.

The statement that the user-level change equals τ times the partition change remains too strong.

Lines 124,185,187. “对于各分区独立读取本分区记录并将贡献求和的机制，若一个用户涉及至多 τ 个分区，每个分区的贡献变化至多为 Δ₁，则用户级敏感度至多为 τΔ₁。”

nnHist_sens uses singleton record partitions and a group size bound k.

Line 189. voteHist_spread_exact formally proves the distance equality for the Boolean identity-vote construction. The adjacency and spread interpretation is additional reasoning.

Line 190. “按用户哈希分区时，每个用户涉及至多一个分区，voteHist_sens_hash 给出 √2 的敏感度上界。”

MINOR

9. ElsUlsDefs.lean:20,38,75. ElsUlsSteps.lean:17. docs/文献对照.md:220,226,235,240.

Replace “最小的噪声” with “满足条件的正噪声尺度的下确界”.

When every positive scale is feasible, the infimum is zero and no smallest positive scale exists.

The mathematical interpretation of gaussR requires s ≥ 0 for s to denote the standard deviation. At negative s its standard deviation is |s|. The probability interpretation of the mixtures requires p ∈ [0,1]. Several algebraic lemmas correctly work outside this range because ENNReal.ofReal truncates negative values.

Line 240. Require K ≥ 1 for scaling and cite both indist_els_scale_iff and indist_els_scale_iff'.

10. ElsUlsRefute.lean:130–135,299–313. docs/文献对照.md:231.

uls_dp_of_le allows negative p. Its probabilistic explanation needs 0 ≤ p.

ulsTV is a definition. uls_dp_tv proves sufficiency. Exactness also needs the matching lower bound from the ULS event (1/2,∞), or specialization of Paper.prop6_no_carrier_gauss_symm_iff at ε = 0.

Add the condition “σ > 0、0 ≤ p ≤ 1” to the ulsTV description. The stated TV formula is mathematically correct.

11. docs/文献对照.md:46,52–56,135. Audit.lean:143,203,241,400,546,574,625,672.

Line 46. Define FPR = P(S), TPR = Q(S) and FNR = Q(Sᶜ). These are conditional probabilities given the dataset.

Lines 52–53. Identify ᾱ and β̄ as upper bounds on FPR and FNR. The probit formula requires both bounds strictly inside (0,1).

Line 55. Add equal priors, measurable binary decisions and common isotropic Gaussian noise with σ > 0 for attainment.

Line 56. Replace “计算” with “给出上界”. Require independent samples, a measurable real-valued score and μ ≥ 0. auroc_gaussianReal proves strict-ranking equality for the identity score. Gaussian ties have probability zero.

Line 135. Specify additive N(0,σ²) noise with σ > 0.

12. docs/文献对照.md:63–64,142,144,146. ClusterSampling.lean:295,339,363,596,711,771.

Line 63. [Bun et al., Theorems 5.1 and 5.2](https://arxiv.org/pdf/2007.12674) give an existential lower bound and a universal upper bound for ε-deletion DP with ε > 0. The lower theorem gives “至少达到该下界”. Define n_min and n_max over the other clusters.

Line 142. cluster_symm gives clusterEps q ε (κ+ε) in both directions. This can equal the sharper value at the endpoints.

Line 144. “sampled_cluster_count 对一个群的伯努利采样器和自然数 c 证明加入方向的当且仅当。laplace_cluster_symm_iff 对三个拉普拉斯分布的混合证明双向的当且仅当。”

Line 146. cluster_steps assumes every stage already satisfies its bound and gives a forward composition upper bound.

13. docs/文献对照.md:74–76,90,162.

Lines 74–75. Require a nontrivial inner-product space for the attained stream maximum and ‖Δ_t‖ ≤ W_t for the weighted upper bound.

Line 76. Add the band-support condition C_rt ≠ 0 implies t ≤ r < t+b.

Line 90. Require independent K-ary RR, measurable singletons, replacement adjacency, all groups of size at most k and one attaining k.

Line 162. Delete “这个值不小”. The displayed value tends to zero as ε tends to zero.

14. docs/文献对照.md:100,196–198. GroupSampling.lean:298,421,461.

Specify unit clipping for the normalized pair, or use means jC and standard deviation σ. Division by C requires C > 0 and gives standard deviation σ/C.

Replace “每个半直线事件” with “每个事件 [t,∞)”.

Replace “两个界之间可以有间隙” with “ganesh_sandwich 给出上下界，尚未证明两者何时相等或严格不同。”

[Ganesh, Theorem 3.1 and Section 3.3](https://arxiv.org/html/2401.10294v2) gives tightness for the every-iterate experiment. Preserve that qualification.

15. docs/文献对照.md:108–110. PrivacyUnits.lean:464,556,615.

Line 108. Add unrestricted vector records, a nontrivial finite-dimensional real inner-product space, isotropic Gaussian noise and absence of individual record clipping.

Line 109. Require a nonempty finite record set and unrestricted vector-valued attributes under the same output-space and noise assumptions.

Line 110. Require nonnegative weights, zeroing adjacency, user weight sums ≤ 1, silo weight sums ≤ W, C ≥ 0 and σ > 0. Specify that σ is the absolute noise scale.

16. docs/文献对照.md:117,119–120,122,175,178–179.

Lines 117,119–120. Specify a fixed initial probability law, per-state group guarantees and nonnegative privacy parameters. The protected output is the final state. The disjoint-stage theorem requires at most one declared touched stage per user.

Line 119. Replace “更小的 δ” with “不超过 nδ 的 δ”. Keep the existing strictness conditions.

Line 122. A literal average requires s equal to the positive number of partitions.

Line 175. State the guarantee for changes confined to the specified user and satisfying the record relation.

Lines 178–179. Add μ′ ≥ 0 for the GDP target and ε′ ≥ 0 for the disclosure witness. The witnesses retain separate output coordinates.

17. docs/文献对照.md:210–211,271,273.

Line 210. Direction terminology differs across papers. [Lebeda et al., Proposition 9 and Conjecture 12](https://arxiv.org/pdf/2405.20769) call H(mixture ‖ Gaussian) the remove direction. DPLean calls Q ≤ e^εP+δ the add direction when Q is the mixture. Give the ordered distributions explicitly.

Line 211. Replace “非自适应的版本没有人陈述过” with “本次文献检查未找到非自适应版本的独立陈述”。

Line 271. Restrict “精确的采样放大” to the specific add/remove and visible-carrier experiments of SamplingTight.lean. The general grouped Gaussian sampling theorem supplies an upper bound.

Line 273. Replace “新的部分是高斯噪声和多步” with “高斯载体模型和可见抽样模式下的多步公式，其数学新颖性尚待核实。” The Gaussian multistep equivalence assumes independent homogeneous conditional Gaussian observations, visible sampling patterns, positive shift and noise scale.

CHECKED AND CORRECT

A1. Modeling and infima.

All four one-step definitions faithfully model the paper on their intended domain.

With P the baseline Gaussian and Q the mixture, Indist (Curve.approx ε δ) P Q means H_{e^ε}(Q ‖ P) ≤ δ. SymIndist takes both directions. Every reviewed use has the correct argument order.

Measure.pi over Fin T gives exactly the independent product appearing in the paper's accountant. This does not require the actual training process to be nonadaptive.

For K ≥ 1, write A and B for the positive feasible ULS and ELS scales.

The universally quantified pointwise implication gives KA ⊆ B and therefore inf B ≤ K inf A.

For the converse, ELS feasibility must be upward closed and include its positive finite lower endpoint whenever that endpoint matters. Gaussian-mixture continuity in total variation supplies closure. Noise convolution supplies upward closure. The reviewed files explicitly prove the latter. They do not state the general equivalence theorem.

An empty feasible set gives ⊤. An infimum of zero is legitimate. If A is empty, the pointwise implication is vacuous and the infimum inequality holds for K ≥ 1. If inf A = 0, the inequality forces inf B = 0.

A2. All 62 public theorem statements checked.

I found no inconsistent hypotheses or mathematical defect. Concrete simultaneous witnesses for the declaration families follow.

• ElsUlsRefute helpers and ElsUlsPositive consistency lemmas. K = 2, p = 1/2, s = 1, j = 1, threshold t = 1, A = Finset.univ on Fin 2. Use K = 1 for elsOut_one.

• uls_dp_of_le, els_not_dp_low_noise, els_not_elsDP_low_noise, both conjecture_one_fails_low_noise results, sigmaULS_eq_zero, sigmaELS_pos and both conjecture_one_literal_false results. K = 2, p = δ = 1/4, ε = 1, σ = 0.05. ELS at noise 0.1 has add gap greater than 0.43749. The full counterexample interval is [p,1−(1−p)^K).

• uls_dp_tv, els_two_not_dp_tv, conjecture_one_fails_tv. K = 2, p = 1/2, σ = 1, ε = 0, δ ≈ 0.19146246. These work at every positive σ with the corresponding δ.

• uls_steps_dp, els_steps_not_dp_low_noise, conjecture_one_fails_steps and S1 through S4. K = T = 2, p = 1/4, ε = 1, δ = 7/16, σ = 0.05. The ELS product add gap exceeds 0.68359. S5 uses T = 1 with the same remaining parameters.

• Scaling, els_remove_pure, elsScaled_add_le, els_add_le_uls, conjecture_one_holds_large_eps, convolution and both noise monotonicity theorems. K = 2, p = 1/2, σ = 1, ε = 2, δ = 0.2. ULS genuinely satisfies the premise by its TV bound. Increase the ULS noise from 1 to 2 and ELS noise from 2 to 3. Both thresholds are satisfied.

• I1 through I7 and J1 through J3. K = 2, p = σ = 1/2, δ = 0.345, δ₀ = 0.35, η = 0.35. For J take ε₀ = 0.012 and ε = 0.01.

ULS at σ′ = 0.499 has TV approximately 0.34182917. ELS at noise 1 on S = (0.75,∞) has add gap

0.5 Φ(0.25) + 0.25 Φ(1.25) + (0.25−e^ε) Φ(−0.75).

This is approximately 0.35297021 at ε = 0 and 0.35069256 at ε = 0.01. Thus σ_ELS ≥ 1 > 2σ_ULS.

The J proof plan is sound. Strict failure on one measurable event persists by continuity in ε. ULS feasibility persists by monotonicity in ε. J2 correctly places the existential ε₀ inside the quantification over δ.

None of the counterexamples requires p = 0, p = 1, K ≤ 1, nonpositive tested noise, δ ≥ 1 or negative ε.

A3. Scope of the refutation.

• Literal infimum conjecture. Refuted.

• T arbitrarily large. Refuted by S3 and S4.

• δ < 1/2, arbitrarily small positive δ, ε > 0, or all three together. Refuted by J3.

• Strictly positive finite optimal multipliers. Refuted by the interior example above. Gaussian mixtures converge in TV to the common baseline as noise increases, giving finiteness. The low-noise limits give positivity for δ < p.

• Any fixed positive lower bound on the tested noise. The one-step TV family still applies at arbitrarily large σ. The positive-ε persistence argument also applies there.

• A fixed moderate ε with unrestricted p and δ. Refuted by the low-noise family.

• Many steps, fixed ordinary sampling probability, δ far below the sampling probability, moderate ε and a lower bound on noise. The reviewed Lean theorems leave this combined restriction unresolved.

A4. Prior art.

I found no independent published resolution of this specific conjecture in the literature searched. The original one-sided integer-order Rényi result remains the directly relevant partial result I could verify.

The convex order Binom(K,p)/K ≤cx Bern(p) is elementary. Jensen's inequality gives it immediately. This order does not imply the required ordering of the Gaussian-mixture experiments. The TV counterexample rules out uniform Blackwell dominance in the conjectured direction.

I found no published comparison that makes the exact positive or negative results immediate. Priority remains unverified.

A5. Independent mathematical check.

For K = 2 put a = 1/(2σ). At the unscaled ELS threshold 1 the add gap is exactly p(2Φ(a)−1), the ULS TV. At that threshold the ELS density ratio is

1 + 2p(1−p)(exp(1/(8σ²))−1) > 1.

Moving the threshold slightly left strictly increases the ELS gap. Therefore ELS TV is strictly larger for every σ > 0 and 0 < p < 1.

For low noise put w = (1−p)^K and write Q = wP+(1−w)R.

The limiting add divergence is 1−w. The limiting reverse divergence is max(0,1−e^εw). The symmetric limit is 1−w for ε ≥ 0. The ULS symmetric divergence is at most p at every noise scale. For products replace w by w^T.

The low-noise theorems use the correct, stronger add-direction limit. I found no mismatch.

B. Replacement sampling.

All six public theorems are mathematically correct. The correspondence with the paper is μ₀ = R, μ₁ = Q, μ₁′ = P, η = q and β = α′/α.

The weights are exactly 1−β on H_α(Q ‖ R) and β on H_α(Q ‖ P). The symmetric theorem supplies the appropriate reversed premises. Equal slacks give qδ. The Gaussian distances are bounded by C and 2C as required.

C. New declarations.

All six requested declarations exist.

• cluster_upper_reverse and cluster_symm_sharp give the claimed common parameter, using P ≤ e^κR.

• laplace_cluster_symm_iff gives the claimed symmetric equivalence.

• sampled_cluster_count gives the forward equivalence for the actual single-cluster Bernoulli sampler.

• Indist.auroc_half_ties_le_gdp gives the standard half-credit AUROC bound.

• spread_bound_is_per_partition proves the stated two-record counterexample, including attainment of record distance 1 and user distance 2.

Verification.

All nine requested Lean source files passed individual lake env lean checks without warnings. The concurrent J and S source files contained no remaining sorry when rechecked. I evaluated their statements and proof plans as requested.

The existing AllAxioms script reported 2,056 theorems and zero additional axioms. Its imported compiled modules predated the latest J and S source changes, so that count does not independently certify those additions.

No files were modified. No build, update or clean command was run.