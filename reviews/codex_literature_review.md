MAJOR

1. docs/文献对照.md:115,169–174,196. G7. Alignment.lean:560–620,643–678,748–811.

“用户级的敏感度不超过记录级的 τ 倍” is false for the stated class of mechanisms.

Counterexample. One user, two Boolean records, one partition. The partition outputs the number of true records. Take s = 1 and c = 2. Clipping preserves the count. The exact record sensitivity is 1, the exact user sensitivity is 2, and τ = 1.

I verified this counterexample in Lean, including the hypotheses of clipAvg_sens.

The proved bounds are τ√2 for vote histograms, 2τc/s for clipped vectors, and k√2 for nearest-neighbour histograms. They multiply an upper bound on the change of one partition by the spread.

Fix G7 and line 196.

“一个用户的记录分布在至多 τ 个分区中。每个分区的输出变化至多为 Δ₁ 时，聚合结果的用户级敏感度不超过 τΔ₁。”

Line 172. voteHist_spread_exact proves a distance equality for a particular Boolean identity-vote construction. The statement itself contains no adjacency, ReadsOnly or spread assertion. Specify τ singleton partitions, the group of all records, replacement adjacency and the all-false/all-true pair.

Line 173. Hashing gives spread at most 1, with equality for nonempty users. It gives a sensitivity upper bound.

Line 174. Require L > 0. user_parts_ge is deterministic. user_parts_sens_lower constructs an ensemble with a scalar Boolean count, not a universal lower bound on every ensemble.

2. docs/文献对照.md:54–55,130–136,188,196. ClusterSampling.lean:5–40,216–225,374–384,449–454.

The exactness claim exceeds the published Lean statements.

Write M₀ = (1−q)R+qP and M₁ = (1−q)R+qQ. The hypotheses of cluster_upper are exactly

Q(S) ≤ e^ε P(S),
P(S) ≤ e^κ R(S).

The conclusion is M₁(S) ≤ exp(clusterEps q ε κ) M₀(S). The direction of hRP is correct.

cluster_upper_remove and cluster_symm use κ+ε. laplace_cluster_iff establishes necessity and sufficiency for the forward Indist inequality only. cluster_exact establishes universal forward sharpness.

The stronger symmetric result is true. I proved in scratch that the reverse inequality also holds at clusterEps q ε κ, using hQP and hRP alone. I also proved the symmetric Laplace equivalence and instantiated the actual Bernoulli mask sampler with an integer count.

Fix G2 to describe the current declarations accurately.

“设 0 ≤ q ≤ 1、ε ≥ 0、κ ≥ 0。若 Q ≤ e^ε P 且 P ≤ e^κ R，则加入方向的最优通用上界为 clusterEps q ε κ。现有 cluster_symm 在 P、Q 双向 ε 接近时给出 clusterEps q ε (κ+ε) 的双向上界。”

Line 134. The limit requires q > 0. At q = 0 the value stays zero. The strict inequalities have the correct conditions.

Line 135. Require ε > 0, scale 1/ε, c ≥ 0, and the specific shifts 0,c,c+1. A literal record count requires c ∈ ℕ. The construction realizes one cluster with all other contributions zero or fixed. Arbitrary additional random contributions need not preserve equality. In cluster_exact, κ/ε can be fractional.

Line 136 and ClusterSampling:382–383. Bun’s bounds coincide whenever the other clusters have equal sizes. For example, sizes (2,3,3) give equal bounds for the first cluster. The notes define both extrema over j ≠ i.

Line 54. Identify Theorem 7 as an existential lower bound and Theorem 8 as a universal upper bound, with r = ℓ/k. Only the algebraic formula of Theorem 8 is recovered by substitution. Neither original sampling theorem is formalized.

cluster_steps assumes a list of stages already satisfying the parameter bound. It supplies a forward composition upper bound. No multistep sharpness follows.

3. docs/文献对照.md:48,122–128,191,198. Audit.lean:30–38,274–287,424–427,506–509.

“One run” and “simultaneous attainment” conflate population guarantees with a joint experiment.

gaussian_mechanism_auditValues_family assumes

∀ j, Sens (Adj j) (Δ j) f,
∀ j, ∃ d d', Adj j d d' ∧ dist (f d) (f d') = Δ j.

It proves a separate IsGreatest for each j. The attaining pair and test can depend on j. There is no common dataset pair, shared output observation, joint confidence statement or canary experiment.

Fix the heading and rows.

“同一个机制对每个隐私单位都有总体审计界。在各分组的敏感度分别达到时，同一个高斯机制对各分组分别达到相应的最优审计值。”

Line 125. Add finite-dimensional real inner-product output, isotropic Gaussian noise, σ > 0, Δ_j > 0, sensitivity upper bounds and attainment for every j.

Line 126. The example uses one user, k ≥ 1 Boolean records, replacement adjacency, countTrue and N(0,σ²) with σ > 0. Both attaining dataset pairs are proved. A strict difference requires k > 1.

Line 127 and Audit:506. Delete the categorical impossibility claim. The count example establishes the factor k. In this very example, knowing the exact record optimum and k determines the user optimum.

Line 198. Replace the experimental prescription with “G1 给出各单位的总体审计界。多组金丝雀共享一次训练的统计保证尚未形式化。”

4. docs/文献对照.md:61,68–69,138–145,190,197,206. MatrixMechanism.lean:7–23,32–52,341–377,551–565,641–653.

G3 combines three distinct statements.

For the nonadaptive mechanism, the released query is C applied to the stacked weighted clipped sums, with additive Gaussian noise of standard deviation σC₀. Arbitrary subsequent processing can destroy the lower bound.

corr_gdp gives B/σ for any common B bounding √(gramAbs C W_u). It assumes nonnegative weights, C₀,σ > 0, zeroOut adjacency and IsGDPNoise at scale σC₀.

corr_gdp_lower is genuine. The domain permits an unrestricted vector at every step of every record. corr_witness sets all records of u to C₀e at every step against zero. This is legal coordinatewise zeroOut adjacency.

corr_gdp_iff additionally requires a nontrivial finite-dimensional real inner-product space, Borel structure, isotropic Gaussian noise, nonnegative weights, entrywise nonnegative CᵀC and at least one group with ‖CW_u‖₂ > 0. The lower theorem requires positivity for the particular u. hpos supplies a distinct Gaussian pair and allows the proof to cover zero-norm groups.

Fix lines 138–143.

“对上述非自适应机制，在零化相邻、权重非负、C₀ 和 σ 为正、CᵀC 逐项非负且至少一个组满足 ‖CW_u‖₂ > 0 时，分组的精确 GDP 参数为 max_u ‖CW_u‖₂/σ。”

Include the output-space and noise conditions above. W_u(t) is a deterministic sum of weights. No record sampling takes place.

Line 144. corrDpsgd is genuinely adaptive. Each query depends on the current state ω. However, grad s ω is evaluated again for every s at the current state. Historical gradient consistency requires suitable transcript storage and readers. No such invariant is imposed. The mechanism returns the final state, which can discard all noisy observations.

The theorem requires square C ≥ 0 entrywise, nonnegative weights, C₀,σ > 0, null-record gradients zero, measurable noisy updates, a common initial probability law and a common bound B ≥ ‖CW_u‖₂ for every u. It proves B/σ suffices. Identically zero gradients refute an unconditional exactness claim.

Line 68 and MatrixMechanism:19–21. The notes state Denisov’s Theorem 2.1 for a full-rank lower-triangular workload A = BC, arbitrary factorization satisfying the sensitivity premise, and continual release B(CG+Z). The triangular hypothesis concerns A. The ICML 2023 Theorem 2.2 extends the transfer argument to multiple participations.

Fix line 206.

“尚未形式化 Denisov 等人的一般自适应转移定理，特别是带有符号抵消的矩阵分解。”

5. docs/文献对照.md:67. MatrixMechanism.lean:469–476.

The paper’s Theorem 2 is misquoted. The detailed quotation in correlated_noise.md:41 gives sens ≤ κ√k′, where κ bounds the column norms. The equality in the survey’s short overview is unreliable.

For C = diag(2,1), b = 1 and k′ = 2, the sensitivity is √5, strictly below 2√2.

Lean proves ‖C1_π‖₂² = |π|c² for a fixed separated pattern with equal selected column norms. It does not maximize over the participation schema or implement the dynamic program.

Fix the paper column to “sens ≤ κ√k′，并且可以用动态规划精确计算敏感度”.

6. docs/文献对照.md:90–91,176–180,192,203. GroupSampling.lean:36–56,277–300,372–406,427–448.

There are three different claims here.

The Jiang row states the joint-convexity formula for zeroing the entire group. Replacement uses 2jC/σ. Both are sufficient bounds on the minimum δ. Require 0 ≤ q ≤ 1, ε ≥ 0, C ≥ 0, σ > 0 and a fixed finite group A of cardinality k. The datasets agree outside A.

groupSampledStep_zeroOut requires x' i = 0 for every i ∈ A. This is whole-group removal against a fixed zero-padded dataset. The theorem has a narrower hypothesis than the library’s coordinatewise zeroOut relation.

The Ganesh and Charles row needs the T-fold product, add/remove adjacency, unit sensitivity normalization and the every-iterate release qualification. Charles uses the symmetric hockey-stick divergence. Lean realizes one step. Dividing by C requires C > 0 and changes the noise standard deviation to σ/C.

ganesh_sandwich gives the direction

Q(S) ≤ e^ε P(S)+δ,

where P is the all-zero Gaussian and Q the binomial mixture. Its lower inequalities are indexed by half-lines. It proves no universal dominance.

GroupSampling:46 incorrectly says “a valid δ” lies between the bounds. Any larger δ remains valid.

Fix G8.

“在上述整组删除模型中，最小可行 δ 不超过二项期望。标量实例产生 Ganesh 的分布对，并且每个半直线事件给出加入方向的必要条件。两个界可能存在间隙。”

Line 180. Delete unconditional inequality. At q = 1 the bounds coincide. At q = 0 both optimal losses vanish.

Line 203. Restrict the missing dominance statement to the specified add/remove sampling model. It does not cover unrestricted replacement.

7. docs/文献对照.md:98–99,190. PrivacyUnits.lean:17–26,220–231,342–344,403–414,430–440.

The ELS and ULS exactness conditions are incomplete.

ELS. Use a fixed finite record set, a user key g, unrestricted vector records in a nontrivial finite-dimensional real inner-product space, unweighted clipped sums, isotropic Gaussian noise, C,σ > 0 and an attained largest user size k ≥ 1.

The exact record/user parameters are C/σ and kC/σ for zeroOut, and 2C/σ and 2kC/σ for replacement. Jiang’s Lemma 4.1 is a generic sensitivity upper bound. Lean specializes it to clipped sums and supplies witnesses.

ULS. Require finite users and records, two distinct indices belonging to the same user, the same output-space and positivity assumptions, and unrestricted records without individual clipping.

The exact parameters proved by uls_exact are C/σ for whole-user removal and 2C/σ for one-record zeroOut. The witness is (2v,−v) against (0,−v), with ‖v‖ = C. A single-record user has record-removal sensitivity C.

Line 99. Specify the sum before clipping, absence of user sampling, and the distinction between removal and replacement. The papers use averaged gradients and sampled training.

PrivacyUnits:437–439. Delete the necessity claim about smaller record clipping. Paper.user_clip_no_record_gain supplies a particular example. It establishes no general necessity theorem.

8. docs/文献对照.md:100. PrivacyUnits.lean:464–478,505–536.

The difference from Ghazi et al. extends beyond GDP versus zCDP.

The notes describe a noisy empirical mean, projection onto a convex hull, whole-record zCDP, partial CDP and a utility guarantee. partial_dp_gaussian assumes two sensitivity bounds for an arbitrary raw query. It imposes no ordering between Δ and Δ₀.

Fix the row.

“论文研究投影后的带噪声均值，并给出整条记录和属性级的集中差分隐私保证及误差界。Lean 对未经投影的查询分别假设两个敏感度上界，给出对应的 GDP 保证。”

For partial_dp_attrSum_exact specify replacement adjacency, a nonempty finite record set, d ≥ 1 attributes, arbitrary vector-valued cells, c,σ > 0 and nontrivial finite-dimensional output. The exact parameters are 2dc/σ and 2c/σ. Strict improvement requires d > 1.

9. docs/文献对照.md:101. PrivacyUnits.lean:567–610.

Kato’s Theorem 5 is a T-round privacy accountant using Rényi composition and conversion. The sensitivity calculation belongs to ULDP-AVG.

Lean uses fixed (silo,user) cells, coordinatewise zeroOut, nonnegative weights, user sums ≤ 1, silo sums ≤ W, a single centrally added Gaussian, C ≥ 0 and σ > 0.

Fix the row.

“ULDP-AVG 的权重约束给出用户敏感度上界 C。Lean 证明单轮集中加噪时的用户级 C/σ 和机构级 CW/σ 的 GDP 保证。论文的分布式噪声生成、多轮会计和抽样放大尚未形式化。”

uldp_uniform correctly specializes to nonempty S and W = |U|/|S|. Its σ is the absolute noise scale.

10. docs/文献对照.md:108–109,163–167,189,196. Alignment.lean:20–28,204–243,264–291,361–427.

The notes describe Wu’s neighbouring datasets as differing by one sample in one of the three datasets. The separate participation assumption limits a user to one stage. That assumption alone does not establish privacy for a user with many records in the same stage.

All wu_three_stage upper bounds assume that every stage already satisfies the desired group-level guarantee from every state. This is a substantive premise.

The model faithfully represents fixed user memberships across several stages. Touches means intersection with a declared read set. ReadsOnly ensures equality of kernels on datasets agreeing there. An unused record can still belong to the declared read set.

Fix lines 108–109 and 165.

“假设每个阶段从每个状态出发都满足相应的组级隐私保证，阶段只依赖声明的记录集合，初始分布固定。对同一用户造成的相邻变化，最终状态的隐私参数可以取该用户涉及的阶段的组合。”

The composition gives upper bounds. The three concrete witnesses use Boolean replacement adjacency on Fin 3, the group R, one record per stage, and separate retained output coordinates.

For line 166 specify separately:

• Independent RR, ε_s ≥ 0. Exact pure parameter Σε_s.

• Independent Gaussian coordinate releases, μ_s ≥ 0 and target μ' ≥ 0. Exact GDP parameter √Σμ_s².

• Independent disclosure, 0 ≤ δ_s ≤ 1 and target ε' ≥ 0. Exact minimum δ = 1−Π(1−δ_s).

These establish sharpness of the respective bounds. They do not jointly characterize the full optimal approximate-DP trade-off at every target ε'.

Alignment:376–378. The sum can equal the maximum when at most one ε_s is positive.

11. docs/文献对照.md:110–111. Alignment.lean:29–31,465–495,501–537.

PSA. The notes report basic composition of released steering vectors. Lean assumes equal per-stage privacy guarantees at every state, ε ≥ 0, a fixed initial law and n stages. It accounts for the final state. Retaining all steering vectors needs an appropriate state representation. The layer mechanism, sensitivity calculation and noise calibration are absent.

The strict inequality is correct for n ≥ 2 and 0 < δ ≤ 1. Add the δ condition to the module overview.

Yu. The paper column incorrectly attributes ε₁+ε₂ to the paper. post_training_dp.md:171 reports PRV accounting and no numbered end-to-end theorem. The cited example gives 5.94 for the first stage and 5.98 overall. That alone does not establish a strict comparison with the arithmetic sum.

Fix the row.

“论文在同一份数据上运行生成和过滤两个阶段，使用 PRV 会计。Lean 假设各阶段已有相应的隐私保证，给出 (ε₁+ε₂, 1−(1−δ₁)(1−δ₂)) 的组合上界，以及 √(μ₁²+μ₂²) 的 GDP 上界。”

Alignment:511–514. approx_composes_sharp_iff establishes universal necessity at summed ε for nonnegative ε_i, δ_i ≤ 1 and Composes.{0,0}.

12. docs/文献对照.md:112–114,171. Alignment.lean:541–574,643–678,698–727.

The paper mechanisms are represented only at the level of selected aggregates.

Line 112. voteHist_sens accepts any record relation r. It assumes a fixed partition, a deterministic local vote satisfying ReadsOnly, and a spread bound. One changed one-hot vote moves the histogram by at most √2.

The notes already give √2 for DP-ICL’s Gaussian vote histogram. Alignment:572–574 incorrectly attributes sensitivity 1 to both papers. PromptPATE’s noisy threshold, abstention and noisy argmax are omitted. DP-ICL’s sampling, partition construction, noisy selection and multi-query accounting are omitted. The Lean Gaussian theorem releases the histogram itself.

Line 113. Amin’s relative-logit clipping, softmax sampling, sparse-vector step and concentrated-DP accounting differ from the Lean mechanism. The reported c/s concerns their specific statistic. Lean uses norm clipping, s > 0, c ≥ 0 and the bound 2τc/s. A literal average requires s = |K| > 0. clipAvg_gdp adds isotropic Gaussian noise with σ > 0.

Line 114. Replace “同上” with “Lean 固定合成候选集合，假设每条记录通过一个固定函数投票，证明单次直方图的变化上界 k√2。Aug-PE 的笔记使用增删相邻、单条记录变化 1 和 T 次迭代。最近邻搜索、候选集合更新和多轮会计尚未形式化。”

The notes explicitly leave the original Private Evolution privacy theorem unverified.

13. docs/文献对照.md:78–81,148–153,189. LabelProfile.lean:7–23,33–46,449–491.

The exact RR profile is correct. The attribution and scope need correction.

Line 78. PROPS gives a labeler upper bound under a cap of k. PostTraining.rrLabels_exact establishes an iff for the released vector of independent binary RR labels, with ε ≥ 0, replacement adjacency, all groups of size ≤ k and one group attaining k. Subsequent model training can reduce the privacy loss. The notes also report an approximate composition variant.

Line 79. group_of_item_approx matches the reported conversion exactly. State k > 0, ε ≥ 0, a reflexive record relation and group size ≤ k. This is a sufficient item-to-group implication. The actual LabelDP-Pro training algorithm is absent.

Line 80 and G4. Specify independent binary RR with common parameter, finite labels and group replacement adjacency. The general profile and pairwise iff permit arbitrary real ε,ε'. The zero-profile and closed-form corollaries require ε ≥ 0.

Line 152. Delete “论文都用 kε”. rrProfile_closed gives the minimum δ on the displayed interval. For conventional DP also require ε' ≥ 0.

Line 153 and row 81. Require ε ≥ 0, a finite label alphabet with measurable singletons and independent K-ary RR. The group iff additionally requires at least two labels and an attained largest group.

LabelProfile:38,476–478. “A small δ removes 2ε” is misleading. At k = 2 the required δ is (e^ε−1)/(e^ε+1), which tends to 1. Require k ≥ 2 for a nonnegative target and state the actual δ.

Line 491. Replace “exact group-privacy theorem” with “geometric-sum group-privacy upper bound”. Paper.prop1_approx establishes sufficiency.

14. docs/文献对照.md:43–47,124. Audit.lean:16–29,39–43,98–126,178–186,523–533.

Line 43. Require 0 < ᾱ,β̄ < 1 for the literal probit formula. probit 0 = probit 1 = 0 by definition. These values carry no inverse-CDF interpretation. The theorem correctly excludes them.

Line 44. The maximum formula needs two probability measures, both privacy directions, ε ≥ 0, ᾱ,β̄ > 0, ᾱ+δ < 1 and β̄+δ < 1. The individual logarithmic inequalities require their respective positivity conditions. Both rows use population bounds and omit the confidence procedure.

Line 45. The pure-DP probability e^ε/(1+e^ε) requires δ = 0. Lean proves equal-prior, unconditional accuracy for a single measurable binary decision. The paper’s conditional pure-DP theorem, abstention model and many-canary tail statement are stronger.

Line 46. Require μ ≥ 0. Gaussian attainment in guessAcc_isoGaussian requires distinct means, common isotropic noise with σ > 0 and μ = dist(x,y)/σ.

Line 47. The strict-ranking statement is accurately described in the table. The module overview needs the same qualification. Under independent X ∼ P and Y ∼ Q, the event is s(X) < s(Y). Ordinary AUROC credits ties by one half. Continuity of the score function alone does not exclude ties. Atomless score distributions suffice.

I proved the half-credit version in scratch using guessAcc_le_gdp on the swapped product experiment.

Line 124. Replace the unrestricted probit assertion with “对任意可测测试，若 FPR ≤ Φ(a) 且 TPR ≥ Φ(b)，则 b−a ≤ μ_j。两个率都在 (0,1) 内时可以直接使用逆分布函数。”

15. docs/文献对照.md:102,155–161,196,208. PrivacyUnits.lean:642–758.

G5 is a correct pair of conditional mixture bounds. It has no record-level data model, gradient computation, sampler over all users or DP quantification over datasets. The premises supply b,v,v' directly.

Fix the setting.

“固定其他用户的贡献 b，设 0 ≤ q ≤ 1、σ > 0、C > 0、ε,ε₀ ≥ 0 且 ‖v‖,‖v'‖ ≤ C。比较两个以相同概率 q 加入用户向量的高斯混合分布。”

The carrier bound leaves the chosen ε unchanged. This does not prove that amplification is impossible. The two-hop bound amplifies each individual hop. The resulting 2ε₁ can exceed ε₀. Comparing the two δ bounds requires matching target ε values.

user_sampling_step_summary proves symmetric user removal and the forward record carrier bound. The two-hop result is in user_sampling_record_both.

Line 196. Attribute vanishing amplification to the appropriate limiting or fully visible experiments. G5 supplies no such necessity result.

16. docs/文献对照.md:188–199,209–210.

The publication-positioning claims exceed the formal evidence.

188. Restrict Gaussian T-step exactness to the independent visible-pattern experiment of prop6_T_steps_gauss_iff, with a common unsampled marker, independent conditional Gaussian observations, homogeneous shift a > 0, scale s > 0, ε ≥ 0 and q ∈ [0,1]. The finite-carrier directional results concern a fixed shift norm and carrier norm, with c = ‖v‖/s. The convergence result requires q > 0.

Replace the novelty assertion with “框架形式化了高斯载体模型、可见抽样模式的多步公式和泊松整群抽样的方向性界。各项结果的新颖性需要分别判断。”

189. Remove the claim that the exact annotator curve and stage accounting are mathematically new. See finding 17.

190 and 197. Restrict simultaneous certification to a common mechanism satisfying each stated adjacency and sensitivity premise. The exact ELS, ULS, attribute and matrix constructions are distinct mechanisms.

191 and 198. Restrict the auditing contribution to population inequalities and attainable Gaussian examples.

192. The formalized result is a one-step upper bound and an explicit instance. The general dominance statement remains absent.

199. Preserve the qualification “调研没有找到”. Specify the exact amplification experiments and group-level mechanisms covered. The notes identify Sato’s 2026 Isabelle draft as covering continuous Gaussian RDP, adaptive composition and a weaker subsampled SGD bound.

209. Replace the categorical literature claim with “本次调研没有找到打乱后按固定批次运行的 DP-SGD 的紧会计结果。” Other shuffle models have different results.

210. Replace the last sentence with “框架尚未定义 Rényi DP 和 zCDP。表中相关条目给出独立证明的 GDP 或 (ε,δ) 版本，各版本的参数和假设分别列出。”

17. docs/文献对照.md:27,46–48,55,69,80–81,102,109,115,118–120,188–191. Novelty.

The following classifications concern mathematical novelty. Formalization and integration into this library are separate contributions.

• G4, row 80. Known exact result. Kairouz, Oh and Viswanath, “The Composition Theorem for Differential Privacy” (2015), and Murtagh and Vadhan, “The Complexity of Computing the Optimal Composition of Differential Privacy” (2018). Set every individual δ_i to zero and every ε_i to ε in optimal composition. Group the subsets by cardinality. The resulting sum is exactly rrProfile. The closed interval formula keeps only the j = h positive term.

• Row 81. Immediate consequence of generalized randomized response and multiplication of likelihood ratios. See Kairouz, Bonawitz and Ramage, “Discrete Distribution Estimation under Local Privacy” (2016). The output y' attains e^{hε}.

• G1, row 48. Immediate consequence of Dong, Roth and Su, “Gaussian Differential Privacy” (2022), and the population audit inequality of Nasr et al. (2023). Gaussian group privacy and sensitivity attainment give the count example. Indexing the same argument by adjacency adds no new statistical theorem.

• Row 46. Standard equal-prior hypothesis testing. Under GDP, TV(P,Q) ≤ 2Φ(μ/2)−1. Optimal accuracy is (1+TV)/2. This also follows from the Gaussian privacy profile of Balle and Wang, “Improving the Gaussian Mechanism for Differential Privacy” (2018), evaluated at ε = 0. The auditing notes independently derive this result at line 182.

• Row 47. Immediate consequence of the GDP ROC envelope and the classical Gaussian AUC calculation. See Dong, Roth and Su, and Hanley and McNeil, “The Meaning and Use of the Area under a Receiver Operating Characteristic Curve” (1982). Integrating the Gaussian ROC gives Φ(μ/√2). The auditing notes already record this derivation at line 183.

• G2, row 55. The closest prior work is Bun et al., “Controlling Privacy Loss in Sampling Schemes” (2022). The visibility formula is the same rational expression. The Poisson specialization, direct three-law formulation and explicit Laplace witness are plausible refinements. I cannot establish priority for them. The algebra follows directly from likelihood-ratio bounds and the mixture decomposition. Basic T-step composition is standard.

• G3, row 69. Direct weighted extension of Choquette-Choo et al., “Multi-Epoch Matrix Factorization Mechanisms for Private Machine Learning” (2023), Corollary 2.1 and Eq. (3), and “(Amplified) Banded Matrix Factorization” (2023), Eq. (5). Replace each unit row constraint by W_t. The mechanism-level result then follows from the Gaussian mechanism. The nonnegative adaptive bound follows from ordinary GDP composition. example_order is an elementary illustration.

• G5, row 102. Immediate combination of joint convexity, Gaussian privacy profiles, Poisson amplification and group privacy through the absent-user distribution. See Balle, Barthe and Gaboardi, “Privacy Amplification by Subsampling” (2018), Balle and Wang (2018), and Vadhan, “The Complexity of Differential Privacy” (2017). The particular record-under-user interpretation may be useful. Both inequalities follow from established tools.

• G6, row 109. Standard sequential and parallel composition applied to the stages involving a user. See McSherry, “Privacy Integrated Queries” (2009), and Smith et al., “Scaling up the Parallel Composition of Differential Privacy” (2022). The sharp δ at summed ε is contained in optimal composition. The Gaussian formula is Dong, Roth and Su. The three witnesses instantiate standard extremal experiments.

• G7, row 115. Direct sensitivity accounting for the PATE aggregate. See Papernot et al., “Semi-supervised Knowledge Transfer for Deep Learning from Private Training Data” (2017), and “Scalable Private Learning with PATE” (2018). The τ factor follows by changing τ bounded votes. The load inequality is the pigeonhole principle. The same-noise family statement follows by applying the sensitivity theorem separately.

• G8. Known constructions and standard joint convexity. Ganesh (2024), Charles et al., Schuchardt et al. (2024) and Jiang et al. (2025) give the relevant sampling literature. The scalar witness is explicitly part of the existing tightness argument.

Fix the classification by distinguishing “已有结论”, “已有结论的直接推论”, “本文的形式化或应用实例” and “数学新颖性尚未核实”. G2 is the strongest candidate for the last category.

MINOR

18. docs/文献对照.md:65–66. MatrixMechanism.lean:27–35,116–119,194–209.

Both rows need the fixed-pattern qualification. isGreatest_streamNorms requires W ≥ 0, a nontrivial inner-product space and entrywise nonnegative Gram matrix. norm_sq_applyMat_le assumes a stream satisfying ‖Δ_t‖ ≤ W_t. Neither theorem takes the maximum over participation patterns.

Line 65 already mentions the missing maximum. Add the same qualification to line 66.

19. docs/文献对照.md:145. MatrixMechanism.lean:489–499. example_order.

The stated theorem calculates squared norms and Gram nonnegativity. The GDP values require division by σ after taking square roots and the hypotheses of corr_gdp_iff.

The first two patterns break an independent-noise tie. The additional pattern (0,5/4) gives an actual strict reversal relative to (1,0).

Fix “√2 和 1” to “√2/σ 和 1/σ”. Describe these as individual group contributions, or instantiate separate one-group adjacencies.

20. ClusterSampling.lean:525–539. Indist.sampled_cluster.

hvis is a real additional condition on the target-absent kernel. For every mask, forcing u in must produce a law bounded by e^κ times the law obtained by forcing u out.

The theorem does not derive this from hin. A mechanism separately revealing the inclusion bit violates finite visibility. The Laplace count kernel satisfies it, as verified in scratch.

State explicitly that deriving κ = nε requires a compatible chain adding the n other records for every fixed outside mask.

21. GroupSampling.lean:172–179. Indist.group_sampled_one.

δ 0 = 0 gives a directional pure-ε inequality. It does not imply equal unsampled laws. Equality is a sufficient special case for ε ≥ 0.

Fix the docstring to give the actual premise.

22. Audit.lean:321–329. MultiGrouping.gdp_audit_cover.

Covering the differing coordinates alone is insufficient. The record relation must be reflexive, and every coordinate pair must satisfy that relation.

Add both qualifications to the docstring.

23. MatrixMechanism.lean:238–245. PrivacyUnits.lean:163–174,318–345. Alignment.lean:567–568,593–595,650–652,703–704,797–800.

Sens means an upper bound. Replace unqualified “has sensitivity Δ” by “has sensitivity at most Δ” where no attainment premise or witness is supplied.

For user_parts_sens_lower, the formal record sensitivity assertion is ≤ 1. The existential lower bound is meaningful even when R is empty, in which case it is zero.

24. Namespace and naming.

I found no conflicting fully qualified declaration.

• Audit.lean:447 and Paper/Result1Tight.lean:228. DPLean.UserRecord.countTrue returns ℝ. DPLean.Paper.countTrue returns ℕ on identical inputs. Use countTrueReal for the former or qualify both consistently.

• LabelProfile.lean:54. The new rrLabels_* results live in DPLean. The mechanism and rrLabels_exact live in DPLean.PostTraining. Qualify the existing declaration in the table and keep the label family together in the API index.

• ClusterSampling.lean:77–86. clusterEps_zero means κ = 0, clusterEps_one means q = 1, and clusterEps_rate_zero means q = 0. The consistent names are clusterEps_visibility_zero, clusterEps_rate_one and clusterEps_rate_zero.

• GroupSampling.lean:280. groupSampledStep_zeroOut suggests the general RecRel.zeroOut relation. groupSampledStep_remove or groupSampledStep_wholeGroupZero describes the actual premise.

• MatrixMechanism.lean:494. example_order is difficult to discover. example_group_order_reversal describes both calculations.

• docs/文献对照.md:37–115. Add the declaration namespaces to the section headings. Audit, ClusterSampling, LabelProfile and GroupSampling primarily use DPLean. MatrixMechanism uses DPLean.MatrixMechanism. PrivacyUnits and Alignment use DPLean.Literature. Opening DPLean.Literature alone does not expose the other declarations.

CHECKED AND CORRECT

I checked all 204 explicitly declared public theorems, the three named instances and their supporting definitions. I found no critical mathematical defect, inconsistent theorem-wide premise or circular witness.

• Audit, 30. The FPR/FNR directions, probit restrictions, equal-prior guessAcc, Gaussian half-spaces, audit maxima and strict-ranking AUROC calculation are correct.

• ClusterSampling, 21. The mixture algebra, monotonicity, endpoints, limit, chain, forward Laplace equivalence and real sampler argument are correct. The half-line [c+1,∞) genuinely attains the forward bound.

• MatrixMechanism, 37. The Gram identities, weighted stream bounds, collinear witnesses, zeroOut adjacency, positivity argument, banded-column identity and adaptive composition are correct.

• LabelProfile, 29. indist_approx_iff_sum uses precisely Σ(Q{a}−e^εP{a})₊. ENNReal subtraction performs the required truncation. The binary profile, Hamming reduction, monotonicity, closed form, group witnesses, LabelDP-Pro conversion and K-ary likelihood-ratio argument are correct.

• GroupSampling, 16. The mask independently samples every record. A identifies the protected records. The binomial count, conditional sensitivity bounds, Gaussian mixture identities, half-line inequalities and adaptive two-step composition are correct.

• PrivacyUnits, 36. The attainment constructions, removal distinctions, attribute factor, uniform silo weights and mixture calculations are correct. indist_approx_trans correctly gives e^{ε₂}δ₁+δ₂. The two-hop proof uses the appropriate opposite directions through the unsampled law.

• Alignment, 35. The touched-stage formulas, disjoint-stage bound, separate exact witnesses, PSA inequality, two-stage composition, partition locality, histogram bounds, scaled clipping and load inequality are correct.

VERIFICATION

All seven files passed individual lake env lean checks without warnings.

The independent axiom audit reported 1895 theorems and zero uses of other axioms.

The source contains 204 public theorems and 47 private lemmas or theorems. The apparent count of 252 includes a prose line beginning with “theorem” at PrivacyUnits.lean:197.

scratch/codex/ReviewLiteratureChecks.lean passed without warnings. It contains the stronger reverse cluster bound, symmetric Laplace equivalence, actual count-mask instance, half-credit AUROC bound and G7 counterexample. Their axiom checks reported only propext, Classical.choice and Quot.sound.

Paper comparisons used the supplied survey notes and existing literature knowledge. The original PDFs and unverified bibliographic claims were not independently checked.

No project source, documentation, reports or research notes were modified. No build, update or clean command was run.