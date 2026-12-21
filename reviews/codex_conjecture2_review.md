MAJOR

1. docs/文献对照.md:247,282–283,310. Findings 2 and 3. Scope of the counterexamples.

Line 247. “但是这时抽样率也必须小。”

M7 establishes sufficiency. It establishes no necessary restriction on p. Class C already gives arbitrarily small δ at fixed p.

Replace with:

“这个构造通过减小抽样率 p，使 δ 任意小。定理没有证明抽样率必须很小。”

Line 282. “两者之间没有定理。”

M6 establishes failure for every prescribed ε ≥ 0 at some δ < p. Moreover, the positive theorem's threshold depends on σ, whereas J2's threshold depends on σ, p and δ. These thresholds do not define a common interval.

Replace with:

“对于每个 ε ≥ 0，反例 B 都给出某个 δ < p 的反例。反例 C 允许固定 p 并使 δ 任意小。本文尚未确定给定 p、K、ε 和 δ 时下确界不等式的完整成立范围。”

Line 283. “对 `K > 2` 我们只有数值结果。”

A and B already cover K > 2.

Replace with:

“对于一步、固定的 0 < p < 1 和 K > 2，本文尚未在 Lean 中证明允许 δ 任意小的反例。”

Line 310. “但是反例不在实用的范围里：δ 接近‘ULS 抽到用户’的概率，或者只有一步。”

A permits the entire interval [a_T,a_KT). B supplies no quantitative gap in its statement.

Replace with:

“反例 A 满足 δ ≥ a_T。反例 B 给出某个 δ < a_T，尚未给出两者差距的定量保证。反例 C 只有一步。第 4.2 节列出的实用条件同时成立时，本文尚未确定猜想是否成立。”

2. DPLean/Literature/ElsUlsInterior.lean:8–12,39–42. Module docstring.

“The counterexamples of `ElsUlsRefute` and `ElsUlsSteps` use `δ ≥ 1 - (1 - p)^T`.”

R5c in ElsUlsRefute uses δ = ulsTV p σ < p.

Replace the opening sentence with:

“The low-noise counterexamples in `ElsUlsRefute` and `ElsUlsSteps` use `δ ≥ 1 - (1 - p)^T`.”

“It proves nothing for `δ` far below `a_T`.”

M3 and M4 apply to every δ < a_T, including arbitrarily small δ at fixed p.

Replace the Limits paragraph with:

“Limits. M3 and M4 apply to every `δ < a_T`. The counterexamples M5 through M7 give no quantitative lower bound on `a_T - δ`. They leave the comparison unresolved for prescribed `δ` far below `a_T` at fixed `p`.”

3. docs/文献对照.md:148,150–154. Finding 7. Matrix mechanism.

The heading “相关噪声下，带权重的分组的参数是各个组的 `‖C·W_u‖₂ / σ` 的最大值” still omits the exactness conditions.

For C = (1,−1), W = (1,1), CW = 0. Opposite unit gradients produce sensitivity 2. The sign condition matters.

Replace the heading with:

“在下列精确性条件下，一个分组的最优 GDP 参数是各组 `‖C·W_u‖₂/σ` 的最大值。”

Line 150. Replace “标准差为 `σC₀` 的高斯噪声” with “标准差为 `σC₀` 的各向同性高斯噪声”.

Line 153. Replace “输出空间是非平凡的有限维实内积空间” with “输出空间是带 Borel 可测结构的非平凡有限维实内积空间”.

Line 154. “更新函数可测” is insufficient. The actual hypothesis hm concerns the composite transition, including the data-dependent query.

Replace with:

“对每一步和每个数据集，从当前状态和高斯噪声到下一状态的复合映射可测。”

4. docs/文献对照.md:291. Class C, ULS multiplier.

“定理没有说明” accurately describes the explicit conclusion of J3, but understates what the existing Lean results establish.

Apply J3 with min(η,p). Then δ < p, so M4 and sigmaSteps_one give positivity. Finiteness follows even from the strict failure itself, since σ_ULS = ⊤ would make σ_ELS ≤ 2σ_ULS automatic.

I verified this consequence in Lean.

Replace the cell with:

“可以同时取正且有限的下确界（由 J3、M4 和 `sigmaSteps_one` 推出）。”

MINOR

5. docs/文献对照.md:220,224. ElsUlsDefs.lean:7,25–28. Finding 1.

Line 224. “这次检查看了 arXiv 两个版本的引用记录，并且选读了相关的论文。”

The research notes distinguish the arXiv and SaTML publications. The [arXiv submission history](https://arxiv.org/abs/2407.07737) lists only v1.

Replace with:

“这次检查查看了 arXiv 第 1 版和 SaTML 发表版的引用记录，并选读了相关论文。”

Line 220. Section 3 assumes exactly K examples per user and p = q = M/N. The general accountant permits a maximum contribution limit.

Replace “一个用户最多有 `K` 个样本。” with:

“论文第 3 节假设每个用户有 K 个样本。在猜想 1 的设置下，两种方法的组大小都取 K，抽样率相同，满足 p = q = M/N。”

Replace “原文没有别的限制。” with:

“猜想原文没有另外规定 ε、δ 或 T 的实用范围。”

These qualifications follow from [Charles et al., Section 3](https://arxiv.org/html/2407.07737v1).

ElsUlsDefs.lean:25–28. Replace the conjecture attribution with “Conjecture 1, arXiv:2407.07737v1, Section 3.”

Replace the Rényi sentence with:

“Lemma 1 compares the one-step Rényi divergences in the mixture-to-Gaussian direction for integer orders α > 1.”

Use the same version identifier in ElsUlsRefute:7, ElsUlsSteps:6 and ElsUlsPositive:7.

6. docs/文献对照.md:208,226,281,331. Status of the restricted conjecture.

“在实用的参数范围里，猜想仍然是公开的。”

The reviewed statements and literature search establish the limits of this investigation. They cannot certify the absence of a result elsewhere.

Replace at 208 and 226 with:

“对于第 4.2 节列出的实用参数范围，本文尚未确定猜想是否成立，本次文献检查也没有找到一般性结论。”

At 281 and 331 use the same combined restriction:

“很多步，固定的普通抽样率，δ 远小于 a_T，中等的 ε，并且噪声不太小。这些条件同时成立时，本文尚未给出一般性证明或反例。”

7. docs/文献对照.md:231,239,249. Product interpretation and class B.

Line 231. “`T` 步的输出是 `T` 个独立的一步输出的乘积”。

Replace with:

“论文的隐私会计使用支配对的 T 重独立乘积。实际训练过程可以是自适应的。”

Line 239. “用户至少有一个样本被抽到的概率是 `a_{KT}`”。

Replace with:

“在用户贡献 K 个样本的 ELS 支配对中，T 步内至少抽到其中一个样本的概率是 `a_{KT}`。”

Line 249. “在证明里 `σ` 很小，所以这个 δ 接近 `a_T`”。

The remark is mathematically justified. A precise version distinguishes the available choice of witness from a quantitative theorem.

“证明中的 s₀ 可以进一步减小。固定 p 和 T 时，随着 σ 趋向 0，这个构造给出的 δ 从下方趋向 a_T。这是对构造的说明。”

The attribution to the previous review is accurate.

8. docs/文献对照.md:264,293,295. Finding 5.

“比值大于 1 的意思是：在这个噪声下，取 `δ = δ_ULS`，逐点的比较不成立。”

This implication is correct for exact divergences with positive denominator. The numerical calculations have no certified error bounds.

Replace with:

“当 δ_ULS > 0 时，精确比值大于 1 意味着取 δ = δ_ULS 时逐点比较失败。表中的计算值提供数值证据，计算误差尚未经过严格验证。”

Line 293. Replace “也有失败的测试点” with “也观察到了比值大于 1 的测试点”.

Line 295. Rows 2 and 8 include one-step tests. The selected rows also include parameters outside the stated practical range.

Replace with:

“表中第 2、3、8 行参与比较的测试点的比值都小于 1。其中只有部分测试点符合上面列出的实用条件。这些计算提供了数值证据。”

9. ElsUlsInterior.lean:21,94–95. Finding 10.

M2's module summary omits necessary hypotheses. The total variation interpretation of ulsTV_lt also needs p ≤ 1.

Replace line 21 with:

“M2. For `T ≥ 1` and `0 < p ≤ 1`, this `δ` is strictly below `a_T`.”

Replace the parenthesis at 95 with:

“For `σ > 0` and `0 < p ≤ 1`, this is the total variation distance of the ULS pair.”

10. ElsUlsPositive.lean:14–15,137–139,479–480. Findings 4 and 9.

“Division by `K` is a measurable bijection.”

Insert “For `K ≥ 1`” and cite both indist_els_scale_iff and indist_els_scale_iff' in the module summary.

“The best threshold is not known.”

Replace with:

“This theorem does not determine the optimal threshold for the two-sided approximate-DP comparison.”

The pure reverse threshold remains mathematically exact, as established in the previous review. The revised Chinese paragraph at 261 correctly describes sufficient conditions.

11. ElsUlsSteps.lean:31–32. ElsUlsRefute.lean:45. ElsUlsInf.lean:12–13,31.

“This file proves nothing for `δ < 1 - (1 - p)^T`.”

S2 applies throughout that range.

Replace with:

“This file gives no counterexample to the infimum comparison for `δ < 1 - (1 - p)^T`.”

“There is no `T`-step analogue (`T ≥ 2`) of the `K = 2`, `ε = 0` result.”

Replace with:

“This file does not establish an all-noise analogue of `conjecture_one_fails_tv` for `T ≥ 2`.”

ElsUlsInf.lean:12. Specify “for `0 < p < 1` and every `σ > 0`”.

Line 31. “anything for `K > 2`” overlooks the general helper lemmas.

Replace with:

“This file gives no small-δ counterexample for `K > 2` or `T ≥ 2`.”

12. ReplaceSampling.lean:175–177. docs/文献对照.md:168–169. Finding 6.

“with the distance `C` from `b` to `b + v'` and the distance `2 C` from `b + v` to `b + v'`.”

These distances can be smaller, including zero.

Replace with:

“The proof uses `Indist.mix_amplify_replace` with `dist b (b + v') ≤ C` and `dist (b + v) (b + v') ≤ 2 C`.”

At 168–169 add:

“两个混合分布使用相同的各向同性高斯噪声 `N(0,σ²I)`。第一个上界要求 `ε ≥ 0`，第二个上界使用 `ε₀ ≥ 0`。”

13. docs/文献对照.md:119–120. Finding 16.

Line 119. “Lean 假设每一层从每个状态出发都有同样的保证，初始分布固定，然后做组合。”

Replace with:

“Lean 假设初始概率分布固定，每一层从每个状态出发都满足相同的组级 (ε, δ) 保证，其中 ε ≥ 0、0 ≤ δ ≤ 1。”

Line 120. Replace “每个阶段从每个状态出发都已经有保证” with “每个阶段从每个状态出发都满足相应的组级保证”.

14. docs/文献对照.md:197. Finding 14.

“标量实例产生 Ganesh 的那一对分布”。

The preceding upper bound uses general C.

Replace with:

“标量实例的基准分布是 `N(0,σ²)`，混合分布的第 j 个分量是 `N(jC,σ²)`。当 C > 0 时，把输出除以 C 得到 Ganesh 的单位裁剪形式，噪声标准差为 σ/C。每个事件 `[t,∞)` 给出加入方向的一个必要条件。”

15. docs/文献对照.md:210,311. Finding 17.

Line 210. “一个方向的 δ 总是不小于另一个方向的 δ。”

The actual ordering remains unspecified. [Lebeda et al., Conjecture 12](https://arxiv.org/pdf/2405.20769) specifies it.

Replace with:

“令 P 为基准高斯分布，Q 为泊松抽样后的高斯混合分布。猜想对所有 k ≥ 1、ε ≥ 0 和抽样概率 q ∈ [0,1]，均有 `H_{e^ε}(Q^⊗k ‖ P^⊗k) ≥ H_{e^ε}(P^⊗k ‖ Q^⊗k)`。论文称左侧为删除方向，DPLean 称它为加入方向。”

Line 311. Replace the final sentence with:

“各步以相同概率独立抽样，抽样模式可见。给定抽样模式，各次入样的高斯观测独立同分布，位移和噪声标准差均为正。`prop6_T_steps_gauss_iff` 对 ε ≥ 0 给出加入方向的等价关系。”


CHECKED AND CORRECT

M0 through M7

All nine public declarations are true and non-vacuous. I found no false theorem or incorrect direction.

M0. Correct induction using approx_composes_sharp at ε₁ = ε₂ = 0, constant product kernels and the measure-preserving Fin equivalence. The empty product has slack zero. The formula uses truncated ENNReal subtraction. Sharpness concerns the general composition law. Equality for every product pair is not asserted.

M1. Correct application of M0 to uls_dp_tv, followed by monotonicity in ε.

M2. Both strict inequalities are correct. The algebraic statements permit nonpositive σ. The counterexamples use positive σ throughout.

M3. Correct specialization of the one-sided ELS failure to K = 1 using elsOut_one. The failed direction is H(Q ‖ P), with Q the mixture.

M4. Correct lower bound on the infimum over positive feasible scales. Its conclusion alone allows ⊤.

M5. Correct strict separation. Its proof establishes σ_ELS ≥ s₀ and Kσ_ULS ≤ s₀/2. No endpoint attainment or continuity argument is needed.

M6. Correct transport through sigmaSteps_one.

M7. Correct order of quantifiers. Its proof also retains δ < a_T, although the displayed conclusion only requires δ < η.

Concrete simultaneous witnesses

M5. K = T = 2, p = 0.5, ε = 1, δ = 0.74999.

At ULS noise 0.12, M1 gives δ ≤ 0.74998455. For every ELS noise s ≤ 0.25 with s > 0, the event max Xᵢ > 1/2 gives an add-direction gap at least

(15/16)Φ(2) − 2eΦ(−2) ≈ 0.79248921.

Thus σ_ELS ≥ 0.25 > 2σ_ULS > 0.

M6. K = 2, T = 1, p = 0.5, ε = 1, δ = 0.4999. The hand calculation at line 277 is accurate. I obtain 0.49982248 and 0.58424959 respectively. The ELS event is (1/2,∞). Noise monotonicity gives the claimed infimum separation.

M7. K = T = 2, p = 0.01, ε = 1, η = 0.02, δ = 0.0198995.

At ULS noise 0.12, M1 gives 0.019899388. For ELS noise 0 < s ≤ 0.25, the event max Xᵢ > 0.75 gives a gap at least

(1−0.99⁴)Φ(1) − 2eΦ(−3) ≈ 0.02581353.

Again σ_ELS ≥ 0.25 > 2σ_ULS > 0.

The three conclusions in M5 through M7 suffice for the requested refutation with a nondegenerate ULS multiplier. The constructed δ is strictly positive. ELS is also finite at every positive δ in this parameter domain. I verified those additional facts separately in Lean.

Section 4.2

The central refutation, both definitions, the complete A interval, the B proof argument, the C quantifiers and the sufficient positive theorem are correct.

For the A example I obtain

a₁₀₀₀ ≈ 9.999999500500017 × 10⁻⁸,
a₂₀₀₀ ≈ 1.999999800100013 × 10⁻⁷.

The example satisfies S4, including the strict inequality δ < 10⁻⁷.

The conclusion table's T, K, ε and δ columns are correct when read with 0 < p < 1 and with ε in C allowed to depend on δ. The last quoted sentence at 297 is fair.

Independent numerical checks

I used conditional Gaussian integration for T = 2 and discretized privacy-loss convolution at two resolutions for the longer products. Both directions were evaluated.

• One-step TV grid, 27 points. Ratios 1.00087095 to 1.46529994.

• Low noise, K = 4, p = 0.1, σ = 0.15, ε = 0. Ratios 2.158407, 1.754304, 1.405509, 1.016186.

• The same parameters with T = 2, ε = 1. Ratio 1.05005749.

• p = 0.75, K = 2, σ = 1, ε = 0.05. Ratios 1.00310234, 1.00500859, 1.00496505 for T = 2,4,8. At T = 2 the divergences are 0.3834329285 and 0.3822470697.

• p = 0.9, K = 2, σ = 1, ε = 1, T = 8. Divergences 0.6756952631 and 0.6729078205. Ratio 1.00414238.

• p = 0.25 grid. All 16 ratios below one. Maximum approximately 0.979453.

All independently checked displayed numbers agree. For the long-step grid I confirmed the reported direction at the 166 points where my computed ULS divergence exceeded 10⁻⁸. I did not certify the near-precision comparisons.

Prior findings

Findings 8, 11, 12, 13 and 15 are correctly applied. The mathematical and attribution corrections in the remaining findings are largely present, subject to the specific items above. In particular, the advanced joint convexity distinction, Gaussian worst-case qualification, partition sensitivity, audit bounds, cluster directions and every-iterate qualification are correct.

Remaining scope of the conjecture

No additional restriction in the literal arXiv v1 conjecture rescues it. Even requiring strictly positive finite multipliers on both sides leaves counterexamples.

Several narrower mathematical questions remain beyond the practical regime. The three formal families do not settle, for example, T ≥ 2 with δ ≤ p/100, or fixed ordinary p with prescribed ε bounded away from zero and arbitrarily small δ.

The practical range at line 281 is a defensible combined restriction. The p = 0.75 failures require no narrowing of that range. They involve T ≤ 8 and ULS divergences approximately 0.38 to 0.69. They exclude a broader claim based solely on multiple steps and moderate noise.

Verification

All seven reviewed Lean source files passed individual `lake env lean` checks without warnings. All nine new declarations depend only on propext, Classical.choice and Quot.sound.

The additional Lean checks are in scratch/codex/ReviewInterior.lean. The independent numerical calculations are in scratch/codex/review_interior_numbers.py.

No protected files were modified. No build, update or clean command was run.