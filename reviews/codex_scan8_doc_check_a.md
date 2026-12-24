# codex review (document check a: Section 0 and Sections 1 to 4), 24 December 2026

> Note for this repository: this is the original text of the review of the document `docs/曲线审计、解码、多步抽样、整数噪声与标签隐私.md`. The files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review, so the sentences that the review quotes are from a working version, and its line numbers differ from the line numbers in this repository. The corrected text was not reviewed again.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Finding |
|---|---|---|
| §0, result count | OK | 29 results in 28 files. G11 and G12 share one file. |
| §0, descriptions of the eight groups | PROBLEM | Several descriptions omit the scope of the exactness results. |
| L15 | PROBLEM | The overview omits sharpness conditions. The numerical column and the report-only sharpness claim need qualifications. |
| L16 | PROBLEM | The objective is an expected score. The proof description and the evidence for nonmonotone scores need corrections. |
| L17 | PROBLEM | The infimum need not be attained. The general asymptotic statement omits hypotheses. |
| H13 | PROBLEM | The nucleus interpretation excludes a valid boundary case. The overview overstates finite-vocabulary exactness. |
| H14 | PROBLEM | The general composition formula needs a sharpness hypothesis. The lower-bound statement is stronger than its cited theorem. |
| H15 | OK | The formula, attainment criterion, parameter range and numerical examples agree with Lean. |
| H16 | PROBLEM | The claimed necessity of varying both vocabulary size and box width is false. |
| P3 | PROBLEM | The overview confuses the radius with its coefficient. Projection and sharpness conditions are missing in several places. |
| H17 | PROBLEM | The title claims necessity. The five-token interpretation and the small-domain example need explicit parameters. |
| H18 | PROBLEM | The description changes the randomized mechanism. The overview overstates the lower bound on the failure probability. |
| S5 | PROBLEM | The model needs a common measurable gradient rule. Several sentences confuse a supremum with an individual mechanism's value. |
| S6 | PROBLEM | The corrected guarantee needs conditional hypotheses. The fixed-count case and two report-only examples need qualifications. |
| S7 | OK | The one-step comparison, reversal, strict bounds and stated limitations agree with Lean. |
| S8 | PROBLEM | The crossing theorem is correct. The earlier one-step theorem needs its parameter restrictions. |
| S9, overview | PROBLEM | The sharpness quantifiers and the observation model are incomplete. |
| S10, overview | PROBLEM | The divergence claim omits the direction, model and fixed parameters. |
| S11, overview | PROBLEM | The one-step model and parameter restrictions are missing. The addition curves can coincide. |
| G10, overview | PROBLEM | The higher-dimensional conclusion needs the exact meaning of worst direction. |
| G11, overview | OK | The strict comparison agrees with Lean. |
| G12, overview | OK | The formula agrees with Lean, with the \(n\ge2\) and unit-shift assumptions inherited from G11. |
| G13, overview | PROBLEM | The older formula needs version identification and a precise observation model. |
| G14, overview | PROBLEM | The two examples need their parameter sets and the signed-coefficient interpretation. |
| Y1, overview | PROBLEM | The sufficient conditions, sharpness family and dataset-dependent budgets are incomplete. |
| Y2, overview | PROBLEM | The exact curves require a specific two-stage model and nondegenerate input spaces. |
| Y3, overview | PROBLEM | Equality of privacy curves does not imply that the released optimizer has a Gaussian distribution. |
| N1, overview | PROBLEM | The interval and threshold statements need positivity and sensitivity hypotheses. |
| N2, overview | PROBLEM | A common noise scale alone does not guarantee privacy. |
| R1, overview | PROBLEM | The model, definition of \(R\) and direction of the explicit counterexample are missing. |
| N3, overview | PROBLEM | The small-\(\delta\) assertion omits the printed range. The second table misclassifies a Lean result as numerical. |
| §0, Lean verification statement | OK | The independent axiom check found no additional axioms. |
| §0, level and practical significance | PROBLEM | The nine entries are groups of findings. The S8 levels extend into the tens of thousands. |
| §0, second table, P3 | PROBLEM | The experimental radius and the scope of the repair need clarification. |
| §0, second table, H17 | PROBLEM | The source prints a whole-answer guarantee. The table needs the stopped-transcript interpretation. |
| §0, second table, S6 | PROBLEM | Fixed participation count alone is insufficient. |
| §0, second table, S9 | OK | The adjacency distinctions and the qualified statement about ULDP-AVG agree with the audit. |
| §0, second table, G13 | OK | The unrestricted-noise interpretation and the limited conclusion about the later propositions are accurate. |
| §0, second table, G14 | PROBLEM | The versions and the coefficient interpretation are incomplete. |
| §0, second table, Y1 | PROBLEM | The three readings concern Theorem 3. Theorem 1 has a separate observation and budget interpretation. |
| §0, second table, N2 | PROBLEM | The versions, calibration and budget interpretations are incomplete. |
| §0, second table, N3 | PROBLEM | The small-\(\delta\) result has a Lean proof and an additional hypothesis. |
| §0, five nonfailure entries | PROBLEM | The S8 entry omits the consequence for a published conjecture. Y3 needs the one-label qualification. |
| §0, earlier open questions | PROBLEM | H13, H14 and S5 answer restricted versions. S7 and S8 answer existence questions. |
| Novelty | PROBLEM | The general classification is conservative. Two nearest-source claims need a search-scope qualification. |
| Lean declaration names | OK | Every cited declaration in §§1–4 exists. |
| Worked-example digits | OK | All displayed numerical approximations in §§1–4 reproduce at their stated precision. |

## 1. Scope and verification

I use **D** for `docs/曲线审计、解码、多步抽样、整数噪声与标签隐私.md`.

I use **E** for `docs/审计的精确值、截断解码、固定阶的混合与两级抽样.md`.

The line numbers below refer to the files as inspected. All Lean paths are relative to `DPLean/`.

I checked the declarations against their actual types, including the definitions used by the statements. I compared the prose with the eight earlier Lean audits and the five named referee reports.

I ran the existing `scripts/AllAxioms.lean` using the permitted single-file Lean command. It checked **14,277 theorems**. It reported **zero uses of other axioms**. The permitted axioms were `propext`, `Classical.choice` and `Quot.sound`.

The imports at `DPLean.lean:235–262` agree with the 28-file count. The mapping at D1697–1724 agrees with the theorem numbering.

I did not run `lake build`. I made no changes outside `scratch/night8/codex_doc_a/`.

## 2. Section 0

### 2.1 Descriptions of the groups

**D15, “我们给出 top-`k` 和 min-p 截断的完整的隐私曲线”**

H13 gives an envelope. Its exactness below the plateau generally requires varying the vocabulary at fixed ratio. H14 gives exactness above a sufficient privacy level. H16 gives a universal sharp cost for rule S.

See `Selection/TopKProfile.lean:748–795,864–883`, `Selection/AdaptiveTruncation.lean:492–528,600–637` and `Selection/GumbelTopKRelease.lean:739–767,1187–1190`.

Replacement:

> 我们给出 top-`k` 截断在固定保留比例下的精确上界和达到条件，min-p 截断在指定参数范围里的完整隐私曲线，以及 nucleus 和 min-p 生成 `T` 个词时在 `ε ≥ Tε₀` 处的精确上确界。对于选出 `k` 个候选以后只发布一个的机制，我们给出规则 S 对全部词表和盒子的最小统一上界，以及规则 U 在固定词表和盒子里的精确参数。

**D19, “病人级的精确的上确界”**

S5 covers one hospital. It assumes a common participation law and conditional independence.

See `Sampling/TwoLevelMultiStep.lean:549–570,988–1021`.

Replacement:

> 这里讲多步抽样，包括一家医院在参加日程独立于数据、抽样随机数和高斯噪声时的病人级精确上确界，一条已发表的服务器保证，以及两个医院级比较的例子。

**D21, “隐私曲线收敛，但是通常的 Rényi 转换给出的 `ε` 不收敛”**

The result concerns a specified independent Gaussian mixture experiment. The divergent Rényi divergence has a direction. The conversion assumes fixed \(0<\delta<1\).

See `Sampling/RecordCountLimit.lean:320–338,365,586,833,1081–1093`.

Replacement:

> 一个病人在几家机构都有记录时，裁剪整家机构的更新仍然可能使一家机构的更新改变 `2C`。对于每条记录贡献相同、独立抽样并加入高斯噪声的模型，固定正的平均抽样数、贡献大小、噪声标准差和步数以后，记录数增加时两个方向的隐私曲线逐点收敛。固定 `0 < δ < 1` 时，去掉方向的 Rényi 界经过通常的转换得到的 `ε` 趋于无穷大。

**D25, “目标扰动在只保护标签时恰好是一个高斯机制”**

The optimizer may be a nonlinear function of a Gaussian statistic. Its distribution need not be Gaussian. Exact recovery gives equality of privacy guarantees.

See `PostTraining/ObjectivePerturbationLabels.lean:333,585,768` and D1276–1283.

Replacement:

> 我们给出指定的随机响应和训练模型下三种隐私单位的精确曲线，检验一条已发表的标签 DP 的界，并且说明在全空间最小点能够确定高斯统计量的条件下，发布这个最小点与发布该统计量有相同的标签隐私曲线。

### 2.2 The first table, L15 through S8

**D31, L15, “每个在水平 `α` 上有效的审计”**

The upper bound requires the protocol in D131. Sharpness is uniform over varying finite spaces. It requires a fixed \(d=\delta_M(\varepsilon_0)\) in the stated range.

`Auditing/PowerCeiling.lean:95–125,220–222,732–737`.

Replacement:

> 设 `ε₀ ≥ 0`、`δ₀ > 0`。全部输入在运行以前确定，给定审计者的初始状态以后各次运行独立。每个对全部 `(ε₀, δ₀)`-DP 机制有效的水平 `α` 的审计，`R` 次运行的功效不超过 `min{1, α · max(1, δ_M(ε₀)/δ₀)^R}`。一次运行、`0 < α ≤ δ₀ ≤ d ≤ 1` 时，对全部有限输入空间和输出空间、满足 `δ_M(ε₀) = d` 的机制和有效审计，功效的最小统一上界是 `αd/δ₀`。

**D32, L16, “每个不减的分数的最大值”**

The optimized quantity is \(\mathbb E[h(W)]\). The guess cap and replacement adjacency matter.

`Auditing/TradeoffAuditExact.lean:139–151,867–889,1139–1165`.

Replacement:

> 秘密独立均匀、`K ≥ 2`、邻近关系为替换一个秘密、`1 ≤ r ≤ m` 时，对连续、对称的权衡函数，arXiv 2410.22235 第 1 版定理 9 的全部子集不等式恰好决定最多猜 `r` 个秘密时 `P[W ≥ v]` 的最大值，以及每个不减的分数 `h` 的期望 `E[h(W)]` 的最大值。

**D33, L17, “对 `ε` 取一对的界的下确界总是有效”**

The domain must be nonempty. The limit requires more than positivity at the critical point.

`Auditing/ProfileInfimum.lean:295–322,687–690,972–977`.

Replacement:

> 设 `K ≥ 2`、`1 ≤ v ≤ r ≤ m`，机制满足非空集合 `S` 中每个 `ε` 的预算。单个预算的上界在 `S` 上的下确界仍是上界，但一般不精确（`29/32` 对 `15/16`）。我们的研究笔记中的一般极限公式有反例。对于二值秘密、`r = m`、`v/m → c ∈ (1/2, 1)`，预算曲线非负、不增，并且在临界点连续且为正时，改正以后的极限成立。

**D34, H13**

The row correctly distinguishes the upper bound, plateau attainment and fixed-ratio least upper bound. The formula identity is correct. The problem is in D311 and the surrounding overview.

**D35, H14, “最坏的 `δ` 恰好是”**

A one-step upper bound does not imply sharpness. The generic theorem requires a lost event of the stated mass, or a sequence approaching it.

`Selection/AdaptiveTruncation.lean:232–236,374–409,492–528,600–637`.

Replacement:

> 在每段历史下，一步在 `ε₀` 处的值都不超过 `Λ ≤ 1` 时，`ε ≥ Tε₀` 处的上界是 `1 − (1 − Λ)^T`。存在第二个分布赋予零概率、在第一个分布下的概率达到或任意接近 `Λ` 的事件时，这个上界是精确的。nucleus 在 `b > 0`、`E/(1 + E) < π < 1` 时有一个有限词表和足够宽的盒子达到它。min-p 在 `V ≥ 2`、`0 < b ≤ m < a` 时有这个上确界，`T ≥ 1` 时无法达到。

**D36, H15**

Correct. The row includes the correct regime and the nonstrict comparison in the attainment criterion.

**D37, H16, “精确参数的闭式”**

The exact box theorem for U assumes \(0\le b\le a\). The selection size satisfies \(1\le k\le V\).

`Selection/GumbelTopKRelease.lean:739–767,1177–1190,1251`.

Replacement:

> 设 `1 ≤ k ≤ V`、`0 ≤ b ≤ a`，选出的集合保密。规则 S 再按私有分数做一次 softmax 抽样，对全部词表和盒子的最小统一上界是 `2kb`。研究笔记中的 `4b` 猜想有反例。规则 U 均匀发布一个候选，在固定词表和盒子里的精确参数有闭式，`1 < k < V`、`b > 0` 时严格小于普通 softmax 的参数。

**D38, P3, “实验的一个阶和半径 `α = 14`、`β = 0.081`”**

The radius is \(14\cdot0.081=1.134\). The log-oscillation sharpness statement requires at least one unrestricted shared factor.

`Prediction/ProductDecoder.lean:145–168,795–799,854–857,1123–1164`.

Replacement:

> 乘积解码中，替换一个示例、固定前文、发布一个词时，arXiv 2501.19287 第 1 版定理 B.3 的不等式 `D_α ≤ 4βα`，按印出的形式，在第 3.2 节的有理数参数和实验使用的 `α = 14`、`β = 0.081`、半径 `αβ = 1.134` 下均不成立。允许词表大小变化时，没有通用常数可以代替 4。替换因子的对数振幅给出上界。至少还有一个其他因子，并且允许其他因子取任意正值时，它是无穷阶散度的最小上界。

**D39, H17, “50 票时不成立”**

The public-code calibration needs the vocabulary and retained-domain conditions. The two repairs have different hypotheses.

`Selection/LimitedDomainVote.lean:532–560,724–747,866–888`.

Replacement:

> 对一票移动，取 `m = k = 50`、`V ≥ 52`、偏移量 1、`d = 2`、`δ = 10⁻⁵`。公开代码使用尺度 `1/ε` 时，单个词的保证在 `ε = 1, 2, 5` 下均不成立。设 `ε > 0`、`0 < δ < 1`。尺度 `2/ε` 配合偏移量 1 和 `d ≥ 1`，对 `m ≤ k ≤ V` 给出成立的保证。`k < m` 时偏移量 1 有反例。改用偏移量 2 和 `d ≥ 1`，保证对每个 `k ≤ V` 成立。

**D40, H18, “`r ≥ 2` 时直接用阈值 2 需要更大的 `δ`”**

The reference quantity is \(\delta_1\). The lower bound need not exceed the entire corrected guarantee \(\max(\delta_1,\delta_G)\). The example requires \(N\ge2r\).

`Selection/KeywordStability.lean:439–455,611–615,749–766`.

Replacement:

> 设 `1 ≤ k < V`、`r ≥ 1`。最多替换 `r` 个文档时，间隔大于 `2r` 保证前 `k` 个关键词的集合不变。`N ≥ 2r` 时，`2r` 是最小的安全阈值。阈值 `2r`、噪声标准差 `2rσ` 的 PTR 机制有病人级保证。`r ≥ 2`、`N ≥ 2r` 时，沿用阈值 2 和标准差 `2σ`，每个病人级保证都需要 `δ ≥ Φ((r − 1)/σ − z) > δ₁`。

**D41, S5, “日程必须独立于数据和噪声”**

The theorem gives sufficient independence hypotheses. One counterexample establishes failure without those hypotheses. It does not establish their necessity for every schedule.

`Sampling/TwoLevelMultiStep.lean:549–570,1014–1021,1313`.

Replacement:

> 一家医院采用多步两级抽样。设 `σ > 0`、`0 ≤ u ≤ 1`、`ε ≥ 0`，参加日程的分布与数据无关，给定日程以后抽样随机数和高斯噪声保持原来的独立分布。在每个正的有限维数里，对全部医院大小和符合条件的自适应梯度，病人级隐私曲线的精确上确界是抽样率 `u` 的普通 DP-SGD 曲线对参加次数的平均。日程依赖噪声时，这个界可以不成立。

**D42, S6, “参加的次数固定时，印出的公式成立”**

The count must equal \(\lambda T\). The schedule must satisfy the common-law and conditional-release hypotheses.

`Sampling/RandomRoundsBound.lean:801–817,835–861`.

Replacement:

> 在独立选择客户端、发布参加标记和固定尺度高斯更新的读法下，arXiv 2401.16251 第 3 版第 5.1 节公式 (8) 的服务器保证，按印出的形式，在 `λ = 1/100`、`T = τ = q = σ = L = 1`、`δ = 10⁻⁵` 时不成立。文件证明改正的对数上界。参加日程独立于数据和机制的随机性、参加次数几乎必然等于整数 `m = λT`，并且每段历史下的本地保证成立时，印出的线性上界成立。

**D43, S7**

Correct. The status cell explicitly identifies the identical-unit-gradient example. The strict inequalities are correct.

**D44, S8, “医院级的两条曲线至少交叉三次”**

The row omits the identical-unit-gradient and independent-product model. These are substantive restrictions.

`Sampling/TwoLevelThreeCrossings.lean:334,479–488,519–542`.

Replacement:

> 在每个病人的梯度都是同一个单位向量、两步独立的医院级高斯混合模型里，取 `K = 2`、`T = 2`、`h = 1/2`、`u = 1`、`σ = 1/100`。每条隐私曲线取加入和去掉两个方向中的较大值。两条曲线至少交叉三次。这否定了研究笔记中的单次变号猜想。

### 2.3 The first table, S9 through N3

**D45, S9, “对全部训练规则成立的最小的 GDP 参数”**

The universal upper bound concerns measurable training rules with common local randomness. Sharpness comes from a particular linear rule. The published counterexample releases the final model.

`Sampling/SiloUserNaive.lean:348,780,795,852,880,950–961,983,1016`. Compare D781–789 and D812–820. This is the scope issue in `reviews/codex_scan8_lean_audit_b3.md:5–11`.

Replacement:

> 设 `C, σ > 0`。裁剪整家机构的更新时，一个用户可以使一家机构的更新改变 `2C`。对本地随机性分布相同的可测训练规则，发布各轮的聚合结果或最后的模型满足 `(2√T/σ)`-GDP。`T, Q ≥ 1`、全局学习率非零时，一个线性训练规则达到这个参数。arXiv 2308.12210 第 3 版 ULDP-NAIVE 的隐私不等式，按印出的形式，在替换一个用户、发布最后模型、两家机构、`T = Q = 1`、`σ = 1/2`、`α = 2`、`δ = 1/4` 和正的全局学习率下不成立。把公式里的 `σ` 换成 `σ/2` 可得到成立的上界。

**D46 and D65, S10, “每个固定的阶 `α > 1` 的 Rényi 散度发散”**

Direction is essential. Write \(P_K\) for the record mixture and \(Q\) for pure noise. The divergence that grows is \(D_\alpha(P_K\Vert Q)\).

The reverse direction has a simple uniform bound for sufficiently large \(K\). The mixture contains \(Q\) with weight \((1-m/K)^K\). Hence \(D_\alpha(Q\Vert P_K)\le-K\log(1-m/K)\), which tends to \(m\).

`Sampling/RecordCountLimit.lean:320–338,365,437,586,833,1081–1093`.

Replacement for D46:

> 固定 `m, C, σ > 0`、`T ≥ 1` 和 `0 < δ < 1`。对 `K ≥ m`，一步的两个分布是 `P_K = Law(C·Bin(K,m/K) + σZ)` 和 `Q = Law(σZ)`，各步独立。两个方向的隐私曲线逐点收敛，去掉方向的误差最多是 `Tm²/K`，一个有限的 `ε` 对全部 `K` 够用。对每个固定的 `α > 1`，`D_α(P_K‖Q)` 趋于无穷大。去掉方向的 `T` 步 Rényi 界经过通常的转换得到的 `ε` 也趋于无穷大，即使允许阶随 `K` 变化。

Replacement for D65:

> 定理 S10 在固定平均抽样数的独立高斯混合模型里证明，两个方向的隐私曲线逐点收敛，但是固定 `0 < δ < 1` 时，去掉方向的 Rényi 界经过通常的转换得到的 `ε` 趋于无穷大。

**D47, S11, “加入的方向上不交叉”**

The parameter restrictions exclude degenerate examples. The addition curves can agree on an interval. The theorem gives a weak ordering and an exact equality condition.

`Sampling/RecordCountCrossing.lean:640,674–693,713`.

Replacement:

> 在一步、每条记录贡献相同的单位向量的高斯混合模型里，设 `K ≥ 1`、`0 < m ≤ K`、`σ > 0`。去掉方向上，`K` 条和 `K + 1` 条记录的曲线在 `ε ≥ 0` 上恰好交叉一次，交叉点 `ε* > 0`。`ε < ε*` 时 `K + 1` 条的值严格更小，`ε > ε*` 时严格更大。加入方向上，`K + 1` 条的值始终不超过 `K` 条的值，`e^(−ε) ≤ (1 − m/K)^K` 时两者相等。

**D48, G10, “四维以上，最坏的位移是坐标轴或者四个 1 的向量”**

`IsWorstShiftTwo` compares sufficient GDP parameters. The higher-dimensional theorem proves a disjunction. It does not calculate the minimum parameter for the four-coordinate shift.

`DiscreteGaussian/WorstDirectionTwo.lean:1392,1426,1437,1491–1493,1521–1530`. Compare D975–977 and audit b4, line 16.

Replacement:

> 四维及以上时，坐标轴位移 `(2, 0, …, 0)` 和位移 `(1, 1, 1, 1, 0, …, 0)` 中至少有一个具有以下性质，对该位移成立的每个非负 GDP 参数都对整个半径为 2 的整数球成立。文件没有决定具体是哪一个，也没有给出四个坐标同时位移 1 时的精确参数。

**D49–50, G11 and G12**

Correct.

`DiscreteGaussian/SumOfNoise.lean:1086,1110,1678–1702`.

The strict comparison holds for every \(\sigma>0\) and \(n\ge2\). The central-mass formula has the stated nonstrict threshold. The earlier computer-assisted cases for two and three summands are relevant prior work. The status cell makes no unsupported priority claim.

**D51, G13, “旧的公式也不成立”**

The earlier coefficient occurs in identified versions. The published result concerns a modular sum and a particular adjacency interpretation.

`DiscreteGaussian/DistributedPrinted.lean:168,193,561,569,577,622`. Compare D1036–1059 and audit b4, lines 413–472.

Replacement:

> 按照 `σ/γ` 可以取任意正数的读法，取 `d = 1`、`n = 10`、`c = γ = 1`、`σ = 1/25`、`β = 1/100`、`m = 2`，把一个客户端的输入从 1 换成 0，发布客户端的和对 2 取模的结果。arXiv 2102.06387 第 4 版定理 1 的不等式，按印出的形式，在这组参数下不成立。第 1、2、3 版和 ICML 2021 版使用的旧公式在同一组参数下也不成立。两个公式分别给出 `ρ ≤ 215` 和 `ρ ≤ 148`，这个例子对每个 `ρ ≤ 300` 都不满足 `ρ`-zCDP。

**D52, G14, “在两组参数下不成立”**

The two decimal comparisons alone do not identify the parameters. The second calculation evaluates the signed \(b_p\) at \(p=0.99\). The challenged clause is the privacy guarantee.

`Noise/BinomialPrintedBound.lean:500,508,619,658,713,873,1019`. Compare D1073–1077 and audit b4, lines 5–11.

Replacement:

> cpSGD 的 arXiv 1805.10559 第 1 版和 NeurIPS 2018 版定理 1 的隐私不等式，按印出的形式，在 `d = 1`、`N = 8000`、`p = 1/2`、`s = 1`、查询值 0 和 1000、`δ = 0.1` 时不成立，事件的值大于 `0.967`。直接把 `p = 0.99` 代入有符号的 `b_p` 时，取 `d = 65025`、`N = 100000`、`s = 1`、查询值为全零向量和全一向量、`δ = 0.1`，印出的 `ε < 1`，事件的值仍大于 `0.75`。`p = 1/2` 并且 `ε ≤ 1` 的情形仍然公开。

**D53, Y1, “估计有界时，乘数 4 的修复的界成立”**

Bounded estimates alone are insufficient. The global mechanism and the pairwise result have different hypotheses. The optimal multiplier is uniform over a varying family. Theorem 1 uses different adjacency and output conventions.

`PostTraining/LabelDPPrintedBound.lean:654–687,924,979,1017,1159,1454–1481`. Compare D1154–1191 and audit b6, lines 5–12.

Replacement:

> arXiv 2505.18407 第 1、2 版定理 3 的纯标签 DP 不等式，按印出的形式，在第 7.2 节的三种读法及相应参数下分别不成立。这里替换一个标签，发布一个抽样的回答。设参数空间的维数为正的有限数，`η`、覆盖度 `s` 和发布处的参考概率为正。在每个提示处的特征距离不超过 1，并且对全部标签在半径 `B` 的闭球内做最大似然拟合时，印出的常数成立。只要求特征范数不超过 1 时，同样的球内拟合满足乘数 4 的修复界。允许比较次数、半径和参考概率一起变化时，4 是最小的统一乘数。定理 1 的近似 DP 不等式在增加一个观察、发布一个抽样的臂、使用原数据集的参数时，两个版本各有反例。

**D54 and D68, Y2, “三种隐私单位的精确的曲线”**

The model randomizes each binary label independently once. The randomized labels remain hidden. The training guarantees hold uniformly over other inputs. Attainment requires enough labels and suitable patient inputs.

`PostTraining/RandomizedLabelsGDP.lean:273,1043,1187–1210`. Compare D1211–1237.

Replacement for D54:

> 每个二值标签独立做一次参数 `ε₀` 的随机响应，随机化后的标签保密。训练对改变一个随机化标签和改变一个病人的输入分别满足统一的 `μ_L`-GDP 和 `μ_X`-GDP。设参数非负、`s ≥ 0`。在有足够标签和所需邻近输入的条件下，三种隐私单位的最坏情形曲线都能达到。两者一起改变时，一个达到最大值的标签位移是 `min(μ_L, 2ε₀/μ_X)`，`μ_X = 0` 时取 `μ_L`。

Replacement for D68:

> 定理 Y2 给出每个二值标签独立做一次随机响应、随机化标签保密、训练满足两种统一 GDP 保证时，三种隐私单位的最坏情形曲线。

**D55 and D98, Y3, “全空间上的最小点的精确的 GDP 参数”**

The exactness theorem requires existence, measurability and sufficient regularity. The printed calibration is for one label.

`PostTraining/ObjectivePerturbationLabels.lean:333,585,768,896,907`. Compare D1278–1290.

Replacement for D55:

> 设 `σ > 0`，正则项可微，目标函数的公开部分严格凸，对全部标签和噪声都有全空间最小点，并且最小点对噪声可测。发布最小点时，保护标签集合 `I` 的精确 GDP 参数是 `D_I/σ`。arXiv 2310.19733 第 1 版定理 5.2 对一个标签给出的噪声，在 `L, ε > 0`、`0 < δ < 1`、`‖x_i‖ ≤ 2L` 时有效，还可以使用严格更小的噪声。

Replacement for D98:

> 定理 Y3 在论文规定的单个标签、特征范数和预算条件下证明，印出的噪声有效，并且存在严格更小的有效噪声。

**D56, N1, “每个 `δ` 的有效的 `ε` 是一个区间”**

The exact interval theorem requires a positive attained sensitivity and \(0<\delta<1\). The constant \(1.01\) fails as a uniform constant. It need not fail at every individual parameter.

`Noise/ClassicalGaussianRange.lean:752–755,1042–1064,1215–1222`.

Replacement:

> 对敏感度 `Δ > 0` 并且有邻近输入达到 `Δ` 的查询，取 `σ = Δ√(2 ln(1.25/δ))/ε`。每个固定的 `0 < δ < 1` 对应一个有效区间 `0 < ε ≤ E_δ`。公式对全部 `0 < δ < 1` 有效，当且仅当 `0 < ε ≤ E*`，其中 `3.78686019316 < E* < 3.78686019317`。在 `0 < ε ≤ 1` 的整个范围里，常数 `1.0101` 统一够用，常数 `1.01` 在 `ε = 1` 时有反例。

**D57, N2, “对全部词使用一个共同的噪声大小时，保证成立”**

This is false for an arbitrary common scale. A sufficiently small common scale can violate DP even with equal covariances.

`Noise/TokenDependentNoise.lean:707–715,735,750–760,778,1103–1121`.

Replacement:

> PeCL 的 arXiv 2509.12958 第 1 版定理 1、第 2 版和正式发表版本的命题 1，按印出的形式，在相同前文、替换一个非停用词、发布该位置的加噪向量、`C > 0`、`δ = 10⁻⁶` 时有以下反例。预算 2 和 4 的例子适用于每个正维数。预算 5 和 4 的例子在维数 4096 时，两个方向在 `ε = 5` 的散度都大于 `4999/5000`。设 `0 < δ < 1`，取 `0 < ε₀ ≤ 1` 并且 `ε₀` 不超过任何词的预算。对全部词使用标准差 `2C√(2 ln(1.25/δ))/ε₀` 的高斯噪声时，保证成立。

**D58, R1, “范数 3 和 2 是一个明确的反例”**

The order of the laws matters. The reverse direction satisfies the inequality. The relative orientation determines the reference distance.

`Renyi/NormRelease.lean:230,510,1705`. Compare D1445–1458.

Replacement:

> 设 `N` 是标准高斯向量，`P_v` 是 `‖v + N‖` 的分布，`R = max(‖v‖, ‖w‖)`。对每个 `d ≥ 2` 和 `α > 1`，不等式 `D_α(P_v‖P_w) ≤ (α‖v − w‖²/2) · 2R²/(2R² + d − 1)` 对全部输入成立，当且仅当 `α ≤ 2`。取 `d = 3`、`α = 4`、`v = 3e₁`、`w = 2e₁`，从 `P_v` 到 `P_w` 的方向给出反例。

**D59, N3, “`δ ≤ 0.18295` 时印出的陈述成立”**

The exact threshold requires positive sensitivity equal to the actual supremum of neighbor distances. The small-\(\delta\) theorem additionally assumes the printed range.

`Noise/GaussianNecessaryScale.lean:244–266,515–536,620–637,745–759`.

Both [arXiv v1, Theorem 4](https://arxiv.org/html/1805.06530v1) and [arXiv v2, Theorem 4](https://arxiv.org/html/1805.06530v2) impose a strict upper bound on \(\delta\).

Replacement:

> 设 `Δ > 0` 是邻近输入的查询距离的上确界，`ε > 0`、`δ ≥ 0`。对全部满足 `(ε, δ)`-DP 的正噪声标准差 `σ`，下界 `σ ≥ Δ/√(2ε)` 成立，当且仅当 `δ ≤ 1/2 − e^ε Φ(−√(2ε))`。arXiv 1805.06530 第 1、2 版定理 4 的不等式，按印出的形式，在 `Δ = 1`、`ε = 1`、`δ = 2/5`、`σ = 2/3` 时不成立。两个端点的交叉点满足 `0.2162 < ε* < 0.2163`。敏感度被达到、`0 < δ < 1/2 − e^(−3ε)/√(4πε)` 并且 `δ ≤ 0.18295` 时，印出的下界成立。

### 2.4 Level statement and the list of six results

**D63, D74, D76 and D92, “九条明确的反例” and “它们违反印出的保证”**

These are nine groups of findings. P3, G14 and Y1 each contain several counterexamples. H17 requires a separate distinction between the printed guarantee and the one-token premise.

The distinction is explicit at D503 and in `reviews/codex_scan8_lean_audit_b1.md:13,16,723–735`.

Replacement for the relevant part of D63:

> 这里还有九组针对已发表保证的检验结果。每一组都说明具体的版本、读法和参数。H17 对整段回答的结论还使用审查报告中的生成和停止规则。

Replacement for D74:

> 关于九组已发表保证的检验结果（P3、H17、S6、S9、G13、G14、Y1、N2、N3）。

Replacement for D76:

> 各组结论针对指定版本中的具体不等式或保证，并且列出参数、邻近关系、发布内容和解释所需的假设。H17 的单词保证是证明使用的前提，论文印出的是整段回答的保证。

Replacement for D92:

> 这些数学例子在写明的模型和参数下违反相应的保证。H17 从单词事件到整段回答的推导使用审查报告中的附加条件。这些例子不说明训练好的模型发生了同样的泄漏，也不说明论文的实验结果无效。

D91 correctly distinguishes mathematical formalization from source correspondence. The independent source comparisons support that distinction.

**D66–69**

D66 needs the single-hospital qualification. D67 needs the nondecreasing objective qualification. D68 is addressed above. D69 omits the sufficient level.

Replacement for D66:

> 定理 S5 给出一家医院在独立参加日程下，多步两级抽样的病人级隐私曲线的精确上确界。

Replacement for D67:

> 定理 L16 给出整条隐私曲线下，一次运行的审计中尾概率和不减分数的期望的精确最大值。

Replacement for D69:

> 定理 H14 给出指定参数范围里的 nucleus 和 min-p 自适应解码在 `ε ≥ Tε₀` 时的精确上确界。

D70 is accurate.

**D72, “定理 S8（`ε` 是几千）”**

Two of the four test levels exceed 20,000.

Replacement:

> 最明显的是定理 G13 的噪声非常小，以及定理 S8 使用的四个检验水平分别是 `2500`、`7500`、`22500` 和 `27500`。

### 2.5 The second table

The following replacements give the substantive content for the affected rows. They preserve the distinction between the printed clause, the interpretation and the surviving results.

**D81, P3**

See D463–486, D498 and `Prediction/ProductDecoder.lean:517–541,854–857,1106–1164`. The printed one-token statement appears in [Theorem B.3](https://arxiv.org/html/2501.19287v1).

Replacement:

> arXiv 2501.19287 第 1 版定理 B.3 检验的是替换一个示例、固定前文、子抽样以前发布一个词的保证。按印出的形式，不等式在第 3.2 节的两组参数下不成立，其中一组使用实验的阶 `14` 和半径 `1.134`。审查没有找到对报告的总预算的违反。正因子的对数振幅给出成立的上界。

**D82, H17**

The source label currently says “定理 2 的证明里的一步”. It needs to identify the actual published conclusion being tested.

[Theorem 2](https://arxiv.org/html/2412.04697v3) states privacy of the generated answer.

Replacement:

> arXiv 2412.04697 第 3 版定理 2 印出整段回答的保证。采用公开代码的 Gumbel 尺度 `1/ε`、`m = k = 50`、`V ≥ 52` 和第 3.3 节的停止规则时，逐词预算 `(2, 10⁻⁵)`、五个词、总目标 `(10, 10⁻⁴)` 给出按印出的形式不成立的例子。Lean 证明五次乘积的不等式。整段回答的解释来自审查报告。尺度 `2/ε` 和相应校准的空输出得分在第 3.3 节的条件下给出成立的单词保证。

**D83, S6**

The linear guarantee requires a fixed count equal to \(\lambda T\) and valid conditional bounds.

Replacement:

> arXiv 2401.16251 第 3 版公式 (8) 的服务器保证，在独立选择客户端、服务器看见参加标记和固定尺度高斯更新的读法下，按印出的形式，在 `λ = 1/100`、`T = τ = q = σ = L = 1`、`δ = 10⁻⁵` 时不成立。每段历史下的本地保证成立时，对数公式给出上界。独立日程的参加次数固定为整数 `m = λT` 时，线性公式也成立。

**D84, S9**

Correct. D815–820 distinguishes replacement, zeroing, deletion with a fixed roster and the separate ULDP-AVG assumptions. The surviving guarantee is explicitly attributed to a paper argument.

**D85, G13**

Correct for the stated v4 interpretation. D1036 and D1055 onward distinguish the small-noise witness from the later restricted propositions.

**D86, G14**

The source cell omits the versions. The phrase “一个系数的读法” does not identify the operation that produces the second counterexample.

Replacement:

> arXiv 1805.10559 第 1 版和 NeurIPS 2018 版定理 1 的隐私不等式，在第 6 节列出的两组参数下，按印出的形式不成立。`ε < 1` 的例子把 `p = 0.99` 直接代入有符号的 `b_p`。附录的证明使用 `p ≤ 1/2`。`p = 1/2` 并且 `ε ≤ 1` 的情形仍然公开。噪声的均方误差公式和准确率的测量不受这些例子影响。

**D87, Y1**

The row incorrectly combines the readings of Theorems 1 and 3. Its surviving statement also omits positive coverage and the type of estimator.

Replacement:

> arXiv 2505.18407 第 1、2 版定理 3 的三个反例分别采用第 7.2 节列出的三种读法，替换一个标签并发布一个抽样的回答。定理 1 的近似 DP 反例增加一个观察，发布一个抽样的臂，并用原数据集计算隐私参数。各自的不等式按印出的形式在相应参数下不成立。定理 3 在全部提示处的特征距离不超过 1、全部标签都采用球内最大似然估计，并且 `η`、覆盖度和发布处的参考概率为正时，印出的常数成立。

**D88, N2**

The source attribution omits v1's different theorem number. The common-scale claim needs the calibration.

Replacement:

> arXiv 2509.12958 第 1 版定理 1、第 2 版和正式发表版本的命题 1，在相同前文的两个非停用词之间、发布一个加噪向量、`δ = 10⁻⁶` 的读法下，按印出的形式，在预算 2 和 4 的正维数例子以及预算 5 和 4 的 4096 维例子中均不成立。两个端点的预算读法都包含在内。论文关于裁剪距离、分数和预算范围的引理在各自条件下仍然成立。对全部词使用第 8 节给出的共同校准噪声，保证成立。

**D89, N3, “`δ ≤ 0.18` 时印出的陈述是对的（数值）”**

The library proves a stronger result. It requires the printed strict range. This is an evidence-classification error as well as a missing condition.

`Noise/GaussianNecessaryScale.lean:634–637`.

Replacement:

> arXiv 1805.06530 第 1、2 版定理 4 的不等式，按印出的形式，在 `Δ = 1`、`ε = 1`、`δ = 2/5`、`σ = 2/3` 时不成立。定理 1、精确判据和算法 1 不依赖这条下界。设正的敏感度被达到，`ε > 0`、`0 < δ < 1/2 − e^(−3ε)/√(4πε)`。`δ ≤ 0.18295` 时印出的下界成立，这一条有 Lean 证明。

### 2.6 The five nonfailure entries

**D95, “请不要把它们读成反例” and D101, “来自我们自己的研究笔记”**

The list contains five editorial entries. Its count is legitimate.

The absolute statement about S8 is incomplete. The single-crossing conjecture originated in the research note. The same example also contradicts a published calibrated-noise conjecture after rescaling.

D722 already acknowledges this. The independent scratch proof is documented in `reviews/codex_scan8_lean_audit_b7.md:1078–1180`.

Replacement for D95:

> 下面五项说明已有保证仍然成立的范围，以及研究笔记中的猜想和已发表猜想之间的区别。

Replacement for D101:

> 定理 L17、H16 和 S8 直接检验的公式或猜想来自我们的研究笔记。S8 的例子经过重新缩放，还在 `K = T = 2`、`p = q = 1/2`、`ε = 22500`、`δ = 9/32` 时违反 arXiv 2407.07737 第 1 版猜想 1 的噪声不等式。这一步由外部审查在单独的 Lean 草稿中验证。该猜想已有其他反例。

D97 is correct. H18 extends a document-level mechanism.

D98 requires the one-label qualification given above.

D99 correctly preserves the textbook guarantee. The customary full domain is \(0<\varepsilon<1\).

D100 correctly distinguishes the published local theorem from the global question answered by R1.

### 2.7 Earlier open questions

The relevant original questions are at E686, E688 and E689. The earlier S1 and S2 statements are at E492–497 and E525 onward.

**D107, H15**

The answer is justified within \(V\ge2,\ 0<b\le m<a\). This covers the missing regime of the previous min-p result. It leaves ordinary untruncated softmax outside that regime.

An exact formulation is:

> 定理 H15 回答了 `V ≥ 2`、`0 < b ≤ m < a` 时 min-p 在 `0 ≤ ε < boxEps` 处的隐私曲线问题。

**D108, H13**

This is a partial answer. The earlier question includes fixed vocabulary sizes. H13 does not calculate every fixed-vocabulary value below the plateau.

Replacement:

> 定理 H13 部分回答了 top-`k` 在 `V/2 < k ≤ V` 时的曲线问题。它给出每个 `ε ≥ 0` 的上界、平台的达到条件，以及 `a ≥ 2b` 时固定 `k/V` 的精确上确界。一般的固定词表在平台以下的精确值仍然公开。

**D109, H14**

The large-\(\varepsilon\) qualification is correct. The decoder classes also need identification.

Replacement:

> 定理 H14 部分回答了多个词的合成问题。它给出 nucleus 和 min-p 在第 2.3 节的参数条件下、`ε ≥ Tε₀` 时的精确上确界。较小 `ε` 处的一般精确曲线仍然公开。

**D110, S5, S7 and S8**

The earlier question explicitly includes multiple hospitals. It also asks how the crossing point changes.

S5 treats one hospital. S7 and S8 provide existence results. S8 alone establishes multiple crossings. S7 establishes reversal at total variation.

Replacement:

> 定理 S5 回答了一家医院在多步抽样时的病人级精确上确界问题。多家医院的情形和定理 S2 中全部严格比较的多步推广仍然公开。定理 S7 给出一步和一百步之间总变差顺序反过来的例子。定理 S8 给出两步时至少交叉三次的例子。一般参数下交叉点随步数怎样变化仍然公开。

**D111, G10**

Correct. The statement explicitly limits the answer to sensitivity two and dimensions one through three. It does not claim a complete classification in higher dimensions.

## 3. Section 1

### 3.1 Common setup

**D119, “这一组使用同一个模型”**

L15 allows an arbitrary neighbor relation and measurable Markov kernels. The independent uniform secret model is a specialization. L16 and L17 require the secret model.

`Auditing/PowerCeiling.lean:92–125,358–363`, `Auditing/OneRun.lean:47–60`.

Replacement:

> 定理 L16 和 L17 使用独立均匀的秘密，邻近关系是替换一个秘密。定理 L15 允许一般的邻近关系和可测的概率机制，并且包含这个秘密模型。

**D125, “然后取最小的”**

The infimum need not be attained.

For a single binary guess with zero slack and \(S=(0,\infty)\), the bound tends to \(1/2\) as \(\varepsilon\) decreases to zero. Every permitted positive \(\varepsilon\) gives a strictly larger bound.

`Auditing/ProfileInfimum.lean:299–302`. See audit b5, lines 646–683.

Replacement:

> 一个简单的办法是对每个 `ε` 计算单个预算 `(ε, δ(ε))` 的上界，然后对这些上界取下确界。这个办法是精确的吗？

### 3.2 L15

**Declarations checked.** `Audit.power_le_oneRun`, `Audit.power_le`, `Audit.ratio_ge_of_power`, `Audit.power_le_of_profile`, `secret_power_le`, `oneRun_factor_sharp`, `Audit.nineteen_mul_le_profile`, `gdpOne_power_four`, `gdpOne_power_37`, `gaussBit_not_dp`.

All exist.

`Auditing/PowerCeiling.lean:220–286,358–363,615–650,732–737`.

D131–141 correctly describes the nonadaptive protocol and the universal null hypothesis.

D143 correctly restricts the infimum to positive denominators. Its empty-set convention is correct.

D144 correctly describes the uniform supremum. D152 correctly includes \(0<\delta_0\le1\).

**D142, “那么 `(δ_M(ε₀)/δ₀)^R ≥ β/α`”**

Lean uses extended nonnegative arithmetic. With ordinary real-number division, the displayed expression requires \(\alpha>0\).

Replacement:

> 如果 `0 < α < β` 并且功效至少是 `β`，那么 `(δ_M(ε₀)/δ₀)^R ≥ β/α`。`α = 0` 时，第 1 条直接给出功效为 0。

**D146, “把一次运行的界写成‘很多个均匀的秘密’的形式”**

The cited specialization uses measurable rejection events and any valid nonnegative privacy budget. Its hypothesis explicitly requires probability laws.

Replacement:

> `secret_power_le` 对有限个独立均匀的秘密、替换一个秘密的邻近关系和每个秘密向量对应的可测拒绝事件，证明一次运行的上界 `α · max(1, δ/δ₀)`。这里 `δ ≥ 0` 是机制满足的一个预算。

**D155–158, “由 `δ_M(ε₀)` 的数值算出的上限”**

The numerical column substitutes the Gaussian profile. An arbitrary 1-GDP mechanism can have a strictly smaller minimum profile.

The rounded value 0.2356 is also slightly below the computed bound. The column needs to identify approximations.

Replacement for the column heading:

> 代入 1-GDP 的高斯隐私曲线得到的上界近似值（只有数值）

Replacement for the numerical entries:

> `≈ 0.2356`

> `≈ 0.7367`

D160 is correct. The Gaussian example fails the stated guarantee at \(4.3\). Monotonicity also establishes failure at \(3.7\).

**D173, “这个范围和 `R` 次运行时的最优性只在审查报告里”**

The report's construction uses independent ideal Gaussian canaries. Its repeated-run sharpness argument requires fresh independent audit inputs.

`reviews/codex_scan8_audit_check.md:201–269`.

Replacement:

> 第 4 条的 Lean 证明只覆盖一次运行和 `0 < α ≤ δ₀ ≤ d ≤ 1`。审查报告另外使用独立的理想高斯金丝雀证明渐近最优性。它对 `R` 次运行的构造每次使用新的独立审计输入。这个构造没有在 Lean 文件里证明，也没有给出重复使用同一组秘密时的最优性。

### 3.3 L16

**Declarations checked.** `CurveDP`, `SecretFDP`, `audit_fdp_isGreatest`, `audit_fdp_tail_isGreatest`, `audit_curve_isGreatest`, `audit_curve_tail_isGreatest`, `SymTradeoff.theorem9Region_eq`, `pair_program_isGreatest`, `half_isGreatest`.

All exist.

`Auditing/TradeoffAuditExact.lean:132–151,390–394,472–489,773–807,839–842,867–889,1051,1139–1165`, and `Auditing/ProfileInfimum.lean:642`.

**D178, “审计者最多猜 `r` 个”**

Lean requires a measurable guess vector. The guess cap holds almost surely for each secret vector. The printed paper imposes its cap on every possible output.

Audit b5, lines 352–398, distinguishes these formulations.

Replacement:

> 对每个秘密向量，机制给出一个概率分布。审计者的猜测向量是输出的可测函数，并且在每个秘密向量对应的分布下，猜测个数几乎必然不超过 `r`，其中 `1 ≤ r ≤ m`。论文要求每个可能的输出都满足这个限制。把例外的零概率输出改成全部放弃猜测，不改变审计概率。

**D180–184, “记 `a_j = P[W = j]`” and “这些不等式是必要的”**

The printed inequalities are correctly reproduced. The Lean membership lemma directly covers exactly \(r\) guesses. For the at-most-\(r\) optimization theorem, the proof pads guesses and obtains a dominating feasible distribution.

`TradeoffAuditExact.lean:390–394,472–489`.

The distinction matters when describing what `a_j` represents in the formal proof.

Replacement:

> 论文定理 9 把 `a_j` 定义为猜对 `j` 个秘密的概率，并给出下面的必要不等式。Lean 直接证明恰好猜 `r` 个时的分布满足这些约束。对于最多猜 `r` 个的审计者，Lean 把猜测补足到 `r` 个，得到一个满足约束、并且每个不减分数的期望都不小于原值的分布。

D186–193 correctly states convexity, continuity, symmetry, the tail objective and the expectation objective. The trade-off conditions are on \([0,1]\). The positive-part constraint has the right coefficients and direction.

**D197, “然后按这个比值给每个猜测向量概率”**

The construction needs uniform selection of the guessed positions. The likelihood ratio also needs the explicit number of patterns. The proof uses an optimizer of a secondary objective. It does not require an unproved termination argument for repeated pooling.

`TradeoffAuditExact.lean:256–262,311–335,514–549,773–807`. See audit b5, lines 485–550.

Replacement:

> 固定猜测的 `r` 个位置以后，恰好猜对 `j` 个的猜测向量有 `w_j = C(r,j)(K − 1)^(r−j)` 个。记 `b_j = a_j/w_j`。如果相邻的比值下降，可以把一部分质量从 `j` 移到 `j + 1`，使两个比值相等，并且保持全部约束和不减分数的期望上界。证明在达到最优值的分布中再选取 `E[W]` 最大的一个，从而得到不减的比值。构造机制时，均匀选择 `r` 个位置。给定这些位置以后，每个恰好猜对 `j` 个的向量的条件概率是 `b_j`。

D201 and D202 are correct.

**D212, “分数必须不减” and “证据只有数值”**

Both expressions are too strong.

Monotonicity is a sufficient condition for the blanket exactness result. The report contains an exact mathematical example of failure for a nonmonotone score.

Under perfect privacy and \(m=r=K=2\), the vector
\[
(a_0,a_1,a_2)=(1/3,2/3,0)
\]
satisfies every subset inequality. Actual outputs are independent of the secrets. Conditional on making \(g\) guesses, the probability of exactly one correct guess is \(0,1/2,1/2\) for \(g=0,1,2\), respectively.

The gap is at least \(1/6\).

`reviews/codex_scan8_lean_audit_b5.md:561–600`.

Replacement:

> 不减是这里保证精确性的充分条件。一般分数可以出现差距。审查报告给出一个纸上的证明，在完全隐私、`m = r = K = 2`、分数为“恰好猜对一个”时，向量 `(1/3, 2/3, 0)` 满足全部子集不等式，给出的期望是 `2/3`，每个实际审计者的期望最多是 `1/2`。报告还记录了 `r = 2` 和 `r = 3` 的一些数值例子。库里的 Lean 文件没有证明这个一般限制。

D213 and D214 correctly identify the relaxation and the limited numerical comparison with Algorithm 3.

### 3.4 L17

**Declarations checked.** `auditBound`, `profileBound`, `profile_audit_upper`, `profileBound_not_exact`, `claimedLimit_fails`, `profile_limit_of_pos`, `gauss_profileBound_two`, `gdp_two_power_le`, `rrAuditProfile`, `audit_curve_tail_isGreatest`.

All exist.

`Auditing/OneRun.lean:47–60,1083–1088`, `Auditing/ProfileInfimum.lean:295–322,371,425,464–470,642–689,741–745,775–778,972–977`.

**D218 and D224, “现在机制对集合 `S` 里的每个 `ε` 满足预算”**

The exact single-budget interpretation requires nonnegative parameters. The upper-bound theorem itself accepts a larger domain. D224 correctly includes nonemptiness but the setup does not identify the domain for exact single-budget optima.

Replacement:

> 设 `K ≥ 2`、`1 ≤ v ≤ r ≤ m`。每个秘密向量对应一个概率分布，猜测向量可测，并且猜测个数在每个输入下几乎必然不超过 `r`。取非空集合 `S ⊆ [0,∞)`，设 `δ(ε) ≥ 0`，机制对每个 `ε ∈ S` 都满足该预算。`profileBound` 是这些单个预算的精确最大值在 `S` 上的下确界。仅用于证明上界时，`profile_audit_upper` 还允许满足相应隐私条件的实数 `ε`。

**D225 and D239, the finite and Gaussian examples**

Both examples use \(S=[0,\infty)\). That choice is essential. A restricted set can produce a different bound.

Replacement for the opening of D225:

> 取 `S = [0,∞)`、`K = 2`、`m = r = 2`、`v = 1` 和 `δ(ε) = max{0, 3 − e^ε}/8`，精确最大值是 `29/32`，下确界的界是 `15/16`，相差 `1/32`。

Replacement for D239:

> 取 `S = [0,∞)` 和 `μ = 1` 的高斯隐私曲线，设 `m = r = v = 2`，考察两个秘密位都猜对的概率。

D227–228 agrees with `profile_limit_of_pos`. The critical interval has the correct open right endpoint.

**D232, “一般的 `r/m → ρ > 0` 时”**

The general statement requires \(v/r\to c\). The preceding paragraph uses \(v/m\to c\), which applies when \(r=m\).

Replacement:

> 我们的研究笔记曾经对二值秘密、`m → ∞`、`r/m → ρ ∈ (0,1]`、`v/r → c ∈ (1/2,1)` 的情形提出一个极限公式。一般的 `ρ` 下，公式的分母是 `ρ(c − E(1 − c))`。下面的随机应答例子取 `r = m`。

D234–235 correctly states the random-response counterexample. Its limiting value is \(1/2\), while the claimed expression gives 1.

D241–243 correctly reports the Gaussian bounds. In particular, the difference at \(\varepsilon=2\) is strictly greater than \(1/5\). The uniform difference above \(\log 3\) is at least \(1/80\).

**D253–255, “下面三条只在审查报告里”**

The report's asymptotic statements omit their hypotheses in D. The factor \(V\) also requires \(\rho\) for the general case. The threshold \(3m/4\) needs an integer convention.

`reviews/codex_scan8_audit_check.md:596–618,704–808` and audit b5, lines 1079–1128.

Replacement:

> 审查报告的推广取二值秘密、`m → ∞`、`r/m → ρ ∈ (0,1]`、`v/r → c ∈ (1/2,1)`，并且假设预算曲线在 `[0,∞)` 上连续、非负、不增。记 `V(ρ,c) = min{1, inf_{1 ≤ E < c/(1−c)} δ(ln E)/(ρ(c − E(1 − c)))}`，记 `P_m` 为精确最大值。以下结论只在审查报告里成立，库里的 Lean 文件没有证明。(a) `δ(ε*) = 0` 时，`P_m − V(ρ,c) · P[Bin(r,c) ≥ v] → 0`。(b) 取 `δ(ε) = max{0, 3 − e^ε}/8`、`r = m`，令 `m` 沿 4 的正整数倍趋于无穷，取 `v = 3m/4`。精确最大值趋于 `1/4`，下确界的界的下极限严格大于 `1/4`。(c) `μ > 0` 的高斯曲线在每个有限的临界点都满足 `δ(ε*) > 0`。

**D247, “最近的来源是”**

The referee report identifies the closest sources examined. It does not establish an unrestricted nearest-source claim.

Replacement:

> 在审查过的来源中，与第 3 条的反例最接近的是 arXiv 2410.22235，与第 4 条的极限最接近的是 arXiv 2503.07199。审查没有找到这两条精确的陈述。

## 4. Section 2

### 4.1 Shared definitions

**D277, “精确的参数是定理 H1 的公式”**

The exact box result assumes \(V\ge1\) and \(0\le b\le a\).

`Selection/BoxSoftmax.lean:193,222–225`.

Replacement:

> 设 `V ≥ 1`、`0 ≤ b ≤ a`。两个邻近的分数向量都在 `[0,a]^V` 里，每个坐标最多相差 `b`。普通 softmax 抽样的精确纯 DP 参数是 `boxEps(V,a,b)`。

**D278, “nucleus 保留概率最高的一段候选，使总概率至少是 `π`”**

Minimality is part of `IsNucleus`. The existing sentence permits retaining additional tokens after the target has been reached.

`Selection/Nucleus.lean:90–92`.

Replacement:

> nucleus 按概率从高到低排列候选，在处理平局以后，保留使累计概率达到 `π` 的最短前缀，其中 `0 < π ≤ 1`。min-p 保留分数不低于最高分减去 `m` 的候选，其中 `0 < p_min ≤ 1`、`m = ln(1/p_min)`。

### 4.2 H13

**Declarations checked.** `trunc_profile_le_topKDelta`, `isGreatest_topKPlateau`, `exists_eq_topKPlateau_tieOrder`, `isGreatest_topKDelta_of_integer`, `isLUB_topKValues`, `tendsto_topKProfile`, `isGreatest_topKPlateau_of_card`, `topKDelta_eq_nucleusDelta`.

All exist.

`Selection/TopKProfile.lean:75–90,121–124,520,748–795,864–883`.

D290–305 are accurate. The raw cutoff can be negative. The document uses the correct plateau formula at zero in that case. The integer condition, fixed-ratio quantifier and public tie-order qualification are correct.

**D311, “只有 `1 − λ > E/(1 + E)` 时……才是 nucleus 截断的隐私曲线”**

This is false at equality.

Take \(E=2,\ V=4,\ k=3\). Then \(\lambda=1/3\), \(\pi=2/3=E/(1+E)\) and \(D=E\). The nucleus expression equals 1 at every \(\varepsilon\ge0\).

For an even vocabulary and \(0<b\le a\), disjoint nuclei are possible at the boundary. They attain privacy loss 1.

`Selection/Nucleus.lean:364–383`, `Selection/NucleusProfile.lean:77–90,864–870`.

The H11 theorem proves a sufficient open regime for its uniform exactness formula. It does not prove the asserted necessity.

Replacement:

> 这里 `δ_nucleus` 表示 H11 使用的公式。两个公式之间的恒等式对每个 `λ < 1` 成立。设 `b > 0`、`a ≥ 2b`、`E/(1 + E) < π = 1 − λ < 1`。H11 证明这个 nucleus 公式是全部有限词表上的精确上确界。在边界 `π = E/(1 + E)`，公式等于 1，正的偶数词表在 `b ≤ a` 时可以用互不相交的保留集合达到 1。这个恒等式本身不说明两个机制等价。

**D313, “这个网格的计算只有数值……词表固定时，`Δ` 在平台以下可以只是上界”**

The grid calculation alone cannot establish a strict gap over all continuous scores.

The earlier audit has a separate paper proof. For this example the continuous maximum is \(9/17\). The envelope is \(8/15\). The difference is \(1/255\).

`reviews/codex_scan8_lean_audit_b2.md:195–225`.

Replacement:

> 在分数只取 `0,b,2b` 的网格上，数值枚举得到最大值 `9/17 ≈ 0.529412`。审查报告另外用纸上的论证证明，这组参数在全部连续分数上的最大值也是 `9/17`，严格小于 `Δ(0) = 8/15`。这个固定词表的严格差距没有在本文件里形式化。

D315 correctly acknowledges the inherited formula and earlier plateau. Its novelty wording is conservative.

### 4.3 H14

**Declarations checked.** `transcript_value_le`, `isGreatest_adaptiveValues`, `isLUB_adaptiveValues`, `isGreatest_adaptiveNucleus`, `isLUB_adaptiveNucleus`, `isLUB_adaptiveMinP`, `adaptiveMinP_lt`, `not_isGreatest_adaptiveMinP`, `exists_adaptiveNucleus_ge`, `exists_adaptiveMinP_gt`, `nucleus_floor_tokens`, `exists_adaptiveNucleus_nineteen_twentieths`, `exists_adaptiveNucleus_50257`, `approx_composes_sharp`.

All exist.

`Selection/AdaptiveTruncation.lean:232–236,321–325,374–409,492–528,600–637,657–699`, `Core/ApproxTight.lean:132`.

D321–326 correctly states the finite-alphabet composition theorem and the additional hypothesis for sharpness.

**D328, “每一步以概率 `Λ` 出现一个丢失的候选”**

This describes one lower-bound construction. It is not a property of every allowed adaptive decoder.

Replacement:

> 为了达到上界，可以在每一步独立重复同一对分布。设某个事件在第一个分布下的概率是 `Λ`，在第二个分布下的概率是 0。第一个输入下，`T` 步中至少一次出现这个事件的概率是 `1 − (1 − Λ)^T`。第二个输入下，这个概率是 0。

D332 and D333 correctly distinguish a finite vocabulary attaining the nucleus bound, a uniform supremum over vocabularies and strict nonattainment for min-p.

**D334, “增大 `ε` 没有帮助” and “min-p 有任意接近这个数的值”**

The theorem supplies a floor. It does not imply that the curve remains constant below \(T\varepsilon_0\).

`exists_adaptiveMinP_gt` states
\[
\forall y<L,\quad \exists x\in\text{adaptiveValues},\quad y<x.
\]
It does not state two-sided approximation to \(L\) at arbitrary real \(\varepsilon\).

Replacement:

> 对任意实数 `ε`，增大 `ε` 都不能把最坏情形的值降到 `L = 1 − (1 − Λ)^T` 以下。nucleus 在第 1 条的词表和盒子里有不小于 `L` 的值。min-p 对每个 `y < L` 都有一个严格大于 `y` 的值。`ε < Tε₀` 时，这两条下界没有确定精确的隐私曲线。

D336–340 correctly distinguishes the limiting floor from a positive-sensitivity guarantee. The 50,257-token theorem really does quantify over all admissible history-dependent tie choices.

D342 accurately qualifies the external composition theorem by nonnegative \(\varepsilon_0\) and two-sided guarantees.

D349's early-stopping statement is correctly conditional on adding the common stopping distribution.

**D350, “审查报告……给出 top-`k` 的同样的公式”**

The report restricts its nontrivial top-\(k\) application.

`reviews/codex_scan8_infer_check.md:2383–2401`.

Replacement:

> 审查报告对 `b > 0`、`a ≥ 2b`、`V/2 < k < V` 的 top-`k` 截断给出相同的合成公式，取 `Λ = λE²/D` 和 `ε₀ = max(0, 2 ln(E/D))`，并且使用报告写明的平局处理方式。`k ≤ V/2` 的完全失败情形取 `Λ = 1`。这些多词结论没有在本文件里证明。

### 4.4 H15

**Declarations checked.** `minPProfile`, `minP_profile_isLUB`, `minPFwd_le_max`, `minPRev_le_max`, `minP_profile_isGreatest_iff`, `truncValues_minP_lt`, `minPProfile_eq_minPDelta`, `minPProfile_antitone`, `continuous_minPProfile`.

All exist.

`Selection/MinPProfile.lean:76–113,192,212,256,279,312,707,809,844,891`.

D354–387 passes the audit.

The forward and reverse terms have the correct direction. The lost-mass expression is correct. The attainment criterion includes equality. The statement about at most three evaluations avoids asserting an unconditional interior stationary point.

The other parameter regimes are appropriately separated. The numerical table is accurate.

### 4.5 H16

**Declarations checked.** `releaseS_le`, `releaseS_universal_iff`, `releaseS_isLUB`, `releaseS_not_attained`, `releaseS_four_mul_fails`, `twoLevelS_lt`, `releaseU_box_iff`, `releaseU_attains`, `gumbelUniformEps_one`, `gumbelUniformEps_self`, `gumbelUniformEps_succ_lt`, `gumbelUniformEps_lt_boxEps`.

All exist.

`Selection/GumbelTopKRelease.lean:87–102,349–355,450–475,739–767,1177–1251`.

D393–403 accurately describes the two release rules and the universal sharpness theorem. D408–416 gives the correct formula, endpoint cases and strict comparison.

**D406, “这个猜想给出的参数不超过 `4b`”**

The general assertion comes from the research note. `twoLevelS_lt` proves the comparison for the particular 54-candidate instance.

Replacement:

> 研究笔记还从这个猜想推导出一个不超过 `4b` 的参数。对于 `V = 54`、`k = 3`、`b = ln 2`、`a = ln 144`，Lean 证明猜想的概率比表达式严格小于 16，同时存在一对邻近输入和一个候选，其实际概率比严格大于 16。

**D423, “`2kb` 的精确性需要 `V` 和 `a` 都可以任意大”**

This necessity claim is false.

Take \(k=1\) and fix \(V=2\). Rule S becomes ordinary softmax. By `BoxSoftmax.lean:92–96`,
\[
\operatorname{boxEps}(2,a,b)
=2b-\log\left(1+\frac{e^{2b}-1}{1+e^a}\right).
\]
It tends to \(2b\) as \(a\to\infty\). The vocabulary stays fixed.

The universal sharpness construction establishes sufficiency of its varying parameters. It does not establish necessity.

The blanket unknown-status claim also misses \(k=1\) and \(k=V\), which reduce to ordinary softmax.

Replacement:

> 规则 S 在一般的固定 `V`、固定 `a` 和 `1 < k < V` 下的精确参数仍然公开。`k = 1` 或者 `k = V` 时，发布的分布等于普通 softmax。文件证明 `2kb` 是对全部词表和盒子的最小统一上界，并且给出词表和盒子随构造变化的逼近例子。

**D424, “它是最坏情形的数学例子”**

The 54-candidate theorem proves existence of a violation. It does not establish that this witness maximizes the loss for those fixed parameters.

Replacement:

> 54 个候选的例子取 `b = ln 2`，每个分数都恰好改变 `b`。它证明这组参数下有一个概率比严格大于 16 的例子。文件没有证明这个例子达到固定参数下的最大值。

D425 correctly distinguishes the two release rules. The joint-release observation is identified as a consequence of the proof.

### 4.6 Section 2 closing claims

**D431, “补上了两个缺口”**

Replacement:

> 定理 H15 在 `V ≥ 2`、`0 < b ≤ m < a` 时给出 min-p 在 `boxEps` 以下的精确曲线。定理 H13 部分回答了 top-`k` 的问题，给出一般上界，在 `a ≥ 2b` 时证明平台的达到条件和固定保留比例的精确上确界。

**D432, “截断的 `δ` 随词数累积成”**

Replacement:

> 在定理 H14 写明的参数和词表条件下，nucleus 和 min-p 在 `ε ≥ Tε₀` 时的精确上确界是 `1 − (1 − Λ)^T`。对任意实数 `ε`，最坏情形的值都不低于这个数。

## 5. Section 3

### 5.1 Shared setup

**D449, “发布得分最大的词”**

The null outcome is part of the released distribution.

Replacement:

> 有限域投票保留票数最多的 `k` 个词，另外给空输出设置一个得分。机制给这些得分分别加入独立的 Gumbel 噪声，发布得分最大的词或者空输出。

**D450, “算法发布出现次数最多的 `k` 个关键词的集合”**

The randomized mechanism also releases a failure outcome.

Replacement:

> 每个文档给出一组关键词。机制检验前 `k` 个关键词的集合是否足够稳定。检验通过时发布这个无序集合，未通过时发布失败标记。

### 5.2 P3

**Declarations checked.** `mozo_printed_bound_fails`, `mozo_output_moments`, `mozo_not_productGuarantee`, `product_no_universal_constant`, `no_productGuarantee`, `fam_output_div`, `mozo_not_productGuarantee_order14`, `productDecoder_logOsc_bound`, `isLUB_productDecoder`, `productDecoder_logOsc_lt`, `productDecoder_repair`.

All exist.

`Prediction/ProductDecoder.lean:137–168,443–455,505–542,553–562,704,723–728,760,854–857,1106,1123,1164,1191–1196`.

**D462–463, “`λ` 取允许的最大值”**

The common vocabulary is finite and nonempty. The permitted coefficient set is essential. The uncapped problem may have no greatest coefficient.

Replacement:

> 在同一个有限非空词表上，公开分布 `p₀` 和每个私有分布 `p_i` 的各个概率都为正。设 `α > 1`、`β ≥ 0`。对每个示例，在允许集合 `Λ` 中取满足两个方向的阶 `α` Rényi 散度都不超过 `αβ` 的最大系数 `λ`，并令 `u_i` 正比于 `p₀^(1−λ) · p_i^λ`。这里假设最大系数存在。有上限的读法取 `Λ = [0,3/2]`，无上限的读法取 `Λ = [0,∞)`。

**D471, “两组示例的混合分布是 `(A, A, B, B)`”**

The distributions are not defined in the prose. The projection claim needs the permitted-coefficient condition.

Replacement:

> 取 `α = 2`、`e^(2β) = 3389/3360`、4 个示例和 100 个词。公开分布前两个词的概率都是 `1/30`，其余概率均分。分布 `A` 的前两个概率是 `1/20` 和 `1/30`，其余 98 个概率各为 `11/1176`。分布 `B` 交换前两个概率。两组分布是 `(A,A,B,B)` 和 `(A,B,B,B)`。对每个包含 1 的允许集合 `Λ`，最大可行系数都是 1。

The two rational moments printed later in D471 are exact. Both strict inequalities hold.

**D472, “对每个 `C`，有一个词表和一个任意小的 `β > 0`”**

The quantifiers include the coefficient set and the arbitrarily small radius. The direction of the family witness is specified.

Replacement:

> 对每个包含 1 的允许集合 `Λ`、每个实数 `C` 和每个 `η > 0`，存在整数 `t ≥ 4` 和 `0 < β < η`。取 `α = 2`、两个示例和 `t² + 2` 个词，从 `(A_t,B_t)` 的输出到 `(A_t,A_t)` 的输出的散度同时严格大于 `Cβα` 和 `ln(36/25)`。

**D473, “`λ ≤ 1.5`”**

The exact witness uses the closed interval \([0,1.5]\). An arbitrary coefficient domain with upper bound 1.5 need not contain its maximizing coefficient.

Replacement:

> 取 `α = 14`、`β = 0.081`、半径 `αβ = 1.134`、4 个示例、100 个词，并且取 `Λ = [0,1.5]`。定理 B.3 的不等式按印出的形式在这组参数下不成立。

D474–476 correctly separates the pure privacy upper bound, the unrestricted-factor supremum and the pointwise sufficient condition. In particular, D475 already includes the missing sharpness restrictions from the earlier audit.

**D484, “这是 Lean 的定理”**

Lean proves the mathematical violation at those parameters. The correspondence with the experimental table is an external source check.

Replacement:

> Lean 证明在 `α = 14`、`β = 0.081`、半径 `1.134` 和 `Λ = [0,1.5]` 时，子抽样以前的单词不等式有反例。外部审查确认这个阶和半径与论文表 5 的 SAMSum 第一行相同。

D485 explicitly identifies the substitution into Theorem A.4 and labels the evidence numerical. D486 correctly limits the conclusion about the reported total budget.

**D488, “最接近的来源是 Private PoEtry”**

The earlier audit explicitly qualified the scope of this search.

`reviews/codex_scan8_lean_audit_b1.md:462–480`.

Replacement:

> 在审查过的来源中，最接近的是 Private PoEtry（arXiv 2602.05012 第 1 版定理 3.1）。它裁剪对数概率并使用指数机制。对数振幅的界可以从有界范围机制的定义直接推导。审查没有在这些来源中找到定理 B.3 的这组反例或者不存在通用乘数的这一族例子。

**D494, “全部例子里它成立”**

The assertion about the listed examples is correct. The exceptional uncapped case remains an important missing condition from audit b1, line 5.

Replacement:

> Lean 的投影定义要求最大可行系数存在。这里的全部例子都满足这个条件。允许集合为 `[0,∞)`、`p_i = p₀` 并且半径非负时，每个非负系数都可行，因此最大可行系数不存在。

**D580, “并且对无穷阶是最小上界”**

Replacement:

> 替换因子的对数振幅控制归一化乘积的纯隐私损失和每个大于 1 的阶的 Rényi 散度。至少还有一个其他因子，并且允许其余因子取任意正值时，对数振幅是无穷阶散度的最小上界。

### 5.3 H17

**Declarations checked.** `ld_scale_one_not_private_one`, `ld_scale_one_not_private`, `ld_scale_one_not_private_five`, `ld_scale_one_five_steps`, `ld_repair_private`, `ld_repair_of_one_le`, `card_limitedDomain_sdiff_le_one`, `ld_scale_two_small_domain`, `ld_scale_two_not_private`, `ld_repair_general`, `exists_votes_example`, `ld_scale_two_example`, `integral_gumbel_win`, `ldLaw_eq_integral`.

All exist.

`Selection/LimitedDomainVote.lean:171–183,333,532–560,693–697,724–792,821,866–894,917,973`.

**D501, “一票移动时需要噪声尺度 `2/ε`”**

The theorem proves sufficiency for the specified calibration. It does not establish a minimum scale for the limited-domain mechanism.

Replacement:

> 定理 H17：有限域投票在一票移动时的反例和尺度 `2/ε` 的充分保证

D503 correctly identifies the public-code scale and distinguishes the printed whole-answer guarantee.

**D508, “第 `k+1` 名的票数” and “`d = d_*`”**

For \(k=V\), there is no next candidate. `nextCount` is zero. The code formula for \(d_*\) vanishes at that endpoint. The general repair uses a positive integer \(d\).

Replacement:

> 空输出的得分是 `h_(k+1) + off + s · ln(d/δ)`，其中 `s > 0`、`d` 是正整数，`off` 是偏移量。`k = V` 时约定 `h_(k+1) = 0`。公开代码在 `1 ≤ k < V` 时使用偏移量 1 和 `d = d_* = min(2,k,V − k)`。下面允许 `k = V` 的修复定理直接取 `d ≥ 1`。

D515 correctly uses strict upper restrictions on \(\delta'\). It correctly distinguishes the calibration \(\delta\) from the challenged \(\delta'\).

**D516, “记 `P` 和 `Q` 是第二个词在两个输入下的概率”**

The document does not identify the histograms until D527. The stopped-transcript implication also requires five permitted generation steps and an ordinary observable token distinct from termination and null outputs.

`LimitedDomainVote.lean:759–761,792–799`. See `reviews/codex_scan8_infer_check.md:680–728` and audit b1, lines 723–735.

Replacement:

> 取 `m = k = 50`、`V ≥ 52`、偏移量 1、`d = 2`，每个词的参数是 `(2,10⁻⁵)`。两个输入的票数分别是 `(25,25)` 和 `(26,24)`，其余词的票数都是 0。记 `P` 和 `Q` 为发布第二个普通词的概率。Lean 证明 `P⁵ − e¹⁰Q⁵ > 0.031`。审查报告选取总目标 `(10,10⁻⁴)`，按公开的合成规则生成五个词。每组使用一个文档，替换一个文档改变一票。每个前文都产生相同的票数，每一步使用新的独立噪声。第二个普通词可以与停止符号和空输出区分。五次都发布这个词的事件排除了提前停止，所以整段回答的不等式按印出的形式在这些参数和读法下不成立。从乘积概率到整段回答的论证来自审查报告。

D518–521 and D523 are correct. The general repair actually permits every positive \(\delta\). The prose's restriction to \(\delta<1\) is a valid specialization.

**D522, “`V ≥ 2`，`m = 2`，`k = 1`”**

The counterexample fixes \(d=d_*=1\). The preceding result allowed arbitrary \(d\ge1\). Carrying that quantifier into this sentence would be false.

Replacement:

> 取 `V ≥ 2`、`m = 2`、`k = 1`、尺度 `2/ε`、偏移量 1 和 `d = d_* = 1`。票数是 `(2,0)` 和 `(1,1)`，平局时第二个词在前。对每个 `ε > 0` 和 `0 < δ < 1 − e^(−ε/2)`，第一个词在第一个输入下的概率严格大于 `δ`，在第二个输入下的概率是 0。

**D525, “两个词的概率之比可以改变大约 `e^(2/s)` 倍”**

When both words stay in the retained set, their within-input odds change by the exact factor \(e^{2/s}\). A single token's cross-input privacy ratio also depends on normalization.

Replacement:

> 如果发生票数变化的两个词在两个输入下都被保留，一个计数增加 1、另一个减少 1，就会使这两个词在同一个输出分布里的概率之比改变 `e^(2/s)` 倍。取 `s = 1/ε` 时，这个因子是 `e^(2ε)`。单个词在两个输入之间的概率比还取决于归一化常数。

D527 reproduces the correct numerical values. D529 appropriately distinguishes the prior repair from the counterexamples. D533–539 correctly limits the source and experimental interpretations.

**D581, “有限域小于票数时，偏移量也要改”**

The counterexample establishes that offset 1 can fail. It does not establish necessity of offset 2 for every \(k<m\).

Replacement:

> 尺度 `2/ε` 配合相应校准的空输出得分可以给出成立的保证。`k < m` 时偏移量 1 有反例。取偏移量 2 和正整数 `d`，保证对全部 `k ≤ V` 成立。

### 5.4 H18

**Declarations checked.** `keywords_stable`, `isGreatest_unstable_gap`, `stable_threshold_iff`, `threshold_two_fails`, `kwPTR_dp`, `kwPTR_approxRenyi`, `kwPTR_two_leak`, `kwPTR_two_delta_ge`, `threshold_two_fails_explicit`.

All exist.

`Selection/KeywordStability.lean:292,430–460,479–485,611–615,642,716–719,749–766`.

D543–550 correctly distinguishes unordered sets, document replacement and the sharp unstable gap.

**D551, “设 `N ≥ 2r`”**

The cited theorem requires \(r\ge1\) and quantifies over natural-number thresholds \(T\).

Replacement:

> 设 `r ≥ 1`、`N ≥ 2r`，并且 `T` 是非负整数。检验 `d_k > T` 对全部数据集安全，当且仅当 `T ≥ 2r`。

D552 is correct.

**D554, “机制先给间隔加高斯噪声，再检验”**

This changes the mechanism. Lean first replaces the gap by its maximum with the threshold. It also subtracts the Gaussian quantile shift.

This distinction affects the release probability for every gap below the threshold.

Replacement:

> 设阈值 `u > 0`、噪声参数 `σ > 0`、`0 < δ₁ < 1`，取实数 `z` 满足 `Φ(−z) = δ₁`。机制抽取 `Z ∼ N(0,1)`，检验 `max(u,d_k) + uσZ − uσz > u`。检验通过时发布计数最高的 `k` 个关键词组成的无序集合，未通过时只发布失败标记。下面分别使用 `u = 2r` 和 `u = 2`。

**D556–557, noisy guarantees**

Both require \(r\ge1\). The approximation notion in the Rényi result is the conditional-event formulation at a fixed order.

Replacement for the opening of D556:

> 设 `r ≥ 1`，取阈值 `2r`，噪声标准差为 `2rσ`。对每个 `ε ≥ 0`，机制满足 `(ε,max{δ₁,δ_G(ε)})`-DP。对每个固定的 `α > 1`，机制还满足按条件事件定义的 `δ₁`-近似 `(α,α/(2σ²))`-RDP。

Replacement for the opening of D557:

> 设 `r ≥ 1`、`N ≥ 2r`。沿用阈值 2 和噪声标准差 `2σ` 时，存在一个事件，它在两个邻近输入下的概率分别是 `Φ((r − 1)/σ − z)` 和 0。

The nonstrict necessary lower bound and the strict comparison with \(\delta_1\) for \(r\ge2\) are correct.

D559's deterministic witness and three Gaussian probabilities are correct.

D561–563 correctly preserve the published document-level result under the quantile reading. D565 correctly accounts for retrieval replacements. D576 correctly excludes order 1.

## 6. Section 4

### 6.1 S5

**Declarations checked.** `sgdCurve`, `sgdAddCurve`, `hospitalRun_remove_le`, `hospitalRun_add_le`, `isLUB_removeValues`, `isLUB_addValues`, `isLUB_patientValues`, `isLUB_patientValues_fresh`, `isLUB_patientValues_count`, `isLUB_patientValues_two`, `isGreatest_patientValues_deterministic`, `revealCoin_onePatient`, `lt_of_mem_patientValues`, `noise_dependent_schedule_breaks`.

All exist.

`Sampling/TwoLevelMultiStep.lean:418–436,549–570,950–959,988–1064,1108–1134,1260–1263,1313`.

**D603 and D611, “每个梯度可以依赖前面的全部输出”**

The same measurable gradient rule is used on both neighboring datasets. At a fixed history, the common patients retain their gradients. Allowing arbitrary dataset-dependent changes in all common gradients would invalidate the proof.

Replacement for D603:

> 病人级的定理 S5 对一家医院给出精确上确界。它等于指定的普通 DP-SGD 曲线对参加次数的平均。

Replacement for the relevant part of D611:

> 每个病人的梯度由训练步数、前面的全部输出和这个病人的数据决定，并且对前面的输出可测，范数不超过 1。比较两个邻近数据集时，使用同一个梯度规则。在相同的历史下，共同病人的梯度保持相同。两个数据集相差一个目标病人，医院在两个数据集里都存在。

D613 correctly states conditional independence of the sampling coins and Gaussian noise.

**D615, “普通 DP-SGD……的曲线”**

The formal object is the scalar dominating Gaussian pair and its independent product. The exact curve of a particular DP-SGD implementation can be smaller.

Replacement:

> 记 `Q = N(0,σ²)`、`P = (1 − u)Q + uN(1,σ²)`。`d_n(ε)` 是 `P` 的 `n` 次独立乘积相对于 `Q` 的 `n` 次独立乘积的 hockey-stick 散度，Lean 里叫 `sgdCurve`。交换两个分布得到加入方向的 `sgdAddCurve`。`ε ≥ 0` 时加入方向的值不超过去掉方向的值。记 `N` 为参加的步数。

D619 correctly uses separate directional curves for all real \(\varepsilon\). This resolves the directional problem identified in audit b7, lines 101–153.

D620 correctly uses a supremum over hospital size, gradient rules and target patients for nonnegative \(\varepsilon\).

**D621, “值是”**

The three declarations are `IsLUB` statements. Individual hospitals need not attain those expressions.

Replacement:

> 设 `ε ≥ 0`，维数是正的有限数。如果每步独立地以概率 `h` 参加，两个方向合在一起的精确上确界是 `∑_n C(T,n)h^n(1−h)^(T−n)d_n(ε)`。如果参加次数几乎必然等于 `m`，上确界是 `d_m(ε)`。`T = 2` 时，上确界是 `P[参加一次] · d_1(ε) + P[参加两次] · d_2(ε)`。

**D622, “一个病人和一个固定的单位梯度就达到这个值”**

The deterministic-schedule theorem for the combined supremum assumes nonnegative \(\varepsilon\) and a nontrivial finite-dimensional space. The revealed-schedule theorem establishes directional equalities for all real \(\varepsilon\).

Replacement:

> 在正的有限维数里，日程确定、`ε ≥ 0` 时，一个病人和一个固定的单位梯度可以达到两个方向合在一起的上确界。随机日程公开时，同一个构造对每个实数 `ε` 都能分别达到两个方向的平均曲线。日程隐藏、`u > 0`、`ε > 0`，并且一次也不参加的概率严格介于 0 和 1 之间时，每家有限医院的值都严格小于两个方向合在一起的上确界。

D623 is correct.

**D625, “`n` 变大时，它们的和变大”**

The argument requires \(u>0\). At zero sampling rate, the sum remains zero.

Replacement:

> `u > 0` 时，让 `n` 个其他病人的梯度都等于同一个单位向量乘以 `n^(−3/4)`。医院参加时，抽到的这些梯度之和在该方向上的期望是 `un^(1/4)`，标准差是 `√(u(1−u))n^(−1/4)`。前者趋于无穷大，后者趋于 0。`u = 0` 时，两个方向在非负 `ε` 处的值直接等于 0。

**D627, numerical example**

The displayed finite-hospital values require fresh participation and corresponding gradient magnitudes. The existing wording does not specify the schedule distribution sufficiently.

Replacement:

> 下面的数字只有数值计算。取 `T = 2`，每一步独立地以概率 `h = 0.5` 参加，`u = 0.2`、`σ = 1`、`ε = 0.1`。目标病人的梯度是固定的单位向量，其他 `n` 个病人的梯度都等于该向量乘以 `n^(−3/4)`。去掉和加入方向的上确界分别约为 `0.04741` 和 `0.02758`。`n = 100` 和 `n = 10^6` 时，去掉方向的值分别约为 `0.04088` 和 `0.04740`。

**D636, “或者 `ε = 0`：这些情形不在文件里”**

The file includes \(\varepsilon=0\) in its upper bounds, supremum theorems and deterministic attainment theorem. The missing result is the complete attainment classification.

Replacement:

> 文件没有给出达到上确界的完整分类。对于隐藏的随机日程，它没有一般地判定恰好参加一次但参加时间随机的情形，也没有一般地判定 `ε = 0` 时的达到问题。`ε = 0` 已经包含在上界和精确上确界的定理里。审查报告另外给出更广的达到条件。

**D734, “S5 把定理 S2 推广到多步”**

Replacement:

> S5 把定理 S2 中一家医院的病人级精确上确界推广到多步。在参加日程满足独立性条件时，这个上确界是普通 DP-SGD 的相应曲线对参加次数的平均。定理没有覆盖多家医院，也没有推广定理 S2 的全部严格比较。

### 6.2 S6

**Declarations checked.** `renyiLE_local`, `serverView_event_gt`, `printedServerEps_fails`, `printedServerEps_fails_event`, `renyiLE_serverRun`, `hockeyStick_serverRun_le`, `renyiLE_scheduledServerRun`, `not_renyiLE_serverView_linear`.

All exist.

`Sampling/RandomRoundsBound.lean:425–436,454–481,550,587–593,649–697,759–817,835–861`.

The printed server expression appears in [arXiv 2401.16251v3, §5.1](https://arxiv.org/html/2401.16251v3).

D642 correctly identifies record addition or removal and the server observation.

**D644, “对阶取最小值”**

The formal definitions use infima. The real-order definition is specialized to \(q=1\).

Replacement:

> 第 5.1 节公式 (8) 和注 (2) 对服务器使用 `λT r_α`，再加上 `ln(1/δ)/(α − 1)`。这里把相应表达式对允许阶的下确界记为 `ε̂`。Lean 的 `printedServerEps` 使用全部整数阶 `α ≥ 2`。`printedServerEpsReal` 对 `q = 1` 的高斯查询使用全部实数阶 `α > 1`。

D648–650 are correct. The retained record is present in the example. The event direction, order 49, strict \(1/2\) comparison and \(1/3600\) lower bound agree with Lean.

**D651, “设被选的客户端的发布对每段历史都有 Rényi 上界 `r`”**

The conditional bound is necessary but does not describe the whole formal model. The absent-client branch and other observations must not expose the target record through an additional channel.

`RandomRoundsBound.lean:762–773,801–817`. Audit b7, lines 566–608.

Replacement:

> 设 `α > 1`、`0 ≤ λ ≤ 1`，每轮独立地以概率 `λ` 选择目标客户端。给定每段历史，未参加分支在两个数据集下使用相同的分布。其他观察的条件分布只依赖历史和本轮带参加标记的输出。各观察空间可数生成。假设客户端参加时的实际发布对每轮、每段历史都有指定方向的 Rényi 上界 `r`。那么服务器记录在这个方向的 Rényi 散度不超过 `T ln(1 − λ + λe^((α−1)r))/(α − 1)`。两个方向分别满足本地假设时，得到双向保证。取 `0 < δ < 1` 和非空的实数阶集合 `A ⊆ (1,∞)`，可以对换算以后的表达式在 `A` 上取下确界。

**D652, “如果日程不依赖数据，并且参加的次数总是恰好 `m`”**

The formal schedule is sampled independently of the release mechanism's random draws. Its conditional release laws must satisfy the same local guarantee.

Replacement:

> 设日程使用两个数据集共同的分布，独立于机制随后使用的随机数，并且参加次数几乎必然等于 `m`。给定日程，每次参加的实际发布在每段历史下都有指定方向的 Rényi 上界 `r`，其他观察满足第 4 条的条件。那么发布日程和全部服务器记录的 Rényi 上界是 `mr`。当 `λT` 是整数并且 `m = λT` 时，这个上界等于印出的线性公式。

**D654, “正确的计算需要 `E[e^{aN}]`”**

For adaptive releases, this is generally a moment upper bound. Equality with the actual moment is not guaranteed.

Replacement:

> 记 `a = (α − 1)r`，`N` 为参加次数。自适应合成把各步的条件矩上界相乘，再对参加日程取平均，得到矩上界 `E[e^(aN)]`。印出的线性表达式对应 `e^(aE[N])`。`r > 0` 并且 `N` 不是常数时，严格凸性给出 `E[e^(aN)] > e^(aE[N])`。实际发布的矩可以严格小于合成得到的上界。

The last two assertions of D654 correctly distinguish failure of the linear Rényi bound from failure of every converted approximate-DP guarantee.

**D663, “另一个有两条记录的例子”**

The published-failure row lacks the actual parameters and observation distributions for Algorithm 3.

`reviews/codex_scan8_multi_check.md:339–365`, audit b7, lines 443–482.

Replacement:

> 第 1、2、3 版算法 3 按实际批大小做除法时，取第 1 条的参数和学习率 `η = 1`。客户端有两个恒为 1 的梯度，邻近数据集去掉其中一条记录。参加时的更新分布分别是 `N(1,1/4)` 和 `N(1,1)`。事件“客户端参加并且 `|X − 1| ≤ 1/2`”违反印出的保证。这个例子由审查报告在纸上证明。

**D664, “参加的次数固定”**

Replacement:

> 第 1、2、3 版在独立日程、参加次数几乎必然等于整数 `λT`、每段历史下的实际本地发布满足相应保证的条件下，线性服务器上界成立。

**D665–666, Figure 5**

The numerical values are correct. The rows need the Gaussian endpoint interpretation and the candidate order sets. An integer-order result for one example does not establish a universal guarantee.

Audit b7, lines 614–643.

Replacement for D665:

> 取图 5 对应的 `T = 20`、`τ = 5`、`λ = 1/2`、`σ = 1`、`δ = 10⁻³`，再取 `q = L = 1`。在固定尺度的高斯查询例子里，对全部整数阶 `α ≥ 2` 取下确界，算得 `ε̂ ≈ 56.907755`，散度约为 `0.00052912 < 0.001`。这个数值例子没有违反该保证。

Replacement for D666:

> 使用上一行相同的高斯查询和参数，对全部实数阶 `α > 1` 取下确界，算得 `ε̂ ≈ 51.282609`，散度约为 `0.00289555 > 0.001`。按这个读法，印出的不等式在这组参数下不成立。这个结论只有数值证据。

D675 correctly explains that these calculations do not establish how Figure 5 was generated.

**D673, “Lean 覆盖全部整数阶和全部实数阶。包含 49 的有限的阶的列表也被覆盖”**

The real-order theorem is specialized to the Gaussian endpoint. Arbitrary finite lists containing 49 are a mathematical consequence of the order-49 witness.

Replacement:

> 对 `q = 1` 的固定尺度高斯反例，Lean 分别证明对全部整数阶 `α ≥ 2` 和全部实数阶 `α > 1` 取下确界时的违反。因为阶 49 已经给出小于 `1/2` 的值，同一个事件也适用于每个包含 49 的有限候选阶集合。后一条由阶 49 的不等式直接推出。

**D736, “平均的参加次数不能代替随机的参加次数”**

This generalization extends beyond the bound tested.

Replacement:

> S6 说明，在服务器看见参加标记的独立抽样模型里，直接用平均参加次数乘以本地 Rényi 上界，可能低估服务器记录的隐私损失。满足第 4.3 节的条件时，对数公式给出成立的上界。审查没有发现报告的实验使用该线性表达式的证据。

### 6.3 S7

**Declarations checked.** `hospitalProdRun`, `noiseRun`, `hospitalTV_one_lt`, `hospital_tv_reversal`, `le_hospitalTV`, `hospitalTV_le`, `flat_adaptive_hundred_lt`.

All exist.

`Sampling/TwoLevelReversal.lean:242–249,293,304,435,449–462`.

D683–701 passes the audit.

The statement restricts the example to identical unit gradients. It uses independent products. It compares the correct direction at \(\varepsilon=0\), where total variation is symmetric.

The hundred-step numbers are strict bounds. The text identifies them as bounds. It also correctly separates the external worst-case argument from the formal mixture calculation.

The adaptive-extension premise in D701 is explicitly stated.

### 6.4 S8

**Declarations checked.** `not_forall_atMostOneSignChange`, `hospitalStepsCurve_three_crossings`, `hospitalStepsDiff_values`.

All exist.

`Sampling/TwoLevelThreeCrossings.lean:334,479–488,519–542`.

**D705, “定理 S1 说：一步时，两条曲线在 `ε ≥ 0` 上恰好交叉一次”**

The earlier result has nondegeneracy hypotheses. For example, with \(u=0\), the curves coincide everywhere.

`Sampling/TwoLevelHospital.lean:1169–1173`. See E492 and audit b7, lines 1024–1031.

Replacement:

> 设置和定理 S7 相同，隐私曲线在每个 `ε ≥ 0` 处取两个方向中的较大值。定理 S1 证明，`K ≥ 2`、`0 < h < 1`、`0 < u ≤ 1`、`σ > 0` 时，一步的两条曲线在 `ε ≥ 0` 上恰好交叉一次。

**D729, “一步时的唯一交叉（定理 S1）仍然成立”**

Replacement:

> 一步时，`K ≥ 2`、`0 < h < 1`、`0 < u ≤ 1`、`σ > 0` 的唯一交叉定理仍然成立。

D707 correctly establishes at least three distinct positive crossings. All three intervals have the correct open endpoints.

D709–718 correctly reports approximate signed values with strict error below \(2\cdot10^{-14}\). The count-vector tail probabilities are correct.

D720's novelty language agrees with the referee report.

D722 correctly distinguishes the two conjectures. The calibrated-noise consequence is supported by the earlier independent scratch proof. The earlier library result is in `Literature/ElsUlsInterior.lean:210`.

D726–730 correctly limits the practical interpretation and the numerical search.

## 7. Numerical reproduction

### 7.1 Auditing

| Location | Quantity | Independent result | Verdict |
|---|---|---:|---|
| D152 | \(0.95/0.05\) | 19 | OK |
| D157 | Gaussian profile at 4 | 0.00004712241201 | OK |
| D157 | Corresponding power bound | 0.235612060040 | OK |
| D158 | Gaussian profile at 3.7 | 0.00014733836556 | OK |
| D158 | Corresponding power bound | 0.736691827782 | OK |
| D160 | Gaussian profile at 4.3 | 0.00001387992279 | OK |
| D202, D225 | Exact optimum | \(29/32=0.90625\) | OK |
| D225 | Infimum bound | \(15/16=0.9375\) | OK |
| D225 | Difference | \(1/32=0.03125\) | OK |
| D212 | Perfect-privacy relaxation and actual optimum | \(2/3,\ 1/2\) | OK |
| D243 | Gaussian infimum bound | 0.526407052248 | OK |
| D243 | Single-budget bound at 2 | 0.780494498648 | OK |

For D157–160, I used
\[
\delta_G(\varepsilon)=
\Phi(1/2-\varepsilon)-e^\varepsilon\Phi(-1/2-\varepsilon).
\]

For D243, I minimized
\[
p^2+\delta_G(\varepsilon)(1-p^2),
\qquad p=\frac{1}{1+e^{-\varepsilon}}.
\]

The numerical minimizer is approximately \(0.27597617\).

The feasible vector \((3,18,11)/32\) gives the stated \(29/32\) tail value. The two endpoint constraints at \(e^\varepsilon=1,3\) force \(a_0\ge3/32\). This independently confirms optimality.

### 7.2 Truncated decoding

| Location | Quantity | Independent result | Verdict |
|---|---|---:|---|
| D313 | Raw cutoff | 0.114316827680 | OK |
| D313 | Plateau | \(9/17=0.529411764706\) | OK |
| D313 | Envelope at zero | \(8/15=0.533333333333\) | OK |
| D313 | Exhaustive grid maximum | \(9/17\) | OK |
| D338 | \(1-(18/19)^{100}\) | 0.995513678271 | OK |
| D338 | \(1-(18/19)^{13}\) | 0.504839772323 | OK |
| D338 | \(1-(18/19)^{12}\) | 0.477330870785 | OK |
| D340 | 50,257-token witness lower expression | 0.995504795177 | OK |
| D380 | \(m=4,\ \delta(0)\) | 0.472117724636 | OK |
| D380 | \(m=4,\ \delta(1/2)\) | 0.342977628012 | OK |
| D380 | \(m=4,\ \delta(1)\) | 0.220109593187 | OK |
| D380 | \(m=4,\ L\) | 0.213013957838 | OK |
| D381 | \(m=1.5\), all four entries | 0.767303462381 | OK |
| D416 | Rule S probability ratio | 18.822878857565 | OK |
| D406 | Conjectured probability ratio | 15.822934462372 | OK |
| D416 | Rule U parameter | 1.385493188842 | OK |
| D416 | \(2\ln 2\) | 1.386294361120 | OK |

The H13 grid enumeration used exact rational weights proportional to \(4,6,9\).

The H16 calculation used the without-replacement probabilities, followed by the conditional release rule. Its exact comparison with 16 agrees with Lean.

### 7.3 Product decoder, voting and keyword selection

| Location | Quantity | Independent result | Verdict |
|---|---|---:|---|
| D471 | Forward second moment | \(6816748210087201/5916140126769601\) | OK |
| D471 | Reverse second moment | \(7725968788449801/6816748210087201\) | OK |
| D480 | Forward divergence | 0.141698325475 | OK |
| D480 | Reverse divergence | 0.125204668320 | OK |
| D480 | Printed bound | 0.034375674599 | OK |
| D493 | \(\beta\) | 0.004296959325 | OK |
| D473 | Order-14 radius | 1.134 | OK |
| D480 | Order-14 printed bound | 4.536 | OK |
| D480 | Order-14 forward divergence | 4.778113958593 | OK |
| D480 | Order-14 reverse divergence | 0.001129067299 | OK |
| D527 | Voting advantage at 1 | 0.175971768239 | OK |
| D527 | Voting advantage at 2 | 0.367098885583 | OK |
| D527 | Voting advantage at 5 | 0.493262358889 | OK |
| D516 | Five-token event advantage | 0.031208538681 | OK |
| D527 | Small-domain release probability | 0.00002718207940 | OK |
| D559 | Keyword leakage, \(r=2\) | 0.00008721761014 | OK |
| D559 | Keyword leakage, \(r=5\) | 0.225597489854 | OK |
| D559 | Keyword leakage, \(r=10\) | 0.999989146876 | OK |

The P3 second moments reproduce exactly. The two directions of the order-14 example differ substantially. D480 correctly attributes a violation to just one direction.

The keyword probabilities use \(z=\Phi^{-1}(1-10^{-6})\) and \(\Phi(r-1-z)\) for \(\sigma=1\).

### 7.4 Multistep sampling

| Location | Quantity | Independent result | Verdict |
|---|---|---:|---|
| D627 | Removal supremum | 0.047410883343 | OK |
| D627 | Addition supremum | 0.027576995973 | OK |
| D627 | Removal, 100 other patients | 0.040880144417 | OK |
| D627 | Removal, \(10^6\) other patients | 0.047396886515 | OK |
| D627 | Noise-dependent actual divergence | 0.3413447461 | OK |
| D627 | Independence-based expression | 0.1914624613 | OK |
| D648, D656 | Order-49 converted budget | 0.484852613854 | OK |
| D656 | Exact divergence at this level | 0.00242399614 | OK |
| D649 | Event advantage at \(1/2\) | 0.000772444575 | OK |
| D663 | Algorithm 3 event advantage at \(1/2\) | 0.000608440608 | OK |
| D665 | Figure 5 Gaussian endpoint, integer orders | 0.000529120187 | OK |
| D666 | Figure 5 Gaussian endpoint, real orders | 0.002895550573 | OK |
| D691 | One-step two-level TV | 0.009875806693 | OK |
| D691 | One-step flat TV | 0.019639017895 | OK |
| D691 | Participation at least once | 0.633967658727 | OK |
| D688 | Hundred-step two-level lower bound | 0.594425525260 | OK |
| D688 | Hundred-step flat upper bound | 0.290856354022 | OK |

For D648,
\[
\frac{49}{200}+\frac{\ln(100000)}{48}
=0.484852613854\ldots
\]

For D649,
\[
1/3600=0.0002777777778\ldots>27\cdot10^{-5}.
\]

For S8, the two-level count weights are \((1/2,0,1/2)\). The flat weights are \((1/4,1/2,1/4)\).

| D line | \(\varepsilon\) | Two-level tail | Flat tail | Difference |
|---|---:|---:|---:|---:|
| 713 | 2500 | \(3/4\) | \(15/16\) | \(-3/16\) |
| 714 | 7500 | \(3/4\) | \(11/16\) | \(1/16\) |
| 715 | 22500 | \(1/4\) | \(5/16\) | \(-1/16\) |
| 716 | 27500 | \(1/4\) | \(1/16\) | \(3/16\) |

The table in D correctly gives an error tolerance for the Gaussian-mixture differences. The rational numbers are exact differences of the discrete tail probabilities.

### 7.5 Additional overview numbers

| Item | Independent check | Verdict |
|---|---|---|
| S9 | The witness at \(\varepsilon=4\) gives approximately 0.49827081, exceeding \(1/4\). | OK |
| G13 | The two printed parameters are approximately 212.79491865 and 146.94872966. Both satisfy the stated integer upper bounds. | OK |
| G14 | The symmetric event advantage exceeds 0.967. The asymmetric example has printed \(\varepsilon\) approximately 0.500435 or 0.498801 under the two relevant formula choices. Both advantages exceed 0.75. | OK |
| Y1 | \(e^{1/2}=1.648721270700\ldots<2\). | OK |
| N1 | \(E^*=3.7868601931608085\ldots\). The required constant at \(\varepsilon=1\) is approximately 1.01001292256644. | OK |
| N2 | The positive-dimensional witness exceeds \(10^{-6}\). The 4096-dimensional tail bounds establish both strict \(4999/5000\) comparisons. | OK |
| R1 | The directed norm-release example gives approximately 1.82558399, exceeding the proposed bound 1.8. | OK |
| N3 | \(\varepsilon^*=0.216282108700\ldots\). The common threshold is 0.182974357515…. | OK |
| N3 | At \(\varepsilon=1\), the necessary-scale threshold is approximately 0.28620821. The printed endpoint is approximately 0.48595533. The example at \(\sigma=2/3\) has divergence approximately 0.32039191. | OK |

## 8. Novelty and earlier audit findings

### 8.1 Referee verdicts

I compared the status cells and the fourteen detailed prior-work paragraphs with these reports.

* `reviews/codex_scan8_infer_check.md:3–22`
* `reviews/codex_scan8_train_check.md:3–16`
* `reviews/codex_scan8_audit_check.md:3–21`
* `reviews/codex_scan8_multi_check.md:3–15`
* `reviews/codex_scan8_fresh_check.md:3–16`

| Result | Referee assessment | Document assessment |
|---|---|---|
| L15 | Universal ceiling partly known. Independent Gaussian sharpness not found. | Appropriate. The inaccessible related document is disclosed. |
| L16 | Partly known. Published necessity precedes the sufficiency result. | Appropriate. |
| L17 | Validity follows easily. Counterexample and corrected limit not found. | Appropriate after the search-scope correction at D247. |
| H13 | Complete envelope not found. Existing bounded-range formula and previous plateau are relevant. | Conservative. |
| H14 | Follows easily from known composition results. | Appropriate. |
| H15 | Exact profile not found. | Appropriate. |
| H16 | Rule S upper-bound precedent partly known. Universal sharpness and exact U formula not found. | Appropriate. |
| P3 | Counterexample and unbounded-factor family not found. Repair follows easily. | Appropriate after the search-scope correction at D488. |
| H17 | Public-code issue partly known. The \(k=m\) repair follows easily. Small-domain counterexample not found. | Appropriate. |
| H18 | Patient-level calibration follows easily. | Appropriate. |
| S5 | Exact supremum partly known. The arbitrary independent schedule is a substantive qualification. | Appropriate. |
| S6 | Counterexample not found. Logarithmic repair follows easily. | Appropriate. |
| S7 | Reversal example not found. | Appropriate. |
| S8 | Multiple-crossing construction not found. | Appropriate. The published conjecture distinction belongs in §0 as well. |

The remaining status cells make no unsupported priority claim.

The higher-dimensional G10 reduction follows readily from known tools. G11 has a partly known precedent. The general G12 threshold was not found in the referee search. Y1's repair follows readily from existing arguments. Y2's patient result also follows readily. The common-scale repair in N2 is known.

The distinction between “没有找到” and a priority claim at D103 is appropriate.

### 8.2 Earlier PROBLEM items that remain relevant

| Earlier audit | Remaining issue in this document | Locations |
|---|---|---|
| `codex_scan8_lean_audit_b1.md` | Uncapped projection existence, radius terminology, unrestricted sharpness, public-code interpretation, five-token event, repair quantifiers and the PTR mechanism. | D38–40, 81–82, 463–494, 501–525, 551–557, 580–581 |
| `codex_scan8_lean_audit_b2.md` | Nucleus regime, fixed-vocabulary exactness, sharpness of composition and the scope of the Gumbel result. | D15, 35, 108–109, 311–313, 328–334, 350, 423, 431–432 |
| `codex_scan8_lean_audit_b3.md` | S9 sharpness quantifiers and S10's directional separation. | D21, 45–47, 65 |
| `codex_scan8_lean_audit_b4.md` | Higher-dimensional comparison semantics, distributed-noise version coverage and the signed binomial coefficient. | D48, 51–52, 86 |
| `codex_scan8_lean_audit_b5.md` | Sharpness domain, measurable guess cap, score interpretation, nonmonotone evidence and asymptotic assumptions. | D31–33, 119–125, 155–173, 178–212, 218–255 |
| `codex_scan8_lean_audit_b6.md` | Positive coverage, estimator scope, uniform sharpness family, dataset-dependent budgets and optimizer recovery. | D25, 53–55, 87, 98 |
| `codex_scan8_lean_audit_b7.md` | S5 attainment, conditional moment bounds, fixed-count schedules, Figure 5 interpretation and the published S8 conjecture. | D41–44, 83, 101, 110, 611–636, 644–673, 705, 729, 734–736 |
| `codex_scan8_lean_audit_b8.md` | Gaussian positivity and sensitivity conditions, common-scale calibration, noise-formula versions and the printed necessary-scale range. | D56–59, 88–89 |

The detailed passages correctly preserve several important source limitations. D485–486 does not infer failure of P3's reported total budget. D534 does not claim that trained models produced the H17 histograms. D675–677 does not establish which accountant generated the S6 experiments. D700 and D730 keep worst-case gradient arguments outside the respective Lean files. D722 identifies the separate calibrated-noise consequence of S8.