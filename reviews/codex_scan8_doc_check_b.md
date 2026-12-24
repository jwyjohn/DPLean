# codex review (document check b: Sections 5 to 11), 24 December 2026

> Note for this repository: this is the original text of the review of the document `docs/曲线审计、解码、多步抽样、整数噪声与标签隐私.md`. The files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review, so the sentences that the review quotes are from a working version, and its line numbers differ from the line numbers in this repository. The corrected text was not reviewed again.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Finding |
|---|---|---|
| S9 | PROBLEM | The independence assumptions and the conditions for sensitivity \(C\) are incomplete. |
| S10 | PROBLEM | The one-step mechanism and the direction of the Rényi results need qualification. |
| S11 | PROBLEM | The attainment statement omits the construction of the extremal pair. The crossing statements are correct. |
| G10 | PROBLEM | One existence theorem is described as an exact-parameter theorem. The higher-dimensional open question is too broad. |
| G11 | PROBLEM | The status of the argument that the sum is not discrete Gaussian needs explicit identification. |
| G12 | PROBLEM | Two rounded sufficient thresholds are presented as exact thresholds. The necessity question conflicts with earlier results. |
| G13 | PROBLEM | The rounding rule, the coefficient convention and the rescaled counterexample need corrections. |
| G14 | PROBLEM | The ordered shift and the indexing of the probability ratios are underspecified. Additional published counterexamples lack parameters. |
| Y1 | PROBLEM | Several hypotheses are missing. The v2 reverse-budget statement is mathematically incorrect. |
| Y2 | PROBLEM | The attainment mechanisms and the earlier randomized-response theorem are described too broadly. |
| Y3 | PROBLEM | The measurable recovery assumptions are incomplete. Several sentences extend exactness beyond the theorem. |
| N1 | PROBLEM | The parameter domains, attainment conditions and distinction between sufficient and exact calibration are incomplete. |
| N2 | PROBLEM | The score threshold, budget interpretation, filtering assumptions and common-scale calibration need corrections. |
| R1 | PROBLEM | The explicit counterexample needs collinear inputs. Several claimed limitations conflict with the referee report. |
| N3, consistency only | PROBLEM | Sections 0 and 9 omit boundary conditions and misstate the evidence for the small-\(\delta\) result. |
| Published-paper scope | PROBLEM | Some version-specific statements and secondary counterexamples need qualifications. I found no assertion that the experiments themselves were disproved. |
| Novelty wording | PROBLEM | Several prior-art entries need narrower claims. I found no occurrence of “first” or “首次” in the document. |
| Worked numerical examples | PROBLEM | The G12 thresholds need correction. The other displayed numerical approximations in scope reproduce. |
| Section 9 | PROBLEM | Six entries need corrections to scope, attribution or novelty. |
| Section 10 | PROBLEM | Several questions are partially answered already. Two questions have answers in the cited referee reports. |
| Section 11, file table | OK | All 28 paths exist. All 191 listed theorem entries exist in their stated files. All file lengths match. |
| Section 11, checks | PROBLEM | Both reported totals are stale. One statement about the timing of the axiom checks needs qualification. |
| Section 11, models | PROBLEM | Four general descriptions incorrectly combine different mathematical models. |
| Section 11, attribution | PROBLEM | The account of the N3 discovery and the claim that all audit findings concerned prose are inaccurate. |

## 1. Scope and verification

All document line numbers below refer to `docs/曲线审计、解码、多步抽样、整数噪声与标签隐私.md`.

I checked the declarations against the current Lean sources. I compared the document with the five referee reports, the eight earlier Lean audits and the completed separate N3 audit.

I ran the following permitted single-file check.

```text
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false scripts/AllAxioms.lean
```

It completed successfully.

```text
checked 14277 theorems in DPLean; uses of other axioms: 0 []
```

I also checked `DPLean.Audit.nineteen_mul_le_profile` separately through a scratch file importing the full library. It uses only `propext`, `Classical.choice` and `Quot.sound`.

I did not run `lake build`. I used the existing build logs for the build totals. I made no project changes outside `scratch/night8/codex_doc_b/`.

The paper comparisons below use the supplied referee reports and their documented version coverage. I did not perform another independent literature search.

## 2. Section 5

### S9. `DPLean/Sampling/SiloUserNaive.lean`

The sensitivity bounds, the positive-step attainment results, the printed epsilon calculation and the concrete Gaussian counterexample agree with Lean.

The three adjacency relations are correctly distinguished at lines 775 to 777. The restriction concerning an empty silo at line 793 is also correct.

**PROBLEM. Lines 761 and 781, “有 `|S|` 家机构” and “至少有一家机构”.**

The paper assumes at least two silos. The Lean upper bounds allow one. The paper also assumes completed linkage, shared identifiers, public counts, compliant participants and no collusion.

Sources: `SiloUserNaive.lean:108–129`. Earlier audit `codex_scan8_lean_audit_b3.md:249–261`.

Replacement:

> 论文假设至少有两家机构，记录已经完成关联，各家机构使用共同的用户标识符，用户数和机构数已知，参加者遵守协议并且没有串通。Lean 的上界允许只有一家机构。服务器观察各家机构的更新之和，外部观察者只看见最后的模型。

**PROBLEM. Lines 783 to 784, “一个有两个用户的线性的例子达到” and “本地的随机性在两个数据集里有相同的分布”.**

The common distribution is insufficient on its own. The local randomness is independent of the Gaussian noise. Both executions use a common initial model and common learning-rate parameters. The sharp sensitivity construction fixes the local learning rate and requires positive local step count.

Sources: `SiloUserNaive.lean:181–219,348–355,780–795,825–852`.

Replacement:

> 一家机构的裁剪后的更新最多改变 `2C`，各家机构的和最多改变 `2C|S|`。取两个用户、一维线性损失、本地学习率 `2C` 和本地步数 `Q ≥ 1`，三种邻近关系下都可以达到这两个值。

> 固定共同的初始模型和全局学习率。本地随机变量在两个数据集上具有相同的分布，并且独立于各家机构、各轮使用的独立高斯噪声。对每个满足这些条件的可测训练规则、每个有限维实内积空间和任意两个数据集，`T` 轮的更新之和组成的序列以及最后的模型都满足 `(2√T/σ)`-GDP。

**PROBLEM. Line 787, “得到的 `ε` 给出一个成立的不等式”.**

`sun_repair` directly concerns the transcript. The final-model guarantee follows by post-processing. The distinction matters when identifying the formal declaration.

Source: `SiloUserNaive.lean:1005–1031`.

Replacement:

> 在第 2 条的条件下，对每个 `α > 1` 和 `δ > 0`，把印出的公式里的 `σ` 换成 `σ/2`，得到的 `ε` 为全部更新之和组成的序列给出成立的不等式（`sun_repair`）。最后的模型通过后处理得到同一个保证。公式的第一项是 `2Tα/σ²`（`sun_repaired_eps`）。

**PROBLEM. Line 814, “对第 1 版、第 2 版和 2024 年正式发表的版本给出相同的结论”.**

The finding agrees with the earlier report. The description obscures which versions the subsequent audit independently inspected. The v2 HTML numbering also matters.

Sources: `SiloUserNaive.lean:79–90`. Earlier audit `b3.md:249–261`.

Replacement:

> 复查报告对第 1 版、第 2 版和 PVLDB 2024 版的替换、置零例子给出相同的结论：按印出的形式，隐私不等式在这些参数下不成立。第 1 版使用算法 3，第 2 版和第 3 版使用算法 1。后两版的 HTML 文本把隐私定理编号为定理 3，排版文本编号为定理 1。后来的审查直接核对了第 2 版和第 3 版的 HTML 文本，第 1 版和正式发表版本的数学结论沿用复查报告。

**PROBLEM. Line 934, “使每个用户的权重的和不超过 1”.**

Nonnegative weights are essential. The other contributions and the normalization must remain unchanged. Line 820 gives these conditions more accurately.

Sources: `DPLean/Literature/PrivacyUnits.lean:610–625`, `SiloUserNaive.lean:133–143`.

Replacement:

> 裁剪整家机构的更新时，用户级的敏感度上界是 `2C`。分别裁剪每个用户的贡献时，若权重非负、每个用户在各家机构的权重之和不超过 1、名单和归一化固定，并且邻近的数据集只去掉这个用户的裁剪后的贡献，其他贡献保持不变，那么敏感度上界是 `C`。

The discussion of ULDP-AVG, the group-privacy baseline and the experiments at lines 820 to 822 otherwise agrees with the referee report.

### S10. `DPLean/Sampling/RecordCountLimit.lean`

The inequalities in lines 851 to 856 are correct. In particular, the two convergence bounds have different constants. The optimized conversion theorem quantifies over every admissible order and every valid Rényi bound. The monotonicity result in Lean is non-strict.

**PROBLEM. Line 843, “每条的贡献是范数不超过 `C` 的向量”.**

A bound on the contributions alone does not specify the mechanism covered by the cited declarations.

The mechanism samples independently, adds the selected vectors and adds independent isotropic Gaussian noise. The unaffected records have unchanged contributions. Attainment uses an aligned group against the empty dataset, followed by a projection.

Sources: `DPLean/OneDirection/GroupStep.lean:210–246`, `RecordCountLimit.lean:1066–1077`.

Replacement:

> 一步中，每条记录以公开的概率 `m/K` 独立抽样。机制发布抽到的贡献向量之和加上独立的高斯噪声 `N(0, σ²I)`，观察者看不见抽样结果。去掉一个病人的至多 `K` 条记录时，其余记录的贡献保持不变。该病人的每条贡献的范数不超过 `C`。在两个方向上，`P_K` 和 `Q` 给出 hockey-stick 值的上界。取恰好 `K` 条贡献均为 `C·e` 的记录，与空数据集比较，其中 `e` 是单位向量，向 `e` 投影就得到这对分布。

**PROBLEM. Lines 853, 855 and 856, “Poisson 极限没有有限的 Rényi 界”, “一步的 KL 散度” and “每个阶”.**

These claims concern the removal direction. The distinction is material. The Poisson mixture contains a component of weight \(e^{-m}\) equal to \(Q\). Consequently, the reverse likelihood ratio is bounded by \(e^m\).

Sources: `RecordCountLimit.lean:641–649,779–805,831–847,882–890,1053–1064`.

Replacement:

> 对每个固定的 `α > 1`，去掉方向的 `D_α(P_K‖Q)` 对每个有限的 `K` 都有限，随 `K` 增加而不减小，并且趋于无穷大。去掉方向的 Poisson 极限 `D_α(P_∞‖Q)` 也是无穷大。一步的 `D_KL(P_K‖Q)` 对每个 `K` 都不超过 `(m + m²)C²/(2σ²)`。

**PROBLEM. Lines 858 and 935. The same qualification applies to lines 21, 46 and 65.**

The unrestricted phrase “固定的 `δ`” includes zero. At zero, the claimed finite uniform epsilon need not exist. The conversion divergence requires \(0<\delta<1\). These results concern fixed positive \(m,C,\sigma\) and a fixed positive number of independent steps.

Sources: `RecordCountLimit.lean:435–440,586–596,1078–1095`.

Replacement:

> 固定 `m, C, σ > 0`、整数 `T ≥ 1` 和 `0 < δ < 1`。对上述一对分布的 `T` 个独立副本，两个方向的隐私曲线在每个固定的 `ε` 处收敛，并且有一个有限的 `ε` 对全部 `K ≥ m` 都够用。去掉方向的通常 Rényi 转换给出的 `ε` 趋于无穷大，即使允许对每个 `K` 重新选择最好的阶也成立。

The corrected numerical gap at line 873 agrees with the earlier audit. The former discrepancy is resolved.

### S11. `DPLean/Sampling/RecordCountCrossing.lean`

The strict inequalities, equality cases and quantifiers at lines 896 to 905 agree with `recordCount_tv_lt`, `recordCount_unique_crossing`, `recordCount_add_direction` and `recordCount_curve_unique_crossing`.

In particular, the strict condition in the addition direction is correctly written as \(e^{-\varepsilon}>(1-m/K)^K\). The endpoint \(m=K\) is included.

**PROBLEM. Line 890, “恰好有 `K` 条记录、每条的贡献都是同一个单位向量的病人达到它”.**

The cited attainment theorem fixes the dataset to those records. It compares against the empty dataset and takes a projection. Arbitrary additional random background contributions can prevent attainment.

Source: `RecordCountCrossing.lean:570–589`.

Replacement:

> 对独立抽样、贡献求和、添加独立高斯噪声的一步机制，去掉病人的记录时其余记录的贡献保持不变。`recordBudgetStep_dominates` 在两个方向上给出支配关系。取一个只包含该病人的 `K` 条记录的数据集，每条贡献都是同一个单位向量 `e`，与空数据集比较。输出向 `e` 投影以后恰好得到上述一对分布（`recordBudgetStep_attained`）。

**PROBLEM. Line 910, “两个二项分布的概率之差”.**

The order of subtraction is unspecified. The displayed signs require the \(K+1\) law minus the \(K\) law. The integral theorem also needs the equal-mean and sign-interval conditions.

Sources: `RecordCountCrossing.lean:52–61,366–380,640–675`, `DPLean/Sampling/TwoLevelHospital.lean:360–379,530–545`.

Replacement:

> 用 `K + 1` 条记录时的二项概率减去 `K` 条记录时的二项概率。两个分布的平均值都是 `m`。差在 `j = 0` 和 `j = K + 1` 处严格为正，差不大于零的整数构成一个区间。`m = K` 时原来的记录数是确定的，直接得到同样的符号条件。高斯混合的交叉定理给出唯一的交叉，`ε = 0` 处的严格比较说明交叉点满足 `ε* > 0`。

## 3. Section 6

### Common definitions

**PROBLEM. Lines 947 and 952, “每个客户端加的噪声也必须是整数” and “噪声是 `Z − Np`”.**

The centered binomial variable is generally not integer-valued. It differs from an integer-valued variable by a known deterministic translation. The scaled mechanism can also have nonintegral outputs.

Source: `DPLean/Noise/BinomialPrintedBound.lean:235–244`.

Replacement:

> 整数安全聚合可以对整数随机变量进行取模加法。二项机制使用整数随机变量 `Z ∼ Bin(N,p)`。中心化以后的噪声是 `Z − Np`，其中 `Np` 是公开的常数。`Np` 不是整数时，中心化可以在整数聚合以后进行。

**PROBLEM. Line 960, “它的标准正态概率等于”.**

The probability of an interval does not determine its length. The definition requires consecutive quantiles of the cumulative distribution. The central-cell formula also uses symmetry.

Source: `DPLean/Lattice/Criterion.lean:139–150,241–249`.

Replacement:

> 对关于 0 对称的整数分布，记 `F(j) = P[X ≤ j]`。整数 `j` 的格是端点为 `Φ⁻¹(F(j−1))` 和 `Φ⁻¹(F(j))` 的区间。它的标准正态概率是 `P[X = j]`。中心的格对应 `j = 0`，长度是 `2Φ⁻¹((1 + P[X = 0])/2)`。

### G10. `DPLean/DiscreteGaussian/WorstDirectionTwo.lean`

**PROBLEM. Line 974, “精确的参数严格小于 `μ(2)`”.**

`exists_lt_dgMuShift_two_of_sq_le_three` establishes the existence of a valid nonnegative GDP parameter strictly below \(\mu(2)\). Its conclusion contains no `IsLeast` assertion for the shorter displacement.

Source: `WorstDirectionTwo.lean:1319–1324`.

Replacement:

> 对每个满足 `‖D‖₂² ≤ 3` 的整数位移，都存在一个参数 `0 ≤ μ < μ(2)`，使这一对分布在两个方向上都满足 `μ`-GDP（`exists_lt_dgMuShift_two_of_sq_le_three`）。

**PROBLEM. Line 975, “恰好四个坐标是 ±1”.**

The other coordinates must be zero. The second condition quantifies over every such displacement.

Source: `WorstDirectionTwo.lean:1392–1401,1491–1498,1521–1532`.

Replacement:

> 四维和更高维时，坐标轴位移与四个坐标为 `1`、其余坐标为 `0` 的位移中，至少有一个是最坏的位移。对 `μ ≥ 0`，这个参数对整个球够用，当且仅当 `μ ≥ μ(2)`，并且它对每个恰好有四个非零坐标、这些坐标均为 `±1` 的位移都够用。

**PROBLEM. Lines 48 and 988, “四维以上没有决定是哪一个”.**

This is accurate for the new theorem in isolation. The full library already proves that the axis gives the exact worst value when \(\sigma\ge1\).

Source: `DPLean/DiscreteGaussian/WorstDirection.lean:1579–1583`.

Replacement:

> 四维和更高维时，新文件把最坏的位移缩小到两个候选。已有的定理 G9 证明 `σ ≥ 1` 时坐标轴位移达到整个球的最坏值。对 `0 < σ < 1`，两个候选的一般比较仍然没有完整的 Lean 证明。

The characterization of `IsWorstShiftTwo` at line 977 is accurate. The earlier audit's concern about feasibility is resolved there.

### G11. `DPLean/DiscreteGaussian/SumOfNoise.lean`

The three mathematical conclusions at lines 998 to 1002 agree with the declarations at lines 203, 704, 1086, 1110 and 1124 of the Lean file.

**PROBLEM. Line 992, “`S` 不是离散高斯”.**

The statement is mathematically correct. Its proof uses the periodic modulation argument. The module explicitly identifies that argument as unformalized. Line 1010 identifies the status of Condition C, but the unconditional distributional statement at line 992 reads as part of the formal result.

Source: `SumOfNoise.lean:14–19`.

Replacement:

> `S` 是这些独立噪声的和。文件说明中的周期性论证表明，对 `n ≥ 2` 和 `σ > 0`，`S` 不服从离散高斯分布。这个周期性论证没有 Lean 证明。

The numerical comparisons and the prior-art paragraph agree with the reports. The central-mass separation is correctly distinguished from the strict comparison of exact GDP parameters.

### G12. `DPLean/DiscreteGaussian/SumOfNoise.lean`

The equivalence, strict central-cell optimality and displacement-one restriction at lines 1014 to 1022 agree with Lean.

**PROBLEM. Line 1024, “`n = 10` 时它是 `σ ≥ 1.82`，`n = 1000` 时是 `σ ≥ 2.82`”.**

The exact thresholds are

\[
\sqrt{1+\ln 10}=1.817301596597\ldots
\]

and

\[
\sqrt{1+\ln 1000}=2.812073128313\ldots.
\]

The second value rounds to 2.81 under ordinary nearest-hundredth rounding. Both displayed inequalities are valid upward-rounded sufficient conditions. Neither is equivalent to the precise condition.

Source: `SumOfNoise.lean:1637–1641,1678–1683`.

Replacement:

> `n = 10` 时，条件的下限约为 `1.817302`。`n = 1000` 时，下限约为 `2.812073`。向上保留两位小数，分别取 `σ ≥ 1.82` 和 `σ ≥ 2.82` 就足够。这些数由公式直接计算得到。

**PROBLEM. Lines 1030 and 1670, “我们不知道它是不是必要的”.**

The general necessity claim already has a negative answer. Lines 1028 and 1608 themselves cite an earlier computer-assisted proof for every positive scale when \(n=2,3\).

Source: `reviews/codex_scan5_lattice_check.md:732–736,981–995`.

Replacement for line 1030:

> 条件 `σ ≥ √(1 + ln n)` 是充分条件。以前的计算机辅助证明表明，`n = 2` 和 `n = 3` 时，每个 `σ > 0` 都可以使用中心的格。对 `n ≥ 4` 和更小的 `σ`，一般情形仍然没有解决。

Replacement for line 1670:

> **G12。** 对 `n ≥ 4` 和 `0 < σ < √(1 + ln n)`，中心的格是否总是最长？对 `n = 2` 和 `n = 3` 的全部正尺度，仍然缺少 Lean 证明。

### G13. `DPLean/DiscreteGaussian/DistributedPrinted.lean`

The normalized scale, the main counterexample, the even-modulus result, the two ordered failures and the literal-deletion direction are correct.

**PROBLEM. Line 1039, “随机舍入到整数，然后加”.**

The mechanism repeats the randomized rounding until the norm test accepts. This changes the law for general inputs.

Sources: `DistributedPrinted.lean:18–36,154–168`.

Replacement:

> 每个客户端把输入裁剪到范数不超过 `c`，除以网格大小 `γ`，应用公开的随机旋转，再独立进行随机舍入。舍入结果通过范数检验以后才被接受，未通过时重新舍入。随后加入参数为 `σ/γ` 的独立离散高斯噪声。服务器观察对 `m` 取模的和。一维 Lean 模型对随机符号求平均，发布模加法的结果。

**PROBLEM. Line 1041, “第一个分支里有一项 `κτd`”.**

The outer factor \(1/2\) is missing from the description of the parameter. The coefficient convention is correct inside the minimum. The ICML main text and supplement also use different theorem numbers.

Sources: `DistributedPrinted.lean:22–27,173–186`. Earlier audit `b4.md:425–437`.

Replacement:

> 按论文的记号，`ρ = (1/2)·min{D²/(nσ²) + κτd, (D/(√n·σ) + τ√d)²}`。arXiv 第 4 版的定理 1 使用 `κ = 2`。第 1、2、3 版的定理 1、ICML 2021 正文的定理 5 和补充材料的定理 1 使用 `κ = 1/2`。

**PROBLEM. Line 1048, “即使取两个 `ρ`”.**

The cited deletion theorem uses the larger of the two v4 values. Its statement specifies this formula.

Source: `DistributedPrinted.lean:634–641`.

Replacement:

> 真正删除一个客户端和它的噪声时，从 10 个客户端到 9 个客户端的方向违反第 4 版印出的保证，即使采用第 4 版公式在 `n = 10` 和 `n = 9` 处给出的两个 `ρ` 中较大的一个也成立（`not_zcdpLE_ddgMech_deletion`）。

**PROBLEM. Line 1049, “取 `c = γ = 400`、`σ = 16`”.**

The nonzero input must also be multiplied by 400. Leaving it at one changes the normalized experiment. The last sentence also combines distinct predicates.

Sources: `DistributedPrinted.lean:51–55,622–634`. Earlier audit `b4.md:589–604`.

Replacement:

> 第 4 版的命题 26 和定理 36 写出的条件是 `σ² ≥ γ/2`。把上面例子的全部输入以及 `c、γ、σ` 同时乘以 400，得到一个输入为 400 的客户端、九个输入为 0 的客户端，以及 `c = γ = 400、σ = 16`。归一化以后的实验保持不变，并且满足这个条件。Lean 证明加入该条件的 `DDGPrivacyStatement` 仍然不成立。复查报告第 8.6 节另行分析了格点单位下的命题 26，以及使用随机符号和模周期 `4γ` 的定理 36。

**PROBLEM. Line 1108, “引言的定理需要写出 `σ/γ` 的一个下限”.**

The example establishes failure of the unrestricted reading. It does not establish that every possible repair must take the form of a lower bound.

Replacement:

> 在算法 1 允许每个正的 `σ/γ` 的读法下，引言的隐私不等式按印出的形式在 `σ/γ = 1/25` 的例子中不成立。复查报告证明，固定噪声贡献者的个数、采用置零邻近关系并加入 `σ/γ ≥ 1/2` 的条件，可以得到第 4 版的保证。

The qualification about the experiments at line 1059 is appropriate.

### G14. `DPLean/Noise/BinomialPrintedBound.lean`

**PROBLEM. Lines 1067 to 1069, “邻近关系是任意的” and “定理 1 有两个条件”.**

An arbitrary relation is permitted. It is an ordered relation. The privacy predicate also includes positive dimension, the probability domain, the three sensitivity bounds and the selected delta domain. The mean-squared-error identity is outside the predicate.

Sources: `BinomialPrintedBound.lean:14–25,101–103,648–668`. Earlier audit `b4.md:124–136`.

Replacement:

> 设 `d ≥ 1`、`0 < p < 1`、`s = 1/j`，其中 `j` 是正整数。邻近关系可以是任意的有向关系。对 `Adj a b`，库里的 DP 定义用数据集 `a` 上的输出概率控制数据集 `b` 上的输出概率。Lean 在 `0 < δ < 1` 和三种敏感度上界成立的条件下检验定理 1 的隐私不等式。该不等式另外要求 `V ≥ 23·ln(10d/δ)` 和 `V ≥ 2Δ_∞/s`。定理里的均方误差等式由复查报告另行检查。

**PROBLEM. Lines 1073 and 1075, “`P − e^ε Q`”.**

The two output laws are never assigned an order. Reversing them changes the claimed event inequality.

Sources: `BinomialPrintedBound.lean:29–41,473–508,619–627`.

Replacement for line 1073:

> 记 `P` 为查询值 1000 时的输出分布，`Q` 为查询值 0 时的输出分布。对事件 `A = {x ≥ 750}`，四种印出的参数都满足 `P(A) − e^ε Q(A) > 0.967 > 0.1`（`binomial_gap_printed`）。

Replacement for line 1075:

> 记 `P` 为查询值是全 1 向量时的输出分布，`Q` 为查询值是全 0 向量时的输出分布。对事件 `A = {Σ_i x_i ≥ d/2}`，有 `P(A) − e^ε Q(A) > 0.75 > 0.1`（`asymmetric_gap`）。

**PROBLEM. Line 1074, “对 `(0, 1)` 里的每个 `δ`，都有 `N` 和 `Δ`”.**

The existence theorem fixes a scalar symmetric mechanism. It quantifies over the coefficients in the formula.

Source: `BinomialPrintedBound.lean:538–546`.

Replacement:

> 固定 `d = 1、p = 1/2、s = 1`。对公式中的任意两个固定系数 `c、κ` 和每个 `0 < δ < 1`，都存在正整数 `Δ` 和整数 `N`，使两个数值条件成立，同时查询值 `Δ` 与 0 的输出分布违反相应的隐私不等式（`exists_gap_of_delta`）。

**PROBLEM. Line 1081, “`h` 是查询值的差除以 `s`”.**

The sign is essential for an asymmetric binomial distribution. The finite support also needs specification.

Sources: `BinomialPrintedBound.lean:719–730,873–896`.

Replacement:

> 对每个满足 `Adj a b` 的有序对，令 `h = j(f(a) − f(b))`。记 `B(v)` 为独立二项坐标组成的向量在 `v` 处的概率，在支撑集合以外取 0。对 `δ ≥ 0`，机制满足 `(ε,δ)`-DP，当且仅当每个这样的有序对都满足 `Σ_{v∈{0,…,N}^d} max(B(v) − e^ε B(v−h),0) ≤ δ`。存在邻近对并且查询值的坐标差有统一上界时，这些有限和的最大值被某一对达到，并且等于最小的非负 `δ`。

**PROBLEM. Line 1082, “平均值附近 `a + H` 以内，相邻两个二项概率”.**

The radius restriction applies to the lower index \(k\). Requiring both indices to belong to the radius can produce a smaller, unsupported bound.

Sources: `BinomialPrintedBound.lean:918–921,1019–1030`. Earlier audit `b4.md:327–339`.

Replacement:

> 设 `d ≥ 1`、`0 < p < 1`、`0 < δ ≤ 1`，三种敏感度上界成立。取 `a = √((N/2)·ln(2d/δ))` 和 `H = Δ_∞/s`。若 `a + H < min(Np,N(1−p))`，则机制满足 `((Δ₁/s)·L,δ)`-DP。这里 `L` 是对所有满足 `0 ≤ k < N` 且 `|k−Np| ≤ a+H` 的整数 `k`，取 `|ln(((N−k)p)/((k+1)(1−p)))|` 的最大值，空集合时取 0。

**PROBLEM. Line 1092, “在选定的参数下不成立”.**

The parameters and released quantities are absent. These are separate paper calculations. They are not consequences of the formalized Theorem 1 counterexample alone.

Source: `reviews/codex_scan8_train_check.md:921–1005`.

Replacement:

> 复查报告另行检验了 arXiv 第 1 版和 NeurIPS 2018 版的定理 3 和定理 4。固定 `d = n = 2、m = 64000、k = 15999、p = 1/2、D = 1、δ = 0.1`，令 `u = 2X_max/15998`，另一个客户端的向量为 0。定理 3 取 `X_max = 1`，替换的两个输入为 `±(5000u,5000u)`。定理 4 取 `X_max = √(2 ln 80)`，替换的两个输入为 `±(1800√2u,0)`。对发布的平均值估计，后一个例子包含逆旋转，两个事件的概率差都大于 `0.93`，分别超过印出的 `0.2` 和 `0.3`。在没有额外限制 `ε` 的读法下，这两条隐私不等式按印出的形式在这些参数下不成立。这些计算只在复查报告里。

The signed \(b_p\) interpretation at line 1077 and the caveat concerning \(p=1/2,\varepsilon\le1\) are both correct.

## 4. Section 7

### Y1. `DPLean/PostTraining/LabelDPPrintedBound.lean`

**PROBLEM. Lines 1140 to 1154, “公开的部分” and “假设三件事”.**

The general result uses a finite action set and a nontrivial finite-dimensional real inner-product space. The paper-admissibility definition has additional positivity and reference-policy conditions. The v2 paper also imposes uniform regularity.

Sources: `LabelDPPrintedBound.lean:264–321,654–703`. Earlier audit `b6.md:78–102`.

Replacement:

> 回答集合有限且非空，参数空间是维数为正的有限维实内积空间。参考策略在每个提示处给出归一化的正概率。论文模型的例子满足 `η > 0、β₀ > 0、λ > 0` 和正的覆盖度 `s`。第 2 版还要求参考策略满足一致的正则性条件，下面的两个提示、均匀参考策略的例子满足这个条件。半径 `B` 非负。

For Y1a, the positive \(\beta_0,\lambda\) assumptions belong to the paper-admissibility discussion. The Lean upper-bound theorem itself does not need them separately.

**PROBLEM. Line 1156, “条件 (1) 比论文写出的条件强” and “必须对每一个提示成立”.**

A diameter bound does not imply an individual norm bound. All features could be equal to a vector of norm two. The diameter would then be zero.

The theorem supplies a sufficient condition. The evaluation-only counterexample does not establish universal necessity at every prompt.

Source: `LabelDPPrintedBound.lean:683–703`. Earlier audit `b6.md:143–185`.

Replacement:

> 论文写出的单个特征的范数上界 1 只保证两个特征的距离不超过 2。Y1a 另外使用每个提示处的特征距离不超过 1 这个充分条件。复查报告给出的例子表明，只限制发布时的提示处的特征距离，不能普遍保证印出的常数。这个例子没有收入库里的 Lean 文件。

**PROBLEM. Lines 1158 and 1162 to 1164, “三个反例都满足” and the example table.**

The counterexamples require positive \(\beta_0,\lambda\). The second example uses different training and evaluation features. The probability order in the row for reading 1 conflicts with the order of the listed label vectors.

Sources: `LabelDPPrintedBound.lean:890–937,979–997,1017–1033`.

Replacement for the introduction:

> 三个例子都使用两个回答、两个提示、均匀的参考策略、真实参数 0，以及任意固定的 `β₀ > 0` 和 `λ > 0`。它们采用第 4.3 节的拟合似然，并把真实奖励的范围理解为包括 0。

Replacement for reading 1:

> 对分别有 2 个和 3 个正标签的两个标签向量，最大似然估计分别为 0 和 `ln(3)/2`，特征为 `−1` 的回答的概率分别为 `1/2` 和 `1/4`。前一个概率除以后一个概率等于 2，超过 `e^{1/2}`。

Replacement for reading 2:

> 100 次比较的训练特征是 `±1/2`，每次比较的特征差为 1，发布时的特征是 `±1`。取 `η = 1/10、B = ln(51/49)`，两个邻近的标签向量分别有 50 个和 51 个正标签。

The estimates in reading 3 and the numerical comparison under the alternative likelihood at line 1202 are correct.

**PROBLEM. Line 1182, “可以改变的参数是三个” and “它至少是”.**

The radius is determined by \(m\). The lower bound applies to the supremum over \(p\). It need not hold for each individual \(p\).

Sources: `LabelDPPrintedBound.lean:1090–1105,1135–1151,1159–1174`.

Replacement:

> 这一族例子允许改变整数 `m ≥ 2` 和参考概率 `0 < p < 1`。比较次数为 `n = 2m`，半径由 `B = ln((m+1)/(m−1))/2` 确定。固定 `m` 时，特征为 `−1` 的回答在估计 0 和估计 `B` 下的概率之比的对数，对全部 `p` 的上确界是 `2B/η`，每个 `p` 给出的值都严格小于这个上确界。这个上确界至少是 `ε_修` 的 `1−1/m²` 倍。

**PROBLEM. Lines 1186 and 1191, “那么反方向没有违反”.**

The v2 counterexample fixes the regularity parameter at zero. The inverse-square-root penalty is the reading used in Appendix B.

Recomputing at \(D^+\) gives \(\delta(D^+)>1\). The printed epsilon expression then contains a real logarithm outside its domain. The text cannot conclude that the reverse guarantee holds.

Sources: `LabelDPPrintedBound.lean:1249–1253,1355–1368,1454–1491`. Earlier audit `b6.md:311–359`.

Replacement for line 1186:

> 两个版本都采用 `1/√N` 的置信惩罚，第 2 版采用均匀参考策略对应的正则性参数 0。取两个臂、均匀的参考策略、`R = 1、β₀ = 1/2、η = 1/1000、N₀ = 400`。用 `D` 计算每个版本印出的隐私参数。在这个读法下，两个版本的近似 DP 不等式按印出的形式在上述参数下都不成立。把同一组参数用于这对数据集时，两个方向都违反不等式。

Replacement for line 1191:

> 第 2 版在 `D⁺` 上重新计算得到 `δ(D⁺) > 1`，数值约为 `1.0081·10¹⁴³`。相应的 `ε(D⁺)` 公式包含 `ln(1−δ(D⁺))`，在实数范围内没有定义。使用重新计算的参数时，反方向没有可供检验的通常的隐私保证。使用 `D` 的参数时，正方向的反例已经成立。

**PROBLEM. Lines 53, 87, 1200 and 1314, “估计有界时，修复的界成立”.**

An arbitrary bounded estimator is insufficient. The estimator must maximize the specified likelihood over the ball, or satisfy the pairwise unconstrained-MLE hypotheses. Positive coverage remains essential.

Replacement:

> 在 Y1a 的全部条件下，印出的纯标签 DP 常数成立。在 Y1b 的特征范数、正覆盖度、正温度和参考概率条件下，闭球内的最大似然估计满足修复的界。对两个都存在且位于球内的无约束最大似然估计，同一个界对这一对邻近标签向量的两个方向成立。

### Y2. `DPLean/PostTraining/RandomizedLabelsGDP.lean`

The three mixture formulas, the parameter \(t\), the attainment conditions in the table, the strict comparison at line 1236 and the numerical ordering at line 1240 agree with the declarations.

**PROBLEM. Lines 1210 and 1217, “一组二值的标签” and “全部训练程序”.**

The index set is finite. The formal `IsGreatest` results use real-valued output mechanisms and ordered neighboring pairs. The upper bounds cover arbitrary measurable output spaces. Real-valued witnesses suffice to establish sharpness.

Sources: `RandomizedLabelsGDP.lean:734–769,1127–1145,1187–1219`.

Replacement:

> 数据集包含一个病人的输入和有限个二值标签。上界适用于满足两个 GDP 条件、输出空间任意的可测概率机制。Lean 的最大值定理对实数输出的训练机制和有序邻近对取最大值。实数输出的例子已经达到一般上界，因此扩大输出空间也不会提高这个最坏值。

**PROBLEM. Line 1237, “对标注者，机制只数标签”.**

`countMech` releases a real Gaussian variable with variance one. The label count determines part of its mean. The descriptions also need to allow parameter coincidences at zero.

Sources: `RandomizedLabelsGDP.lean:942–946,1145–1182`.

Replacement:

> 三个达到最大值的例子都使用 `countMech`，发布方差为 1 的高斯随机变量。记 `i` 为选定位置中随机响应以后取值为真的标签数，`X` 为病人输入。标注者例子的均值是 `iμ_L`，病人例子的均值是 `μ_X·1{X=x₁}`，两者一起的例子的均值是 `μ_X·1{X=x₁}+it`。每个隐私单位都有一个机制和一对数据集同时对全部 `s ≥ 0` 达到最大值。参数取零时，部分例子可以重合。

**PROBLEM. Line 1251, “没有训练噪声时的纯 DP 的精确参数 `kε`”.**

The earlier theorem concerns direct release of the entire randomized-response vector. It also requires that the largest group size \(k\) is attained. Arbitrary noiseless post-processing can reduce the privacy loss.

Sources: `DPLean/PostTraining/Coverage.lean:112–120,300–308`, `DPLean/Literature/LabelProfile.lean:468–481`.

Replacement:

> 以前的定理 `rrLabels_exact` 讨论直接发布全部二值标签的随机响应结果。设每个标签的参数 `ε ≥ 0`，每个组至多有 `k` 个标签，并且某个组恰好有 `k` 个标签。那么组级纯 DP 的精确参数是 `kε`。`rrLabels_approx_group_exact` 在相同的组大小条件下给出完整的近似 DP 曲线。`full_of_label_input_gdp` 对同一个分组的标签改变和输入改变分别使用已有的 GDP 保证，得到两者一起改变时的参数上界 `μ_X + μ_L`。

**PROBLEM. Line 1316, “同一次训练对三个单位给出三个不同的保证”.**

The theorem takes three separate maxima. It does not prove three universally distinct guarantees for one fixed training procedure. For example, all three curves vanish when both GDP parameters are zero.

Replacement:

> Y2 分别给出标注者、病人和两者一起改变时的精确最坏情形曲线。三个最大值可以由不同的训练机制达到。定理写明的正参数条件和数值例子给出了相应的严格比较。

### Y3. `DPLean/PostTraining/ObjectivePerturbationLabels.lean`

The objective decomposition, signed maximum, ridge result, printed-noise comparison and distinction concerning constrained estimation are correct.

**PROBLEM. Line 1263, “特征差 `x_i` 是公开的向量”.**

The full formal setting requires a finite index set and a finite-dimensional real inner-product space with its Borel measurable structure.

Source: `ObjectivePerturbationLabels.lean:276–287,333–339`.

Replacement:

> 比较次数有限，公开的特征差 `x_i` 属于有限维实内积空间，使用这个空间的 Borel 可测结构。标签 `y_i ∈ {0,1}` 是私有的，噪声 `W ∼ N(0,σ²I)` 独立于标签，且 `σ > 0`。

**PROBLEM. Line 1283, “这一条需要发布能确定统计量”.**

The theorem requires a measurable injective release into a countably separated measurable space. Set-theoretic determination alone does not express measurable recovery.

An alternative declaration uses an explicit measurable left inverse.

Sources: `ObjectivePerturbationLabels.lean:383–407,432–447`.

Replacement:

> 对多个标注者，邻近关系允许改变一个标注者的全部标签，其他标签保持不变。设 `σ > 0、μ ≥ 0`，发布函数可测且为单射，输出空间具有可数分离的可测结构。那么机制满足 `μ`-GDP，当且仅当对每个标注者 `u` 都有 `D_u/σ ≤ μ`（`release_gdp_grouping_iff`）。给出可测的恢复函数时，也可以直接使用 `release_dp_iff_statLaw`。

**PROBLEM. Lines 1292, 1317 and the corresponding cells at lines 25 and 55, “精确的参数是 `2L/σ`” and “有相同的隐私曲线”.**

The exactness result requires recovery or the full-space minimizer hypotheses. It cannot be inferred for every measurable release.

Sources: `ObjectivePerturbationLabels.lean:405–432,585–600,768–793`.

Replacement for line 1292:

> 一个标注者只有一次比较时，`D_I = ‖x_i‖`。在 Y3a 第 2 条的全空间最小点条件下，或者发布能够可测地恢复扰动后的统计量时，`‖x_i‖ = 2L` 给出精确的 GDP 参数 `2L/σ`。下面的数值针对这个高斯统计量计算。

Replacement for the general descriptions:

> 在 Y3a 的可微性、严格凸性、全空间最小点存在性和可测性条件下，发布最小点与发布扰动后的高斯统计量具有相同的隐私曲线。一般的可测后处理具有 `D_I/σ` 的 GDP 上界。论文的有约束估计具有这个上界，其精确参数仍然没有确定。

**PROBLEM. Line 1319, “Y1 和 Y3 只回答标注者的问题”.**

Y1a to Y1c cover one label change. Y1d covers adding one reward observation. Neither is a general group-level annotator guarantee.

Replacement:

> Y1a 到 Y1c 保护一次比较的偏好标签，Y1d 检验增加一次奖励观察时的保证。Y3 允许改变一个标注者的整组标签。这些结果都没有给出病人提示的隐私保证。Y2 分别讨论三个隐私单位，其中病人输入的改变需要训练机制已有相应的 GDP 保证。

## 5. Section 8

### N1. `DPLean/Noise/ClassicalGaussianRange.lean`

**PROBLEM. Line 1328, “敏感度 `Δ` 是……最大距离”.**

The maximum need not exist. This also conflicts with N3's explicit treatment of an unattained supremum.

Sources: `ClassicalGaussianRange.lean:67–76`, `DPLean/Noise/GaussianNecessaryScale.lean:259–273`.

Replacement:

> 查询的全局 `ℓ₂` 敏感度是邻近数据集上的查询值距离的上确界。存在一对邻近数据集达到这个上确界时，称敏感度被达到。用于校准的 `Δ` 也可以是这个上确界的一个已知上界。

**PROBLEM. Lines 1340 to 1348, “这个机制在预算 `ε` 处的 `δ` 是”.**

The parameter domains are incomplete. With a loose sensitivity bound, the formula gives a sufficient delta. It need not be the mechanism's minimum delta.

Sources: `ClassicalGaussianRange.lean:692–752,1190–1222`.

Replacement:

> 设 `Δ > 0` 是查询的敏感度上界，`ε > 0`，`0 < δ < 1`，`c ≥ 1`。令 `z = √(2 ln(c/δ))`，采用标准差 `σ = Δz/ε`。这个机制满足 `(ε,F_z(ε))`-DP，其中 `F_z(ε) = Φ(ε/(2z)−z)−e^ε Φ(−ε/(2z)−z)`。存在一对邻近数据集达到距离 `Δ` 时，`F_z(ε)` 是最小的 `δ`。

**PROBLEM. Lines 1352 to 1355 and line 56, “有效的 `ε` 组成一个区间” and “最坏的 `δ`”.**

The fixed-delta interval theorem treats the profile inequality. The general uniform threshold and unique worst delta require \(c>1\). The numerical value \(3.78686019316\ldots\) is for \(c=5/4\).

Sources: `ClassicalGaussianRange.lean:711–752,780–826,1042–1064,1215–1222`.

Replacement:

> 对固定的 `c ≥ 1` 和 `0 < δ < 1`，满足 `F_z(ε) ≤ δ` 的正数 `ε` 恰好组成区间 `(0,E_c(δ)]`。敏感度被达到时，这个区间就是机制满足目标保证的全部正预算。

> 对每个 `c > 1`，存在唯一的正阈值 `E_*(c)`。在这个阈值处，恰好有一个 `δ_* ∈ (0,1)` 使校准的精确曲线等于 `δ_*`，其他目标值处都严格小于目标。取 `c = 5/4` 时，`3.78686019316 < E_*(5/4) < 3.78686019317`。敏感度被达到时，公式对全部 `0 < δ < 1` 有效，当且仅当 `0 < ε ≤ E_*(5/4)`。

> 对每个 `0 < ε ≤ 1` 和 `0 < δ < 1`，常数 `1.0101` 够用。常数 `1.01` 在 `ε = 1` 时对某个 `0 < δ < 1` 不满足精确的校准条件。

**PROBLEM. Line 1360, “对每个 `δ' ≤ 2 · 10⁻⁵`”.**

The declaration explicitly requires \(0\le\delta'\).

Source: `ClassicalGaussianRange.lean:1197–1204`.

Replacement:

> 取 `ε = 10`，并且假设正的敏感度 `Δ` 被达到。对每个 `0 ≤ δ' ≤ 2·10⁻⁵`，采用上述标准差的机制都不满足 `(10,δ')`-DP（`classicalMech_fails_ten`）。

**PROBLEM. Line 1376, “每条‘不满足 DP’的结论都需要”.**

This is a restriction of the formalized failure theorems. The referee report separately addresses unattained sensitivity.

Replacement:

> N1 文件中关于具体机制不满足 DP 的定理都显式要求存在一对邻近数据集达到正的敏感度 `Δ`。对宽松的敏感度上界，文件给出充分保证。敏感度是没有达到的上确界时，复查报告另有纸上的论证，N1 文件没有形式化这个情形。

**PROBLEM. Line 1379, “直接求满足 `F ≤ δ` 的最小的 `σ`”.**

The displayed \(F_z\) has already substituted a particular calibration. The general optimization must retain \(\sigma\) as a free variable.

Source: `ClassicalGaussianRange.lean:75–76`.

Replacement:

> 精确的高斯校准对给定的正敏感度 `Δ`、`ε > 0` 和 `0 < δ < 1`，求满足 `deltaGauss ε (Δ/σ) ≤ δ` 的最小正标准差 `σ`。

**PROBLEM. Line 1558, “`ε ≤ 3.78` 时公式对每个 `δ` 都安全”.**

The numerical sufficient threshold is correct. The positivity conditions are missing.

Replacement:

> 对 `Δ > 0、0 < ε ≤ 3.78、0 < δ < 1`，常数为 `1.25` 的教科书校准给出有效保证。全部目标值共同适用的精确阈值是 `E_*(5/4)`。固定目标值时的有效范围由 `E_{5/4}(δ)` 决定。

### N2. `DPLean/Noise/TokenDependentNoise.lean`

The two calibrated scales, the direction of the budget-2 versus budget-4 failure, the two high-dimensional failures and the distinction between the embedding release and the final model agree with Lean.

**PROBLEM. Lines 1383 to 1388, “预算 `ε_t` 由词的分数计算”.**

The identity `peclTokenBudget_eq` requires positive predictive probability. The scoring rule used here fixes the budget endpoints and the mixing coefficient. Filtering can change the score. A score-zero token has a separate interpretation in the published versions.

Sources: `TokenDependentNoise.lean:140–156,615–630,658–665`. Earlier audit `b8.md:1019–1057`.

Replacement:

> 设 `C > 0`，词向量属于维数为正的有限维实内积空间。下面采用预算端点 1 和 10，以及分数权重 `1/2`。对 `p(t) > 0`、没有被停用词过滤改变分数的词，预算满足 `ε_t = 1 + 9p(t)e^{−S₂(t)}`（`peclTokenBudget_eq`）。两个反例中的相关词都具有严格为正的融合分数，因此不需要决定分数为 0 时的处理方式。

**PROBLEM. Line 1399, “在两个方向上都有一个事件 `A`”.**

The high-dimensional inequality concerns two directed divergences. The witnessing events can differ. A single event cannot give both positive discrepancies with the fixed order of \(P,Q\).

Source: `TokenDependentNoise.lean:750–792`.

Replacement:

> 设 `C > 0`，维数为 4096，两个词在相同前文下的概率分别为 `4/9` 和 `1/3`，上下文分数都是 0。采用任一印出的噪声公式，以 `δ = 10⁻⁶` 校准。记预算 5 和预算 4 的词的输出分布分别为 `P` 和 `Q`。存在可测事件 `A` 和 `B`，使 `P(A)−e⁵Q(A)>4999/5000` 并且 `Q(B)−e⁵P(B)>4999/5000`。这对任意词向量都成立。

**PROBLEM. Lines 57, 88, 1400 and 1431, “一个共同的噪声大小” and “论文的预算都不小于 1”.**

A common scale alone is insufficient. The common scale must be calibrated to sensitivity \(2C\) and a valid lower budget. The formalized budget function takes values at least one. This does not resolve the paper's score-zero endpoint convention.

Sources: `TokenDependentNoise.lean:1103–1127`. Earlier audit `b8.md:1085–1101`.

Replacement:

> 取 `C > 0、0 < δ < 1`，并选取满足 `0 < ε₀ ≤ 1` 且不超过每个词的预算的共同参数。对全部裁剪后的词向量，包括分数为 0 的词，加入标准差为 `2C√(2 ln(1.25/δ))/ε₀` 的高斯噪声，两种预算读法下的保证都成立。Lean 定义的预算函数始终不小于 1，因此可以取 `ε₀ = 1`。

The paper identifier in line 88 also needs the version distinction.

> arXiv 2509.12958 第 1 版的定理 1、第 2 版和 EMNLP 2026 版的命题 1。两个相关的词都没有被停用词过滤改变分数。

**PROBLEM. Line 1412, “所以两个邻近的输入给出相同的预算” and “全部分数严格在 0 和 1 之间”.**

The score calculation requires the support threshold \(1/5\). The contextual scores include three zeros. Strict positivity concerns the fused scores.

The budget function on the vocabulary stays the same. The budget evaluated at the changed position changes from two to four, or from five to four.

Sources: `TokenDependentNoise.lean:897–916,953–972,1001–1028`. Separate audit `codex_scan8_lean_audit_n3.md:582–651,668–704`.

Replacement:

> 取任务支持阈值 `θ = 1/5`。每个任务的词频等于计数除以该任务最大的词计数。四个词的上下文分数依次为 `0、0、0、(ln 3)/6`。在第一个任务里把一次词 1 的出现替换为词 2，四个上下文分数保持不变（`peclContext_count`）。固定相同前文下的预测概率以后，每个词对应的预算函数保持不变，四个融合分数都严格介于 0 和 1 之间。发生替换的位置使用的预算从 2 变成 4。维数为 4096 的另一个例子使用概率 `4/9、1/3、1/9、1/9`，发生替换的位置使用的预算从 5 变成 4。

**PROBLEM. Line 1416, “上面的例子在三个版本里都否定印出的不等式”.**

The preceding paragraph describes the unrealizable three-token frequencies. The paper-specific claim must explicitly identify the four-token instances.

Replacement:

> 对第 1 版的定理 1、第 2 版和 EMNLP 2026 版的命题 1，在两个相关词都没有被停用词过滤改变分数的读法下，按印出的形式，词向量发布的隐私不等式在上述四个词、六个任务的两组参数下都不成立。三个词的两个例子只用于检验 Lean 定义。后来的审查直接核对了两个 arXiv 版本，正式发表版本的核对来自较早的复查报告。

The earlier three-token realization problem is resolved in the current Lean library. The normalized four-token construction is valid.

**PROBLEM. Lines 1429 and 1621, “给出标准差不同的高斯分布的 Rényi 散度”.**

The cited finite divergence formula requires a finiteness condition.

Source: `reviews/codex_scan8_lean_audit_b8.md:1173–1176`.

Replacement:

> arXiv 2308.15250 第 2 版附录 A.2 的引理 2 给出标准差不同的各向同性高斯分布的 Rényi 散度公式。对有序分布对 `P、Q` 和阶 `α > 1`，有限值公式要求 `ασ_Q² + (1−α)σ_P² > 0`。

**PROBLEM. Line 1440, “预算 10 和 9 的一对词不是一个可用的例子”.**

The exclusion is conditional. Nonnegative contextual scores are an extra hypothesis. The scoring equations alone do not ensure this.

Sources: `TokenDependentNoise.lean:677–686`. Earlier audit `b8.md:1138–1142`.

Replacement:

> 在分数权重为 `1/2`、没有过滤、两个词的上下文分数都非负，并且两个正的预测概率之和不超过 1 的条件下，两个预算的和不超过 11（`peclTokenBudget_add_le`）。因此在这些条件下，预算 10 和 9 不能同时出现。论文的上下文分数公式本身没有保证所有词的上下文分数非负。

### R1. `DPLean/Renyi/NormRelease.lean`

**PROBLEM. Lines 1443 to 1449, “当且仅当阶 `α ≤ 2`”, “产生任意多的合成数据” and “变小的比例”.**

The threshold theorem requires \(d\ge2\) and \(\alpha>1\). The synthetic-data mechanism is specifically \(ZV\). The multiplier measures retained divergence, rather than the fraction removed.

Sources: `NormRelease.lean:14–36,1676–1687,1705–1712`.

Replacement for the heading:

> 定理 R1：维数 `d ≥ 2` 时，范数发布的局部放大因子对全部输入给出 Rényi 上界，当且仅当 `1 < α ≤ 2`。

Replacement for the model:

> 论文的线性模型使用 `V = v + N`，其中 `N` 的坐标是独立的标准正态变量。合成数据是 `ZV`，矩阵 `Z` 的元素是独立的标准正态变量，并且 `Z` 独立于 `V`。论文命题 4.2 说明，合成记录数趋于无穷时，Rényi 散度趋于发布 `VᵀV` 的散度。参数只有一列时，`VᵀV = ‖v+N‖²`。

Replacement for the multiplier:

> 设 `Δ = ‖v−w‖` 且 `R = max(‖v‖,‖w‖)`。发布完整向量时，阶 `α > 1` 的 Rényi 散度是 `αΔ²/2`。当 `Δ > 0` 时，放大因子是发布范数以后的散度除以 `αΔ²/2`。论文定理 5.2 的局部比较使用 `d ≥ 2` 和固定的 `α > 1`。

**PROBLEM. Line 1460, “对每个 `b ≥ …`，范数 `b + 1` 和 `b` 违反不等式”.**

The order condition \(\alpha>2\) is missing. Norms alone do not determine \(\Delta\). The opposing vectors \((b+1)u\) and \(-bu\) have the same norms and a different right-hand side.

Source: `NormRelease.lean:740–746`.

Replacement:

> 当 `d = 3、α > 2` 时，对任意满足 `b ≥ 2α³/((α−1)(α−2))` 的 `b`，取单位向量 `u`，令 `v = (b+1)u、w = bu`。此时 `Δ = 1`，从 `P_v` 到 `P_w` 的 Rényi 散度严格超过上述界（`not_renyiLE_normLaw3_of_two_lt`）。

**PROBLEM. Lines 58 and 1462, “两个范数是 3 和 2”.**

The same missing direction condition affects the concrete numerical example.

For \(v=3e_1,w=-2e_1\), the purported upper bound would be \(45\), not \(1.8\).

Sources: `NormRelease.lean:477–490,510–516`.

Replacement:

> 取 `d = 3、α = 4、v = 3e₁、w = 2e₁`。此时 `Δ = 1、R = 3`，局部因子是 `9/10`，代入得到的界是 `9/5`。Lean 证明 `D₄(P_v‖P_w) > 9/5`。数值计算得到的散度约为 `1.825584`。

**PROBLEM. Lines 1469 and 1472, “不排除一个常数不同” and “我们没有证明不等式是严格的”.**

The referee report actually proves the \(O(d^{-1})\) bound and strictness for unequal norms in the relevant order range. These results are outside the Lean theorem.

Sources: `reviews/codex_scan8_fresh_check.md:548–569,571–595`.

Replacement:

> 复查报告第 1.7 节在纸上证明，对固定的 `R、Δ、α`，高斯 Gram 矩阵发布具有 `O(1/d)` 的全局界，其中允许 `α > 2`。这个界使用与原来局部因子不同的系数，尚未形式化。

> 当 `d ≥ 2、1 < α ≤ 2` 时，复查报告第 1.6 节对两个不同的均值范数证明了严格不等式。均值范数相同但向量不同的情形，两个范数分布相同，左边为 0，右边为正。两个向量相同时两边都是 0。Lean 文件给出非严格的上界。

**PROBLEM. Line 1473, “所以没有放大”.**

The bound equals one when \(d=1,R>0\). This does not establish equality of the original and released divergences.

For \(v=-w\ne0\), the two released distributions are identical.

Source: `NormRelease.lean:1655–1678`.

Replacement:

> 当 `d = 1、R > 0` 时，公式中的因子等于 1，因此这条上界没有给出严格的放大保证。实际的散度仍然可以减小。例如取 `v = −w ≠ 0`，两个范数分布相同，发布范数的散度为 0。

### N3. Cross-section consistency only

I checked the consistency references against `DPLean/Noise/GaussianNecessaryScale.lean` and `reviews/codex_scan8_lean_audit_n3.md`.

**PROBLEM. Line 59, “它对全部满足……的 `σ` 成立” and “`δ ≤ 0.18295` 时”.**

The positive domains, actual sensitivity and printed-range restriction are missing. The printed and exact intervals also differ at zero.

Sources: `GaussianNecessaryScale.lean:244–273,494–532,634–650`. Separate audit `codex_scan8_lean_audit_n3.md:822–836`.

Replacement:

> 设查询的全局 `ℓ₂` 敏感度为 `Δ > 0`，并且 `ε > 0、δ ≥ 0`。对每个满足 `(ε,δ)`-DP 的正标准差 `σ`，下界 `σ ≥ Δ/√(2ε)` 成立，当且仅当 `δ ≤ 1/2 − e^εΦ(−√(2ε))`。当 `ε > ε*` 时，arXiv 1805.06530 第 1 版和第 2 版定理 4 印出的上端点超过精确阈值，其中 `0.2162 < ε* < 0.2163`。按印出的形式，隐私下界在 `Δ = 1、ε = 1、δ = 2/5、σ = 2/3` 时不成立。敏感度被达到时，对印出范围内的每个 `δ ≤ 0.18295`，下界仍然成立。

**PROBLEM. Line 89, “`δ ≤ 0.18` 时印出的陈述是对的（数值）”.**

The current library has a formal theorem with the stronger cutoff \(0.18295\).

Replacement:

> 定理 1、精确的高斯隐私判据和算法 1 仍然成立。敏感度被达到时，Lean 已经证明，对印出范围内满足 `δ ≤ 0.18295` 的参数，定理 4 的下界成立（`printed_of_small_delta`）。

The open-problem statement at line 1689 correctly distinguishes the formalized threshold from the unformalized general minimum-scale calculation. The claims concerning the unavailable proceedings version agree with the separate audit.

## 6. Worked numerical examples

I recomputed the numerical examples using the existing numerical verification programs and independent calculations in the permitted scratch directory.

| Document lines | Recomputed quantities | Verdict |
|---|---|---|
| 795–801 | \(1/2-e^{-4}=0.4816843611\). Actual discrepancy approximately \(0.49827081\). | OK |
| 807–810 | Printed epsilon values \(0.79431477,\ 2.81363219,\ 10.72482411,\ 4.72838699\). | OK |
| 807–810 | Actual deltas \(0.005166256,\ 0.020035650,\ 0.183031092,\ 0.042836227\). | OK |
| 807–810 | Repaired epsilon values \(1.69273375,\ 6.20805370,\ 25.91935168,\ 10.72482411\). | OK |
| 868–871 | \(D_2=0.35737402,\ 2.90199841,\ 40.10272844,\ 2039.4829814\). | OK |
| 873 | Finite and limiting deltas \(0.0897142865,\ 0.0899007646\). Gap \(0.0001864782\). Bound \(0.0125\). | OK |
| 916 | TV values \(0.0382924923,\ 0.0379440082\). Crossing \(0.0613280733\). Delta \(0.0241018471\). | OK |
| 917 | TV values \(0.1790993902,\ 0.1782789853\). Crossing \(0.3556770665\). Delta \(0.1078960824\). | OK |
| 983 | Axis \(10.30531945\). Four-coordinate displacement \(10.34638818\). | OK |
| 984 | Axis \(9.66324110\). Four-coordinate displacement \(9.63987376\). | OK |
| 988 | Numerical transition approximately \(0.2744622028\). | OK |
| 1004 | \(0.64338213,\ 0.72034758\). Relative increase approximately \(11.96\%\). | OK |
| 1004 | \(0.72251969,\ 0.72259776\). | OK |
| 1024 | Exact thresholds \(1.8173015966,\ 2.8120731283\). | PROBLEM |
| 1024 | Boundary scale \(1.3012098910\). Cell gap \(1.6802889\cdot10^{-5}\). | OK |
| 1053 | Current \(\rho=212.79491865\). Earlier \(\rho=146.94872966\). KL \(309.5042677\). | OK |
| 1073–1084 | Scalar epsilon approximately \(62.08243,\ 62.10966\). Both below 77. | OK |
| 1075–1077 | Asymmetric epsilon approximately \(0.49880105,\ 0.50043453\). The certified event bound exceeds \(0.75\). | OK |
| 1162–1164 | Probability ratios \(2\) and \(2\). Second example log ratio \(0.4780271\), printed epsilon \(0.4166597\). | OK |
| 1186–1191 | v1 budget approximately \((10.0625,9.66559\cdot10^{-5})\). v2 budget approximately \((10.06250000425,4.25398\cdot10^{-9})\). | OK |
| 1194–1202 | \(e^{1/2}=1.64872127\), repaired epsilon \(4/3\), alternative fit log ratio \(0.65672225\). | OK |
| 1244–1245 | At zero, approximately \(0.17696,\ 0.382925,\ 0.499086\). At one, \(0,\ 0.126937,\ 0.254196\). | OK |
| 1247 | Required epsilon approximately \(0.93731750,\ 4.37717810,\ 5.29717818\). | OK |
| 1296–1298 | Deltas \(1.47475\cdot10^{-9},\ 1.39554\cdot10^{-8},\ 6.45982\cdot10^{-8}\). | OK |
| 1296–1298 | Noise ratios \(0.621081,\ 0.740051,\ 0.852153\). | OK |
| 1353–1362 | \(E_*=3.7868601931608\), \(E(10^{-5})=8.41977130\), ratios \(0.79705955,\ 2.26537436\), worst delta \(0.89623382\). | OK |
| 1355 | \(c_*(1)=1.010012922566\ldots\). | OK |
| 1404–1412 | Contextual scores \(0,0,0,0.1831020481\). Protected budgets \(2,4\) and \(5,4\). | OK |
| 1462 | Divergence \(1.8255839886\), proposed bound \(1.8\). | OK |

For R1, the independently evaluated fourth moment is approximately \(239.06894084\). The two comparison values are approximately \(239.06891466\) and \(221.40641620\). The strict inequalities are numerically consistent.

For N2, recomputation of the full vocabulary gives the following budgets.

| Predictive probabilities | Four budgets |
|---|---|
| \(1/9,1/3,1/3,2/9\) | \(2,\ 4,\ 4,\ 2.66536636\) |
| \(4/9,1/3,1/9,1/9\) | \(5,\ 4,\ 2,\ 1.83268318\) |

The contextual scores and the budget functions remain unchanged after the specified count replacement.

## 7. Section 9. Prior art

I compared the entries with `codex_scan8_infer_check.md`, `codex_scan8_train_check.md`, `codex_scan8_audit_check.md`, `codex_scan8_multi_check.md` and `codex_scan8_fresh_check.md`. I also used the later Lean audits where they refined the earlier literature findings.

| Entry | Verdict | Finding |
|---|---|---|
| L15 | PROBLEM | The earlier construction has a parameter restriction. |
| L16 | PROBLEM | The scope of necessity and sufficiency needs specification. |
| L17 | OK | The earlier bound and the separate limit contribution are distinguished. |
| H13 | OK | The plateau and earlier formula are acknowledged. |
| H14 | PROBLEM | The earlier composition theorem has a narrower hypothesis set. |
| H15 | OK | The prior plateau and the contribution below the cutoff are distinguished. |
| H16 | OK | The upper bound and the sharpness result have separate attributions. |
| P3 | OK | The existing bounded-range argument and the paper-specific counterexamples are distinguished. |
| H17 | PROBLEM | The two failures and the implementation interpretation need separate wording. |
| H18 | OK | The patient extension receives the appropriate modest verdict. |
| S5 | OK | The contribution is identified as partly known. |
| S6 | OK | The logarithmic participation result and the published-version limitation are recorded. |
| S7 | OK | The reversal example has the appropriate prior-art qualification. |
| S8 | OK | The relationship to the earlier conjecture is appropriately limited. |
| S9 | OK | The sensitivity phenomenon and the paper-specific counterexample are distinguished. |
| S10 | PROBLEM | The report says the result follows easily from known tools. |
| S11 | OK | The exact consecutive-count comparison was not found in the surveyed sources. |
| G10 | OK | The earlier large-scale result is acknowledged. |
| G11 | OK | The prior convolution and theta-function results are distinguished from strict GDP separation. |
| G12 | OK | The earlier two- and three-summand calculations are acknowledged. |
| G13 | OK | The parameter restriction and coefficient change are recorded. |
| G14 | OK | The finite privacy-loss methods and the particular counterexamples are distinguished. |
| Y1 | OK | The repair is described as an accessible consequence of earlier methods. |
| Y2 | OK | All three contributions have the correct separate novelty verdicts. |
| Y3 | OK | The earlier objective-perturbation analysis is acknowledged. |
| N1 | OK | The known large-epsilon limitation and the precise threshold are distinguished. |
| N2 | PROBLEM | The known results require the scale and finiteness qualifications given above. |
| R1 | OK | The contribution and collision risk agree with the report. |
| N3 | PROBLEM | The equality case and the separate sufficient condition are missing. |

### L15. Line 1574, “已经有共同随机数的构造和 `δ` 上的因子”.

The earlier construction gives the stated factor under a specific parameter restriction.

Source: `DPLean/Auditing/PowerCeiling.lean:68–77`.

Replacement:

> arXiv 2305.08846 第 1 版的算法 4 和附近的说明已经给出共同随机数的构造。在 `0 < mδ ≤ rβ` 时，这个构造给出 `δ` 上的因子 `m/(rβ)`，其中 `β` 是一个分支的概率。复查没有找到对全部有效检验成立的不等式，也没有找到 `R` 次运行的定理。

### L16. Line 1575, “已经有必要性” and “充分性：没有找到”.

The relevant exactness result concerns nondecreasing scores under the specified audit model. The finite trade-off formulation requires a continuous symmetric trade-off function.

Source: `DPLean/Auditing/TradeoffAuditExact.lean:8–39,103–113`.

Replacement:

> arXiv 2410.22235 第 1 版的定理 9 给出子集不等式的必要性，算法 3 和定理 10 给出有效的数值程序。对独立均匀的 `K ≥ 2` 值秘密、替换一个秘密的邻近关系和至多 `r` 次猜测，在连续对称的权衡函数条件下，复查没有找到这些约束足以确定每个非减分数的精确最大值的已有陈述。

### H14. Line 1581, “已经包含上界”.

The cited composition result assumes nonnegative epsilon and ordinary two-sided one-step guarantees. The Lean finite-alphabet statement also permits a directional inequality and real epsilon.

Source: `reviews/codex_scan8_lean_audit_b2.md:507–539`.

Replacement:

> 对 `ε₀ ≥ 0` 和两个方向都成立的一步 DP 保证，arXiv 1311.0776 第 4 版定理 3.3 中 `i = 0` 的情形已经给出该合成上界。库里的 `approx_composes_sharp` 给出两步的同一种规律。这里的有限字母表证明还处理单方向的不等式和严格形式。截断解码的应用可以从合成规律和已有的一步结果直接得到。

### H17. Line 1588, “尺度 `1/ε` 不成立是部分已知” and “`k < m` 时偏移量 1 不够”.

The sensitivity issue is partly known. The source survey did not locate an explicit earlier report of either particular counterexample. The offset-one theorem is existential.

Sources: `DPLean/Selection/LimitedDomainVote.lean:7–25`. Earlier audit `b1.md:881–895`.

Replacement:

> 一票移动引起的敏感度问题部分已知。公开代码采用的尺度 `1/ε` 来自具体实现。复查没有找到以前明确报告本文两个反例的来源。`k = m` 时，尺度 `2/ε` 和相应校准的空输出阈值给出的修复可以从已有结果直接得到。`k < m` 时，存在偏移量 1 不够用的参数。没有截断和空输出时的精确纯 DP 参数已经由库里的 `softmax_vote_iff` 给出。

### S10. Line 1601, “各个部分已知”.

The referee verdict is `FOLLOWS EASILY`. The report did not locate separate published statements of every conclusion.

Source: `reviews/codex_scan8_train_check.md:4,1277–1283`.

Replacement:

> S10 的结论可以从已有的二项高斯混合、固定计算量抽样、Poisson 逼近和凸序比较得到。复查没有找到把隐私曲线的收敛、每个固定阶 `α > 1` 的 Rényi 散度发散和通常转换的发散明确结合起来的已有陈述。

### N2. Line 1621, “共同的噪声大小：已知的充分的做法”.

The common scale requires calibration to a public sensitivity bound. The unequal-variance Rényi expression requires the stated finiteness condition.

Replacement:

> arXiv 2308.15250 第 2 版附录 A.2 的引理 2 在相应的有限性条件下给出不同标准差的各向同性高斯分布的 Rényi 散度。使用公开的敏感度上界和共同的有效预算校准一个共同的高斯噪声标准差，是已有的充分做法。复查没有找到对 arXiv 2509.12958 这条具体的词级不等式的反例报告。

### N3. Lines 1541, 1542 and 1623, “和精确的阈值等价” and “加强定理 4”.

The strict Zhao condition alone excludes equality. The appendix separately covers equality. Vinterbo's stronger conclusion has a separate sufficient tail condition.

Source: `reviews/codex_scan8_lean_audit_n3.md:323–379,525–535,832–836`.

Replacement:

> arXiv 1911.12060 的定理 2 第（i）项、注 4 和附录 D 给出最优标准差的表达式，并且区分 `2δ` 小于、等于和大于 `1−e^ε·erfc(√ε)` 的三种情况。由此可以得到包括等号的精确条件 `δ ≤ δ₀(ε)`。arXiv 2012.10523 的注 3 对满足该文公式（7）的双侧尾概率充分条件的标准差给出更强的下界。

### Remaining publication and novelty wording

The inaccessible-source paragraph at line 1625 agrees with the reported reading limitations.

The prior-art paragraphs within Sections 5 to 8 generally preserve the distinction between a known phenomenon, an elementary consequence and a specific statement that the searches did not locate.

The following earlier audit findings are resolved in the current document or Lean sources.

- S9's replacement, zero-valued records and fixed-roster deletion are distinguished.
- S10's numerical removal gap is corrected.
- G13's averaged-sign observer is disclosed.
- G14's signed coefficient interpretation is explicit.
- G11's modulation argument avoids the previously incorrect Fourier normalization.
- Y1 distinguishes the two likelihood expressions.
- Y3 records the extra Lean endpoint \(\delta=1\).
- N2 contains realizable four-token examples.
- N2 cites Theorem 4.1 of the appropriate Gaussian-spectrum source.
- R1 distinguishes the precise local-multiplier question from the broader published question.

The remaining substantive overlaps with the earlier `PROBLEM` findings are identified individually above.

## 8. Section 10. Open problems

### Line 1633. L15, “`R` 次运行、`α > δ₀` 时因子的最优性”.

The report proves asymptotic attainment with independent Gaussian canaries for all \(0<\alpha<1\). Its repeated-run argument requires fresh independent audit inputs.

Source: `reviews/codex_scan8_audit_check.md:198–269`.

Replacement:

> L15：复查报告对每个 `0 < α < 1` 给出独立高斯金丝雀的渐近最优性证明。`R` 次运行的构造要求每次重新独立抽取审计输入。这个渐近结论以及输入依赖以前输出的自适应审计都没有 Lean 证明。

### Line 1637. L17, “一般的 `r/m → ρ > 0` 的极限”.

The asymptotic results require further assumptions on the threshold sequence and the privacy profile.

Source: `DPLean/Auditing/ProfileInfimum.lean:52–61`.

Replacement:

> L17：设 `r/m → ρ > 0`、`v/r → c`、`1/2 < c < 1`，隐私曲线连续、非负且非增。一般比例下临界点处曲线为正时的极限、临界点处曲线为零时的修正，以及极限中下确界仍然不精确的例子，目前只有复查报告中的证明。`r = m` 且临界点处曲线为正的情形已经形式化。

### Line 1644. H15, “`T` 个 min-p 的词在 `T·boxEps` 以下的精确曲线”.

The unrestricted wording includes \(T=1\). The one-token theorem already answers that case in the stated nontrivial regime.

Source: `DPLean/Selection/MinPProfile.lean:13–39`, particularly `minP_profile_isLUB`.

Replacement:

> **H15**：在 `V ≥ 2、0 < b ≤ m < a` 的条件下，`T ≥ 2` 个 min-p 词组成的序列在 `0 ≤ ε < T·boxEps` 时的精确隐私曲线。一个词的完整曲线已经形式化。

### Line 1664. S10, “对全部 `K` 够用的 `ε` 的明确的值” and “最小的 `ε` 是否收敛”.

These are valid descriptions of what is absent from the Lean file. As general mathematical open questions, both are too broad.

An explicit sufficient value follows from the existing moment bound and elementary information inequalities. Set

\[
M=\frac{T(m+m^2)C^2}{2\sigma^2}.
\]

Convexity of KL in either argument bounds both directed product divergences by \(M\). For an event satisfying \(P(A)>e^\varepsilon Q(A)\), binary data processing gives

\[
D_{\rm KL}(P\Vert Q)
\ge P(A)\log\frac1{Q(A)}-\log 2
\ge \varepsilon P(A)-\log 2.
\]

Hence \(\varepsilon=(M+\log 2)/\delta\) is sufficient for every admissible \(K\) and both directions when \(\delta>0\).

Convergence of the least nonnegative epsilon follows from pointwise profile convergence and continuity of the limiting profile. A directed profile is strictly decreasing wherever it is positive for these mutually absolutely continuous laws. Taking the maximum of the two directed profiles preserves the required strict decrease. The endpoint at zero follows by the same bracketing argument.

These are paper deductions. I did not formalize them.

Sources: `RecordCountLimit.lean:333–346,435–440,882–890`, `codex_scan8_train_check.md:1234–1262`.

Replacement:

> **S10**：文件尚未形式化对全部 `K` 够用的显式预算，以及固定 `0 < δ < 1` 时最小非负 `ε` 的收敛。显式的充分预算可以从两个方向的 KL 上界得到，最小预算的收敛可以从隐私曲线的收敛和极限曲线的连续严格下降性质得到。更紧的 Rényi 转换仍然需要分析。去掉方向的 Rényi 散度的严格单调性只有复查报告中的证明。

### Line 1669. G10, “四维以上，每个 `σ` 时哪个候选更坏”.

The library already determines the worst value for \(\sigma\ge1\). It does not establish all strict comparisons or exclude ties.

Source: `DPLean/DiscreteGaussian/WorstDirection.lean:1579–1583`.

Replacement:

> **G10。** 四维和更高维时，`0 < σ < 1` 范围内两个候选的完整比较、相等条件和最坏方向改变的次数。`σ ≥ 1` 时已经证明坐标轴达到最坏值。一般尺度下三个对角位移的精确 GDP 参数的闭式仍然没有给出。

### Line 1670. G12

The necessity question is answered negatively for \(n=2,3\). The exact replacement appears in Section 3 of this report.

### Line 1672. G13, “`σ/γ ≥ 1/2` 时的修复的 Lean 证明”.

The repair in the referee report assumes a fixed number of noise contributors and zero-out adjacency.

Sources: `DistributedPrinted.lean:69–83`, `codex_scan8_train_check.md:2085–2127`.

Replacement:

> **G13。** 固定噪声贡献者的个数，采用把一个客户端输入换成 0 的邻近关系。在 `σ/γ ≥ 1/2` 时，第 4 版公式的修复仍然缺少 Lean 证明。旧的系数 `κ = 1/2` 在这个完整范围内是否够用，也没有确定。

### Line 1680. Y2, “`2ε₀ > μ_X μ_L` 时”.

The sentence includes \(\mu_X=0\). That case reduces to the annotator curve. The unresolved optimization should identify the nondegenerate regime.

Source: `RandomizedLabelsGDP.lean:267–275,1208–1219`.

Replacement:

> **Y2**：当 `μ_X > 0、μ_L > 0、k ≥ 1` 并且 `2ε₀ > μ_X μ_L` 时，两者一起改变的曲线是否具有不含上确界运算的公式？`μ_X = 0` 时，这条曲线退化为标注者的曲线。

### Line 1687. N2, “加噪声的向量之间的精确的 `δ`”.

The exact two-Gaussian calculation already appears in the referee report. It is also known in the cited Gaussian-spectrum literature.

Sources: `codex_scan8_fresh_check.md:1775–1909`, `codex_scan8_lean_audit_b8.md:1164–1184`.

Replacement:

> **N2**：两个给定的正定协方差高斯分布之间的精确隐私曲线已有文献结果，复查报告第 3.8 节也给出不同各向同性尺度下的计算。这个计算尚未形式化。整个序列的合成保证、修复对准确率的影响和论文实验中的实际分数仍然没有确定。

### Line 1688. R1, “论文的一般的准则能不能改进” and “`α ≤ 2` 时不等式是不是严格的”.

The referee report answers two precise versions of these questions.

It supplies a counterexample to a uniform linear dependence on Fisher information under the abstract criterion's stated assumptions. It also proves strictness in the scalar norm problem for distinct inputs in dimension at least two.

Sources: `codex_scan8_fresh_check.md:548–595,827–898`.

Replacement:

> **R1**：多列参数的高斯 Gram 矩阵发布，以及 `d ≥ 2、1 < α ≤ 2、v ≠ w` 时的严格不等式，已有复查报告中的论证，尚未形式化。复查报告还证明，只使用论文一般准则中的 Fisher 信息和高阶矩条件，不能普遍得到关于 Fisher 信息的线性全局界。`α > 2` 时最好的全局因子、增加哪些条件可以得到更强的准则，以及一般维数下反例的明确参数，仍然没有确定。

### Other Section 10 entries

I found no contradiction with the library or the cited reports for the remaining entries concerning L15's unavailable source, L16's nonmonotone objectives, L17's general finite gap, H13, H14, H16, P3, H17, H18, S5 to S9, S11, the remaining G11 and G12 extensions, G14, Y1, Y2's repeated randomization, Y3, N1 and N3.

The distinctions between missing Lean proofs and existing paper arguments are particularly important for S5, S6 and S9. Those distinctions are present in the document.

## 9. Section 11

### 9.1 File paths and theorem names

I verified the following rows against their current source files. The `G11、G12` row correctly combines two theorem groups in one file.

| Document line | Item | File | Lines | Verdict |
|---|---|---|---:|---|
| 1697 | L15 | `DPLean/Auditing/PowerCeiling.lean` | 773 | OK |
| 1698 | L16 | `DPLean/Auditing/TradeoffAuditExact.lean` | 1174 | OK |
| 1699 | L17 | `DPLean/Auditing/ProfileInfimum.lean` | 1047 | OK |
| 1700 | H13 | `DPLean/Selection/TopKProfile.lean` | 896 | OK |
| 1701 | H14 | `DPLean/Selection/AdaptiveTruncation.lean` | 705 | OK |
| 1702 | H15 | `DPLean/Selection/MinPProfile.lean` | 899 | OK |
| 1703 | H16 | `DPLean/Selection/GumbelTopKRelease.lean` | 1257 | OK |
| 1704 | P3 | `DPLean/Prediction/ProductDecoder.lean` | 1203 | OK |
| 1705 | H17 | `DPLean/Selection/LimitedDomainVote.lean` | 986 | OK |
| 1706 | H18 | `DPLean/Selection/KeywordStability.lean` | 772 | OK |
| 1707 | S5 | `DPLean/Sampling/TwoLevelMultiStep.lean` | 1352 | OK |
| 1708 | S6 | `DPLean/Sampling/RandomRoundsBound.lean` | 881 | OK |
| 1709 | S7 | `DPLean/Sampling/TwoLevelReversal.lean` | 468 | OK |
| 1710 | S8 | `DPLean/Sampling/TwoLevelThreeCrossings.lean` | 549 | OK |
| 1711 | S9 | `DPLean/Sampling/SiloUserNaive.lean` | 1031 | OK |
| 1712 | S10 | `DPLean/Sampling/RecordCountLimit.lean` | 1095 | OK |
| 1713 | S11 | `DPLean/Sampling/RecordCountCrossing.lean` | 734 | OK |
| 1714 | G10 | `DPLean/DiscreteGaussian/WorstDirectionTwo.lean` | 1547 | OK |
| 1715 | G11, G12 | `DPLean/DiscreteGaussian/SumOfNoise.lean` | 1711 | OK |
| 1716 | G13 | `DPLean/DiscreteGaussian/DistributedPrinted.lean` | 641 | OK |
| 1717 | G14 | `DPLean/Noise/BinomialPrintedBound.lean` | 1104 | OK |
| 1718 | Y1 | `DPLean/PostTraining/LabelDPPrintedBound.lean` | 1491 | OK |
| 1719 | Y2 | `DPLean/PostTraining/RandomizedLabelsGDP.lean` | 1451 | OK |
| 1720 | Y3 | `DPLean/PostTraining/ObjectivePerturbationLabels.lean` | 930 | OK |
| 1721 | N1 | `DPLean/Noise/ClassicalGaussianRange.lean` | 1228 | OK |
| 1722 | N2 | `DPLean/Noise/TokenDependentNoise.lean` | 1127 | OK |
| 1723 | R1 | `DPLean/Renyi/NormRelease.lean` | 1719 | OK |
| 1724 | N3 | `DPLean/Noise/GaussianNecessaryScale.lean` | 770 | OK |

All **191 listed theorem entries** resolve to declarations in the indicated files.

The shortened names for Y1, Y2 and Y3 rely on the namespaces `DPLean.PrintedLabelDP`, `DPLean.RandomizedLabels` and `DPLean.LabelObjective`, respectively. The names involving `Audit`, `PrefModel` and `SymTradeoff` also resolve.

I found no nonexistent Lean declaration cited in Sections 5 to 8.

### 9.2 Checks

**PROBLEM. Line 1728, “9186 个任务”.**

The newer complete build log records 9187 jobs and exit status zero.

Source: `scratch/night8/build_full2.log:264–265`.

Replacement:

> 完整编译的记录见 `scratch/night8/build_full2.log`。`lake build` 成功完成 9187 个任务。

**PROBLEM. Line 1729, “checked 14189 theorems”.**

The earlier total predates the current full import. I independently reproduced the new result.

Sources: `scratch/night8/axioms_full2.log:1–2`, `scripts/AllAxioms.lean:4–20`, `DPLean.lean:258`.

Replacement:

> 公理检查 `lake env lean scripts/AllAxioms.lean` 报告 `checked 14277 theorems in DPLean; uses of other axioms: 0 []`。全部定理使用的公理都属于 `propext`、`Classical.choice` 和 `Quot.sound` 这三条标准公理。

**OK. Line 1730.**

I found no use of `sorry`, an additional axiom declaration, `native_decide`, the `admit` tactic or an increased `maxHeartbeats` setting in the 28 files.

The English word `admit` occurs in a documentation sentence in `TokenDependentNoise.lean:120`. It is ordinary prose.

**OK. Line 1731.**

The full import succeeded. The following renamed declarations exist.

| Declaration | Source |
|---|---|
| `rrAuditProfile` | `DPLean/Auditing/ProfileInfimum.lean:371` |
| `hospitalProdRun` | `DPLean/Sampling/TwoLevelReversal.lean:242` |
| `scheduledServerRun` | `DPLean/Sampling/RandomRoundsBound.lean:851` |

The current library has no compilation conflict from these names.

**PROBLEM. Line 1732, “对每个文件的主要定理运行了 `#print axioms`”.**

The nine reports exist. The earlier b5 audit predates the separately named specialization `Audit.nineteen_mul_le_profile`. Its report explicitly says no separate named theorem existed at that time.

The specialization has subsequently been checked. I also verified it independently.

Sources: `reviews/codex_scan8_lean_audit_b5.md:44,267–270`, `scratch/night8/fix_b5/ax.lean:773`, `DPLean/Auditing/PowerCeiling.lean:284–286`.

Replacement:

> codex 在审查各个文件时，对当时的主要定理运行了 `#print axioms`，并且用单独的 Lean 文件检验了若干陈述的适用范围和非空性。九份审查报告记录了这些检查。审查以后增加的定理也有单独的公理检查，当前全部库的公理检查覆盖 14277 条定理。

### 9.3 Model descriptions

**PROBLEM. Line 1736, “每个文件的说明里有一张表” and “把这些定义和论文的 HTML 版对照了一次”.**

This is too broad. The verification sources vary. H17 uses an implementation-specific interpretation. S6 formalizes output laws and a fixed-scale query. G14's official conference supplement was unavailable. N2's proceedings check came from an earlier report.

Sources: `LimitedDomainVote.lean:7–15`, `RandomRoundsBound.lean:15–20,141–150`, `TokenDependentNoise.lean:17–22`, `codex_scan8_lean_audit_b4.md:425–437`.

Replacement:

> 九条涉及印出不等式的结论都使用 Lean 中明确写出的数学定义。各文件的说明分别记录建模选择、参数限制和依赖的读法。部分定义依据论文正文，部分还使用公开代码、附录或者复查报告记录的版本。外部审查直接核对了能够读取的文本。没有直接读取的版本和依赖较早报告的部分，分别写在各节的限制里。

**PROBLEM. Line 1737, “机制是‘秘密位到输出的分布’的任意函数，只受 DP 的不等式约束”.**

L15 uses measurable probability kernels with a fixed protocol state and independent runs conditional on that state. L16 and L17 use more structured secret and guessing models. The secrets are not restricted to bits in the general L16 theorem.

Sources: `PowerCeiling.lean:95–124,220–230`, `TradeoffAuditExact.lean:11–19,773–786,1139–1154`, `ProfileInfimum.lean:8–19`.

Replacement:

> L15 对给定输入空间、输出空间和邻近关系上的可测概率核讨论有效检验。审计输入由预先抽取的协议状态决定，给定这个状态时各次运行独立。L16 和 L17 使用各自写明的秘密分布、邻近关系和猜测次数限制。L16 允许 `K ≥ 2` 个可能的秘密值，秘密独立且均匀分布，邻近输入只改变一个秘密。

**PROBLEM. Line 1738, “解码的定理里，分数向量在盒子”.**

This describes only part of the selection results. P3, H17 and H18 have different mechanisms. H16's universal upper bound does not require a box.

Sources: `GumbelTopKRelease.lean:24–43`, `ProductDecoder.lean:14–31`, `LimitedDomainVote.lean:17–25`, `KeywordStability.lean:14–23`.

Replacement:

> H13 到 H16 的分数模型在相应的定理中使用盒子 `[0,a]^V` 和逐坐标变化上界 `b`，其中 H16 规则 S 的通用上界还允许没有盒子限制的分数。P3 使用替换一个示例以后重新归一化的乘积分布。H17 使用一票移动的计数模型。H18 使用至多 `r` 份文档或者回答发生替换时的关键词计数模型。

**PROBLEM. Line 1739, “抽样的定理里，观察者看不见哪些记录被抽到”.**

The observation model varies. S5 includes a revealed schedule. S6 explicitly permits the server to observe participation and individual selected-client updates. S9 does not require a record-sampling rule.

Sources: `TwoLevelMultiStep.lean:45–53`, `RandomRoundsBound.lean:24–33,141–150`, `SiloUserNaive.lean:181–219`.

Replacement:

> 抽样定理分别写明观察者能够看见的信息。S5 区分隐藏和公开的参加日程。S6 中服务器看见哪些客户端参加以及参加者的更新。S7、S8、S10 和 S11 使用各自指定的隐藏抽样机制或者相应的分布对。S9 的一般上界允许任意满足条件的本地训练规则，服务器观察更新之和。抽样、噪声和日程的独立性条件以各个定理的陈述为准。

**OK. Line 1740.**

The `open private` dependency is real. The reference to private declarations is a maintenance issue. It introduces no additional logical axiom.

### 9.4 Attribution

**PROBLEM. Line 1742, “复查了每个候选的证明和已有文献（五份报告）” and “定理 N3 的反例”.**

The chronology is inaccurate. The five referee reports predate the N3 finding. The explicit counterexample to the printed Gaussian necessary-scale interval appears in the subsequent b8 audit. The separate N3 report then checks the resulting formalization and prior art.

Sources: `reviews/codex_scan8_fresh_check.md:1379–1385`, `reviews/codex_scan8_lean_audit_b8.md:441–518`, `reviews/codex_scan8_lean_audit_n3.md:1–25,323–379`.

Replacement:

> codex 的五份复查报告检查了八份调研笔记中的候选结论及相关文献。后来的第八份 Lean 审查报告在核对高斯校准的已有文献时，给出了定理 N3 涉及的具体反例。定理 N3 随后另有查重笔记和独立的 Lean 审查报告。

**PROBLEM. Line 1742, “它找到的问题都在说明文字里……已经全部改正”.**

The earlier N2 audit identified a mathematical realization problem. The normalized task frequencies of the three-token example cannot describe a complete vocabulary. Addressing this required new Lean definitions and theorems for a realizable four-token construction.

The new N3 audit also records remaining prose problems. The assertion that every issue has been corrected is unsupported.

Sources: `reviews/codex_scan8_lean_audit_b8.md:694–778`, `TokenDependentNoise.lean:873–916,972–1028`, `reviews/codex_scan8_lean_audit_n3.md:17–25,668–704`.

Replacement:

> 九份审查报告检查了 Lean 定理、建模选择、论文版本和说明文字。审查没有发现已经证明的 Lean 定理存在逻辑错误。审查还检查了例子能否满足论文的建模条件。定理 N2 增加了从四个词、六个任务的实际计数构造的例子，并且证明这些例子满足归一化条件。审查报告分别记录了已经核实的数学结论、适用范围和尚未形式化的论证。

The available execution records support the stated Codex model identifier. I could verify the existence of the individual review reports and the current file structure. I could not independently establish every historical claim about the exact division of drafting work among the Opus agents.