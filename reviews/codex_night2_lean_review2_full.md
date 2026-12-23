> Note for this repository: this is the original text of the review. The files in `scratch/` and other working files that it names are not in this repository. Links to them were removed. The findings were applied after the review.

| Theorem | Verdict | Reason |
| --- | --- | --- |
| `delMean_zero` | OK | Degree zero returns the sum of the weights, including on an empty type. |
| `weighted_newton` | OK | The degree restriction is unused in the proof but keeps every binomial denominator positive. |
| `delMean_crossing` | OK with wording change | Both comparisons with the value at degree `k` allow equality. |
| `sum_delMean_le` | OK with wording change | The bound concerns the expected partial sum under a binomial count and assumes the crossing condition. |
| `weighted_esymm_le` | OK with wording change | The displayed product inequality includes zero total weight, where a normalized mean is undefined. |
| `delMean_le_zero` | OK with wording change | The right side is the value at degree zero, and the factor `J` can be constant. |
| `poisson_region_le` | OK | Both laws evaluate the same Poisson rejection event, with equality possible. |
| `poisson_lt_uniform_of_nonpos` | OK | This is strict remove-direction separation for every finite `ε ≤ 0`, including total variation. |
| `poisson_lt_uniform_add` | OK | Swapping the two probability laws gives precisely the stated add direction for every finite `ε ≥ 0`. |
| `poisson_lt_uniform_near_zero` | OK | The quantified interval extends all the way to negative infinity with a strictly positive right endpoint. |
| `uniform_lt_poisson_exists` | OK with wording change | The statement gives a positive point with reversed strict inequality, with no equality witness or eventual quantifier. |
| `algOne_eq_map` | OK | The second Gaussian factor is independent of the first, and only their product is released. |
| `isProbabilityMeasure_algOne` (instance) | OK | The output law has mass one even at the degenerate noise parameters. |
| `algOne_budget_lower` | OK | The single direction from count `n+1` to `n` already forces the lower bound for nonnegative counts. |
| `algOne_budget_eventually` | OK | One finite threshold works for both directions and all real orders greater than one. |
| `algOne_budget_isLeast` | OK | The stated budget is feasible and minimal on each sufficiently large neighboring pair. |
| `exp_moment_ge_of_nat` | OK | A single shift suffices, and the extended expectation permits infinite moments. |
| `exists_better_noise` | OK | A probability law satisfies all the class constraints and has a strictly smaller finite moment. |
| `gaussian_in_class` | OK | The variance, feasible shifts and finite Gaussian moment are correct for every real `L`. |
| `gaussian_optimal_iff` | OK with wording change | The equivalence concerns moment minimization, while the cited open question asks about strict power maximization. |
| `privateSampler_iff` | problem | The equivalence is correct for families of output laws, but the existence direction omits the paper's input measurability requirement for a Markov kernel. |
| `iidLaw_le_empirical` | OK | The bound is the empirical maximum among identically distributed independent coordinates. |
| `sampler_risk_lower` | OK | A lower bound for all feasible families also applies to measurable kernels. |
| `sampler_risk_exact` | problem | Lean proves attainment under a sufficient threshold for the family model, leaving the measurable-kernel step outside the statement. |
| `sampler_risk_two_two` | problem | The claimed frontier is exact for the Lean predicate, with the same missing kernel condition in the sufficient direction. |

## Verification

Axioms.lean imported the project modules and ran `#print axioms` on all 22 public theorems of the six target files, both public theorems of the supporting file and its probability instance. `lake env lean scratch/codex_night2g/Axioms.lean` exited successfully under Lean 4.34.1. Every entry in the output lists exactly `propext`, `Classical.choice`, `Quot.sound`. None depends on `sorryAx` or a project axiom.

Hypotheses.lean checks for proposition parameters absent from the elaborated proof body. Only `weighted_newton.hj` was absent. This syntactic check cannot establish logical necessity. The discussion below also identifies redundant or restrictive assumptions by their mathematical effect. A **problem** in the table marks a gap in matching the published model. I found no false Lean conclusion or main result obtained from an undefined operation.

## Allocation

### WeightedNewton.lean

* **Lines 6 to 11, 20 to 25.** Put `T = Fintype.card ι`. Then `D_j = delMean w x j = ∑ᵢ wᵢ eⱼ(x without i) / choose(T−1,j)`, as in the allocation review, lines 395 to 409 and 461 to 476. Scaling all weights scales the result. Replace line 20 with “Sum over deleted indices of the degree-`j` elementary symmetric means, weighted by `w i`. The weights need not sum to one.” The degree-zero denominator is one even when natural subtraction gives `0−1 = 0`. The empty outer sum is zero. For common weight `w` and `j<T`, this equals `T w` times the ordinary degree-`j` mean on all coordinates. The file credits the classical inequality appropriately.
* **Lines 64 to 66, 123 to 124, 357 to 369.** The auxiliary inequality works at all degrees. For `j>T−1` the definition returns zero by empty sums and Lean's division convention. The public restriction `j+2 ≤ T−1` ensures `T≥3` and genuine means at all three degrees. All-zero weights and zero coordinates can give legitimate equality. No positivity of the sum of weights is needed.
* **Lines 379 to 382, 395 to 398.** Take all `xᵢ=1` and all `wᵢ=1`. Every valid degree has value `T`. Replace line 395 with “If `D_k ≤ D_0`, then `D_j ≥ D_k` for `j < k` and `D_j ≤ D_k` for `k ≤ j < T`.” Line 379 can say “A nonincreasing step implies that all subsequent valid steps are nonincreasing.” Strictly positive inputs are sufficient for the ratio argument and hold in the Gaussian application. They are stronger than necessary for the comparison itself. With nonnegative inputs, the positive degrees form an initial segment when `D_0>0`, since every positive monomial has positive subproducts. A zero tail creates no further crossing.
* **Lines 430 to 435.** Replace line 430 with “Assume `D_k ≤ D_0`. For `B ∼ Bin(T,k/T)`, the expectation of `∑_{j<B} D_j` is at most `∑_{j<k} D_j`.” Without the premise, `T=2, k=1, wᵢ=1, xᵢ=2` gives `2.5 > 2`. The largest summation index is `n=T`, so `T−n` is genuine and every inner index satisfies `j<T`. Both crossing results assume `1≤k<T`, which implies `T≥2` and `0<q<1`.

### SymmetricInequality.lean

* **Lines 6 to 8, 17 to 18, 52 to 55, 83 to 85, 353 to 357.** The product constraint is equivalent to the one in the header since `1−q>0`. Here `mᵢ=xᵢ/(1+xᵢ)` is well defined. The review, lines 411 to 423, uses positive coordinates and states a strict equality characterization. Lean proves the weak inequality on the closed nonnegative domain. At `x=0` it reads `0≤0`. At the stated constant point there is equality with positive total weight. Replace the header's maximization sentence with “Write `M = ∑ᵢ mᵢ`. For `M>0` the weighted mean is maximized at `xᵢ=q/(1−q)`. The theorem multiplies both sides by `M` and includes `M=0`.” Line 83 can say “Deleting a smaller coordinate leaves a symmetric sum at least as large.” The separate zero branch of `symD` implements the formal degree minus one as zero.
* **Lines 424 to 428, 466 to 483.** Replace line 424 with “With a positive nondecreasing factor `J` on `(0,∞)`, the weighted mean at degree `k` is at most its value at degree zero.” Both sides are positive. For `ξᵢ=1` and `J=1`, both equal `T`. Only values and order on the finite set of observed `ξᵢ` matter, and nonnegativity of `J` there would suffice for this inequality. Strict positivity supports the subsequent crossing lemma. The product restriction relates these numbers to the Poisson region. No distributional assumption on the algebraic inputs is required.

### KOutOfT.lean

* **Lines 5 to 14, 26 to 35, 121 to 134, 565 to 570.** Defs.lean, lines 75 to 80, 135, 148 and 585 to 588, gives probability weights and a mixture of product Gaussians. The identity matrix shifts exactly the selected coordinates by one. RandomShift.lean, lines 20 to 23 and 106 to 108, defines the event supremum and the common null law. Thus the paper's threshold is `γ=exp ε`. Lean's `c` in the region theorem is a log threshold, while the review at lines 379 to 384 subtracts `T log(1−q)` after changing variables. For `c≤T log(1−q)` the event is the whole space and both masses are one. Strictness of the optimized divergence still has content.
* **Lines 144 to 146, 191 to 207, 316 to 325, 384 to 389, 639 to 641.** All five public results exclude `σ=0` and require `1≤k<T`. The log arguments and bases of real powers are strictly positive. The integral defining `shiftJ` has continuous positive integrand on a compact interval. The increment lemma includes integrability and the smooth comparison bounds the test and its derivative. The factor `stepD · shiftJ` is the review's `σ⁻² mᵢ J(ξᵢ)`. Replace line 384 with “Comparison for bounded nondecreasing continuously differentiable functions of the Poisson **log** likelihood ratio, with bounded derivative zero on `(0,∞)`.” On lines 30, 121 and 639 the density interpretations presume `σ>0`, and line 639 presumes sampler weights. At `σ=0` a nonzero shift of a point mass is singular. These private formulas have no density interpretation there.
* **Lines 778 to 784, 805 to 865, 869 to 889.** For probability measures the empty event already contributes zero, so truncating each difference at zero preserves the supremum. Both divergences are bounded by one before `toReal`. The region comparison is weak. Strict separation uses a positive-mass discrepancy between optimal events, with the case `k=1, ε=0` supplied by `tv_poisson_lt`. The swap identity gives the add result. The interval endpoint can depend on `T,k,σ`. These conclusions match the review, lines 346 to 368.
* **Lines 934 to 937.** Replace “The curves cross” with “At some `ε>0` the allocation has strictly smaller remove-direction divergence.” Together with lines 886 to 889 the reversed point lies beyond the initial interval. Continuity gives an equality point mathematically, since changing `exp ε` by `d` changes the event supremum by at most `|d|`. This statement alone quantifies neither an equality point nor a whole tail. Che and Xu's Theorem 6.2 already gives the whole tail.

## Algorithm 1

* **LargerGroups.lean, lines 6 to 11, 19 to 25, 38 to 41 and 72.** The released variable is `Y=X(1+rZ)`, with `X∼N(n,σ²)` independent of standard normal `Z`. The conditional variance `(rX)²` is nonnegative, so `Real.toNNReal` loses nothing, including for negative `X`. At `X=0` the conditional law is a point mass. The joint law of `(X,Y)` would reveal the first draw. To remove any ambiguity in line 7, use “Draw `X∼N(n,σ²)` internally, then release only `Y∣X∼N(X,(rX)²)`.”
* **LargerGroups lines 207 to 212, LargeCounts.lean lines 6 to 10, 1300 to 1302 and 1318 to 1351.** The rescaling has `a=n/σ, b=1/r, d=1/σ` and positive multiplier `σr`, exactly as in large_counts.md, lines 5 to 11. Both parameters have type `ℝ≥0` and are nonzero. At `r=0` the original Gaussian budget would persist. At `σ=0` the normalizations would fail. The lower bound assumes `n≥0` and only the direction `n+1` against `n`. Its premise is satisfiable since the second stage is a common postprocessing of the Gaussian pair. The two-sided budget quantifies over **all** real `α>1` after choosing one count threshold. `IsLeast` includes membership, ruling out an empty budget set. It does not require any order attaining the supremum.
* **Basic.lean, lines 17 to 19, LargeCounts lines 221 to 238, 302 to 307, 533 to 537, 852 to 871, 967 to 993 and 1266 to 1285.** `RenyiLE` requires absolute continuity and a nonnegative integral bounded by a finite exponential. The order restriction is supplied by `AlgOneBudget`. The exponents `α` and `α−1` are positive. Division by the integration variable at zero affects only a Lebesgue null set. The product law is absolutely continuous, and its density is positive and finite almost everywhere. At product zero the unnormalized Gaussian product density actually diverges like the integral of `1/|x|` near zero. A quotient at that singleton cannot influence the moment. On negative inputs `Real.log z = log |z|`. There is no conversion of an infinite moment to a real number. Replace line 967 with “The unnormalized product density is positive and finite Lebesgue almost everywhere.”
* **Scope and auxiliary descriptions.** A precise header for LargeCounts lines 6 to 8 is “Fix `σ,r>0`. For every sufficiently large real `n`, the least two-sided zCDP budget for the pair `(n,n+1)` is `1/(4σ²)`, half the first-stage budget.” For a vertex with both neighbors, increase the cutoff by one. The fixed-order limit, a global nonincreasing schedule and a utility guarantee are separate claims. See the source, lines 92 to 96 and 123, and the problem review, lines 228 to 238. At lines 100 to 103 and 121 to 124 use “The squared distance increases by at least `(w−x)²/2`” and “On `[x,x+1]` the squared distance increases by at most four.” At line 533 use “Logarithmic upper bounds for the density and ratio on `0<|z|<1`.” These statements alone give no matching lower asymptotic.

## ExponentialMoment.lean

**Lines 8 to 14 and 940 to 945.** [Kuang, Gang and Xia, v2, §7, p. 29](https://arxiv.org/pdf/2605.29388#page=29) ask whether the Gaussian strictly maximizes statistical power under the relaxed trade-off constraint. The Gaussian location and expected log-growth enter their Theorem 2 on p. 10. Lean compares exponential moments weakly. It contains no rejection rule, alternative law, power functional or uniqueness assertion.

Replace lines 8 to 14 with “Kuang, Gang and Xia (arXiv 2605.29388v2, Section 7) ask about strict maximization of statistical power. Here we study a related expected log-growth criterion. For independent, centered symmetric noise `X` with finite exponential moment, a mean-preserving private e-value is `E exp(−X)/𝔼 exp X` when `log E` has sensitivity `Δ` and `X` satisfies `GDPNoise Δ μ`. When the log expectations are finite, expected log-growth decreases by `log 𝔼 exp X`. Fix `Δ,μ,L>0`. Consider symmetric laws about zero with a positive log-concave density giving `μ`-GDP for every shift of size at most `Δ`. Among these laws the centered Gaussian of standard deviation `Δ/μ` minimizes `𝔼 exp(LX)` exactly when `2LΔ/μ²` is an integer.” Replace line 940 with “Gaussian noise minimizes the exponential moment in this class if and only if `2LΔ/μ²` is an integer.”

The objectives can select different laws even when the integer condition holds. Use two neighbors with e-values `1` under the null and `e` under the alternative. Take `Δ=μ=L=1`, rejection threshold `e²`, Gaussian standard deviation `v≥1` and validity shift `v²/2`. Power is `Φ(−1/v−v/2)`. At `v=√2` it exceeds the value at `v=1`, since `−√2>−3/2`. Both noises meet the GDP constraint. See posttraining review, lines 480 to 482 and 556 to 593.

* **Lines 27 to 35.** `SymmetricNoise` centers at zero. The paper permits a location parameter, separated out above. `GDPNoise` demands the bound for every shift of size at most `Δ`. This is a uniform sensitivity guarantee and may test more shifts than the actual adjacent data pairs. For probability measures the event formulation agrees with randomized tests by GDPTest.lean, lines 49 to 55 and 108 to 112. Replace line 33 with “The law has density `exp(−V)` on the whole real line for a finite convex potential `V`.” This excludes compact support in isolation. In the class with `Δ>0`, GDP at `Δ` forces equivalence with that translate since the GDP curve vanishes at zero. The support of a log-concave probability density is an interval. Invariance under that nonzero translation forces full support. Probability normalization is a separate conjunct throughout.
* **Lines 39 to 41, 95 to 98, 122 to 125 and 155.** In the integer case the natural number is positive by the parameter signs. The proof uses one direction of the single shift, and the other follows by GDP symmetry. Log-concavity and a density are unnecessary here. With `Δ=μ=L=1`, the Gaussian itself is an equality example. The lower bound is automatic on an infinite moment, without making it vacuous for finite competitors. Lines 17 and 439 can say “Perturb the inverse of the transport `g(z)=F⁻¹(Φ(z))`.” This distinguishes its real argument from a probability level.
* **Lines 871 to 874, 898 to 903 and 940 to 945.** A noninteger example is `Δ=μ=1, L=1/4`. The strict upper bound forces a finite witness. Both the witness and the Gaussian are probability measures. The Gaussian variance is positive before conversion to `ℝ≥0`. Its identity holds even for `L=0` or negative `L`. The equivalence has the intended positive domain. No integer truncation occurs in passing from `ℤ` to `ℕ` at lines 956 to 961. The objective is always `∫⁻` of a measurable nonnegative function. The ordinary Gaussian integral at lines 932 to 934 explicitly has integrability evidence. The noninteger construction's positive real integral at lines 447 to 449 cannot be witnessed by the default zero of a nonintegrable Bochner integral.
* **Lines 607 to 608 and 800 to 803.** Use “`wt ε x = arctan′(εx)`, so the derivative in `x` of `arctan(εx)` is `ε · wt ε x`” and “Gaussian integral `𝔼[exp(dZ) sin(rZ)]` for standard normal `Z`.”

## PrivateSampler.lean

**Lines 24 to 32, 73 to 76, 164 to 165 and 205 to 207.** [Asoodeh, §2, Definition 2.1 and equations (1) and (2)](https://arxiv.org/pdf/2612.00407#page=7) uses a Markov kernel. Finite output justifies checking LDP on singletons and TV by summing the positive part, since both rows have mass one. Input `Θ` has no measurable structure in Lean. Even for `k=2` the simplex of inputs is uncountable. A choice of a probability vector for every input does not provide measurability under the usual Borel structure.

This affects the claimed kernel **existence** in three rows of the table under the usual Borel interpretation. With a discrete input σ-algebra every row family is a kernel. The necessity arguments and lower bound survive either interpretation. For the iid family there is a short mathematical bridge. With fixed lower and upper bands, clip each target coordinate to the band. When mass is below one interpolate toward the upper band, and when it is above one interpolate toward the lower band. At mass one keep the clipped row. Each strict branch has a positive interpolation denominator, and the finite sums, min, max and branch tests are Borel functions of the polynomial target coordinates. This gives a measurable choice, as anticipated in the review, lines 33 to 58. The Lean predicate does not express that step. For arbitrary measurable inputs the target coordinates themselves need a measurability assumption for this argument.

Replace line 30 with “For finite outputs, a family of probability vectors `M θ` satisfies pairwise `ε`-LDP and has excess at most `a` from each target `P θ`. For probability targets the error is joint total variation. Measurability in `θ` is outside this definition.” A kernel version on the simplex would additionally require `∀ y, Measurable (fun θ => M θ y)` for its Borel structure.

* **Lines 4 to 17.** Replace the title with “Finite-alphabet private multi-sampling under joint total variation.” Replace the attribution with “Asoodeh gives the NML bound and the optimal asymptotic scaling. The general finite-alphabet dependent risk remains uncharacterized in that paper. Remark 4.5 gives `1/2` for `m=k=2, ε=0`.” See [§4, pp. 18 to 21](https://arxiv.org/pdf/2612.00407#page=20) and the review, lines 324 to 337. The single-sample case also has prior exact results.
* **Lines 11 to 14 and 72 to 76.** Replace the description with “Assume `ε≥0`, `0≤a≤1`, finite output, and probability targets including a point mass. Feasibility is equivalent to a common nonnegative vector `u` of mass at most `1+(exp ε−1)a` with `∑ᵧ(P θ y−u y)₊≤a` for each input.” The vector can lie below a target and need not have mass one. For normalized worst-case TV smoothing the corresponding information quantity is `log max(1,C_a)` with `C_a` the least admissible mass, per review lines 130 to 148. The point mass supplies both an input and an output. Its role is substantive. The two Bernoulli targets with parameters `0.4,0.6` admit outputs `0.45,0.55` at `a=0.05, exp ε=11/9`, yet any such vector needs mass at least `1.1>1+(2/9)0.05`. The endpoints `a=0,1` mean exact reproduction and unrestricted TV error respectively.
* **Lines 208 to 221, 267 to 269 and 482 to 484.** Replace lines 211 and 220 with “For `m≥1`, sum over ordered outputs of their maximum iid probabilities at the empirical laws” and “Maximum probability of `y` among iid laws.” For `y=01` the iid maximum is `1/4`, whereas independent coordinates with different laws can assign probability one. With `m=0` the product is empty and there is no empirical distribution. The empirical lemma excludes that case, and the supplied probability vector rules out `k=0`. The risk theorems explicitly require `m≥1, k≥2`. Thus `m+k−1` is genuine natural subtraction and every occurrence count for an observed symbol is positive.
* **Lines 536 to 553.** There are `N=choose(m+k−1,m)` types. Each constant sequence contributes one and each type contributes at most one to the Shtarkov sum `C`, so `2≤k≤C≤N`. The denominator is at least `N`. Feasibility already implies `a≥0` and `ε≥0` by a nonempty row and the self-comparison of a positive entry. The explicit signs are harmless. The large-budget hypothesis implies `ε≥0` and can be met at fixed `m,k`. Replace line 550 with “If `exp ε ≥ (2m+1)N²`, a family of output laws attains the preceding lower bound.” Exactness uses both theorems. This sufficient threshold does not characterize the transition in review lines 242 to 274.
* **Lines 649 to 651.** Replace line 649 with “For `m=k=2` and every `ε≥0`, a family of output laws is feasible exactly for TV tolerances at least `3/(2(exp ε+2))`.” The four maximum likelihoods are `1,1/4,1/4,1`, hence `C=5/2, N=3`. At `ε=0` the expression is `1/2`. The nonnegative tolerance hypothesis could be omitted since for negative `a` both sides are false.

## 随机分配与泊松抽样.md 的原文依据

行号对应文档的 SHA256 前缀 `6cf237293b58`。论文行号采用指定的本地文本。新颖性判断限于所核对的来源。

* Chua 等人，2412.16802v2 第 299 至 300、1145 至 1147、1170 至 1177 行。定理 D.1 讨论 `k=1` 的删除方向。两种严格次序各有一个实数见证。定理 3.4 已经比较了充分大时的双向隐私曲线。附录末尾询问，针对每个 `σ>0、T>1`，能否找到一个非负的 `ε`，使随机分配的双向最大值更大。取零即可同时比较两个方向。
* Che 和 Xu，2609.01944v1 第 471 至 480、542 至 550、609 至 617、682 至 703 行。命题 5.1 覆盖删除方向 `0<γ≤(1−q)^T`，其中 `γ=exp ε`。交换方向后得到添加方向的对应区间。命题 5.3 固定的是任意 `γ≥1`。备注 5.5 把 `γ=1` 的结果用于 Chua 等人的问题。该备注使用了“Resolution”一词，证明有小噪声条件，其余证据来自数值计算。定理 6.2 的尾部结论强于文档定理 2(c)。
* 同文第 238 至 247、319 至 330、369 至 377、388 至 402、435 至 441、840 至 853 行。定理 3.2 涵盖负相依的参与指示变量、相同边际概率及元素非负的 Gram 矩阵。推论 3.7 和 3.8 包括均匀分配及每轮选择一步的独立多轮分配。定理 4.3 已有实数阶渐近结论。命题 7.1 比较分配的添加方向和泊松的删除方向。
* 同文第 706 至 712、891 至 931 行。O1 问删除方向的唯一交点。O2 问渐近展开的误差和常数。O3 问稠密情形和中间噪声区间。O4 问高斯以外的机制及更一般的隐私分析。O5 包括实数阶、一般负相依抽样和添加方向。O6 问弱信号时的共同规律。O7 问实际矩阵的符号条件及一般半正定矩阵上的最坏情形。本文定理 3 涉及 O4 和 O5 的部分情形。超模次序下的比较有单独的数学论证，见分配评审第 93 至 97 行。文档中列出的 Lean 定理没有直接把一般负相依作为前提。

## 中文逐句替换

引用块保留原句或原表格单元格。每段“替换”后的文字可以直接用于对应位置。

### 开头和背景

**第 3、5 行**

> 这份文档讲 2026 年 12 月 23 日的主要新结果。读者只需要本科的概率论知识。
>
> 每个术语第一次出现时有定义。同一个概念始终用同一个词。

**替换**　本文比较随机分配和泊松抽样。第 6 节区分已有结论和本文的扩展。阅读定理 3 需要了解 Rényi 散度和矩阵。

第 24 行已经使用 Rényi 散度。后文也没有给出它的定义。`δ` 有时指一个方向，有时指两个方向的最大值。

**第 18 行**

> **回答（下面都是定理，对每个噪声 `σ > 0`、每个 `1 ≤ k < T` 成立）。**

**替换**　定理 1 和定理 2 讨论一轮训练。各步使用独立高斯噪声，标准差为 `σ>0`。每条记录均匀选择 `1≤k<T` 步。定理 3 至定理 5 的条件分别列在正文中。

**第 23 行**

> `ε` 大到某个值以后有严格更小的点。所以两条曲线相交。

**替换**　删除方向上，存在一个正的 `ε`，使随机分配的曲线严格更低。由连续性可知，两条曲线在正半轴上有交点。Che 和 Xu 已证明，对所有充分大的 `ε`，随机分配的曲线都严格更低。

**第 24 行**

> 对 `δ` 积分以后，次序总是对的：随机分配不超过泊松抽样。所有实数阶 `α ≥ 2` 的 Rényi 散度也是这样。噪声可以是任何分布。

**替换**　定理 3 比较删除方向的曲线积分和 `α≥2` 的 Rényi 散度。各步独立时，似然比需要满足相应的矩条件。在定理 3 的高斯模型中，泊松删除方向的 Rényi 散度还可以控制分配的添加方向。

**第 25 至 26 行**

> 从定理 3 得到一个可以计算的 `(ε, δ)` 上界。它用**相同的**抽样率，对两个方向都成立。
>
> 定理 4 对患者级、多轮、自适应的向量梯度也成立。

**替换**　定理 4 在高斯模型下给出相同抽样率的双向上界。定理 5 把这个上界用于独立高斯噪声下的患者级训练。它允许多轮训练和自适应的有界向量梯度。

**第 28、131 行**

> "随机分配至少和泊松抽样一样私密"这句话，逐点看是错的，积分以后看是对的。
>
> 积分以后的比较：随机分配总是更好

**替换**　逐点比较时，结果取决于方向和阈值。在定理 3 的条件下，按 `t=exp ε` 对删除方向的曲线积分，随机分配的积分不超过泊松抽样的积分。

**标题替换**　删除方向的曲线积分比较

积分变量是 `t`。当每一步的似然比都等于一时，两个积分相等。

**第 30 行**

> 定理 2 对所有参数回答了一篇 AISTATS 2025 论文留下的公开问题（见 2.2 节）。定理 3 回答了一篇 2026 年 9 月的论文列出的两个公开问题的主要部分（见 3.3 节）。

**替换**　Chua 等人提出的问题只涉及 `k=1`。Che 和 Xu 已经证明了小噪声情形。定理 2 在 `ε=0` 处给出所有正噪声水平的结论，并推广到 `1≤k<T`。定理 3 回答了 Che 和 Xu 的 O4 和 O5 中的部分问题。

**第 44、53 行**

> `(ε, δ)`-差分隐私的意思是：两个方向的 `H_ε` 都不超过 `δ`。`δ` 越小，隐私越好。
>
> 最坏的情况是：每次使用这条记录，都给输出加上长度为 1、方向固定的向量。所以一轮的输出是 `T` 个数：

**替换**　固定 `ε≥0`。每一对相邻数据集的两个方向都要满足 `H_ε≤δ`。可用的 `δ` 越小，保证越强。

**第 53 行替换**　在每条记录的梯度长度不超过 1、各步使用独立高斯噪声的模型中，可以用标量输出给出最坏情况的上界。固定方向的单位梯度可以达到这个上界。标量模型每轮输出 `T` 个数。

**第 61、66 行**

> 它的平均值是 1。
>
> 隐私曲线是似然比的一个平均：`H_ε(P‖N) = E_N (L − e^ε)₊`，这里 `(x)₊ = max(x, 0)`。

**替换**　在没有这条记录的分布 `N` 下，`ξ_t` 的平均值是 1。删除方向的曲线为 `H_ε(P‖N) = E_N (L − e^ε)₊`。这里 `(x)₊ = max(x, 0)`。

**第 79 行**

> `ε` 大的地方，重要的是罕见而巨大的泄露。泊松抽样可以使用很多次。所以泊松抽样更差。

**替换**　在这个两步例子中，泊松抽样可能使用同一条记录两次。删除方向上，`ε` 充分大时，泊松抽样的曲线更高。

### 第 2 节的出处和证明

**第 83 行**

> Chua 等人（AISTATS 2025，arXiv 2412.16802，附录 D）证明：存在某个实数 `ε`，在那里随机分配更差。但是这个 `ε` 可以是负数。负的 `ε` 对隐私没有直接的意义。他们明确写出：对所有 `σ` 和 `T`，是否总有这样的 `ε ≥ 0`，是一个公开问题。

**替换**　Chua 等人研究了 `k=1` 的情形。附录 D 的定理 D.1 证明，删除方向的两条曲线在不同的实数 `ε` 处各有高低。分配曲线更高的那个 `ε` 可能为负。负阈值的比较可以换算成添加方向的正阈值比较。作者问，对于每个 `σ>0、T>1`，能否找到 `ε≥0`，使随机分配在两个方向取最大值后仍然严格更高？

**第 84 至 85 行**

> Che 和 Xu（arXiv 2609.01944，2026 年 9 月）得到三个部分的回答。
>
> 对固定的 `T` 和 `k`，如果 `σ` **足够小**，那么 `ε = 0` 时随机分配严格更差（命题 5.3、备注 5.5）。对别的 `σ`，他们给出数值。

**替换**　Che 和 Xu 证明了几个相关结论。命题 5.3 固定 `T、k` 和任意 `ε≥0`。当 `σ` 足够小时，删除方向的分配曲线严格更高。噪声阈值可以依赖这三个参数。备注 5.5 取 `ε=0`，回答了 Chua 等人问题中的小噪声情形。作者也在一些参数点上观察到了同样的现象。

**第 86、89 行**

> 在添加方向，如果 `ε ≥ T · log(1/(1−q))`，那么随机分配严格更差（命题 5.1）。这时泊松抽样的 `δ` 正好是 0。
>
> 所以还缺两块：`ε = 0` 附近的**所有** `σ`；添加方向的**所有** `ε ≥ 0`。

**替换**　记 `b=T log(1/(1−q))`。命题 5.1 证明，删除方向上，`ε≤−b` 时分配曲线严格更高。等价地，添加方向上，`ε≥b` 时分配曲线严格更高。这个区间内泊松抽样的添加方向曲线为零。

**第 89 行替换**　对任意 `σ>0`，还需要证明添加方向上 `0≤ε<b` 的比较。这也给出删除方向上 `−b<ε≤0` 的比较。零点处的严格不等式还可以延伸到右边的一小段。

**第 101 行**

> (b) 对 Chua 等人的问题给出肯定的回答，对每个 `σ > 0` 和每个 `k` 都成立。(c) 是已知的（Che 和 Xu 的定理 6.2）。我们从定理 3 得到它的另一个证明。

**替换**　取 `k=1、ε=0`，两个方向都等于总变差距离。因此 (a) 已经回答了 Chua 等人的问题。(b) 还给出了零点右侧的区间。两个结论都适用于 `1≤k<T`。Che 和 Xu 的定理 6.2 已经给出了比 (c) 更强的结论。这里用 (b) 和定理 3(a) 另证 (c)。

**第 103 行**

> `k = 1` 的情况有另一个独立的证明：`tv_poisson_lt` 和 `allocation_dichotomy`。

**替换**　`k=1、ε=0` 时，通用证明直接使用 `tv_poisson_lt`。`allocation_dichotomy` 给出 `k=1` 时的零点右邻域、积分比较和一个反向点。

依据为 `KOutOfT.lean` 第 782 至 784 行和 Main.lean 第 46 至 50 行。

**第 112 至 114 行**

> 所以"重复加在同一步"把更多的概率推进 `A`。泊松抽样的多次使用分散在不同的步上，效率更低。
>
> 对使用次数求和，得到 `P_泊松(A) − N(A) ≤ qT · (P_分配(A) − N(A))`，而 `qT = 1`。
>
> `A` 对泊松抽样是最优的事件，对随机分配不是。所以不等式是严格的。

**替换**　把新的一次使用放在尚未使用的步骤上，事件 `A` 的概率至多增加 `TV(P_分配,N)`。使用两个不同步骤时，严格的反射不等式给出严格上界。泊松抽样恰好选中这两个步骤的概率为正。对使用次数取平均，得到 `TV(P_泊松,N) < qT · TV(P_分配,N)`。这里 `qT=1`。

TotalVariation.lean 第 537 至 541、564 至 567、597 至 601、805 至 842 行使用平移后的事件和总变差上界。原式本身可由通用的 `poisson_region_le` 推出。直接从反射求和得到的是总变差上界。固定事件的概率差与总变差之间还差一次取上确界。

**第 120 至 124 行**

> 每多用一步，`r_n(c)` 增加一点。对 `c` 积分以后，这个增量是一个**加权的初等对称和**。
>
> 加权的初等对称和满足牛顿不等式。它给出：增量的符号（相对一个水平线）最多改变一次。
>
> 在 `log L_泊松 ≤ 0` 的区域，一个代数不等式确定了改变的位置：从第 `k` 个增量开始，增量不超过零水平线。
>
> 二项分布的平均值是 `k`。所以平均以后，`E r_n(c) ≤ r_k(c)`，对每个 `c ≤ 0`。
>
> `ε ≤ 0` 的最优事件正好是 `log L_泊松 > ε`。这给出定理 2(a)。

**替换**　固定 `c≤0`。记 `d_j=r_{j+1}(c)−r_j(c)`。用光滑函数逼近事件的指示函数。每个增量都可以通过对噪声积分来计算。被积函数含有加权的初等对称和 `D_j`。在 `log L_泊松≤0` 的区域，代数不等式给出 `D_k≤D_0`。结合牛顿不等式并取极限，得到 `j<k` 时 `d_j≥d_k`，`k≤j<T` 时 `d_j≤d_k`。因此 `r_n(c)≤r_k(c)+(n−k)d_k`。二项分布的平均值是 `k`，所以 `E r_n(c)≤r_k(c)`。取 `c=ε`，这个事件对泊松抽样最优。还要证明分配可以选到严格更好的事件。`k=1、ε=0` 时直接使用上一节的严格比较。

参见 `KOutOfT.lean` 第 316 至 325、384 至 425、565 至 570、782 至 784、823 至 865 行。比较基准是第 `k` 项。全空间事件的增量可以全部为零。

**第 127 行**

> 对 `c > 0`，第 3 步不成立。这和定理 2(c) 一致。

**替换**　当 `c>0` 时，边界上的似然比为 `exp c>1`。这时无法直接使用第 3 步的代数不等式。

### 第 3 节的积分比较和已有工作

**第 135、137、143 行**

> 设各步的噪声独立（分布任意），或者噪声是相关的高斯噪声而且策略矩阵 `C` 满足 `CᵀC` 的每个元素都不小于 0。设 `q = k/T`。那么：
>
> (b) 对每个实数 `α ≥ 2`，随机分配的 `α` 阶 Rényi 散度不超过泊松抽样的。
>
> （Lean 里，(a) 对高斯噪声用曲线的形式写出；对任意噪声用等价的 `E (L − γ)₊²` 的形式写出。）

**第 135 行替换**　设 `q=k/T`。各步独立时，每一步使用记录后的分布都要对未使用时的分布绝对连续。记相应的似然比为 `ξ_t`。在未使用记录的分布下，它的均值为 1。(a) 要求每个 `ξ_t` 的二阶矩有限。(b) 要求相应的 `α` 阶矩有限。另一种情形是高斯模型。把噪声变换为标准高斯后，记各步的位移为矩阵 `C` 的列。要求 `CᵀC` 的元素都非负。

**第 137 行替换**　(b) 对每个满足条件的实数 `α≥2`，删除方向上有 `D_α(P_分配‖N)≤D_α(P_泊松‖N)`。

**第 143 行替换**　Lean 对高斯模型直接比较曲线积分。对各步独立的模型，Lean 比较 `E_N (L−γ)₊²`。这个期望等于 (a) 中相应积分的两倍。

Dominance.lean 第 438 至 441、481 至 484 行明确要求 `MemLp`。例如恒为零的噪声在平移一单位后与原分布互相奇异，似然比公式无法表示全部概率。使用扩展实数可以另行讨论无穷大的上界。原文的任意分布说法超出了这里的实数积分定理。

**第 145 行**

> `E (L − γ)₊` 就是 `δ`。定理 2 说它没有固定的次序。`E (L − γ)₊²` 有固定的次序。中间没有别的情况：codex 的纸面证明说明指数 2 不能变小。

**替换**　当 `γ>0` 时，`E_N (L−γ)₊` 是删除方向在 `ε=log γ` 处的曲线值。它的大小关系会改变。二次幂的比较对所有 `γ≥0` 成立。对每个 `1<p<2`，都存在高斯例子和正阈值，使 `p` 次幂的比较反向。最后这个结论来自纸面证明。

分配评审第 164 至 190、196 至 226 行区分了带阈值的幂函数和其他检验函数。这个反例也没有判定阈值固定为零时的 Rényi 比较。

**第 149、154 至 155 行**

> 一个集合函数 `F(S)` 叫**超模**的，意思是：集合越大，加一个新元素的增量越大。
>
> 令 `F(S) = E[φ'(L_分配) · ∏_{t∈S} ξ_t]`。右边的平均是 `E F(S_泊松) − E F(S_分配)`。
>
> **关键**：`F` 是超模的，因为 `φ'` 是凸的和不减的。所以第 4 步的差不小于 0。

**替换**　设 `A⊆B`，且 `i` 不属于 `B`。把 `i` 加入 `B` 的增量至少等于把它加入 `A` 的增量。满足这个条件的集合函数叫超模函数。

**第 154 至 155 行替换**　记 `L_S` 为固定使用步骤集合 `S` 时的似然比。令 `F(S)=E_N[φ'(L_分配) L_S]`。右边的平均为 `E F(S_泊松)−E F(S_分配)`。各步独立时，`L_S=∏_{t∈S}ξ_t`。利用独立性、均值为 1 和导数的凸性与单调性，可以证明 `F` 超模。在高斯模型中，证明还用到位移向量的内积非负。于是这个差非负。

参见 `Dominance.lean` 第 295 至 304 行和 GaussianDominance.lean 第 142 至 170 行。相关高斯位移的似然比含有交叉项。平方范数 `‖∑ᵢ aᵢ‖²` 一般不同于各个平方范数之和。

**第 157 行**

> 证明短。它不需要 `α` 是整数，也不需要噪声是高斯的。以前的证明展开 `L^α`，所以只能处理整数 `α`。

**替换**　各步独立时，这个证明允许满足矩条件的非高斯分布。Che 和 Xu 的定理 3.2 展开整数次幂，得到有限步数下的比较。他们的定理 4.3 还给出了一些实数阶的渐近结果。

**第 161 行**

> Che 和 Xu（arXiv 2609.01944，定理 3.2）证明了：高斯噪声、**整数**阶 `α ≥ 2`。他们列出的公开问题包括：O4（别的噪声）和 O5（实数阶）。定理 3 回答 O4 里各步独立的情况，和 O5 里 `α ≥ 2` 的部分。`3/2 ≤ α < 2` @@ORDER@@。`α < 3/2`、步数足够多时，他们已经证明次序是反的。

**替换**　Che 和 Xu 的定理 3.2 证明了高斯模型中整数阶 `α≥2` 的删除方向比较。该定理允许一般的负相依抽样，并要求位移向量的内积非负。O4 讨论高斯以外的情形。O5 讨论实数阶、一般负相依抽样和添加方向。定理 3 给出了独立似然比满足矩条件时的比较，也给出了随机分配在实数阶 `α≥2` 的比较。对于 `3/2≤α<2`，这一定理没有给出一般结论。Che 和 Xu 的定理 4.3 固定 `k=1`、正的 `σ` 和阶数 `α`。当 `T` 充分大时，在删除方向，`1<α<3/2` 时分配的散度更大，`3/2<α<4` 时分配的散度更小。

**第 163 行**

> O5 还问添加方向：他们的命题 7.1 只对 `k = 1`、整数 `α` 和 `T → ∞` 成立。定理 3(c) 对每个 `T`、每个 `k`、每个实数 `α ≥ 2` 成立。它从两个事实得到：定理 3(b)；"删除方向不小于添加方向"（`docs/单向定理与猜想12.md` 的定理 1，这里转换到 Rényi 散度）。所以用泊松抽样的 Rényi 会计，对随机分配的两个方向都是安全的。

**替换**　命题 7.1 固定 `k=1`、整数阶 `α≥2` 和 `σ>0`。当 `T` 充分大时，泊松抽样删除方向的 Rényi 散度可以控制随机分配的两个方向。在定理 3 的高斯模型中，(b) 和 (c) 把这个比较推广到每个有限的 `T`、`1≤k<T` 和每个实数阶 `α≥2`。这里还用到了高斯位移混合的添加方向散度不超过删除方向散度。

RenyiTwoSided.lean 第 226 至 235、276 至 289 行分别比较负次幂与正次幂、两个方向的最大值与泊松正次幂。第 138 行的方向正确。该结果和定理 1 的逐点添加方向比较使用不同的量。

**第 167 至 168、170 行**

> **定理 4。** 对 `ε ≥ 0` 和 `0 < h ≤ e^ε`，随机分配（每轮独立，`κ` 轮）的两个方向的 `δ` 都不超过
> `(1/(2h)) · ∫_{e^ε − h}^∞ H_{log t}(P_泊松‖N) dt`。
>
> 它从 `(x − c)₊ ≤ (x − c + h)₊² / (4h)` 得到。右边只用泊松抽样的曲线。这条曲线有成熟的计算方法。

**替换**　设各轮独立分配，共 `κ` 轮。取 `ε≥0` 和 `0<h≤e^ε`。在定理 3 的高斯模型中，两个方向的曲线都不超过 `(1/(2h)) · ∫_{e^ε−h}^∞ H_{log t}(P_泊松‖N) dt`。在定理 3(a) 的独立噪声条件下，删除方向也满足这个上界。证明使用 `(x−c)₊≤(x−c+h)₊²/(4h)` 和定理 3(a)。高斯模型还用到添加方向的曲线不超过删除方向的曲线。标准独立高斯模型可以用隐私损失的卷积计算右边。

**第 24、25、163、167、222 行的反例。** 取 `T=2、k=1`，每步独立抽取 `Pr(Z=n)=2^(−n−1)`，其中 `n≥0` 为整数。使用记录时加一。单步似然比在零点为零，在其余非负整数处为二，所有正阶矩有限。分配和泊松的似然比分别为 `(ξ₁+ξ₂)/2` 和 `(1+ξ₁)(1+ξ₂)/4`。无记录时 `(0,0)` 的概率是 `1/4`，分配后为零。因此分配的添加方向 Rényi 散度为无穷大。泊松似然比在 `[1/4,9/4]` 内，两个方向的散度都有限。取 `ε=log 4、h=1`，积分从 3 开始，右边为零，分配的添加方向曲线恰为 `1/4`。这也解释了 GaussianDominance.lean 第 376 至 385 行和 Dominance.lean 第 492 至 497 行的条件差别。

**第 174、202 行的表头**

> 随机分配的真值（蒙特卡洛）

**替换**　随机分配的 `ε` 估计值（蒙特卡洛）

**第 181 行**

> 第四行：arXiv 2502.08202 的上界给出 0.237。

**替换**　第四行取 `k=1、q=1/T`。使用 arXiv 2502.08202v4 定理 4.6 的删除方向上界，数值估计得到 `ε≈0.237`。

用 verify_numbers.py 调用文档配套的离散化函数，得到 `0.237218`。这个数值可以复现。原论文的定理还允许选择其他泊松抽样率。

**第 183 行**

> 如果只有一轮标准的 balls-in-bins，直接用它们更好。定理 4 的用处是：它是一个封闭的定理；它对相关噪声和下面的患者级也成立。噪声很小、步数很少的时候，定理 4 比较松。

**替换**　一轮标准的 balls-in-bins 可以直接计算分配曲线。定理 4 用泊松曲线给出上界。它也适用于定理 3 的相关高斯模型。第 4 节给出患者级的扩展。这个上界有时会比较宽松。

### 第 4 至 5 节的适用范围

**第 189、191 至 192 行**

> 随机分配把每条记录独立地分到各步。
>
> 这些数在各步之间**互相依赖**。所以隐私曲线不是乘积。`m` 大的时候，直接计算很贵。
>
> 各步独立。每步的记录数是二项分布 `Bin(m, k/T)`。所以曲线是一维计算的乘积。

**替换**　每轮中，各条记录独立选择各自的 `k` 个步骤。同一轮各步的记录数之和固定为 `mk`。这使联合分布的计算更复杂。泊松抽样时，各步的记录数独立，分别服从 `Bin(m,k/T)`。在标量模型中，各步输出的联合分布是乘积分布。可以用隐私损失的卷积计算整条曲线。

**第 194、196 行**

> **定理 5。** 设患者有任意多条记录。每轮把每条记录独立地分到 `k` 步。梯度是任意维的向量，长度不超过 `C`，可以依赖以前的所有输出。那么患者级的两个方向的 `δ`，都不超过定理 4 右边的数，其中泊松抽样的每一步用二项分布的记录数。
>
> 右边是乘积：`samplerLaw_poisson_eq_pi`。

**替换**　设患者有有限的 `m` 条记录。各轮和各条记录独立分配。每轮每条记录均匀选择 `k` 步，每个步骤执行一次。各步加入独立高斯噪声，标准差为 `σ>0`。每条记录的梯度是有限维向量，长度至多为 `C`，可以是历史输出的可测函数。加入或移除患者时，其他记录沿用相同的抽样规则和更新函数。定理 4 的积分上界适用于两个方向。上界中的泊松模型在每一步使用标量位移 `C·B`，其中 `B∼Bin(m,k/T)`。

**第 196 行替换**　`samplerLaw_poisson_eq_pi` 说明，当每轮的每个步骤至多执行一次时，上界中的泊松输出服从乘积分布。

Adaptive.lean 第 28 至 32、381 至 397、455 至 468、523 至 528 行。步骤顺序的单射条件用于乘积分解。一般积分上界本身允许重复访问。

**第 198 行**

> "患者"可以换成任何受保护的组。所以定理对多重分组里的每个组成立，只要用那个组的记录数。

**替换**　对每个固定的受保护组，可以分别比较加入和移除该组时的输出。只要其余记录仍满足定理 5 的条件，就可以使用该组的记录数计算上界。

**第 210、212 行**

> "一般群组转换"的做法是：先算一条记录的泊松抽样的隐私，再用一般的群组隐私公式转换到 `m` 条记录。
>
> 组小、步数少的时候，一般群组转换和定理 5 差不多，有时更好。组大、轮数多的时候，定理 5 更好，但是改进是百分之几，不是几倍。定理 5 比泊松抽样的直接计算只多 2% 到 5%。

**替换**　“一般群组转换”这一列使用泊松抽样的单条记录保证。它给出泊松抽样的群组上界。定理 5 给出随机分配的群组上界。两列对应的抽样方法不同。在表中五个例子里，定理 5 的 `ε` 估计值比直接计算的患者级泊松结果高约 2% 至 5%。

patient_allocation_bound.py 第 3 至 7、84 至 98 行使用 `k=1、C=1`。按表格显示值，差幅依次约为 4.79%、4.65%、2.25%、2.08%、2.18%。这些数字没有建立一般的优劣关系。第 214 行对已有标量化引理的归属与 `Adaptive.lean` 第 15 至 20 行一致。

**第 220 至 222 行**

> 不要写"随机分配至少和泊松抽样一样私密"。定理 1 说：在添加方向，它对每个 `ε ≥ 0` 都是错的。
>
> 不要用泊松抽样的 `δ(ε)` 直接代替随机分配的 `δ(ε)`。定理 4 给出正确的修正。修正不大。
>
> 如果用 Rényi 会计，而且阶 `α ≥ 2`，用泊松抽样的值代替是正确的。定理 3(b) 和 (c) 说明了这一点，对两个方向都成立。

**替换**　在定理 1 的一轮高斯模型中，添加方向上，分配曲线对每个 `ε≥0` 都严格更高。两个方向取最大值后，零点附近也有严格差距。定理 4 在其高斯条件下给出双向上界。上界的宽松程度因参数而异。对实数阶 `α≥2`，在定理 3 的高斯模型中，泊松抽样删除方向的 Rényi 散度可以控制分配的两个方向。对一般独立似然比，(b) 给出删除方向的比较。

定理 4 的原始右端至少为 `E_N[(L_泊松−e^ε)₊²]/(4e^ε)`。固定 `T,k,ε`，独立高斯模型下 `E_N L_泊松² = (1+q²(exp(1/σ²)−1))^T`。当 `σ` 趋于零时，此二阶矩趋于无穷大。因为 `L²≤2(L−e^ε)₊²+2e^(2ε)`，即使优化 `h`，原始右端也可能任意大。

### 第 6 节的已有结论与新颖性

**第 230 行**

> 整数阶 `α ≥ 2`、高斯噪声的 Rényi 比较

**替换**　Che 和 Xu 的定理 3.2 已证明高斯模型下整数阶 `α≥2` 的删除方向比较。它允许负相依抽样，要求 Gram 矩阵各项非负。命题 7.1 还给出 `k=1`、固定阶数和噪声、步数充分大时的双向上界。

**第 231 行**

> 用相同抽样率给随机分配一个 `δ` 上界（另一种形式，系数约 1.58）

**替换**　Feldman 和 Shenfeld 的定理 4.6 已给出 `k=1` 的泊松分解上界。取 `q=1/T` 时，删除方向的系数随 `T` 增大趋近 1.58。两个方向各有自己的系数和阈值变换。

见 2502.08202v4 第 578 至 597 行。删除方向的系数为 `1/(1−(1−1/T)^T)`。

**第 232 行**

> "RDP 保证总是更好"（没有给出证明）

**替换**　Dong、Chen 和 Özgür 讨论了均衡迭代抽样和泊松抽样的 Rényi 保证。现有文献核查记录将该比较列为数值观察。

这项归属来自本地文献核查记录第 41 行。所指定的两篇比较论文不能核实这句中文是否逐字对应 2503.03043 的原文。

**第 235 至 238 行**

> 存在实数 `ε`（可以是负数），使随机分配更差
>
> `σ` 足够小时，`ε = 0` 处随机分配更差
>
> 添加方向，`ε ≥ T log(1/(1−q))` 时随机分配更差
>
> 定理 2(c)：`ε` 足够大时随机分配更好

**第 235 行替换**　Chua 等人的定理 D.1 证明，`k=1` 时，删除方向的两条曲线在实数轴上各有严格更高的点。

**第 236 行替换**　Che 和 Xu 的命题 5.3 证明，对固定的 `T、k、ε≥0`，噪声充分小时，删除方向的分配曲线严格更高。备注 5.5 讨论了 `ε=0` 时的双向比较。

**第 237 行替换**　命题 5.1 已证明，删除方向在 `ε≤T log(1−q)` 时、添加方向在 `ε≥−T log(1−q)` 时，分配曲线严格更高。

**第 238 行替换**　定理 2(c) 给出一个正的反向点。Che 和 Xu 的定理 6.2 已证明，对每个 `1≤k<T`，删除方向上所有充分大的 `ε` 都有这个次序。Chua 等人的定理 3.4 已给出 `k=1` 时充分大阈值的双向结论。

**第 239 至 240 行**

> 定理 3：实数阶 `α ≥ 2`、任意噪声、积分曲线、有限 `T` 的两个方向
>
> 没有找到更早的证明。撞车风险：中到高
>
> 定理 1（所有 `ε ≥ 0`）、定理 2(a)(b)：对所有 `σ`、`T`、`k`
>
> 没有找到更早的证明。撞车风险：中

**第 239 行替换**　定理 3 在独立似然比满足矩条件时，比较删除方向的曲线积分和实数阶 `α≥2` 的 Rényi 散度。在所述高斯模型中，它还给出有限步数的双向 Rényi 上界。所核对的两篇论文没有给出这些完整结论。

**第 240 行替换**　定理 1 和定理 2(a) 把命题 5.1 的严格次序扩展到整个添加方向 `ε≥0` 和删除方向 `ε≤0`。定理 2(b) 还包括零点右边的一段区间。这些结论适用于每个 `σ>0、1≤k<T`。所核对的两篇论文没有给出这个范围的证明。

**第 243 行**

> 原定理没有给出这一点：它的 `ε` 可以是负数，而且原文把 `ε ≥ 0` 列为公开问题。

**替换**　Chua 等人的定理 D.1 只保证删除方向在某个实数处严格更高。这个点可以远离零。附录末尾问的是，两个方向取最大值后，能否总在某个非负的 `ε` 处得到严格反向比较。

2602.17284 第 1651 至 1659 行确实提到了零点极限。即使知道一个非负见证，也不能单凭这一点推出零点附近的次序。

**第 245、247 至 249 行**

> **仍然公开的问题。**
>
> 两条曲线是不是只相交一次？这是 2609.01944 的猜想 6.3。
>
> `3/2 ≤ α < 2` 时的次序。
>
> 多轮时的逐点比较。

**替换**　本文定理没有解决的几个问题

1. 在一轮高斯模型的删除方向，两条曲线是否只有一个交点，且分配曲线在交点前严格更高、交点后严格更低？这是 Che 和 Xu 的猜想 6.3，也是 O1。
2. 在一般有限步数的高斯模型中，`3/2≤α<2` 时，删除方向的 Rényi 散度能否保持同样的次序？这是 O5 的一部分。
3. 各轮独立分配时，定理 1 和定理 2(a)(b) 的严格比较能否推广到多轮？
