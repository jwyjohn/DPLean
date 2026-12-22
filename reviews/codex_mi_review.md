1. MAJOR. MutualInformation.lean:187–196, docs/洗牌与缓冲区猜想.md:158. Conditional mutual information.

`lintegral_mutualInfo_shuffleKernel_le` accepts an arbitrary family η, including nonmeasurable families. Mathlib's `lintegral` is a lower integral. The docstring's identification with conditional MI needs additional regularity.

Counterexample. Let U be uniform on [0,1], B a fair sign, X₁=(U,B), X₂=(U,0). Let Q be the product of fair signs indexed by [0,1], with the product σ-algebra. Define dK(u,b)/dQ = 1 + b yᵤ/2. This is a measurable log 3-DP kernel. Every measurable output event depends on countably many coordinates. Consequently the shuffled reports are independent of (U,B) under the joint law. Yet for every fixed u the conditional channel reveals information about B through coordinate u.

Restrict the docstring's identification to standard Borel spaces. Replace the documentation with:

“在标准 Borel 空间中，取给定 X₋₁ 时 X₁ 的正则条件分布，再对 X₋₁ 取平均，就得到条件互信息的同一个上界。用户的数据可以相关。Lean 证明了积分上界，没有证明这个积分等于条件互信息。”

2. MAJOR. docs:178,186. “旧定理能推出的最好的界” is false.

Write E=exp(ε₀). The displayed third column correctly evaluates

min{ε₀ E²(E−1)/[(E+1)²n], log(1+(E−1)/n)}.

Even the [2021 clone theorem](https://arxiv.org/abs/2012.12803) alone yields a better conversion from pairwise KL to MI. Put f(t)=t log t−t+1 and g(t)=t−1−log t. Since g/f decreases and the likelihood ratio against the output marginal is at most E, the averaged reverse KL is at least g(E)I/f(E). Adding forward and reverse KL gives the averaged pairwise KL. Hence

I ≤ E f(E)/[(E+1)n].

At ε₀=1, n=1000 this gives 0.000731059, below the displayed 0.000918.

Replace the heading with “从两个已有结果推得的上界的较小值”.

Replace the explanation with “第三列取两个上界的较小值。记 E = exp(ε₀)。两个上界分别是 ε₀E²(E−1)/[(E+1)²n] 和 log(1+(E−1)/n)。这两个公式由我们从已有结果推导得到。”

3. MAJOR. README.md:134, docs:16,151,164, MutualInformation.lean:7–10. The protocol and input quantifiers need precision.

The README and section 0 omit the conditioning or fixed-background qualification. Unconditional MI can stay positive as n grows when all inputs equal the same random bit. The product law also requires independent local randomness. With shared fair randomness U, two users reporting Xᵢ XOR U each satisfy marginal 0-DP, yet equality of their reports reveals X₁ when X₂=0.

Replace the setting with “全部用户使用同一个非自适应的 ε₀-DP 本地随机化器。给定全部输入，各条报告相互独立。洗牌采用独立的均匀随机排列。”

For README and section 0 use “固定其他用户的输入后，目标用户的输入与洗牌后的全部报告之间的互信息有一个对每个 n 都成立的上界。”

Append to the lower bound “目标用户的输入在两个非空白符号上均匀分布。其他用户的输入都固定为空白。”

4. MINOR. CloneKL.lean:7–10,453–457, docs:174. The adaptive MI theorem requires `κ` and `hκ`. Measurability in history and pointwise DP alone do not ensure measurability in the input. For n=1, two distinct randomized-response rows on an input space with the trivial σ-algebra already illustrate the issue.

“固定其他用户的输入。若洗牌输出的分布随目标用户的输入可测变化，互信息也满足这个上界。”

5. MINOR. docs:171. The likelihood ratio is an arithmetic mean in the augmented experiment. The actual observer need not know the blanket positions.

“令 N−1 服从 Bin(n−1,γ)。额外公布其他用户中没有使用公共部分的报告的位置。以剩下的 N 条报告都来自归一化公共分布为参照，似然比等于 N 个单条报告似然比的平均值。”

6. MINOR. docs:160,191. Strict comparisons require ε₀>0. The capacity claim for small n is too broad. At n=2, ε₀=0.1, D gives 0.000775606 and the single-report capacity bound gives 0.001249826.

“固定 ε₀ > 0。当 n 充分大时，第二个上界更小。”

“当 n = 1 且 ε₀ > 0 时，单条报告的容量上界更小。它等于 ε₀/(e^{ε₀}−1) − 1 + log((e^{ε₀}−1)/ε₀)。”

7. MINOR. MutualInformationTight.lean:6–11,29–36,363–367. State k≥1 and explicitly take the positive part of the lower bound. At k=0 both measures are zero. At k=6, E=20, n=1 the raw expression is −0.0192533 and `ENNReal.ofReal` gives zero. The theorem is valid.

8. MINOR. BlanketShuffle.lean:8,52,347. Include [Gascón](https://arxiv.org/abs/1903.02837) in the author list. `shuffleRun_const` requires independence from both position and history. `klDiv_shuffleLaw_le` assumes γQ≤K i for every user, including i₀. BlanketMoments.lean:17,22 should specify the empty mean convention and the intended m-element index set for `binWeight`. CloneKL.lean:253 should specify 0≤x<1.

Novelty and improvements

The cautious novelty wording in section 3 is fair. I found no earlier statement of the full D, its finite-n lower bound, or E for all adaptive randomizers. [Su, Cheng and Wang](https://arxiv.org/abs/2511.15051) already ask the nonasymptotic question and give the kRR asymptotic example. The absolute leading constant follows readily from that example in the small-ε₀ limit. The finite-n statement is stronger. The November local PDF confirms the separate-manuscript announcement. I could verify the April version only through the supplied research notes.

Two improvements follow on paper.

• BlanketMoments.lean:538–590. Replace the second multiplier by

1 + 2a + 4a²(n+1)/(n+2).

Use (N−1)/N³ ≤ 1/[N(N+1)] directly. This removes the factor 2 on s², where s is the single-report variance. Then (1−γ)/3+s ≤ γ(E−1), using s≤(1−γ)(Eγ−1). Retain the original third denominator. The result strictly improves the second branch for ε₀>0.

• D extends to adaptive randomizers admitting measurable blanket laws Qₜ(h) with γQₜ(h)≤Rₜ(d,h)≤EγQₜ(h) for one common deterministic γ. After exposing the nonblanket positions and identities, each active likelihood ratio has conditional mean one and lies in [γ,Eγ]. Iterated convexity replaces these ratios by independent endpoint variables with the same mean. Both D bounds follow. General adaptive DP does not ensure this common γ.

Checks passed

• All six source files passed `lake env lean`. All 34 public declarations and `stronger_clone` depend only on `propext`, `Classical.choice`, `Quot.sound`.

• `mutualInfo` is standard MI in nats for probability inputs and Markov kernels. `shuffleLaw` is the uniform permutation mixture of independent reports. `shuffleKernel` updates exactly i₀. Both KL tools have the correct direction and handle infinity correctly.

• D follows from Var(r)≤(1−γ)(Eγ−1)≤γv and E[1/N]≤1/(nγ), followed by Jensen or the fourth-moment inequality. The lower bound has the correct second and third moments. For k=2, τ²/(2v) tends to 1/2 as ε₀ decreases to zero. The same ε₀ works for every n.

• E follows by conditioning on the clone count and bounding KL by ε₀ tanh(ε₀/2)/N. The twofold comparison is correct by tanh(ε₀/4)≤ε₀/4. The user-specific randomizer counterexample is valid. Tagged binary randomized response gives 0.110944 nats at ε₀=1 against D's 0.00228562 at n=100.

• All 15 numerical entries round correctly. Tested 12,480 random channels, 540 blankRR cases and 400 adaptive protocols, including ε₀ up to 100. No bound violations. The m=0, ε₀=0, γ=1 and empty-type cases introduce no defect in the main theorems.