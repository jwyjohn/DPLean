> Note for this repository: this is the original text of the review. `CLAIM.md`, `BLUEPRINT.md`, `BLUEPRINT2.md` and the files in `scratch/` are working files. They are not in this repository. The findings were applied after the review.

## Findings

1. **Major. `docs/洗牌与缓冲区猜想.md:250`**  
   Averaging `T` requires the marginal output distribution. Using another fixed input can give `2/3 > C* = 4/9` at `E = 3`. Replace the opening with

   > 在有限字母表上，`P` 是给定 `X₁` 时的洗牌输出分布，`P'` 是对 `X₁` 取平均得到的输出分布。对 `KL(P ‖ P')` 取平均就得到互信息。我们求相应的 `T` 的平均值的上确界。

2. **Major. `README.md:5`**  
   The English summary omits essential restrictions. Replace the mutual information clause with

   > the exact leading constant for each fixed ε₀ ≥ 0 and two-sided bounds for n ≥ 2 on the supremum of one user's mutual information with the shuffled reports over finite alphabets, with the other inputs fixed and all users independently applying the same nonadaptive ε₀-DP local randomizer

3. **Major. `docs/洗牌与缓冲区猜想.md:15`**  
   The buffer claim exceeds [Conjecture 9.1](https://arxiv.org/pdf/2404.16706#page=71) and its Lean refutation. Replace the conjecture cell with

   > 次数为 `O(log n)` 的有理函数可以同时满足猜想中的两个均方误差上界 `1/n`

4. **Moderate. `docs/洗牌与缓冲区猜想.md:221`, `ChainLift.lean:6`, `SharpBoundChain.lean:9,10`**  
   At `E = m = 3`, the new error is 38 and the original error is 4. Replace the comparison with

   > 固定 `E > 1`，当 `m` 趋于无穷时，新旧误差项的比值趋于 `1/E`。固定 `m ≥ 3`，当 `E` 增大时，新误差项按 `E³` 增长，原误差项按 `E²` 增长。

5. **Moderate. `README.md:134,138`, `docs/洗牌与缓冲区猜想.md:315`**  
   The numerical comparison requires `worstInfo_le_chain`. [Theorem 14](https://arxiv.org/pdf/2511.15051#page=16) uses a different constant from April's Theorem 17. November's Theorem 5.1 concerns position leakage, while Theorem 5.2 concerns message leakage.

6. **Minor. `docs/洗牌与缓冲区猜想.md:213,235,241,252,257,355`, `SignedLiftMoment.lean:290,291`**  
   Remaining qualifications concern attainment, positive privacy parameters, measurable spaces and integrability.

Complete replacement text for all findings (local file, not included)

## Verdict

**Lean passes. Documentation requires revision.**

All three requested `#print axioms` checks returned exactly `[propext, Classical.choice, Quot.sound]`. The definitions, casts, normalization and `3 ≤ m` hypotheses are correct. Junk values outside the intended domain cannot affect the theorems.

Both numerical tables pass, including all five thresholds **7, 17, 243, 2288, 18088**, the 18.5% reduction and the 0.6% gap.

The previous binary-alphabet, supremum, `shuffleChi` and measurability findings are substantially repaired. The qualified novelty claims remain defensible. I verified the November PDF directly and relied on the repository's research notes for the April version.

All 3,885 compiled theorem declarations passed the independent axiom check. No project files were modified.