> Note for this repository: this is the original text of the review. The files in `scratch/` and other working files that it names are not in this repository. Links to them were removed. The findings were applied after the review.

[审查报告](codex_night2_lean_review2_full.md) · Lean 公理检查结果

25 项声明中，16 项通过，6 项需要调整措辞，3 项存在论文模型与 Lean 定义之间的差距。

- `PrivateSampler` 缺少 Markov 核对输入的可测性条件。
- `gaussian_optimal_iff` 证明指数矩最优性，论文第七节询问统计检验功效。
- 中文文档中的一般噪声双向上界存在反例。报告包含具体计算和逐句替换文字。

全部公理检查通过，仅依赖 `propext`、`Classical.choice` 和 `Quot.sound`。

所有新增文件均位于 `scratch/codex_night2g/`。未修改项目源码或文档。