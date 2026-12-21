# 多重分组证明填补 DP 大模型训练的单位空白

2023–2026 年的顶会论文已经给出了**单一隐私单位**的紧会计。记录级 DP-SGD 有 Poisson 采样的紧主导对。用户级有两种做法：Charles 等人对"按样本采样"（ELS）给出 Binom(k,p) 高斯混合，对"按用户采样"（ULS）给出 Bern(q) 高斯混合，两者都是紧的（[来源](https://arxiv.org/html/2407.07737v1)）。但是，笔记没有找到任何论文让**一次训练同时对多个可以重叠的单位**（记录、用户、机构、标注者）分别给出保证。笔记也没有找到 2023–2026 年的顶会论文在"高斯噪声 + T 步组合"的 DP-SGD 中处理**采样单位和保护单位不同**的情况。最接近的已有工作是 Bun 等人在 FORC 2022 的结果。它只覆盖纯 ε、单次发布和不放回的聚类采样，并证明聚类变大时放大消失（[来源](https://drops.dagstuhl.de/storage/00lipics/lipics-vol218-forc2022/LIPIcs.FORC.2022.1/LIPIcs.FORC.2022.1.pdf)）。后训练论文普遍假设"一个人只在一个阶段或一个分区"，Wu 等人（ICLR 2024）明确写出了这个假设，并把"一个用户进入多个阶段"留作未处理的情况（[来源](https://arxiv.org/html/2310.16960v2)）。审计论文没有在一次训练中同时审计两个单位。机器检查方面，笔记没有找到 GDP 组合定理、精确采样放大或 DP-SGD 的完整机器证明。最接近的是 SampCert（PLDI 2025，离散域、纯 DP 和 zCDP）和 Sato 的 Isabelle 草稿（2026，RDP，粗糙的子采样界）（[来源](https://arxiv.org/html/2412.01671v3)，[来源](https://arxiv.org/pdf/2610.25636)）。所以，现有 Lean 4 库中的"多重分组"结果正好落在这些空白上。对一篇 ACL 投稿，本报告推荐三个角度，按优先级排列：(1) 载体效应：按用户、文档或机构采样时，细单位的 ε 放大会消失；(2) 一次训练、多个单位的证书；(3) 后训练多阶段流水线中"一个用户进入多个阶段"的精确会计。每个角度都有接近的已有工作，所以投稿必须写清差异：高斯/GDP 曲线、T 步组合、精确（iff）陈述和机器检查。

## 本报告用三种标记区分事实的来源

本报告先定义固定用词。**隐私单位**是 DP 保证要保护的数据块，例如一条记录或一个用户的全部数据。**分组**是把数据集分成块的一种方式。块可以重叠。**多重分组**是同时考虑多种分组，例如按记录、按用户、按医院。**相邻关系**说明两个数据集怎样不同。本报告用三种相邻关系：**加删**（AR，加入或删除一个单位）、**替换**（RP，替换一个单位）、**置零**（zero-out，把一个单位的贡献换成零）。**主导对** (P,Q) 指：对所有 ε，机制的隐私曲线 δ(ε) ≤ H_{e^ε}(P‖Q)，其中 H_{e^ε}(P‖Q) = sup_S P(S) − e^ε Q(S) 是"曲棍球散度"。**紧**指存在一个实例使等号成立。**权衡函数** T(P,Q)(α) 是第一类错误不超过 α 时第二类错误的最小值。**μ-GDP** 指 T ≥ G_μ，其中 G_μ(α) = Φ(Φ⁻¹(1−α) − μ)。**采样单位**是每一步被随机选入批次的块。**保护单位**是相邻关系中改变的块。**载体**是被采样的粗单位；细单位"坐在"载体上。

本报告用三种标记区分来源。**【论文】**表示论文自己陈述的结果。**【推导】**表示笔记作者自己的推导，论文没有陈述。**【开放】**表示开放问题，或者笔记在定向搜索后没有找到相关工作（这是"没有找到证据"，不是"证明不存在"）。本报告保留笔记中的全部核实标记：**【未核实】**（没有对照原始来源确认）、**【复述】**（由抓取工具转述，不是逐字引用）、**【需复核】**（文本层有乱码或疑似印刷错误）。论文表中标"笔记只记录姓"的行，笔记只记下了作者的姓；若该行出现全名，全名由本报告补充，没有经过笔记核实，引用前应在原页面核对。

## 方向一：用户级的紧会计已经存在，多个单位同时保护还没有人做

### 主要论文

| 标题 | 作者 | 会议与年份 | URL |
|---|---|---|---|
| Mind the Privacy Unit! User-Level Differential Privacy for Language Model Fine-Tuning | Lynn Chua, Badih Ghazi, Yangsibo Huang, Pritish Kamath, Ravi Kumar, Daogao Liu, Pasin Manurangsi, Amer Sinha, Chiyuan Zhang | COLM 2024 | [arXiv 2406.14322](https://arxiv.org/abs/2406.14322) |
| Fine-Tuning Large Language Models with User-Level Differential Privacy（发表题目：Learning with User-Level Differential Privacy Under Fixed Compute Budgets） | Zachary Charles, Arun Ganesh, Ryan McKenna, H. Brendan McMahan, Nicole Mitchell, Krishna Pillutla, Keith Rush | arXiv 2024；ICML 2024 workshop（TF2M）；笔记记录发表于 IEEE SaTML 2025，但只通过一条引用和 Google 博客的 IEEE Xplore 链接确认，arXiv 页面没有写会议 | [arXiv 2407.07737](https://arxiv.org/abs/2407.07737)；[Google 博客](https://research.google/blog/fine-tuning-llms-with-user-level-differential-privacy/) |
| Tight Group-Level DP Guarantees for DP-SGD with Sampling via Mixture of Gaussians Mechanisms | Arun Ganesh | arXiv 2024（arXiv 页面没有列出同行评审会议） | [arXiv 2401.10294](https://arxiv.org/abs/2401.10294) |
| Unified Mechanism-Specific Amplification by Subsampling and Group Privacy Amplification | Jan Schuchardt, Mihail Stoian, Arthur Kosmala, Stephan Günnemann | NeurIPS 2024（arXiv 注释 "Accepted at NeurIPS 2024"；不是 ICLR 2024） | [arXiv 2403.04867](https://arxiv.org/abs/2403.04867) |
| Calibrating Noise for Group Privacy in Subsampled Mechanisms | Yangfan Jiang, Xinjian Luo, Yin Yang, Xiaokui Xiao | PVLDB 2025（据 arXiv 注释） | [arXiv 2408.09943](https://arxiv.org/abs/2408.09943) |
| User-Level Differential Privacy With Few Examples Per User | Badih Ghazi, Pritish Kamath, Ravi Kumar, Pasin Manurangsi, Raghu Meka, Chiyuan Zhang | NeurIPS 2023 | [arXiv 2309.12500](https://arxiv.org/abs/2309.12500) |
| User-level Differentially Private Stochastic Convex Optimization: Efficient Algorithms with Optimal Rates | Hilal Asi, Daogao Liu | AISTATS 2024 | [PMLR](https://proceedings.mlr.press/v238/liu24g.html) |
| User-level Private Stochastic Convex Optimization with Optimal Rates | Raef Bassily, Ziteng Sun | ICML 2023（笔记只读了摘要的搜索摘要，没有读定理原文） | [PMLR](https://proceedings.mlr.press/v202/bassily23a.html) |
| Faster Algorithms for User-Level Private Stochastic Convex Optimization | Andrew Lowy, Daogao Liu, Hilal Asi | NeurIPS 2024（只读了摘要） | [arXiv 2410.18391](https://arxiv.org/abs/2410.18391) |
| A Huber Loss Minimization Approach to Mean Estimation under User-level Differential Privacy | Puning Zhao, Lifeng Lai, Li Shen, Qingming Li, Jiafei Wu, Zhe Liu | NeurIPS 2024 | [NeurIPS](https://papers.nips.cc/paper_files/paper/2024/hash/ead8e195df586b9e7c10fcd114a6b9d1-Abstract-Conference.html) |
| Private Mean Estimation with Person-Level Differential Privacy | Sushant Agarwal, Gautam Kamath, Mahbod Majid, Argyris Mouzakis, Rose Silver, Jonathan Ullman | 会议可能是 SODA 2025【未核实】 | [arXiv 2405.20405](https://www.arxiv.org/abs/2405.20405) |
| Algorithms with More Granular Differential Privacy Guarantees | Badih Ghazi, Ravi Kumar, Pasin Manurangsi, Thomas Steinke | ITCS 2023 | [DROPS](https://drops.dagstuhl.de/opus/volltexte/2023/17557/) |
| Uldp-FL: Federated Learning with Across-Silo User-Level Differential Privacy | Fumiyuki Kato, Li Xiong, Shun Takagi, Yang Cao, Masatoshi Yoshikawa | PVLDB vol. 17 (2024) | [PVLDB PDF](https://www.vldb.org/pvldb/vol17/p2826-kato.pdf) |
| Subject Granular Differential Privacy in Federated Learning | Virendra J. Marathe, Pallika Kanani, Daniel W. Peterson, Guy Steele Jr. | arXiv（没有列出会议） | [arXiv 2206.03617](https://arxiv.org/abs/2206.03617) |
| Controlled privacy leakage propagation throughout overlapping grouped learning | Shahrzad Kiani, Franziska Boenisch, Stark C. Draper | IEEE JSAIT 2024 | [arXiv 2503.04054](https://arxiv.org/abs/2503.04054) |
| It's My Data Too: Private ML for Datasets with Multi-User Training Examples | Arun Ganesh, Ryan McKenna, H. Brendan McMahan, Adam Smith, Fan Wu | ICML 2025 | [PMLR](https://proceedings.mlr.press/v267/ganesh25a.html) |
| Granularity is crucial when applying differential privacy to text: An investigation for neural machine translation | Doan Nam Long Vu, Timour Igamberdiev, Ivan Habernal | Findings of EMNLP 2024 | [ACL Anthology](https://aclanthology.org/2024.findings-emnlp.29/) |
| What Does it Mean for a Language Model to Preserve Privacy?（背景，2022） | Hannah Brown, Katherine Lee, Fatemehsadat Mireshghallah, Reza Shokri, Florian Tramèr | FAccT 2022 | [arXiv 2202.05520](https://arxiv.org/abs/2202.05520v2) |

### 主要定理

| 论文 | 定理与公式【论文】 | 假设 | 相邻关系 | 是否紧 |
|---|---|---|---|---|
| Chua 等人 COLM 2024 | 没有编号定理。论文引用的朴素转换（Vadhan 2017）：(ε,δ)-DP 且每个用户 ≤ k 条记录 ⇒ (kε, δ·(e^{kε}−1)/(e^ε−1)) 用户级 DP。终版改用 Ganesh (2024) 的混合高斯会计。用户级算法：用户平均梯度 g_{t,i} = (1/k′_i)Σ_j ∇ℓ，再裁剪到 C，再加 N(0,σ²C²I) | 会计假设 Poisson 采样，实现用 shuffle，所以结果只"在相对意义上"有信息 | 加删一个用户的全部文本 | 朴素转换不紧 |
| Charles 等人，Thm 1 与 Thm 3（ELS） | δ(ε) = H^sym_{e^ε}( N(0,σ²)^{⊗T}, N(Binom(G,p),σ²)^{⊗T} )，其中 N(Binom(K,p),σ²) = Σ_c Pr[Binom(K,p)=c]·N(c,σ²) | Poisson 样本采样；每用户 ≤ G 条 | 加删一个用户 | 紧：对任何 δ′ < δ(ε) 都有实例违反 (ε,δ′) |
| Charles 等人，Thm 2（ULS） | δ(ε) = H^sym_{e^ε}( N(0,σ²)^{⊗T}, N(Bern(q),σ²)^{⊗T} ) | 用户以概率 q 被选中；用户平均梯度裁剪到 C | 加删一个用户 | 紧 |
| Charles 等人，Lemma 1 与 Conjecture 1 | 对整数 Rényi 阶 α，噪声 Kσ 的 ELS 至少和噪声 σ 的 ULS 一样私密。猜想：(ε,δ) 下 σ_ELS ≤ K·σ_ULS 对所有 ε,δ,T,p,K 成立 | G_ULS = G_ELS = K，p = q | 加删一个用户 | (ε,δ) 版本【开放】 |
| Ganesh 2024，Thm 3.1 与 3.3 | P = N(0,σ²)，Q = Σ_j Pr[Binom(k,q)=j]·N(j,σ²)，每步一次，组合 T 次。固定批大小时用 2 × Hypergeom(B, n+k, k) | Poisson（3.1）或固定批（3.3）；证明假设所有梯度范数 ≤ L，所以裁剪不起作用 | 加入至多 k 条 / 删除至多 k 条 | "除离散化误差外"紧，前提是公开每一次迭代 |
| Schuchardt 等人 NeurIPS 2024，Thm 3.7 与 3.8 | 高斯情形：Ψ_α ≤ Ψ_α( Σ_{i=1}^{K₋+1} N(·∣i−1, σ/L₂)·Binom(i−1∣K₋,r) ‖ Σ_{j=1}^{K₊+1} N(·∣−(j−1), σ/L₂)·Binom(j−1∣K₊,r) )；K₊ = 0 时退化为 Ganesh 的主导对 | Poisson 率 r；Ψ_α 包括曲棍球散度和 Rényi 散度 | 插入 K₊、删除 K₋；也有替换与图上的相邻 | 在"机制特定"意义下紧（App. M.3） |
| Jiang 等人 PVLDB 2025，Thm 4.1 | τ_m(α) = (1/(α−1)) log Σ_{k=0}^m C(m,k)(1−q)^{m−k}q^k exp((α−1)αk²/(2σ²))；Lemma 4.1：k 个邻居的敏感度 ≤ kC | Poisson | m 条记录加删（无界）或替换（有界） | 渐近最优（与下界只差加性常数） |
| Ghazi 等人 NeurIPS 2023，Thm 10 与 11 | 任意记录级 (ε′,δ′) 学习器可变成用户级 (ε,δ) 学习器，隐私项中的用户数约减少 √m 倍。ε′ 的确切指数在 PDF 文本层有乱码【需复核】 | 足够小的 ε, δ；算法低效 | 替换一个用户的 m 个样本 | ε 依赖不紧（作者列为开放问题） |
| Asi 与 Liu AISTATS 2024，Thm 4.1 | E L(θ̂) − min L ≤ O( GR·( 1/√(nm) + √(d log²(ndm/δ))/(n√m ε) ) ) | 凸、G-Lipschitz、i.i.d.、n ≳ log(mdn/δ)/ε | 替换一个用户 | 最优（相差对数因子） |
| Ghazi 等人 ITCS 2023（partial DP），Thm 11 | 同一个高斯投影机制**同时**满足 ½ε²-zCDP（ε = Δ/(σn)）和 ε₀-∇₀CDP（ε₀ = Δ₀/(σn)） | Δ 是整条记录的敏感度，Δ₀ 是单个属性的敏感度 | 替换一条记录 / 一个属性 | 没有陈述 |
| Uldp-FL PVLDB 2024，Thm 5 | 权重 w_{s,u} > 0 且 Σ_s w_{s,u} = 1 ⇒ 用户敏感度为 C；ε = Tα/(2σ²) + log((α−1)/α) − (log δ + log α)/(α−1) | 一个用户的记录分布在多个 silo | 至多一个用户的记录不同 | RDP 转换不紧 |
| Marathe 等人，Lemma 3.6 | 按 subject 先平均再求和 ⇒ subject 敏感度 ≤ C | subject 的记录可以分布在多个联邦用户中 | 一个 subject | 没有陈述 |
| Ganesh 等人 ICML 2025，Def. 2.1 | "固定超图"相邻：存在用户 u，使所有不含 u 的样本都不变。在 (k,b)-min-sep 下，DP-MF 是噪声乘数 σ/√k 的高斯机制；选取最大样本子集使每个用户 ≤ k 条是 NP-hard | 先做贡献限制 | 一个用户 u 的样本可变（一个样本可属于多个用户） | 没有陈述 |

### 哪些结果可以放进 Lean 框架

ULS 是"采样单位 = 保护单位 = 用户"的情况。用户平均梯度裁剪到 C，所以每个用户的权重上界 W_u = 1，每步的 GDP 参数是 1/σ（采样放大之前）【推导】（[来源](https://arxiv.org/html/2407.07737v1)）。Chua 等人的用户平均、Uldp-FL 的 Σ_s w_{s,u} = 1、Marathe 等人的 Lemma 3.6 都是"每个分组有权重上界 W_u ⇒ 敏感度 max_u W_u·C"的实例。框架的"一次高斯噪声，每个分组一个参数 W_j/σ"直接包含它们【推导】（[来源](https://arxiv.org/html/2308.12210v3)，[来源](https://arxiv.org/html/2206.03617)）。Partial DP 的 Thm 11 是"两个分组、一次高斯噪声"的特例【推导】（[来源](https://arxiv.org/pdf/2209.04053)）。Jiang 等人的 Lemma 4.1（k 个邻居 ⇒ kC）是框架覆盖数群隐私的三角不等式特例【推导】（[来源](https://arxiv.org/pdf/2408.09943v2)）。

框架还**没有**覆盖 ELS 的用户级主导对，也就是 Binom(k,p) 高斯混合。它需要新的证明：一个分组内的 k 条记录被**独立**采样，所以每步的差是二项分布个高斯的混合，不是单个高斯平移。笔记还指出两个没有论文陈述的结果，而框架可以直接给出。第一，ULS 的**记录级**保证：用户是被采样的粗单位，记录是被保护的细单位，这正是框架的载体分析的设定【推导】。第二，两级裁剪（先裁剪记录，再在用户内加权平均，再裁剪用户）同时给出记录级和用户级敏感度。框架已有多级裁剪结果，笔记没有找到任何论文陈述它【推导】。

### 空白

笔记用多种措辞搜索后，没有找到对**任意重叠分组**同时给出多个保证的一般理论【开放】（[来源](https://arxiv.org/html/2308.12210)）。最接近的是 partial DP（两个保证）、Uldp-FL（用户跨 silo）和 Ganesh 等人 ICML 2025（一个样本属于多个用户，但每次只分析一个单位，并先做贡献限制）。笔记也没有找到这样的紧主导对：被保护的组的记录**作为一个整体**和其他重叠的组一起被采样【开放】。理论论文（Ghazi、Asi–Liu）用"替换一个用户"并固定用户数；大模型论文用"加删一个用户"。两种约定的换算在敏感度上差 2 倍，框架应该把两种都写明（[来源](https://arxiv.org/pdf/2309.12500)）。其他开放问题包括：Charles 等人的 Conjecture 1；每个用户的样本数不同且保密时的最优速率【开放】；Poisson 会计与 shuffle 实现之间的差距（[来源](https://arxiv.org/html/2406.14322v3)）。

## 方向二：采样单位和保护单位不同时，ε 放大会消失

### 主要论文

| 标题 | 作者 | 会议与年份 | URL |
|---|---|---|---|
| How Private are DP-SGD Implementations? | Lynn Chua, Badih Ghazi, Pritish Kamath, Ravi Kumar, Pasin Manurangsi, Amer Sinha, Chiyuan Zhang | ICML 2024 | [arXiv 2403.17673](https://arxiv.org/abs/2403.17673) |
| Scalable DP-SGD: Shuffling vs. Poisson Subsampling | 同上 7 位作者 | NeurIPS 2024 | [arXiv 2411.04205](https://arxiv.org/abs/2411.04205) |
| Balls-and-Bins Sampling for DP-SGD | Lynn Chua, Badih Ghazi, Charlie Harrison, Ethan Leeman, Pritish Kamath, Ravi Kumar, Pasin Manurangsi, Amer Sinha, Chiyuan Zhang（笔记只记录姓：Chua, Ghazi, Harrison, Leeman, Kamath, Kumar, Manurangsi, Sinha, Zhang） | AISTATS 2025 | [PMLR](https://proceedings.mlr.press/v258/chua25a.html) |
| Privacy Amplification by Random Allocation | Vitaly Feldman, Moshe Shenfeld（笔记只记录姓：Feldman, Shenfeld） | NeurIPS 2025（spotlight） | [NeurIPS](https://proceedings.neurips.cc/paper_files/paper/2025/hash/8a724af64e891da5c84078af2c308a72-Abstract-Conference.html) |
| A Statistical Viewpoint on Differential Privacy: Hypothesis Testing, Representation and Blackwell's Theorem | Weijie J. Su | arXiv 2024 综述（没有列出会议） | [arXiv 2409.09558](https://arxiv.org/html/2409.09558v2) |
| Unified Enhancement of Privacy Bounds for Mixture Mechanisms via f-Differential Privacy | Wang, Su, Ye, Shokri, Su（笔记只记录姓） | NeurIPS 2023 | [arXiv 2310.19973](https://arxiv.org/abs/2310.19973) |
| Shifted Interpolation for Differential Privacy | Bok, Su, Altschuler（笔记只记录姓） | ICML 2024 | [arXiv 2403.00278](https://arxiv.org/abs/2403.00278) |
| It's Our Loss: No Privacy Amplification for Hidden State DP-SGD With Non-Convex Loss | M. S. M. S. Annamalai | AISec '24（ACM CCS workshop） | [arXiv 2407.06496](https://arxiv.org/html/2407.06496v3) |
| The Last Iterate Advantage: Empirical Auditing and Principled Heuristic Analysis of Differentially Private SGD | Thomas Steinke, Milad Nasr, Arun Ganesh, Borja Balle, Christopher A. Choquette-Choo, Matthew Jagielski, Jamie Hayes, Abhradeep Thakurta, Adam Smith, Andreas Terzis | ICLR 2025 | [arXiv 2410.06186](https://arxiv.org/html/2410.06186v4) |
| Convergent Privacy Loss of Noisy-SGD without Convexity and Smoothness | Chien, Li（笔记只记录姓） | ICLR 2025 | [ICLR](https://proceedings.iclr.cc/paper_files/paper/2025/hash/20bc215c474ed38d70d0ec246c3d6361-Abstract-Conference.html) |
| Controlling Privacy Loss in Sampling Schemes: An Analysis of Stratified and Cluster Sampling | Mark Bun, Jörg Drechsler, Marco Gaboardi, Audra McMillan, Jayshree Sarathy（笔记只记录姓） | FORC 2022 | [LIPIcs PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol218-forc2022/LIPIcs.FORC.2022.1/LIPIcs.FORC.2022.1.pdf) |
| Privacy Amplification by Structured Subsampling for Deep Differentially Private Time Series Forecasting | Jan Schuchardt, Mina Dalirrooyfard, Jed Guzelkabaagac, Anderson Schneider, Yuriy Nevmyvaka, Stephan Günnemann（笔记只记录姓） | ICML 2025（spotlight） | [PMLR](https://proceedings.mlr.press/v267/schuchardt25a.html) |
| Individual Privacy Accounting for Differentially Private Stochastic Gradient Descent | Yu, Kamath, Kulkarni, Liu, Yin, Zhang（笔记只记录姓） | 页面只写 "Reviewed on OpenReview"；搜索结果称 TMLR 2023【未核实】 | [arXiv 2206.02617](https://arxiv.org/html/2206.02617v7) |
| Have it your way: Individualized Privacy Assignment for DP-SGD | Franziska Boenisch, Christopher Mühl, Adam Dziedzic, Roy Rinberg, Nicolas Papernot（笔记只记录姓） | NeurIPS 2023（以会议论文集为准；arXiv 注释写 NeurIPS'2024，两者冲突） | [NeurIPS](https://proceedings.neurips.cc/paper_files/paper/2023/hash/3cbf627fa24fb6cb576e04e689b9428b-Abstract.html) |
| The Adverse Effects of Omitting Records in Differential Privacy | Miranda-Pascual, Parra-Arnau, Strufe | 标注为已被 USENIX Security '26 接收（只读了摘要） | [arXiv 2601.05180](https://arxiv.org/abs/2601.05180) |

### 主要定理

| 论文 | 定理与公式【论文】 | 假设 | 相邻关系 | 是否紧 |
|---|---|---|---|---|
| Chua 等人 ICML 2024 | Poisson：A^{⊗T} 对 B^{⊗T}，A = (1−q)N(0,σ²) + qN(1,σ²)，B = N(0,σ²)。Prop 3.1（确定性批）：δ_D(ε) = Φ(−σε + 1/(2σ)) − e^ε Φ(−σε − 1/(2σ))，即 1/σ-GDP 曲线。Thm 4.1：δ_S ≤ δ_D。Thm 4.2：D 与 P 不可比较。Conj 3.2：shuffle 的紧主导对 | 单轮（one epoch），q = 1/T | 置零 | Poisson 紧；shuffle 只有下界 |
| 同上，数值 | σ = 0.5，T = 10⁴，δ = 10⁻⁶：ε_P < 1.96，而 ε_S > 10.994 | | | |
| Chua 等人 NeurIPS 2024，Thm 3.3 | 截断 Poisson：δ_P(ε) ≤ max{H_{e^ε}(P_P‖Q_P), H_{e^ε}(Q_P‖P_P)} + T(1+e^ε)Ψ，Ψ = Pr[Bin(n,b/n) > B]。Thm 3.5 的印刷版本漏掉 e^ε 因子，抓取工具标记为疑似印刷错误【需复核】 | 多轮 shuffle 只给下界 | 置零 | shuffle 上界【开放】 |
| Balls-and-bins AISTATS 2025，Thm 3.1 | P_B = (1/T)Σ_t N(e_t, σ²I_T)，Q_B = N(0, σ²I_T)。Prop 3.3：δ_B ≤ δ_S ≤ δ_D | 每条记录恰好进入一个随机批次 | 置零 | 紧；但确定性的紧会计算法【开放】（只有 Monte Carlo 高概率上界） |
| Feldman 与 Shenfeld NeurIPS 2025，Thm 4.1 | 随机分配的隐私曲线 ≤ Poisson 率 η = 1/(t(1−γ)) 的曲线 + tδ₀ + δ；Cor 4.5（高斯）：≤ 率 2k/t 的 Poisson 曲线 + 2δ | σ 足够大 | 加删（实现为替换成 ⊥） | 没有正式下界；早期版本有错误（Thm 4.8 系数错误） |
| Su 综述 | G_{μ1} ⊗ G_{μ2} = G_{√(μ1²+μ2²)}；DP-SGD：p√T → ν 时极限为 μ = ν√(e^{1/σ²} − 1) | CLT 渐近 | | 组合是精确等式 |
| Wang 等人 NeurIPS 2023，Lemma 3.1 | 混合的权衡函数满足联合凹性：T(P_w,Q_w)(α(t,c)) ≥ Σ_i w_i T(P_i,Q_i)(α_i(t,c))。右边等于"公开混合下标 I"时的权衡函数 | | | 一般不紧；Prop 6.1 给出 m = 2 时的等号条件 |
| Bok 等人 ICML 2024，Thm 4.2 | μ = √( ((1−c^t)/(1+c^t))·((1+c)/(1−c)) )·L/(nσ)，c = max{∣1−ηm∣, ∣1−ηM∣} | M-光滑、m-强凸、只公开最后一次迭代 | 一个损失下标不同 | "所有参数下完全紧" |
| Annamalai AISec '24 | 没有编号定理。构造一个非凸损失，使最后一次迭代编码整条轨迹的对数似然比 | Poisson，η = C = 1 | 加入一条 | 经验结论 |
| Steinke 等人 ICLR 2025，Thm 1 | 线性损失、只公开最后一次迭代：P = Binomial(T,q) + N(0,σ²T)，Q = N(0,σ²T) | 线性损失 | 加删 | 对线性损失紧；对非线性只是启发式，有反例 |
| Chien 与 Li ICLR 2025，Thm 3.1 | 投影噪声 SGD 的 Rényi 隐私损失有收敛上界（非凸时 c = 1 + ηL） | 直径 D 的凸约束集、裁剪、只公开最后一次迭代；不分析 Poisson | 替换 | 紧性只是猜想 |
| Bun 等人 FORC 2022，Thm 7 与 8 | 聚类采样（从 k 个聚类不放回抽 ℓ 个）：下界 ε′ ≥ ln(1 + [(ℓ/k)/(ℓ/k + (1−ℓ/k)e^{−(n_i+n_min)ε})]·(e^ε − 1))；上界把 n_min 换成 n_max | 纯 ε-DP 机制，单次发布 | 无界：加删一个个体 | 聚类大小相同时上下界相等；聚类变大时 ε′ → ε，"基本没有放大" |
| Schuchardt 等人 ICML 2025，Thm 4.2 与 4.4 | λ = 1 时轮级：P = MoG(均值 [0,2]，权重 [1−r, r], σ) 对 N(0,σ)；步级有效采样率为 ρ·r | 两级采样：先采样序列，再采样子序列 | w-event / w-user（序列内的元素） | λ = 1 时紧；λ > 1 只有乐观下界，紧界【开放】 |
| Yu 等人，Thm 3.1 | 把每步 RDP 中的 C 换成该样本的实际裁剪范数 Z_t^{(i)}，按样本组合 | Poisson | 输出特定的个体 DP | 没有陈述 |

### 哪些结果可以放进 Lean 框架

框架已有 Poisson 放大的精确 iff 陈述。它对应 Chua 等人的单记录紧主导对。但这组论文都用**置零**相邻，所以框架应该写明与加删的关系；笔记指出在置零下 Poisson 主导对与加删相同【推导】（[来源](https://arxiv.org/html/2403.17673v2)）。Chua 等人的 Prop 3.1 正是 1/σ-GDP 的曲线，框架的"高斯机制 iff 紧 + GDP 组合"直接给出它。

框架的**载体分析**对应 Bun 等人的 FORC 2022 结果。Bun 等人的解释是：聚类变大时，机制"更容易反推哪些聚类被抽中，从而破坏样本的保密性"（[来源](https://drops.dagstuhl.de/storage/00lipics/lipics-vol218-forc2022/LIPIcs.FORC.2022.1/LIPIcs.FORC.2022.1.pdf)）。Wang 等人的 Lemma 3.1 给出同一现象的 f-DP 机制：如果混合下标（谁被抽中）被公开，权衡函数退化为 Σw_iT(P_i,Q_i)。这仍然在 δ 上有放大，但纯 ε 曲线没有收益【推导】（[来源](https://arxiv.org/abs/2310.19973)）。这和框架的结论"δ 乘以 q，但 ε 放大可以消失"一致。框架相对 Bun 等人的新内容是：高斯/GDP 曲线（不只是纯 ε）、Poisson 采样（不是不放回）、T 步闭式、带最坏方向的高斯夹逼，以及 DP-SGD。Schuchardt 等人 NeurIPS 2024 处在**相反**的情形：被保护组的成员被独立采样，所以二项混合比事后群隐私给出**更多**放大（[来源](https://arxiv.org/abs/2403.04867v3)）。

Steinke 等人 Thm 1 在 q = 1 时给出 P = N(T,σ²T) 对 Q = N(0,σ²T)，即 μ = √T/σ，与公开全部迭代的 GDP 值相同。这可以作为框架 DP-SGD 轨迹紧性定理的直接推论【推导】（[来源](https://arxiv.org/pdf/2410.06186)）。Yu 等人的个体会计在单侧曲线框架中是"异质 μ_t^{(i)} = Z_t^{(i)}/σ 在同一 q 下的组合"；前提是把每组的界做成与输入无关【推导】（[来源](https://arxiv.org/html/2206.02617v7)）。

### 空白

shuffle 的紧会计仍然【开放】，Chua 等人的 Conjecture 3.2 在笔记检查的所有来源中都没有被证明（[来源](https://arxiv.org/html/2403.17673v2)）。笔记没有找到 2023–2026 年的顶会论文，在"按用户、客户端或 silo 做 Poisson 采样 + 记录级相邻"的 DP-SGD 中，用公式陈述放大减少或消失【开放】。二手来源（arXiv 2510.19934、DP-BREM arXiv 2306.12608）提到用户级 DP "缺少"子采样放大，但笔记只看了搜索摘要【未核实】（[来源](https://arxiv.org/html/2510.19934v1)）。"被保护的组在相关（聚类）采样下，配合高斯噪声和组合"的紧主导对也没有找到【开放】。Schuchardt 等人 ICML 2025 把"用双层采样做用户级大模型微调"和"词元级或句子级私有语言建模"列为未来工作（[来源](https://arxiv.org/html/2502.02410v3)）。这两点和载体分析直接相关。

## 方向三：相关噪声的敏感度公式只覆盖指示向量，不覆盖带权分组

### 主要论文

| 标题 | 作者 | 会议与年份 | URL |
|---|---|---|---|
| Improved Differential Privacy for SGD via Optimal Private Linear Operators on Adaptive Streams（背景，2022） | Sergey Denisov, H. Brendan McMahan, Keith Rush | NeurIPS 2022 | [arXiv 2202.08312](https://arxiv.org/abs/2202.08312) |
| Multi-Epoch Matrix Factorization Mechanisms for Private Machine Learning | Christopher A. Choquette-Choo, H. Brendan McMahan, Keith Rush, Abhradeep Thakurta | ICML 2023 | [arXiv 2211.06530](https://arxiv.org/abs/2211.06530) |
| (Amplified) Banded Matrix Factorization: A unified approach to private training | Christopher A. Choquette-Choo, Arun Ganesh, Ryan McKenna, H. Brendan McMahan, Keith Rush, Abhradeep Thakurta, Zheng Xu | NeurIPS 2023 | [arXiv 2306.08153](https://arxiv.org/abs/2306.08153) |
| Banded Square Root Matrix Factorization for Differentially Private Model Training | Nikita Kalinin, Christoph Lampert | NeurIPS 2024 | [arXiv 2405.13763](https://arxiv.org/html/2405.13763v3) |
| A Hassle-free Algorithm for Private Learning in Practice: Don't Use Tree Aggregation, Use BLTs（ACL Anthology 版本可能用另一个题目，笔记没有确认） | H. Brendan McMahan, Zheng Xu, Yanxiang Zhang | EMNLP 2024 Industry Track | [arXiv 2408.08868](https://arxiv.org/abs/2408.08868)；[ACL Anthology](https://aclanthology.org/2024.emnlp-industry.64.pdf) |
| Privacy Amplification for Matrix Mechanisms（MMCC） | Christopher A. Choquette-Choo, Arun Ganesh, Thomas Steinke, Abhradeep Thakurta | ICLR 2024（Spotlight） | [arXiv 2310.15526](https://arxiv.org/abs/2310.15526) |
| Near Exact Privacy Amplification for Matrix Mechanisms | Christopher A. Choquette-Choo, Arun Ganesh, Saminul Haque, Thomas Steinke, Abhradeep Thakurta（ICLR PDF 与海报页的作者数不同，笔记没有解决） | ICLR 2025 | [arXiv 2410.06266](https://arxiv.org/html/2410.06266v2) |
| Correlated Noise Provably Beats Independent Noise for Differentially Private Learning | Christopher A. Choquette-Choo, Krishnamurthy Dvijotham, Krishna Pillutla, Arun Ganesh, Thomas Steinke, Abhradeep Guha Thakurta | ICLR 2024 | [arXiv 2310.06771](https://arxiv.org/abs/2310.06771) |
| Efficient and Near-Optimal Noise Generation for Streaming Differential Privacy | Krishnamurthy Dvijotham, H. Brendan McMahan, Krishna Pillutla, Thomas Steinke, Abhradeep Thakurta | arXiv 2024；FOCS 2024【未核实】 | [arXiv 2404.16706](https://arxiv.org/abs/2404.16706) |
| Sampling-Free Privacy Accounting for Matrix Mechanisms under Random Allocation | Jan Schuchardt, Nikita Kalinin | arXiv 预印本（2026，没有会议） | [arXiv 2601.21636](https://arxiv.org/html/2601.21636) |
| Continual Counting on Unbounded Streams with User-Level Differential Privacy | Joel Daniel Andersson, Pavel Arkhipov, Ben Jacobsen, Nikita Kalinin, Lena Wurzinger | arXiv 预印本（2026，没有会议） | [arXiv 2612.25604](https://arxiv.org/abs/2612.25604) |
| Federated Learning of Gboard Language Models with Differential Privacy | Zheng Xu, Yanxiang Zhang, Galen Andrew, Christopher A. Choquette-Choo, Peter Kairouz, H. Brendan McMahan, Jesse Rosenstock, Yuanbo Zhang | ACL 2023 Industry Track（只核实到摘要） | [arXiv 2305.18465](https://arxiv.org/abs/2305.18465) |
| Correlated Noise Mechanisms for Differentially Private Learning | Krishna Pillutla, Jalaj Upadhyay, Christopher A. Choquette-Choo, Krishnamurthy Dvijotham, Arun Ganesh, Monika Henzinger, Jonathan Katz, Ryan McKenna, H. Brendan McMahan, Keith Rush, Thomas Steinke, Abhradeep Thakurta | arXiv 2025 专著（没有会议；只读了第 1–2 章） | [arXiv 2506.08201](https://arxiv.org/abs/2506.08201) |
| Matrix Factorization for Practical Continual Mean Estimation Under User-Level Differential Privacy | Nikita P. Kalinin, Ali Najar, Valentin Roth, Christoph H. Lampert | arXiv 预印本（2026） | [arXiv 2601.22320](https://arxiv.org/abs/2601.22320) |

### 主要定理

记号：A = BC 是工作负载的分解；X = CᵀC 是 Gram 矩阵；机制是 M(x) = B(Cx + Z)。参与模式 π ⊆ [n] 是一个单位可能出现的步集合，Π 是所有允许的模式。相邻数据流在一个单位的贡献上不同，**参与模式保持不变**（[来源](https://arxiv.org/pdf/2211.06530v2)）。

| 论文 | 定理与公式【论文】 | 假设 | 相邻关系 | 是否紧 |
|---|---|---|---|---|
| Denisov 等人 NeurIPS 2022，Thm 2.1 | 若对所有相邻数据流 ‖C(G−H)‖_F ≤ κ，且 Z ~ N(0,κ²σ²) 使非自适应版本满足 (ε,δ)/zCDP/μ-GDP，则自适应选择输入行时保证不变 | A 下三角满秩；高斯噪声（证明用球对称性） | 每种相邻关系分别成立 | 参数完全相同 |
| Choquette-Choo 等人 ICML 2023，Cor 2.1 与 Eq. (3) | 当 CᵀC ≥ 0（逐元素）时，向量敏感度等于标量敏感度：sens = max_{π∈Π} √(1ᵀ X_{[π,π]} 1)。一般情况下计算敏感度是 NP-hard（正文陈述，引用 Tropp 2004，不是编号定理）。Thm 2.1：sens ≤ λ√k，λ = max_π ‖C_{[:,π]}‖₂ | 每步贡献范数 ≤ 1 | 一个样本的贡献被置零或替换 | X ≥ 0 时精确 |
| 同上，Thm H.1 与反例 | k ≤ 2、X ≥ 0、G 的行共线或正交时 ‖CG‖_F ≤ 1；一般情况的常数在 PDF 文本中显示为 "π2"，可能是 π/2 或 √(π/2)【需复核】。n = k = 3、d = 2 的反例给出 ‖CG‖_F = √1.1 ≈ 1.049 | | | 标量到向量的一般误差项【开放】 |
| BandMF NeurIPS 2023，Eq. (5)/Prop. E.1 与 Thm 2 | sens_Π(C)² ≤ max_π Σ_{i,j∈π} ∣X_{ij}∣；C 为 b-带状时，在 b-min-sep 下 sens ≤ κ√k′（κ 为最大列范数），并可多项式时间精确计算 | b-min-sep 参与 | 同上 | 带状时精确 |
| BandMF NeurIPS 2023，Thm 4 与 5 | b-带状下三角 C 加分区采样，等价于 k 次敏感度 κ 的子采样高斯查询 | | | |
| Kalinin 与 Lampert NeurIPS 2024，Thm 2 | 非负、递减的下三角 Toeplitz 矩阵：sens_{k,b}(M) = ‖Σ_{j=0}^{k−1} M_{[:,1+jb]}‖₂ | | | 精确 |
| BLT EMNLP 2024 Industry，Eq. (6) 与 Thm 3.1 | C ≥ 0 时 sens = ζ max_π ‖C u(π)‖₂；Toeplitz 非增时最坏模式为 π* = (0, b, …, (k−1)b)，O(kn) 可算。Remark 3.2：‖Cu(π*)‖₂ 一般只是下界，对二叉树矩阵是否紧【开放】 | 用户级 FL | 置零一个用户的全部增量 | |
| MMCC ICLR 2024，Thm 3.1、4.8 | 条件组合：坏事件概率 ≤ δ 时，H_ε(M(D),M(D′)) ≤ H_ε(P₁×…×P_n, Q₁×…×Q_n) + δ；MMCC 输出 (ε, δ₁+δ₂) | C 非负；自适应时 C 下三角 | | ε → 0 时紧；n ≈ 2000 要运行几个小时 |
| ICLR 2025，Lemma 3.2 | balls-in-bins：P = (1/b)Σ_i N(m_i, σ²I)，m_i = Σ_j ∣C∣_{1:n, bj+i}，Q = N(0,σ²I) | C 下三角非负 | 加入（删除时交换） | 主导对是精确的；会计用 Monte Carlo |
| Ganesh 等人 ICML 2025 | (k,b)-min-sep 下 DP-MF 是噪声乘数 σ/√k 的高斯机制 | 贡献限制 | 固定超图 | 列出"用户级 DP-MF 在样本级采样下的紧放大"为开放问题 |

### 哪些结果可以放进 Lean 框架

笔记作者给出一个论文中没有陈述的推广【推导】（[来源](https://arxiv.org/pdf/2306.08153v2)）。设分组 u 在第 t 步的权重上界为 W_u(t) ≥ 0（公开、事先固定），差矩阵 Δ 满足 ‖Δ_t‖₂ ≤ W_u(t)·ζ。那么 ‖CΔ‖_F² = Σ_{s,t} X_{st}⟨Δ_s, Δ_t⟩ ≤ ζ² Σ_{s,t} ∣X_{st}∣ W_u(s) W_u(t)。如果 X = CᵀC 逐元素非负，等号成立：取所有 Δ_t = ζW_u(t)e（同一个单位向量 e）。于是 sens_u = ζ√(W_uᵀ X W_u) = ζ‖C W_u‖₂，每个分组的 GDP 参数是

**μ_u = ‖C W_u‖₂ / σ，前提是 CᵀC 逐元素非负。**

C = I 时它回到框架的独立噪声结果 √(Σ_t W_u(t)²)/σ。ICML 2023 的 Cor 2.1 与 Eq. (3) 是 W_u 取 π 的指示向量、再对未知 π 取最大值的特例。多个分组时，同一个机制给出 μ_g = max_{u∈g} ‖C W_u‖₂/σ。没有 X ≥ 0 时，只有 ∣X∣ 上界是安全的；精确值推广了 NP-hard 的标量情形。笔记建议 Lean 中写两个定理：一个在假设 ∀ s t, 0 ≤ (CᵀC) s t 下的精确定理，一个用 ∣X∣ 的一般上界定理【推导】。

自适应性需要以下假设：高斯噪声；对每个分组的相邻关系，编码器敏感度界对所有相邻数据流（包括自适应生成的）都成立；A（或 C）下三角；参与模式和权重与数据无关。Denisov 的定理按相邻关系陈述，所以可以对每个分组分别使用【推导】（[来源](https://arxiv.org/pdf/2202.08312)）。专著中把 C 归一化后得到 "μ = 1/σ" 的 GDP 形式，与框架的风格一致；替换列范数为多参与或带权敏感度是唯一需要的改动【推导】（[来源](https://arxiv.org/html/2506.08201v1)）。

### 空白

笔记没有找到任何论文陈述带权（非指示向量）的敏感度 √(W_uᵀXW_u)，也没有找到"一次相关噪声训练同时给出样本级和用户级保证"的结果【开放】。一个单位在同一步出现多次（W_u(t) > 1）时，指示向量公式会低估敏感度；Ganesh 等人用贡献限制回避了这个问题（[来源](https://arxiv.org/html/2503.03622)）。专著的搜索摘要称它把平方敏感度写成 Σ_{t,τ}⟨g_t,g_τ⟩(CᵀC)_{t,τ}，这一点没有在正文核实【未核实】（[来源](https://arxiv.org/pdf/2506.08201)）。专著的多参与与放大章节没有读到，所以这一角度有"已被专著写过"的风险。带分组的放大（m_i = ∣C∣W_u^{(i)}）也没有论文陈述，而且更难：一个组的记录被独立采样，混合不是单一平移【开放】。

## 方向四：后训练论文都假设一个人只在一个阶段、一个分区

### 主要论文

| 标题 | 作者 | 会议与年份 | URL |
|---|---|---|---|
| Privately Aligning Language Models with Reinforcement Learning | Wu, Inan, Backurs, Chandrasekaran, Kulkarni, Sim（笔记只记录姓） | ICLR 2024 | [arXiv 2310.16960](https://arxiv.org/abs/2310.16960) |
| Differentially Private Reward Estimation with Preference Feedback | Ray Chowdhury, Zhou, Natarajan（笔记只记录姓） | AISTATS 2024 | [PMLR](https://proceedings.mlr.press/v238/ray-chowdhury24a.html) |
| PROPS: Progressively Private Self-alignment of Large Language Models | Teku, Tian, Bhattacharjee, Chakraborty, Bedi, Tandon（笔记只记录姓） | TMLR 2025 | [arXiv 2508.06783](https://arxiv.org/abs/2508.06783) |
| PSA: Differentially Private Steering for Large Language Model Alignment | Goel, Hu, Gurevych, Sanyal（笔记只记录姓） | ICLR 2025 | [arXiv 2501.18532](https://arxiv.org/abs/2501.18532) |
| Improved Algorithms for Differentially Private Language Model Alignment | Chen, Tang, Liu, Xu（笔记只记录姓） | arXiv 2025（没有会议） | [arXiv 2505.08849](https://arxiv.org/abs/2505.08849) |
| Towards User-level Private Reinforcement Learning with Human Feedback（AUP-RLHF） | Zhang, Lei, Ding, Li, Xiang, Xu, Xu, Wang（笔记只记录姓） | arXiv 2025（没有会议） | [arXiv 2502.17515](https://arxiv.org/html/2502.17515v1) |
| Privacy-Preserving Reinforcement Learning from Human Feedback via Decoupled Reward Modeling | Cho, Sun（笔记只记录姓） | arXiv 2026（没有会议） | [arXiv 2603.22563](https://arxiv.org/html/2603.22563v1) |
| Regression with Label Differential Privacy | Badih Ghazi, Pritish Kamath, Ravi Kumar, Ethan Leeman, Pasin Manurangsi, Avinash Varadarajan, Chiyuan Zhang（笔记只记录姓） | ICLR 2023 | [arXiv 2212.06074](https://arxiv.org/abs/2212.06074) |
| Optimal Unbiased Randomizers for Regression with Label Differential Privacy | Badanidiyuru, Ghazi, Kamath, Kumar, Leeman, Manurangsi, Varadarajan, Zhang（笔记只记录姓） | NeurIPS 2023 | [NeurIPS](https://papers.nips.cc/paper_files/paper/2023/hash/bd5d436621dd3ee728b11c067d32d488-Abstract-Conference.html) |
| LabelDP-Pro: Learning with Label Differential Privacy via Projections | Ghazi, Huang, Kamath, Kumar, Manurangsi, Zhang（笔记只记录姓） | ICLR 2024 | [ICLR](https://proceedings.iclr.cc/paper_files/paper/2024/hash/00153f90d9177dd3a872133972bc8dea-Abstract-Conference.html) |
| Does Label Differential Privacy Prevent Label Inference Attacks? | Wu, Zhou, Weinberger, Guo（笔记只记录姓） | AISTATS 2023 | [PMLR](https://proceedings.mlr.press/v206/wu23a.html) |
| Label Differential Privacy and Private Training Data Release | Busa-Fekete, Muñoz Medina, Syed, Vassilvitskii（笔记只记录姓） | ICML 2023 | [PMLR](https://proceedings.mlr.press/v202/busa-fekete23a.html) |
| Flocks of Stochastic Parrots: Differentially Private Prompt Learning for Large Language Models | Duan, Dziedzic, Papernot, Boenisch（笔记只记录姓） | NeurIPS 2023 | [arXiv 2305.15594](https://arxiv.org/abs/2305.15594) |
| Privacy-Preserving In-Context Learning for Large Language Models（DP-ICL） | Wu, Panda, Wang, Mittal（笔记只记录姓） | ICLR 2024 | [arXiv 2305.01639](https://arxiv.org/html/2305.01639) |
| Privacy-Preserving In-Context Learning with Differentially Private Few-Shot Generation | Tang, Shin, Inan, Manoel, Mireshghallah, Lin, Gopi, Kulkarni, Sim（笔记只记录姓） | ICLR 2024 | [ICLR](https://proceedings.iclr.cc/paper_files/paper/2024/hash/8cb564df771e9eacbfe9d72bd46a24a9-Abstract-Conference.html) |
| DP-OPT: Make Large Language Model Your Privacy-Preserving Prompt Engineer | Hong, Wang, Zhang, Li, Li, Wang（笔记只记录姓） | ICLR 2024（据 arXiv 注释为 spotlight） | [arXiv 2312.03724](https://arxiv.org/abs/2312.03724) |
| Differentially Private Next-Token Prediction of Large Language Models（PMixED） | Flemings, Razaviyayn, Annavaram（笔记只记录姓） | NAACL 2024 | [ACL Anthology](https://aclanthology.org/2024.naacl-long.247) |
| Private prediction for large-scale synthetic text generation | Amin, Bie, Kong, Kurakin, Ponomareva, Syed, Terzis, Vassilvitskii（笔记只记录姓） | Findings of EMNLP 2024 | [ACL Anthology](https://aclanthology.org/2024.findings-emnlp.425/) |
| Differentially Private Synthetic Data via Foundation Model APIs 1: Images（Private Evolution） | Lin, Gopi, Kulkarni, Nori, Yekhanin（笔记只记录姓） | ICLR 2024 | [arXiv 2305.15560](https://arxiv.org/abs/2305.15560) |
| Differentially Private Synthetic Data via Foundation Model APIs 2: Text（Aug-PE） | Xie, Lin, Backurs, Gopi, Yu, Inan, Nori, Jiang, Zhang, Lee, Li, Yekhanin（笔记只记录姓） | arXiv 2403.01749；ICML 2024【未核实】 | [arXiv 2403.01749](https://arxiv.org/html/2403.01749) |
| Privacy-Preserving Instructions for Aligning Large Language Models | Yu, Kairouz, Oh, Xu（笔记只记录姓） | ICML 2024 | [PMLR](https://proceedings.mlr.press/v235/yu24e.html) |
| Differentially Private Knowledge Distillation via Synthetic Text Generation（DistilDP） | Flemings, Annavaram（笔记只记录姓） | Findings of ACL 2024（隐私会计只来自摘要和搜索摘要） | [ACL Anthology](https://aclanthology.org/2024.findings-acl.769) |
| Controllable Synthetic Clinical Note Generation with Privacy Guarantees | Baumel, Manoel, Jones, Su, Inan, Bornstein, Sim（笔记只记录姓） | arXiv 2024（没有会议） | [arXiv 2409.07809](https://arxiv.org/html/2409.07809v1) |

### 主要定理

| 论文 | 定理与公式【论文】 | 假设 | 相邻关系 | 是否紧 |
|---|---|---|---|---|
| Wu 等人 ICLR 2024，Thm 2 | "Our DP alignment framework is (ε,δ)-differentially private."三阶段 SFT → 奖励模型 → DPPPO 都用 DP-SGD；对不相交的 D1、D2、D3 用并行组合；正文没有给出证明 | "一个用户至多贡献三个数据集之一"；T_PPO = 1 | 三个数据集之一中的一个样本 | 没有陈述 |
| Chowdhury 等人 AISTATS 2024 | 二元随机响应（RR）：P[ỹ = y] = e^ε/(1+e^ε)。Thm 4.2：误差 ≤ (C/γ)·((e^ε+1)/(e^ε−1))·√((d+log(1/α))/n) + C′√λB，与 Thm 3.1 下界 Ω(d/n + d/((e^ε−1)²n)) 匹配。Thm 5.2（中心模型）：目标扰动，σ = L√(8 log(2/δ) + 4ε)/ε 时满足 (ε,δ)-label DP | BTL 模型；输入公开，只有标签私有 | 一个样本的标签不同 | 局部模型速率匹配；中心模型上下界差因子 d【开放】 |
| PROPS TMLR 2025，Lemma 1 | (ε,0)-偏好 DP；若每个标注者至多标 k 对，基本组合给出 (kε,0) 标注者级保证。论文印出的"高级组合"版本 ε = kε² + ε√(2k log(1/δ′)) 与标准 Dwork–Rothblum–Vadhan 形式 ε√(2k ln(1/δ′)) + kε(e^ε−1) 不同【需复核】 | 先对所有标签做 RR，再把数据分成 K 个不相交阶段 | 一个偏好翻转 | 没有陈述 |
| PSA ICLR 2025 | v_l = (1/n)Σ d̄_i + N(0,σ²)，σ = 2√(2 ln(1.25/δ))/(nε)；∣𝒮∣ 层用基本组合得 (∣𝒮∣ε, ∣𝒮∣δ) | 每个差向量裁剪后范数 ≤ 1 | 一个演示三元组（替换或加删没有说明） | 没有陈述 |
| AUP-RLHF（2025 预印本），Thm 1、3、4、6 | 用户级标签 DP。RR 基线需要每个标签 ε/m，误差含 (e^{ε/m}+1)/(e^{ε/m}−1)；新算法速率 Õ((L/(κγ))[1/√(mn) + √d/(√m n ε)])，下界 Ω(d/√(nm) + √d/(√m n (ε+δ))) | 每个用户 m 对；输入公开 | 一个用户的标签不同 | 没有陈述 |
| Cho 与 Sun（2026 预印本），Prop 6 | 若奖励学习是 (ε,δ)-DP，整个流水线也是（后处理） | | 整个元组 (x,a¹,a²,y)，Hamming 距离 1 | 有极小极大下界 Thm 10 |
| Ghazi 等人 ICLR 2023，Thm 5 与 6 | RR-on-Bins 在所有 ε-DP 标签随机化器中达到最小期望损失；Laplace 先验估计 ε₁ 加 RR-on-Bins ε₂ 共 (ε₁+ε₂)-DP | 有限支撑先验 | 一个样本的标签 | 最优（Thm 5） |
| LabelDP-Pro ICLR 2024，§6 | "a user-level DP guarantee of (ε, δ) translates into an item-level DP guarantee of (ε/k, δ/keε) by group privacy" | 每用户 ≤ k 个样本 | 一个用户的全部样本 | 通用群隐私界 |
| Busa-Fekete 等人 ICML 2023，Thm 6.1、7.1 | 基于模型的标签 RR 在某些分布下对任何 α > 1 都不满足 (α,ε,P)-标签 RDP；Mechanism 2（替换为合成样本）在 ε ≥ 2 log(1 + (1−λ)k/λ) + Δ 时满足。Thm 5.2 的指数位置可能有乱码【需复核】 | 特征依赖于标签 | 带条件特征的标签 DP | |
| Wu 等人 AISTATS 2023 | 标签 DP 只相对于 Bayes 分类器限制攻击优势；具体公式没有提取【未核实】 | | | |
| Flocks NeurIPS 2023 | PromptPATE 用 Confident-GNMax；教师用不相交数据，所以敏感度为 1；GPT-3 在 SST-2 上 ε = 0.147（δ = 10⁻⁶）。PromptDPSGD 用矩会计【复述】 | 不相交教师 | 一个样本 | 数据相关会计 |
| DP-ICL ICLR 2024，Thm 3 与 4 | 投票直方图 Δ₂ = √2，σ = 2√(log(1.25/δ))/ε；嵌入均值 Δ = 1 | 样本先 Poisson 采样，再分成不相交子集 | 一个示例 | |
| Tang 等人 ICLR 2024，Thm 4.2 | 每个词元：p̃ = (1/M)(Σ_i p^i + N(0,2σ²I))，Σp^i 的 ℓ₂ 敏感度 ≤ √2；放大后数值组合 | 分析假设 Poisson，实验用不放回 | 一条记录 | |
| DP-OPT ICLR 2024，Thm A.3 | m 个词元给出 (O(√(m log(1/δ′))ε₀), mδ₀ + δ′) | | 加删一个样本 | |
| PMixED NAACL 2024，Thm 5.1 与 5.2 | β ≤ log(N e^{(α−1)ε_G/T} + 1 − N)/(4(α−1)α) 时每次查询 (α, ε_G/T)-RDP；T 次查询 (α, ε_G)-RDP | | **加删一个分区 D_i**；论文称"若每个用户的数据在一个子集中"则是用户级 | |
| Amin 等人 Findings EMNLP 2024，Thm 1 | ρ = r·[½(c/(sτ))² + 2/(sσ)²]，ε = ρ + √(4ρ log(1/δ))【复述】；Lemma 2：按提示的函数（如哈希）划分时并行组合；Lemma 3：敏感度 c/s | Assumption 1：划分只依赖提示 | 加删一个样本 | |
| Aug-PE，Thm 2 | T 次迭代、噪声 σ：(ε,δ)-DP 当且仅当 Φ(√T/(2σ) − εσ/√T) − e^ε Φ(−√T/(2σ) − εσ/√T) ≤ δ | 每个私有样本投一票，Δ = 1 | 加删一个样本 | 紧（iff） |
| Yu 等人 ICML 2024 | 两个阶段都读 D_real：DP 微调 (ε₁,δ₁) 与 DP 直方图过滤 (ε₂,δ₂)，用 PRV 会计组合（ε₁ = 5.94 时总 ε = 5.98）；没有端到端编号定理 | | 加删一条指令 | |

### 哪些结果可以放进 Lean 框架

框架的多阶段会计（记作 MS）陈述：一个组只为读取它记录的阶段付费，δ = 1 − ∏(1 − δ_s)，对见证流水线精确。Wu 等人的 Thm 2 是 MS 中"每个用户只进一个阶段"（∣S∣ = 1）的角落【推导】。他们说，若一个用户出现在所有三个阶段，就"需要高级组合和预算分配"，但没有处理（[来源](https://arxiv.org/html/2310.16960v2)）。MS 直接给出这个开放情况的精确基本组合答案。Yu 等人 ICML 2024 中每条指令被两个阶段读取，MS 给出 ε₁ + ε₂ 与 δ = 1 − (1−δ₁)(1−δ₂)；论文报告的是更紧的 PRV 数值，那部分不在框架内【推导】（[来源](https://arxiv.org/html/2402.13659v2)）。PSA 对同一记录读取 ∣𝒮∣ 层，MS 给出 δ = 1 − (1−δ)^{∣𝒮∣}，比 ∣𝒮∣δ 稍紧【推导】（[来源](https://arxiv.org/html/2501.18532v2)）。

框架的"二元 RR 在标签上的群代价恰为 kε"（记作 RRk）说明：PROPS 的 Lemma 1、LabelDP-Pro §6 的 RR 曲线和 AUP-RLHF 的 RR 基线用的是通用群隐私上界，而对二元 RR 这个上界**正好达到**，因为全部 k 个标签翻转时隐私损失随机变量取 ±kε【推导】（[来源](https://arxiv.org/html/2508.06783v2)）。所以 PROPS 的标注者级界对纯 RR 不能再改进；AUP-RLHF 必须把单标签预算设为 ε/m，这支持他们改用非 RR 机制的动机。K 元 RR 和 RR-on-Bins 应该也有同样的精确性，但框架目前只覆盖二元 RR【推导】。

框架的链式法则（记作 CR："标签 DP + 输入 DP ⇒ 整条记录 DP"）是 Busa-Fekete 等人批评的正面对应：当特征携带标签信息时，只有标签 DP 不够；如果特征的发布也是输入 DP，整条记录就是 DP【推导】（[来源](https://proceedings.mlr.press/v202/busa-fekete23a/busa-fekete23a.pdf)）。Cho 与 Sun 站在整元组一侧，Chowdhury、PROPS、AUP-RLHF 站在只有标签一侧，没有论文把同一条记录的标签 DP 阶段和输入 DP 阶段组合起来【推导】（[来源](https://arxiv.org/html/2603.22563v1)）。

PromptPATE、DP-ICL、Tang 等人、DP-OPT 和 Amin 等人都是框架 PATE 结果（记作 PATE-τ）在 τ = 1 时的实例【推导】。一个用户的 r 条记录落在 τ 个不同分区时，最多改变 τ 个投票或分布。笔记给出的放大后敏感度是：投票直方图 ℓ₂ 为 √(2τ)（各票移到不同类别时），若 τ 票都在同两个类别之间移动则为 τ√2，与框架的"τ 倍"一致；截断 logit 平均为 τc/s；Aug-PE 直方图为 √r（不同箱）到 r（同一箱）【推导】（[来源](https://arxiv.org/html/2407.12108)）。PMixED 保护整个分区，是群级的 τ = 1 角落。Amin 等人的 Assumption 1（按提示的函数划分）使"按用户哈希"成为可能，从而强制 τ = 1；这正是框架负载 × 扩散 ≥ 组大小（记作 LS）的权衡：按用户哈希使负载不均，但扩散为 1【推导】。Aug-PE 中有 r 个样本的用户，最坏情况 μ_user = r√T/σ，这是一个精确的群级 GDP 陈述，框架的纯 ε RRk 没有覆盖【推导】（[来源](https://arxiv.org/html/2403.01749)）。

### 空白

除了通用群隐私（PROPS）和 AUP-RLHF 的用户级标签 DP，笔记没有找到在**标注者**层面（一个标注者标很多对）给出 DP 保证的已发表论文【开放】。七篇 PATE/ICL 类论文都没有讨论"一个用户分布在多个分区"的情况【开放】（这是七篇论文中证据的缺失，不是证明）。笔记没有找到 2023–2026 年同行评审的临床语言模型论文给出正式的**病人级** DP 定理；Baumel 等人用"单个用户的数据"定义相邻，但没有说明多笔记病人的处理（[来源](https://arxiv.org/html/2409.07809v1)）。临床流水线常把编码员的标签阶段（ICD 编码）和笔记文本的输入阶段结合，CR 可以直接给出病人级整记录保证【推导】。其他 2025–2026 对齐论文（arXiv 2505.15694、2510.13512、PrivDPO 2608.05040、NeurIPS 2026 海报 "Differentially Private Sparse Reward Estimation with Preference Feedback"）只通过搜索摘要看到，定理【未核实】（[来源](https://arxiv.org/abs/2505.15694)）。

## 方向五：没有一次训练同时审计多个单位的结果

### 主要论文

| 标题 | 作者 | 会议与年份 | URL |
|---|---|---|---|
| Tight Auditing of Differentially Private Machine Learning | Milad Nasr, Jamie Hayes, Thomas Steinke, Borja Balle, Florian Tramèr, Matthew Jagielski, Nicholas Carlini, Andreas Terzis（笔记只记录姓） | USENIX Security 2023 | [USENIX](https://www.usenix.org/conference/usenixsecurity23/presentation/nasr)；[arXiv 2302.07956](https://arxiv.org/pdf/2302.07956) |
| Privacy Auditing with One (1) Training Run | Thomas Steinke, Milad Nasr, Matthew Jagielski（笔记只记录姓） | NeurIPS 2023（Outstanding Paper） | [NeurIPS](https://proceedings.neurips.cc/paper_files/paper/2023/hash/9a6f6e0d6781d1cb8689192408946d73-Abstract.html) |
| Auditing f-Differential Privacy in One Run | Mahloujifar, Melis, Chaudhuri（笔记只记录姓） | ICML 2025（oral） | [PMLR](https://proceedings.mlr.press/v267/mahloujifar25a.html) |
| Privacy Audit as Bits Transmission: (Im)possibilities for Audit by One Run | Xiang, Wang, Wang（笔记只记录姓） | USENIX Security 2025 | [USENIX](https://www.usenix.org/conference/usenixsecurity25/presentation/xiang-zihang) |
| Tight Privacy Audit in One Run | Xiang, Wang, Xiao, Tian, Wang（笔记只记录姓） | arXiv 2025（没有找到会议） | [arXiv 2509.08704](https://arxiv.org/html/2509.08704) |
| How Well Can Differential Privacy Be Audited in One Run? | Keinan, Shenfeld, Ligett（笔记只记录姓） | NeurIPS 2025（poster） | [NeurIPS](https://neurips.cc/virtual/2025/poster/120361) |
| Nearly Tight Black-Box Auditing of Differentially Private Machine Learning | Annamalai, De Cristofaro（笔记只记录姓） | NeurIPS 2024 | [arXiv 2405.14106](https://arxiv.org/pdf/2405.14106) |
| Unleashing the Power of Randomization in Auditing Differentially Private ML | Pillutla, Andrew, Kairouz, McMahan, Oprea, Oh（笔记只记录姓） | NeurIPS 2023 | [NeurIPS PDF](https://papers.neurips.cc/paper_files/paper/2023/file/d09ef5264966e17adffd3157265c9946-Paper-Conference.pdf) |
| Tighter Privacy Auditing of DP-SGD in the Hidden State Threat Model | Cebere, Bellet, Papernot（笔记只记录姓） | ICLR 2025 | [arXiv 2405.14457](https://arxiv.org/pdf/2405.14457) |
| To Shuffle or not to Shuffle: Auditing DP-SGD with Shuffling | Annamalai, Balle, Hayes, De Cristofaro（笔记只记录姓） | NDSS 2026（据 arXiv v3 脚注） | [arXiv 2411.10614](https://arxiv.org/pdf/2411.10614) |
| Privacy Auditing of Large Language Models | Panda, Tang, Nasr, Choquette-Choo, Mittal（笔记只记录姓） | ICLR 2025 | [arXiv 2503.06808](https://arxiv.org/pdf/2503.06808) |
| Natural Identifiers for Privacy and Data Audits in Large Language Models | Rossi, Marek, Boenisch, Dziedzic（笔记只记录姓） | 据 arXiv 注释被 ICLR 2026 接收（只读了摘要） | [arXiv 2606.24408](https://arxiv.org/abs/2606.24408) |
| Advancing the State-of-the-Art in Empirical Privacy Auditing | Mitchell, Andrew, Ganesh, McMahan, Kairouz（笔记只记录姓） | arXiv 2026（没有会议；只读了摘要） | [arXiv 2606.10481](https://arxiv.org/abs/2606.10481) |
| Beyond Membership: Limitations of Add/Remove Adjacency in Differential Privacy | Pradhan, Jälkö, Zanella-Béguelin, Honkela（笔记只记录姓） | 被 ICLR 2026 接收（只读了摘要） | [arXiv 2511.21804](https://arxiv.org/abs/2511.21804) |
| User Inference Attacks on Large Language Models | Kandpal, Pillutla, Oprea, Kairouz, Choquette-Choo, Xu（笔记只记录姓） | EMNLP 2024（main） | [ACL Anthology](https://aclanthology.org/2024.emnlp-main.1014) |
| One-shot Empirical Privacy Estimation for Federated Learning | Andrew, Kairouz, Oh, McMahan, Oprea, Suriyakumar（笔记只记录姓） | ICLR 2024 | [arXiv 2302.03098](https://arxiv.org/pdf/2302.03098) |
| Auditing Privacy Mechanisms via Label Inference Attacks | Busa-Fekete, Dick, Gentile, Muñoz Medina, Smith, Swanberg（笔记只记录姓） | NeurIPS 2024 | [NeurIPS](https://proceedings.neurips.cc/paper_files/paper/2024/hash/97005e2b425c93015a91c312ba5c5298-Abstract.html) |
| Observational Auditing of Label Privacy | Kalemaj, Melis, Boucher, Mironov, Mahloujifar（笔记只记录姓） | arXiv 2025（没有会议） | [arXiv 2511.14084](https://arxiv.org/abs/2511.14084) |
| Canaries in the Bank: Auditing User-Level Privacy in Private Evolution | Aketi, Ullah, Gade（笔记只记录姓） | arXiv 2026（没有会议；只读了摘要） | [arXiv 2609.13499](https://arxiv.org/abs/2609.13499) |

### 主要定理

| 论文 | 定理与公式【论文】 | 假设 | 单位 | 是否紧 |
|---|---|---|---|---|
| Nasr 等人 USENIX Security 2023 | Eq. (9)：ε_lower = max{ln((1−ᾱ−δ)/β̄), ln((1−β̄−δ)/ᾱ), 0}；Eq. (12)：μ_lower = Φ⁻¹(1−ᾱ) − Φ⁻¹(β̄)；Cor 5：μ-GDP ⇔ δ(ε) = Φ(−ε/μ + μ/2) − e^εΦ(−ε/μ − μ/2) | ᾱ, β̄ 为 Clopper–Pearson 上置信界 | 一条记录 | 白盒、每步 Dirac 梯度金丝雀时两次训练即紧；GDP 审计用 1,000 个观测即可紧 |
| Steinke 等人 NeurIPS 2023，Thm 2.1/5.2 | 正确猜测数被 Binomial(r, e^ε/(e^ε+1)) 随机主导，外加 O(δ) 项（≤ 2mδ） | m 个金丝雀各以 1/2 概率独立加入 | 一条记录（对 S 的每个坐标） | δ = 0 时紧；理想高斯例子下界 2.675 对上界 4.38 |
| Mahloujifar 等人 ICML 2025，Thm 9 与 10 | f-DP 版本的一次审计界（含递归算法）【复述，未逐符号核对；f̄ 的确切定义没有记录】 | | | 作者称是估计，不是严格上界 |
| Xiang 等人 USENIX Security 2025 | 每位互信息 MI(Bᵢ;B̂ᵢ) ≤ u_f(1/2)；只有 d ≪ n 个噪声源时一次审计不可能【复述】 | | | |
| Xiang 等人 arXiv 2509.08704，Thm 1 与 Eq. 14 | f-DP 机制的审计被"每位一个独立 f-DP 信道"主导；单位最小错误为 (α_opt + f(α_opt))/2【复述】 | | | 作者称首次在 δ > 0 时紧 |
| Keinan 等人 NeurIPS 2025，Thm 5.1 | 最优效能 E* ≤ … ≤ p(ε(M_Z))，三个差距之一是元素之间的**干扰** | 不弃权 | | |
| Steinke 等人 ICLR 2025，Thm 1 | 见方向二 | | | |
| Cebere 等人 ICLR 2025 | "Implication 1"：若一个数据点每步都被使用，隐藏中间模型不会放大隐私 | | | 每步插入时紧；稀疏插入时不紧 |
| Panda 等人 ICLR 2025 | 新词元金丝雀，黑盒，理论 ε = 4 时审计得 ε ≈ 1；100 次猜测在 99% 置信、δ = 10⁻⁵ 下最大可达 2.99 | Steinke 的实现 | 一条记录 | 远不紧 |
| Kandpal 等人 EMNLP 2024，Prop 1 | log(α_u) + KL(D_u‖D_{−u}) < T̄(D_u) ≤ α_u·χ²(D_u‖D_{−u}) | 用户内独立 | 用户 | 只报告 AUC，没有 ε 下界 |
| Andrew 等人 ICLR 2024，Thm 3.3 | 随机方向金丝雀客户端的估计 ε̂ 依概率收敛到高斯机制的精确 ε | k = o(d) 等 | 用户/客户端 | 估计，不是界 |
| Busa-Fekete 等人 NeurIPS 2024，Thm 3.5 | RR 下 IEAdv = (min{η, 1−η} − π)·𝟙{η ∈ [π, 1−π]}，π = 1/(1+e^ε) | 每条记录一个二元标签 | 标签 | |
| Pillutla 等人 NeurIPS 2023，Thm 3 | (ε,δ)-LiDP ⇔ (ε,δ)-DP | | 一条记录（K 对 K−1 金丝雀） | |
| Annamalai 等人 NDSS 2026 | 用 shuffle 训练的模型隐私被高估"最多 4 倍"，两种常见变体泄漏"最多 10 倍" | | | |

### 哪些结果可以放进 Lean 框架

框架的检验形式定理是："μ-GDP 当且仅当每个检验在水平 α 下的功效 ≤ Φ(Φ⁻¹(α) + μ)"。对一个真实错误为 (α, β) 的检验，它给出 μ ≥ Φ⁻¹(1−α) − Φ⁻¹(β)，这正是 Nasr Eq. (12) 的总体版本，是一行推论【推导】（[来源](https://arxiv.org/pdf/2302.07956)）。映射 (α,β) ↦ Φ⁻¹(1−α) − Φ⁻¹(β) 对两个参数都递减，所以置信上界加联合界给出高概率下界；Clopper–Pearson 的覆盖性质本身需要作为外部引理【推导】。Eq. (9) 是对 f_{ε,δ} 的同一逆否陈述。

在先验 1/2 下，μ-GDP 机制对一个比特的最小错误是 ½·min_α(α + G_μ(α)) = Φ(−μ/2)，在 α = Φ(−μ/2) 处达到。所以一次审计中每次猜测的准确率上限是 **Φ(μ/2)**，这是 p(ε) = e^ε/(1+e^ε) 的 GDP 版本【推导】（笔记从 Xiang 等人 Eq. 14 推出，论文中没有写出这个式子）（[来源](https://arxiv.org/html/2509.08704)）。μ-GDP 下最优检验的 AUROC 是 ∫(1 − G_μ(α))dα = Φ(μ/√2)，这是标准高斯事实，笔记没有在这些论文中找到；它给出 Kandpal 等人只定性提到的显式 AUROC 上界【推导】（[来源](https://arxiv.org/pdf/2310.09266)）。

审计中"紧"的情形正好是每步输出律为高斯平移的情形：Dirac 金丝雀、每步出现、q = 1。框架的精确紧性定理（高斯机制、DP-SGD 轨迹实例）是这些审计的理论对应。一个形式化的"审计匹配理论"陈述应该是：在最坏实例下，最优检验在每个 α 处达到功效 Φ(Φ⁻¹(α) + μ)，所以对总体错误应用 Eq. (12) 恰好返回 μ【推导】。

### 空白

笔记没有找到任何论文在**同一次训练**中同时审计记录级和用户级隐私，并对每个单位报告统计有效的下界【开放】。最接近的工作是 Andrew 等人（用户级估计，不是界）、Kandpal 等人（用户级攻击，没有 ε 界）、Panda 等人（只有记录级）、Aketi 等人（只有用户级）和 Mitchell 等人（重复插入金丝雀，细节【未核实】）（[来源](https://arxiv.org/abs/2606.10481)）。笔记也没有找到在大模型审计中使用 f-DP/GDP 一次审计检验的论文【开放】。笔记提出一个设计【推导】：在同一次训练中放入两族独立的 Bernoulli(1/2) 金丝雀——m₁ 个单记录金丝雀和 m₂ 个合成"用户"（每个是 k 条记录的块，整体加入或删除）——然后对每一族分别用 f = G_{μ_record} 和 f = G_{μ_user} 的 f-DP 一次审计界。有效性需要"对另一族比特的每个取值，机制对本族一个坐标都是 μ_g-GDP"，框架的每分组保证正好提供这个假设。联合陈述（两族的联合界）和紧性仍然【开放】，而且 Keinan 等人指出的干扰会使用户级审计变松（[来源](https://arxiv.org/pdf/2503.07199)）。群隐私预测 μ_user ≤ k·μ_record，而用户级裁剪的 DP-SGD 可以给出 μ_user = μ_record；能区分这两种预测的审计会是一个新的实证检验【推导】。Pradhan 等人指出加删相邻会高估属性隐私，这说明框架为每个分组固定一种相邻关系时必须写明是哪一种（[来源](https://arxiv.org/abs/2511.21804)）。

## 方向六：GDP 组合、精确放大和 DP-SGD 还没有完整的机器检查证明

### 主要论文与工件

| 标题 | 作者 | 会议与年份 | URL |
|---|---|---|---|
| Verified Foundations for Differential Privacy（SampCert） | Markus de Medeiros, Muhammad Naveed, Tancrède Lepoint, Temesghen Kahsai, Tristan Ravitch, Stefan Zetzsche, Anjali Joshi, Joseph Tassarotti, Aws Albarghouthi, Jean-Baptiste Tristan | PLDI 2025 | [PLDI](https://pldi25.sigplan.org/details/pldi-2025-papers/45/Verified-Foundations-for-Differential-Privacy)；[GitHub](https://github.com/leanprover/SampCert) |
| verified-gaussiandp（Lean GDP 小仓库） | Hao Xu | GitHub 2026（不是论文） | [GitHub](https://github.com/Tongji708A/verified-gaussiandp) |
| Formalization of Differential Privacy in Isabelle/HOL | Tetsuya Sato, Yasuhiko Minamide | CPP 2025 | [CPP](https://popl25.sigplan.org/details/CPP-2025-papers/5/Formalization-of-Differential-Privacy-in-Isabelle-HOL)；[arXiv 2410.15386](https://arxiv.org/abs/2410.15386) |
| Formalization of Rényi Differential Privacy in Isabelle/HOL (Draft version) | Tetsuya Sato | arXiv 2026 草稿（没有会议） | [arXiv 2610.25636](https://arxiv.org/abs/2610.25636) |
| Composition Theorems for f-Differential Privacy | Fernandes, McIver, Sadeghi（笔记只记录姓） | FoSSaCS 2026（纸面证明，没有机器检查） | [arXiv 2512.21358](https://arxiv.org/abs/2512.21358v1) |
| Modular Verification of Differential Privacy in Probabilistic Higher-Order Separation Logic（Clutch-DP） | Haselwarter, Aguirre, Gregersen, Li, Tassarotti, Birkedal（笔记只记录姓） | PLDI 2026 | [arXiv 2604.12713](https://arxiv.org/abs/2604.12713) |
| Lower bounds for hypothesis testing based on information theory（TestingLowerBounds） | Rémy Degenne | Lean 项目（已停止维护，迁移到 Statlib） | [Reservoir](https://reservoir.lean-lang.org/@RemyDegenne/testing_lower_bounds) |
| Formalizing information theory in Lean 4: divergences, hypothesis testing and the data processing inequality | Lorenzo Luccioli | 硕士论文，Bologna 2024 | [PDF](https://amslaurea.unibo.it/32676/1/MasterThesis.pdf) |
| Duet（背景，2019） | Near 等人 | OOPSLA 2019 | [arXiv 1909.02481](https://arxiv.org/abs/1909.02481v1) |

### 主要内容

SampCert 有 12,000 多行 Lean 证明。它提供一个抽象 DP 接口（单调性、自适应顺序组合、后处理、到近似 DP 的转换），实例化了纯 DP 和 zCDP（通过 Rényi 散度），并有验证过的**离散** Laplace 和离散高斯采样器、Bun–Steinke 的 zCDP→(ε,δ) 转换、SVT 和并行组合。它限于可数域，没有 f-DP/GDP、连续高斯、子采样放大或 DP-SGD（[来源](https://arxiv.org/html/2412.01671v3)）。Tongji 仓库有 13 个声明，README 自称"简化模型"；它只检查 μ 的代数恒等式（如平方和开根），没有证明组合后的机制是 μ-GDP（[来源](https://github.com/Tongji708A/verified-gaussiandp)）。Sato 与 Minamide 在 Isabelle 中形式化了一般（可非对称）相邻下的 (ε,δ)-DP、连续 Laplace、基本组合、后处理和 L1 直方图的群隐私（[来源](https://arxiv.org/html/2410.15386v1)）。Sato 的 2026 草稿有 18,043 行，包括连续高斯的 RDP、RDP 自适应组合、RDP→DP 转换和 Poisson 子采样的高斯 SGD。但它的子采样规则基于 Rényi 散度的联合凸性，作者自称"简单但粗糙"，不是 Mironov 或 Wang–Balle–Kasiviswanathan 的紧分析。作者还写道，形式化时发现"一个著名的子采样高斯核心引理中有技术缺口"，但提取的文本没有指明是哪个引理（[来源](https://arxiv.org/pdf/2610.25636)）。Clutch-DP 在 Rocq 中给出 (ε,δ) 的分离逻辑（[来源](https://arxiv.org/abs/2604.12713)）。一篇 2026 年表格基础模型论文（arXiv 2610.10068）被搜索引擎报告含 Lean 4 形式化，但摘要没有提到【未核实】（[来源](https://arxiv.org/abs/2610.10068)）。

### 哪些结果可以放进 Lean 框架，以及空白

与已找到的全部机器检查 DP 相比，以下内容看起来是新的【推导】：单侧隐私曲线；完整的测度论 GDP 组合证明及其紧性；GDP 的检验形式；高斯与 Laplace 的 iff 紧性；精确的 Poisson 放大；任意重叠分组的自适应群级 DP-SGD；多级裁剪；隐私容量的 LP 对偶；标签 DP 链式法则和群级 PATE。部分重叠的工作是：自适应组合与后处理（SampCert、Sato–Minamide、Sato 2026）；只对 L1 直方图的群隐私（Sato–Minamide）；连续高斯 RDP 与粗糙的子采样 SGD（Sato 2026）（[来源](https://arxiv.org/abs/2610.25636)）。笔记没有专门搜索"矩阵机制形式化"或"用户级 DP 形式化"，所以这两项的"不存在"只依赖一般搜索【开放】。笔记也没有找到把 DP 理论和 Lean 证明放在一起的 ACL/EMNLP 论文，但没有做专门搜索。

对一个约 900 个定理、由 AI 辅助完成的库，笔记建议投稿报告四项内容【推导】：对所有主定理运行 `#print axioms`；没有 `sorry` 或 `admit`；一份人工审查过的主陈述列表，用论文记号写出并逐一对应 Lean 名称（SampCert 用 `paper_mapping.md` 这样做）；一份明确的建模简化列表（[来源](https://github.com/leanprover/SampCert)）。Lean Zulip 上对 Math Inc 的 Gauss 的讨论显示，审稿人会追问错误形式化的陈述（[来源](https://leanprover-community.github.io/archive/stream/219941-Machine-Learning-for-Theorem-Proving/topic/Math.2C.20Inc.2C.20and.20Gauss.20discussion.html)）。投稿还应该写明：曲线是否单侧以及如何恢复对称性；实值机制与浮点实现的区别；可测性假设；每个分组用哪种相邻关系（[来源](https://arxiv.org/html/2410.15386v1)）。

## 论文结果与框架的对应：15 项已覆盖，10 项只差一个推论，11 项需要新证明

下表把论文结果放进框架。"已覆盖"指现有库的定理已经给出该结果或它的一个严格推广。"直接推论"指只需组合库中已有的定理。"需要新证明"指需要新的数学工具。凡标【推导】的条目，论文本身没有陈述该结果。

| 类别 | 论文结果 | 框架里的对应 | 说明 |
|---|---|---|---|
| 已覆盖 | GDP 组合 G_{μ1}⊗G_{μ2} = G_{√(μ1²+μ2²)}（Su 综述；Nasr Cor 5） | GDP 组合定理及其紧性 | 精确等式 |
| 已覆盖 | 确定性批 δ_D = 1/σ-GDP 曲线（Chua ICML 2024 Prop 3.1） | 高斯机制 iff 紧 + GDP 组合 | |
| 已覆盖 | Aug-PE Thm 2（T 次高斯的 iff 条件） | 高斯 iff + 组合，μ = √T/σ | |
| 已覆盖 | 单记录 Poisson 紧主导对（Chua ICML 2024） | Poisson 放大的精确 iff | 需写明置零与加删的关系 |
| 已覆盖 | ULS 用户级（Charles Thm 2） | 用户分组被采样并裁剪：W_u = 1 + Poisson 放大 | 采样单位 = 保护单位 |
| 已覆盖 | Uldp-FL 的 Σ_s w_{s,u} = 1；Marathe Lemma 3.6；Chua 的用户平均 | 每个分组的参数 W_j/σ（权重上界） | 【推导】 |
| 已覆盖 | Partial DP Thm 11（一次高斯，两个保证） | 一次高斯噪声，每个分组一个 GDP 参数 | 【推导】 |
| 已覆盖 | k 个邻居 ⇒ kC（Jiang Lemma 4.1）；Vadhan/Ghazi Lemma 6 的 kε | 覆盖数群隐私（因子 k，在陈述的范围内精确） | (ε,δ) 的 δ 放大形式可能还需一步 |
| 已覆盖 | 两级裁剪（没有论文陈述） | 多级裁剪（记录/用户/机构） | 【推导】 |
| 已覆盖 | 聚类采样中放大消失（Bun FORC 2022） | 载体分析：δ 乘以 q，ε 放大可以消失 | 设定不同：框架是高斯、Poisson、T 步；Bun 是纯 ε、不放回、单次 |
| 已覆盖 | Wu ICLR 2024 Thm 2（不相交阶段的并行组合） | 多阶段会计 MS，∣S∣ = 1 | |
| 已覆盖 | Yu ICML 2024（两阶段读同一数据） | MS，两个阶段都读，δ = 1 − (1−δ₁)(1−δ₂) | PRV 的更紧数值不在框架内 |
| 已覆盖 | PROPS Lemma 1 的 kε；LabelDP-Pro §6 的 RR 群隐私；AUP-RLHF 的 ε/m | 二元 RR 的精确群代价 kε | 说明这些界对二元 RR 不能改进 |
| 已覆盖 | Busa-Fekete ICML 2023 的批评；Cho 与 Sun 的整元组 DP | 链式法则：标签 DP + 输入 DP ⇒ 整记录 DP | 【推导】 |
| 已覆盖 | PromptPATE / DP-ICL / Tang / DP-OPT / Amin（不相交分区）；PMixED（分区级）；Amin Assumption 1（哈希划分） | PATE-τ 在 τ = 1 时；负载 × 扩散 ≥ 组大小 | 【推导】 |
| 直接推论 | Wu ICLR 2024 的开放情况"一个用户在多个阶段" | MS 直接给出精确基本组合答案 | 【推导】 |
| 直接推论 | ULS 的**记录级**保证（没有论文陈述） | 载体分析：用户为粗单位被采样，记录为细单位被保护 | 【推导】 |
| 直接推论 | Nasr Eq. (12) 与 Eq. (9) 的总体版本 | GDP 检验形式的逆否 | 置信区间部分需外部引理 |
| 直接推论 | 一次审计每次猜测的准确率 ≤ Φ(μ/2) | 检验形式在先验 1/2 下 | 【推导】 |
| 直接推论 | Steinke ICLR 2025 Thm 1 在 q = 1 时 μ = √T/σ | DP-SGD 轨迹紧性 | 【推导】 |
| 直接推论 | PSA 的 (∣𝒮∣ε, 1 − (1−δ)^{∣𝒮∣}) | 精确 (ε,δ) 组合 δ = 1 − ∏(1−δ_s) | 比 ∣𝒮∣δ 稍紧 |
| 直接推论 | DP-ICL / Tang / Amin 在用户跨 τ 个分区时的敏感度（√(2τ) 到 τ√2；τc/s） | PATE-τ | 【推导】 |
| 直接推论 | Aug-PE 中 r 个样本的用户：μ_user ≤ r√T/σ | 群因子 + GDP 组合 | 【推导】 |
| 直接推论 | 加权聚合（Huber 权重、Uldp-FL）：μ = max_u w_u C/σ | 每分组权重上界 | 【推导】 |
| 直接推论（有前提） | Yu 等人的个体会计 | 异质 μ_t 的组合 + Poisson 放大 | 需要把每组的界做成与输入无关【推导】 |
| 需要新证明 | ELS 用户级紧主导对 N(Binom(k,q),σ²)（Ganesh Thm 3.1；Charles Thm 1/3） | 组内记录独立采样的高斯混合 | 组合后需 PLD 意义的主导 |
| 需要新证明 | 插入 + 删除的双侧二项混合（Schuchardt NeurIPS 2024 Thm 3.7/3.8） | 耦合 / 条件最优传输 | |
| 需要新证明 | Jiang Thm 3.1/4.1；Charles Lemma 1 | 需要 Rényi 散度层 | 库目前没有 RDP |
| 需要新证明 | Charles Conjecture 1（σ_ELS ≤ Kσ_ULS 的 (ε,δ) 版本） | 在 GDP/PLD 下比较两个混合 | 【开放】 |
| 需要新证明 | 不放回采样放大 ε′ = ln(1 + η(e^ε−1))（Ghazi Thm 7）；shuffle；balls-and-bins（AISTATS 2025 Thm 3.1, Prop 3.3）；随机分配（Feldman–Shenfeld） | 新的采样方案 | δ_B ≤ δ_S ≤ δ_D 用联合凸性和后处理，可能较短 |
| 需要新证明 | Wang NeurIPS 2023 Lemma 3.1（f-DP 混合的联合凹性） | 一般 f-DP 混合 | 也可作为载体分析的另一种证明 |
| 需要新证明 | 最后一次迭代的 GDP（Bok ICML 2024 Thm 4.2） | 强凸收缩 + 平移插值 | |
| 需要新证明 | 相关噪声：每分组 μ_u = ‖CW_u‖₂/σ（CᵀC ≥ 0）与 ∣X∣ 上界 | 线性代数 + 现有高斯定理 | 证明短；【推导】 |
| 需要新证明 | Denisov Thm 2.1 的自适应性；MMCC；balls-in-bins MF 主导对 | 球对称性；条件组合 | |
| 需要新证明 | 一次审计界（Steinke Thm 5.2；Mahloujifar Thm 9；Xiang Thm 1）；μ-GDP 下 AUROC = Φ(μ/√2) | 统计层；对权衡函数积分 | AUROC 式为【推导】 |
| 需要新证明 | K 元 RR 与 RR-on-Bins 的精确群代价；Chowdhury 的目标扰动；PMixED 的 RDP；指数机制 / RNM | 新机制 | |

## 七个可以写成论文的角度，载体效应排第一

下表按"新颖性、可证明性、对大模型训练实践的意义"综合排序。"可证明性"中的"已证"表示现有库已经有核心定理。"最接近的已有工作"一栏供读者判断新颖性风险。

| 排名 | 角度 | 新颖性 | 可证明性 | 实践意义 | 最接近的已有工作 | 新颖性风险 |
|---|---|---|---|---|---|---|
| 1 | **载体效应**：按用户、文档、打包序列或机构采样时，记录级或实体级的 ε 放大会消失；δ 只乘以 q | 高（在高斯/GDP + T 步 + DP-SGD 下） | 高（已证：高斯夹逼、最坏方向、T 步闭式） | 高：ULS、FL 客户端采样、文本打包都是这种情况 | Bun 等人 FORC 2022（纯 ε、不放回聚类、单次发布、聚类大时 ε′ → ε）；Wang 等人 NeurIPS 2023 Lemma 3.1（公开混合下标）；Schuchardt 等人 ICML 2025（双层结构采样，λ > 1 开放，把用户级 LLM 双层采样列为未来工作）；Marathe 等人（"水平组合"开放）；Schuchardt 等人 NeurIPS 2024（相反情形） | 中：现象本身已知（Bun 2022），必须强调高斯、组合、精确性和 LLM 后果 |
| 2 | **一次训练、多单位证书**：同一 DP-SGD 运行对记录、用户、文档、标注者、机构各给一个 μ_g，分组可重叠，含干扰与容量 LP | 中高 | 高（已证：每分组 W_j/σ、多级裁剪、干扰、LP 对偶） | 高：数据有多个合理单位（发件人与邮件线程、作者与文档） | Ganesh 等人 ICML 2025（固定超图、多用户样本，但先做贡献限制、每次一个单位）；Ghazi 等人 ITCS 2023 Thm 11（两个保证）；Charles 等人与 Chua 等人（单一单位）；Uldp-FL（权重和为 1） | 中：审稿人可能认为"一次高斯给每个分组一个敏感度"很直接；价值在重叠、干扰、LP 和精确性 |
| 3 | **后训练流水线的单位会计**：一个用户进入多个阶段（SFT、奖励模型、PPO/DPO、合成数据、蒸馏）；标签 DP + 输入 DP 链式法则；标注者级精确 kε；PATE 中用户跨 τ 个分区与按用户哈希划分 | 中 | 高（已证：MS、CR、RRk、PATE-τ、LS） | 很高（ACL 读者熟悉这些流水线） | Wu 等人 ICLR 2024（明说"一个用户在多个阶段"未处理）；Yu 等人 ICML 2024（同一数据两阶段，PRV）；PROPS TMLR 2025；Cho 与 Sun 2026 预印本；Chen 等人 2025 预印本；AUP-RLHF 2025 预印本；PMixED NAACL 2024；Amin 等人 Findings EMNLP 2024 | 中高：基本组合与并行组合是常识；新内容是精确（见证）陈述和单位记账 |
| 4 | **重叠保护块的混合主导对**：把 Ganesh/Charles 的 Binom(k,q) 混合推广到被保护块与采样单位任意重叠的情况，得到 Poisson-二项型混合，并用同样的一维构造证明紧 | 中高 | 中（需要新的混合主导证明） | 中高 | Ganesh 2024；Charles 等人；Schuchardt 等人 NeurIPS 2024；Jiang 等人 PVLDB 2025 | 中：方法路线清楚，别人可能很快做出 |
| 5 | **相关噪声的多分组保证**：μ_g = max_{u∈g} ‖C W_u‖₂/σ（CᵀC ≥ 0），按相邻关系分别自适应；一般情况用 ∣X∣ 上界 | 中 | 高（短的线性代数 + 已有高斯定理；自适应部分需新证明） | 中高：BLT/DP-FTRL 已用于生产（Gboard） | Choquette-Choo 等人 ICML 2023 Cor 2.1/Eq. 3；BandMF NeurIPS 2023 Prop E.1 与 Thm 2；Denisov NeurIPS 2022 Thm 2.1；Ganesh 等人 ICML 2025（σ/√k）；BLT EMNLP 2024 Industry Eq. 6；2025 专著（未读章节可能已有类似式子【未核实】） | 高："已是常识"的风险最大 |
| 6 | **大模型的多单位一次审计**：同一次训练放入单记录金丝雀和 k 记录"合成用户"金丝雀，各用 GDP 一次审计界；准确率上限 Φ(μ/2) | 高 | 中（每族转换是推论；一次审计统计界与紧性需新工作） | 高，但实验成本高 | Steinke 等人 NeurIPS 2023；Mahloujifar 等人 ICML 2025；Xiang 等人 USENIX Security 2025 与 arXiv 2509.08704；Panda 等人 ICLR 2025；Andrew 等人 ICLR 2024；Kandpal 等人 EMNLP 2024；Aketi 等人 2026 预印本；Mitchell 等人 2026 预印本（重复金丝雀，细节【未核实】）；Keinan 等人 NeurIPS 2025（干扰） | 中：两篇 2026 预印本只读了摘要，可能重叠 |
| 7 | **Charles Conjecture 1**：在 GDP/PLD 下证明 σ_ELS ≤ K·σ_ULS，或给出反例 | 高 | 低（开放问题，结果不确定） | 中：帮助选择 ELS 还是 ULS | Charles 等人 Lemma 1（只有整数阶 RDP 版本） | 低（如果做成），但失败风险高 |

**角度一的要点。** 论文的核心定理已经在库中：粗单位被 Poisson 采样、细单位被保护时，δ 乘以 q，而 ε 放大可以消失。投稿要把它翻译成大模型的语言。第一个推论是 ULS 的记录级保证，这是笔记明确指出没有论文陈述的结果（[来源](https://arxiv.org/html/2407.07737v1)）。第二个推论是：文本被打包成训练序列后，打包方式决定有效单位；JAIR 2026 综述的搜索摘要提到大多数 DP 合成文本论文"省略了隐私单位的讨论"，但笔记没有读全文【未核实】（[来源](https://arxiv.org/abs/2512.03238)）。与 Bun 等人的差异必须放在引言：他们的结论是纯 ε、单次、不放回；本工作是高斯曲线、Poisson、T 步组合、DP-SGD，且有最坏方向和闭式（[来源](https://drops.dagstuhl.de/storage/00lipics/lipics-vol218-forc2022/LIPIcs.FORC.2022.1/LIPIcs.FORC.2022.1.pdf)）。Schuchardt 等人 ICML 2025 把用户级 LLM 微调的双层采样列为未来工作，这既是机会，也说明同组作者可能在做（[来源](https://arxiv.org/html/2502.02410v3)）。

**角度二的要点。** 这个角度回答实践问题："我的一次微调对每个可能的单位各给出多少保护？"它可以直接利用 Ganesh 等人 ICML 2025 的固定超图相邻作为一个分组的定义，再展示框架不需要先做贡献限制也能给出每个单位的精确参数（[来源](https://arxiv.org/html/2503.03622)）。Chua 等人在 Enron 上以发件人为单位（[来源](https://arxiv.org/html/2406.14322v3)），Kandpal 等人指出数据常常不能分成不相交用户（"邮件线程、协作文档"）（[来源](https://arxiv.org/pdf/2310.09266)），这两点可作为重叠分组的动机。

**角度三的要点。** 这个角度对 NLP 读者最直观。Wu 等人在正文中写出了 MS 要去掉的假设，所以引言可以直接引用它（[来源](https://arxiv.org/html/2310.16960v2)）。审稿人可能说"基本组合是常识"。回应应该是：精确性（见证流水线上等号成立）、δ = 1 − ∏(1−δ_s) 的锐度、标注者级 RR 的 kε 不能改进，以及 CR 填补的"标签阶段 + 输入阶段"组合，这些都没有论文陈述。

**组合建议。** 一篇长文可以把角度一作为主结果，角度二作为框架，角度三作为后训练应用，Lean 证明作为可信度来源。角度四和角度五适合作为后续工作或附录中的扩展。角度七只适合作为附带的探索。

## Conclusion

笔记显示，近期文献的主要缺口不在"单个单位的会计更紧一点"，而在**单位之间的关系**：采样单位与保护单位不一致、一个人跨多个阶段或分区、多个单位同时需要保护。每一篇相关论文都用一个假设回避了这些关系——每个用户只进一个阶段（Wu 等人）、数据按用户划分（PMixED、Amin 等人）、先做贡献限制（Ganesh 等人 ICML 2025）、或者假设 Poisson 而实现用 shuffle（Chua 等人、Charles 等人）。现有 Lean 库的多重分组结果，正好是去掉这些假设后的精确陈述。所以，库的价值不只是"把已知结果机器检查一遍"，而是给出文献明确留下的若干情况的答案，并且附有 iff 级别的紧性。

主要风险有两个。第一，载体效应和每分组敏感度在概念上接近已知结果（Bun 等人 2022、partial DP、矩阵机制的敏感度公式），审稿人可能认为它们是常识；投稿必须用大模型的具体后果（ULS 的记录级保证、打包序列、多阶段对齐）说明这些结果改变了实践中的数字。第二，若干关键比较对象只核实到摘要（Mitchell 等人与 Aketi 等人的审计、专著的多参与章节、Charles 等人的会议信息），投稿前应该逐一读全文，确认没有人已经陈述了同样的定理。
