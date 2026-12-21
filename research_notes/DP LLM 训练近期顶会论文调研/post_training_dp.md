# Differential privacy in LLM post-training (alignment, label DP, PATE/ICL, private prediction, DP synthetic text, DP distillation), 2023–2026

How to read these notes. Every paper below was checked on the web (arXiv abstract or HTML, proceedings page, or the PDF text). Theorem text comes from the arXiv HTML or PDF. Where the fetch tool paraphrased a theorem, the formula is given in my notation and marked "restated". Anything I could not check is marked **unverified**. Framework names used in the Inferences: **(CR)** chain rule "label-DP + input-DP ⇒ full-record DP"; **(RRk)** exact group cost k·ε of binary RR on labels; **(PATE-τ)** PATE sensitivity for a group spread over τ teachers; **(MS)** multi-stage accounting where a group pays only for the stages that read its records, with δ = 1 − ∏(1 − δ_s); **(LS)** load × spread trade-off for data splits.

## Q1. DP alignment / RLHF / DPO / steering: which stages are private, how are they composed, which unit is protected?

### Takeaway
Published DP-alignment work uses three units: (a) **one record in one stage's dataset**, with parallel composition over disjoint stage datasets (Wu et al. ICLR 2024, Chen et al. 2025); (b) **one preference label**, through RR or central label DP (Chowdhury et al. AISTATS 2024, PROPS TMLR 2025); (c) **one demonstration triple** (PSA, ICLR 2025). Only PROPS (by basic composition, k·ε) and AUP-RLHF (2025 preprint) treat a labeler or user who gives many labels. Wu et al. state outright that their parallel-composition claim needs "a single user can contribute to at most one of three datasets". That condition is exactly the hypothesis our (MS) result removes.

### Cited Findings

**Wu, Inan, Backurs, Chandrasekaran, Kulkarni, Sim — "Privately Aligning Language Models with Reinforcement Learning", ICLR 2024** ([arXiv 2310.16960](https://arxiv.org/abs/2310.16960); [ICLR proceedings](https://proceedings.iclr.cc/paper_files/paper/2024/hash/477b39bfb9db99f60914dbfed5f23eb2-Abstract-Conference.html))
- Mechanism: a three-stage pipeline. (1) SFT with DP-SGD on D1 (prompt plus reference answer). (2) Reward model with DP-SGD on D2 (two generations plus a preference bit), only in the human-preference setting. (3) DPPPO, a PPO variant using DP-SGD, on D3 (unlabeled prompts). The reward model is trained with DP so that PPO can use it as a public object (post-processing), and T_PPO = 1 so that subsampling amplification holds. — [arXiv HTML](https://arxiv.org/html/2310.16960v2)
- Adjacency: Definition 1 is standard (ε,δ)-DP for D1, D2 "differing in at most one entry". Neighbours "differ by a single sample in one of these three datasets", and the paper assumes "a single user can contribute to at most one of three datasets". — [arXiv HTML](https://arxiv.org/html/2310.16960v2)
- Composition: **parallel composition** (McSherry 2009) over the disjoint D1, D2, D3. Every stage runs at the same (ε,δ), so the total is (ε,δ), not a sum. If one user could appear in all three datasets, the authors say advanced composition and a budget split would be needed, and they do not pursue this. — [arXiv HTML](https://arxiv.org/html/2310.16960v2)
- Theorem 2 (verbatim): "Our DP alignment framework is (ϵ,δ)-differentially private." No proof is given in the text. Accounting is cited to Abadi et al. 2016 and Gopi et al. 2021 (PRV accountant). Experiments use ε ∈ {1,2,4,8} with δ = 1/|D|. — [arXiv HTML](https://arxiv.org/html/2310.16960v2)
- Stated limitations: the single-stage-per-user assumption; T_PPO > 1 needs new accounting; open questions on tighter guarantees and the online setting. — [arXiv HTML](https://arxiv.org/html/2310.16960v2)

**Ray Chowdhury, Zhou, Natarajan — "Differentially Private Reward Estimation with Preference Feedback", AISTATS 2024 (PMLR 238)** ([PMLR](https://proceedings.mlr.press/v238/ray-chowdhury24a.html); [arXiv 2310.19733](https://arxiv.org/pdf/2310.19733))
- Model: BTL, P(y_i = 1 | x_i) = σ(x_iᵀθ*), with x_i = φ(s_i,a_i¹) − φ(s_i,a_i⁰). Assumption 2.1: θ* ∈ Θ_B = {⟨1,θ⟩ = 0, ‖θ‖ ≤ B} and ‖φ‖ ≤ L. The data (s_i, a_i⁰, a_i¹) is public and only y_i ∈ {0,1} is private. — [PDF text](https://arxiv.org/pdf/2310.19733)
- Definition 2.2 (central label DP): (ε,δ)-label DP "for any two datasets D and D′ that differ in the label of a single sample". Definition 2.3 (local): each label is privatized by a local randomizer R with P[R(y)∈S] ≤ e^ε P[R(y′)∈S] + δ. Remark 2.4: local label DP implies central label DP by post-processing. — [PDF text](https://arxiv.org/pdf/2310.19733)
- Mechanism: binary RR, P[ỹ = y] = e^ε/(1+e^ε) = σ(ε). Then either an MLE on the flipped labels or a debiased-loss estimator θ̂_RR. — [PDF text](https://arxiv.org/pdf/2310.19733)
- Theorem 3.1 (local lower bound, semi-norm): for any ε-local-label-DP estimator, E‖θ̂ − θ*‖²_{Σ_D+λI} ≥ Ω(d/n + d/((e^ε − 1)² n)). Theorem 3.2 gives the ℓ₂ analogue. — [PDF text](https://arxiv.org/pdf/2310.19733)
- Theorem 4.1 (MLE, needs ε > 2LB): ‖θ̃_MLE − θ*‖_{Σ_D+λI} ≤ (C/γ)·((e^{ε−2LB}+1)/(e^{ε−2LB}−1))·√((d+log(1/α))/n) + √λ B, with γ = 1/(2+e^{−2LB}+e^{2LB}). — [PDF text](https://arxiv.org/pdf/2310.19733)
- Theorem 4.2 (debiased RR): with probability ≥ 1−α, ‖θ̂_RR − θ*‖_{Σ_D+λI} ≤ (C/γ)·((e^ε+1)/(e^ε−1))·√((d+log(1/α))/n) + C′√λ B. The privacy cost is O((1/(e^ε−1))√(d/n)), which matches Theorem 3.1. — [PDF text](https://arxiv.org/pdf/2310.19733)
- Theorem 4.5 (SGD-RR, ℓ₂, Assumption 4.4: λ_min(Σ) ≥ κ): ‖θ̂_SGD-RR − θ*‖ ≤ C·(L/(γκ))·((e^ε+1)/(e^ε−1))·√(log(log n/α)/n). — [PDF text](https://arxiv.org/pdf/2310.19733)
- K-wise extension (Plackett–Luce with the top choice only) uses K-RR. — [PDF text](https://arxiv.org/pdf/2310.19733)
- Central model: Theorem 5.1 (lower bound) E‖θ̂ − θ*‖² ≥ Ω(d/(nL²) + d²/(n²(ε+δ)²)). Mechanism: objective perturbation, θ̂_obj = argmin_{θ∈Θ_B} l_D(θ) + (β/2)‖θ‖² + wᵀθ, with w ~ N(0,σ²I). **Theorem 5.2 (Privacy):** with σ = L√(8 log(2/δ) + 4ε)/ε, Algorithm 2 is (ε,δ)-label DP (central). Theorem 5.3 and Corollary 5.4 give error Õ(L√(d log(1/δ))/(nεκγ) + L/(κγ√n)). The gap between upper and lower bounds (a factor of d) is stated as open. — [PDF text](https://arxiv.org/pdf/2310.19733)
- Unit: one label of one comparison. The text motivates "protecting privacy of each individual labelers", but the definitions are per-sample label adjacency. No result for labelers with several labels was found in the text I extracted (grep for "group", "user-level" and "each labeler" found only motivation). — [PDF text](https://arxiv.org/pdf/2310.19733)

**Teku, Tian, Bhattacharjee, Chakraborty, Bedi, Tandon — "PROPS: Progressively Private Self-alignment of Large Language Models", TMLR 2025** ([arXiv 2508.06783](https://arxiv.org/abs/2508.06783); [MLAnthology TMLR](https://mlanthology.org/tmlr/2025/teku2025tmlr-props))
- Definition 2 (preference-level (ε,δ)-DP): neighbours differ in one preference, ℓ_i ↦ 1 − ℓ_i. RR flips with γ_ε = 1/(1+e^ε). — [arXiv HTML](https://arxiv.org/html/2508.06783v2)
- Mechanism: apply RR to all labels, then split into K disjoint subsets D₁..D_K (with K = 2, n₁ = n₂ = n/2). Stage 1: DPO on D₁ with RR labels gives M₁. Stage k: M_{k−1} labels D_k, and these labels are fused with the RR labels by an MLE rule Λ = (−1)^{ℓ_RR} log((1−γ_ε)/γ_ε) + (−1)^{ℓ_M} log((1−γ_M)/γ_M), with an estimate γ̂_M = (μ − γ_ε)/(1 − 2γ_ε). Privacy rests on post-processing plus each label being used in exactly one stage. — [arXiv HTML](https://arxiv.org/html/2508.06783v2)
- **Lemma 1 (privacy):** PROPS is (ε,0)-preference-DP. If no labeler labels more than k pairs, then by basic composition it is (kε,0) at the labeler level. An "advanced composition" variant is printed as ε_Labeler = kε² + ε√(2k log(1/δ′)), δ = δ′. Caution: this differs from the standard Dwork–Rothblum–Vadhan bound ε√(2k ln(1/δ′)) + kε(e^ε − 1). — [arXiv HTML](https://arxiv.org/html/2508.06783v2)
- Theorem 1 (utility, two stages, log-linear policy): ‖θ̂_PROPS − θ*‖ ≤ O(√κ/(γβ(1 − 2 min(γ_M1, γ_ε)))·√(d/n₂)). — [arXiv HTML](https://arxiv.org/html/2508.06783v2)
- Limitations: prompts and responses are not protected (labels only); labeler-level guarantees weaken as k grows; binary preferences only. — [arXiv HTML](https://arxiv.org/html/2508.06783v2)

**Goel, Hu, Gurevych, Sanyal — "PSA: Differentially Private Steering for Large Language Model Alignment", ICLR 2025** ([arXiv 2501.18532](https://arxiv.org/abs/2501.18532); [ICLR poster](https://iclr.cc/virtual/2025/poster/28523))
- Mechanism (Algorithm 1, per layer l ∈ 𝒮): d_i^l = h_l(p_i,c_i⁺) − h_l(p_i,c_i⁻); clip and scale d̄_i^l = d_i^l / max{C_l, ‖d_i^l‖}, so ‖d̄‖ ≤ 1; v_l^priv = (1/n)Σ_i d̄_i^l + N(0,σ²) with σ = 2√(2 ln(1.25/δ))/(nε). This implies Δ = 2/n under replace-one adjacency (my inference; the paper does not derive it). — [arXiv HTML](https://arxiv.org/html/2501.18532v2)
- Unit: one demonstration triple (p_i, c_i⁺, c_i⁻). Replace versus add/remove is not specified. — [arXiv HTML](https://arxiv.org/html/2501.18532v2)
- Facts 2.1–2.3: Gaussian mechanism, basic composition ((ε,δ)+(ε,δ) ⇒ (2ε,2δ)), post-processing. Guarantee (prose, not numbered): the released steering vectors over |𝒮| layers are (|𝒮|ε, |𝒮|δ)-DP by basic composition, and unlimited steered queries are post-processing. There is no utility theorem. — [arXiv HTML](https://arxiv.org/html/2501.18532v2)

**Chen, Tang, Liu, Xu — "Improved Algorithms for Differentially Private Language Model Alignment", arXiv 2505.08849 (May 2025; no venue stated)** ([arXiv](https://arxiv.org/abs/2505.08849))
- DP-AdamW, with P sequential phases, each on a disjoint partition 𝒟_p. The paper says disjointness prevents costs from adding, but gives no formal proof. Accounting is (Eε, Eδ) over E epochs. Example-level unit. There are no numbered theorems, and the paper mentions both a custom accountant and a moments accountant, which conflict. — [arXiv HTML](https://arxiv.org/html/2505.08849v1)

**Zhang, Lei, Ding, Li, Xiang, Xu, Xu, Wang — "Towards User-level Private Reinforcement Learning with Human Feedback" (AUP-RLHF), arXiv 2502.17515 (Feb 2025; no venue on page)** ([arXiv HTML](https://arxiv.org/html/2502.17515v1))
- Definition: (ε,δ) **user-level label DP**. Neighbours differ in the labels of one user. Each user gives m preference pairs; prompts and responses are public. — [arXiv HTML](https://arxiv.org/html/2502.17515v1)
- Critique of the group-privacy baseline: user-level ε via RR needs per-label ε/m. Theorem 1: θ̂_RR is ε-DP and ‖θ̂_RR − θ*‖₂ ≤ O((1/(γ√λ_min(Σ_D)))·((e^{ε/m}+1)/(e^{ε/m}−1))·√((d+log(1/α))/(nm))). The error grows with m. — [arXiv HTML](https://arxiv.org/html/2502.17515v1)
- AUP-RLHF: users are split into k disjoint subsets; per-user averaged gradients; an AboveThreshold concentration test; outlier removal; Gaussian noise ∝ τ² with τ ≈ Õ(1/√m). Theorem 3: with σ = Õ((n/ñ)·ε/√(T ln(1/δ))), the algorithm is (ε,δ) user-level label DP. Theorem 4: E‖θ̂ − θ*‖ ≤ Õ((L/(κγ))[1/√(mn) + √d/(√m n ε)]). Theorem 6 (lower bound): Ω(d/√(nm) + √d/(√m n (ε+δ))). — [arXiv HTML](https://arxiv.org/html/2502.17515v1)

**Cho, Sun — "Privacy-Preserving Reinforcement Learning from Human Feedback via Decoupled Reward Modeling", arXiv 2603.22563 (Mar 2026; no venue)** ([arXiv HTML](https://arxiv.org/html/2603.22563v1))
- Unit: the full tuple (x, a¹, a², y), with Hamming-1 adjacency. The paper argues label DP fits annotator privacy, not end-user privacy. Only reward learning is DP; the Gibbs or best-of-N policy is post-processing. Proposition 6: if reward learning is (ε,δ)-DP then so is the pipeline. Theorem 9: Δ_η ≤ Õ(ηd/n + ηd/(n²ε²)). Theorem 10 (minimax lower bound): R_n ≥ c_η max{d/n, min(1/(nε), d/(n²ε²))}. The paper contrasts its design with DP-RLHF's disjoint halves under parallel composition. — [arXiv HTML](https://arxiv.org/html/2603.22563v1)

**Other 2025–2026 items found but checked only via search snippets (treat as partly unverified):**
- Zhou, Wu, Orabona, "A Unified Theoretical Analysis of Private and Robust Offline Alignment: from RLHF to DPO", arXiv 2505.15694 — [arXiv](https://arxiv.org/abs/2505.15694)
- "Offline and Online KL-Regularized RLHF under Differential Privacy", arXiv 2510.13512. Local label DP; the snippet reports regret O(d_F log(N_F T)/(e^ε−1)²) — [arXiv](https://arxiv.org/abs/2510.13512v1)
- "Differentially Private Sparse Reward Estimation with Preference Feedback" (Ding et al.), listed as a NeurIPS 2026 poster — [NeurIPS](https://neurips.cc/virtual/2026/poster/148832)
- "Private Direct Preference Optimization for LLM Alignment" (PrivDPO), arXiv 2608.05040, label-DP-style "preference privacy" — [arXiv](https://arxiv.org/pdf/2608.05040)
- DPPrefSyn, DP synthetic preference data, arXiv 2605.30808 — [arXiv](https://arxiv.org/html/2605.30808)

### Inferences
- **Wu et al. ICLR 2024 is a special case of (MS).** It assumes each user touches one stage, so every user pays only that stage's (ε,δ). (MS) drops the assumption. A user whose records lie in a set S of stages pays Σ_{s∈S} ε_s with δ = 1 − ∏_{s∈S}(1 − δ_s). Wu et al.'s Theorem 2 is the |S| = 1 corner. Their "would need advanced composition" remark is the gap that (MS) fills with an exact basic-composition statement.
- **Chowdhury et al., PROPS and AUP-RLHF's RR baseline are instances of (RRk).** PROPS Lemma 1 (kε for a labeler with k labels) and LabelDP-Pro's group-privacy step (Q2) use the generic group-privacy upper bound. (RRk) shows that for binary RR the value kε is *exact*: the privacy-loss random variable takes ±kε when all k labels flip. So the PROPS labeler-level bound cannot be improved for pure RR, and AUP-RLHF's choice of per-label ε/m is forced for RR-based user-level label DP. This supports their motivation for a non-RR mechanism.
- **The PROPS stage split is an (LS) instance.** Labels are split disjointly across K stages, so load = 1 stage per label. A labeler whose k labels fall across several stages still pays kε, because RR is applied once to every label before the split. Spreading does not matter here: the RR step is the only private access.
- **Cho & Sun and Wu et al. sit on the full-record side of (CR).** Chowdhury, PROPS, AUP-RLHF and PrivDPO sit on the label-only side. (CR) states that label-DP(ε_L) plus input-DP(ε_I) gives a full-record guarantee. None of these papers composes a label-DP stage with an input-DP stage on the same record, so this is a gap our chain rule can fill directly. Example: DP prompts via Yu et al. (Q4) plus RR labels via PROPS gives full-tuple DP.
- PSA's (|𝒮|ε, |𝒮|δ) uses basic composition over layers on the *same* records. Under (MS) every demonstration reads all |𝒮| layer-stages, so δ_total = 1 − (1−δ)^{|𝒮|}, which is slightly sharper than |𝒮|δ.

### Gaps
- I could not open the PROPS proof of Lemma 1 to see whether its "advanced composition" formula is a typo; it disagrees with the standard form.
- The full PDFs of Zhou–Wu–Orabona (2505.15694), the KL-regularized RLHF paper (2510.13512), PrivDPO (2608.05040) and Ding et al. (sparse rewards) were not opened; theorem statements are unverified.
- I found no published paper that states a DP guarantee at the **annotator** level where one annotator labels many comparisons, other than via generic group privacy (PROPS) or AUP-RLHF's user-level label DP.

## Q2. Label DP (RR with prior, regression, LabelDP-Pro, critiques, user-level/multi-label)

### Takeaway
Label DP throughout this line of work uses the adjacency "differ on the label of a single training example". The only group-level treatment I found inside the label-DP canon is LabelDP-Pro (ICLR 2024, Section 6). It handles a user with k examples by *generic group privacy*: a user-level (ε,δ) target becomes item-level (ε/k, δ/(k e^ε)). The AUP-RLHF (2025) RR baseline uses the same reduction. Two critiques limit what label DP means. Wu et al. (AISTATS 2023) show label DP bounds attack advantage only relative to the Bayes classifier. Busa-Fekete et al. (ICML 2023) show label-only RR can be arbitrarily weak when features depend on labels.

### Cited Findings

**Ghazi, Kamath, Kumar, Leeman, Manurangsi, Varadarajan, Zhang — "Regression with Label Differential Privacy", ICLR 2023** ([arXiv 2212.06074](https://arxiv.org/abs/2212.06074); [ICLR](https://iclr.cc/virtual/2023/poster/10740))
- Definition 2: datasets are adjacent if they "differ on the label of a single training example"; ε-label DP is ε-DP under this adjacency. — [ar5iv](https://ar5iv.labs.arxiv.org/html/2212.06074)
- RR-on-Bins (Algorithm 1), with Φ: 𝒴 → 𝒴̂ non-decreasing: Pr[Ŷ = ŷ] = e^ε/(e^ε + |𝒴̂| − 1) if ŷ = Φ(y), and 1/(e^ε + |𝒴̂| − 1) otherwise. — [ar5iv](https://ar5iv.labs.arxiv.org/html/2212.06074)
- Theorem 5 (optimality): for losses satisfying Assumption 4 and any finitely supported prior P, some RR-on-Bins with non-decreasing Φ attains the minimum expected loss among all ε-DP label randomizers. Algorithm 2 is a DP over interval partitions running in O(k²). — [ar5iv](https://ar5iv.labs.arxiv.org/html/2212.06074)
- Theorem 6 (composition): LabelRandomizer_{ε₁,ε₂} (Laplace histogram prior with scale 2/ε₁, then RR-on-Bins with ε₂) is (ε₁+ε₂)-DP. Theorem 7: with an estimated prior, the excess loss is O(B√(|𝒴|/n)) when ε₁ = √(|𝒴|/n). — [ar5iv](https://ar5iv.labs.arxiv.org/html/2212.06074)
- No discussion of user-level privacy or several labels per user was found in the part I read. — [ar5iv](https://ar5iv.labs.arxiv.org/html/2212.06074)

**Badanidiyuru, Ghazi, Kamath, Kumar, Leeman, Manurangsi, Varadarajan, Zhang — "Optimal Unbiased Randomizers for Regression with Label Differential Privacy", NeurIPS 2023** ([proceedings](https://papers.nips.cc/paper_files/paper/2023/hash/bd5d436621dd3ee728b11c067d32d488-Abstract-Conference.html); [arXiv 2312.05659](https://arxiv.org/html/2312.05659v1))
- Definition 3 (feature-oblivious label DP): a labels party sends one message M(y₁..y_n) that is ε-DP under single-y_i adjacency. Theorem 5: a randomizer preserves the Bayes-optimal predictor for all distributions iff it is unbiased (E[M(y)] = y). Theorem 6: for convex loss and finitely supported prior there is an optimal ε-DP unbiased randomizer with ≤ 2|𝒴| outputs. Lemma 8: grid discretization costs ≤ KΔ. Prior estimation is a Laplace histogram (ε₁) plus the randomizer (ε₂), giving ε₁+ε₂ total. No user-level discussion. — [arXiv HTML](https://arxiv.org/html/2312.05659v1)

**Ghazi, Huang, Kamath, Kumar, Manurangsi, Zhang — "LabelDP-Pro: Learning with Label Differential Privacy via Projections", ICLR 2024** ([ICLR proceedings](https://proceedings.iclr.cc/paper_files/paper/2024/hash/00153f90d9177dd3a872133972bc8dea-Abstract-Conference.html))
- Definition 2 (verbatim): "A randomized training algorithm A is (ε, δ)-LabelDP if it is (ε, δ)-DP when two input datasets differ on the label of a single training example." — [PDF](https://proceedings.iclr.cc/paper_files/paper/2024/file/00153f90d9177dd3a872133972bc8dea-Paper-Conference.pdf)
- Mechanism: DP-SGD (central, approximate DP) followed by a feature-only Denoiser. SelfSpan projects g̃_t onto span{∇ℓ(θ_t,(x_i,κ))}_{i∈I_t^G, κ∈[K]}; SelfConv and AltConv project onto convex hulls, AltConv on an independent batch so that subsampling amplification is kept. The projection uses only features, so it is post-processing for label DP. — [PDF](https://proceedings.iclr.cc/paper_files/paper/2024/file/00153f90d9177dd3a872133972bc8dea-Paper-Conference.pdf)
- **User-level (Section 6):** neighbours "differ on all the examples from a single user". On Criteo Attribution each user is capped at k ∈ {2,5,10} examples. For RR they "use group privacy (see e.g. Vadhan, 2017)"; for DP-SGD and LabelDP-Pro they use per-user gradients. Quote: "a user-level DP guarantee of (ε, δ) translates into an item-level DP guarantee of (ε/k, δ/keε) by group privacy". The paper also notes that small ε "is also essential for user-level privacy where the privacy budget is shared by multiple examples of each user". — [PDF](https://proceedings.iclr.cc/paper_files/paper/2024/file/00153f90d9177dd3a872133972bc8dea-Paper-Conference.pdf)
- Theory: Lemmas 3, 4, 6, 7 give bias–variance and excess-loss bounds for projected noisy gradients. I found no separate numbered privacy theorem beyond the standard DP-SGD accounting. — [PDF](https://proceedings.iclr.cc/paper_files/paper/2024/file/00153f90d9177dd3a872133972bc8dea-Paper-Conference.pdf)

**Wu, Zhou, Weinberger, Guo — "Does Label Differential Privacy Prevent Label Inference Attacks?", AISTATS 2023 (PMLR 206: 4336–4347)** ([PMLR](https://proceedings.mlr.press/v206/wu23a.html); [arXiv 2202.12968](https://arxiv.org/abs/2202.12968))
- Claim (abstract): label DP limits a label-inference adversary's advantage *relative to the Bayes classifier*. At ε = 0 the optimal attack is the Bayes classifier and does not depend on the training labels. The bound gives guidance for choosing ε. — [arXiv abstract](https://arxiv.org/abs/2202.12968)
- The exact bound formula was **not extracted** (unverified).

**Busa-Fekete, Muñoz Medina, Syed, Vassilvitskii — "Label Differential Privacy and Private Training Data Release", ICML 2023 (PMLR 202: 3233–3251)** ([PMLR](https://proceedings.mlr.press/v202/busa-fekete23a.html))
- Definition 4.2 (label DP with static features): D_α(M(x,y)‖M(x,y′)) ≤ ε. Definition 4.3 (label DP with conditional features): D_α(M(f_P(y),y)‖M(f_P(y′),y′)) ≤ ε, where f_P(y) samples x ~ P_{X|y}. — [PDF](https://proceedings.mlr.press/v202/busa-fekete23a/busa-fekete23a.pdf)
- Theorem 5.1 (attributed to Wu et al. 2022): for any ε ≥ 0 there is an (∞,ε)-label-RDP mechanism and a P such that M has no (ε̃,P)-expected attack utility for any ε̃ < 1. — [PDF](https://proceedings.mlr.press/v202/busa-fekete23a/busa-fekete23a.pdf)
- Theorem 5.2: under (α,ε,P)-label RDP with conditional features, the attack utility is bounded by ε̃ = 1 − exp(−ε)δ^{1/(α−1)}(1 − p*) − (k−1)δ ℓ* (as extracted from the PDF text; the exponent layout may be garbled). — [PDF](https://proceedings.mlr.press/v202/busa-fekete23a/busa-fekete23a.pdf)
- Theorem 6.1: model-based RR on labels (Mechanism 1) does not satisfy (α,ε,P)-label RDP for any α > 1, ε < ∞, for some P. Theorem 7.1: Mechanism 2 (synthetic-example replacement) satisfies (α,ε)-label RDP for ε ≥ 2 log(1 + (1−λ)k/λ) + Δ, when D_α(P_{X|y}‖P̂_{X|y}) ≤ Δ. — [PDF](https://proceedings.mlr.press/v202/busa-fekete23a/busa-fekete23a.pdf)

**User-level DP fine-tuning (background for group costs)**
- Chua et al., "Mind the Privacy Unit! User-Level Differential Privacy for Language Model Fine-Tuning" (COLM 2024 per search; arXiv 2406.14322). Proposition 1 (group privacy, Vadhan 2017): an (ε,δ)-DP mechanism on k-capped data is (kε, δ·(e^{kε}−1)/(e^ε−1))-user-level DP. The printed formula has "e^{kε−1}", likely a typo. They run record-level DP-SGD at ε′ = ε/k, δ′ = δ(e^{ε′}−1)/(e^ε−1), and compare it with user-wise DP-SGD (per-user average gradient clipped to C). User-wise DP-SGD is generally better, especially at small ε. — [arXiv HTML](https://arxiv.org/html/2406.14322v1); [search](https://arxiv.org/abs/2406.14322)
- Charles, Ganesh, McKenna, McMahan, Mitchell, Pillutla, Rush, "Fine-Tuning Large Language Models with User-Level Differential Privacy", arXiv 2407.07737 (no venue on page). Theorem 1 (ELS, user-level): δ(ε) = H^sym_{e^ε}(N(0,σ²)^{⊗T}, N(Binom(G,p),σ²)^{⊗T}). The paper says this is tight (Theorem 3) and scales near-linearly in G, whereas generic group privacy scales exponentially. Theorem 2 (ULS): δ(ε) = H^sym_{e^ε}(N(0,σ²)^{⊗T}, N(Bern(q),σ²)^{⊗T}). — [arXiv HTML](https://arxiv.org/html/2407.07737v1)

### Inferences
- **LabelDP-Pro §6 and PROPS Lemma 1 are direct instances of (RRk).** They use the generic group-privacy upper bound. For binary RR, (RRk) shows that kε is attained (pure DP, δ = 0), so the RR curve in LabelDP-Pro Table 7 is evaluated at the *correct* level, not a loose one. For K-ary RR the same exactness should hold (all k labels moved between the e^ε and 1 cells), but our framework currently covers only binary RR. Extending (RRk) to K-RR and to RR-on-Bins (Ghazi 2023) is a natural next result.
- **Charles et al.'s ELS theorem is the Gaussian-mechanism analogue of a "group cost" theorem.** It shows group cost under subsampled Gaussian is near-linear in G, not the exponential δ blow-up of the generic bound. Our framework has no Gaussian group result; this is an "uncovered" item.
- **(CR) fits the Busa-Fekete critique well.** Their Definition 4.3 shows that label-only DP is not record DP when features carry label information. (CR) states the clean positive result: if the feature release is input-DP and the labels are label-DP, the full record is DP. This explains why Busa-Fekete Mechanism 2, which randomizes the features too (synthetic x), recovers a finite ε.

### Gaps
- RRWithPrior (Ghazi et al., NeurIPS 2021) was not re-fetched; it is background only (unverified details).
- The Wu et al. (AISTATS 2023) bound formula was not extracted.
- I found no label-DP paper for ranking or pairwise preferences with an exact (non-group-privacy) user-level analysis, other than AUP-RLHF's gradient-based mechanism.

## Q3. PATE and partition-based methods for LLMs (PromptPATE, DP-ICL, DP few-shot generation, DP-OPT, PMixED, private prediction, Private Evolution)

### Takeaway
All of these mechanisms partition the private data into **disjoint** subsets (teacher prompts, ICL subsets, fine-tuned ensemble members, batches). They rely on "one record is in one subset", so one record changes one vote, one distribution or one clipped-logit average. Per-query sensitivities are: √2 (Gaussian vote histogram, ℓ₂), 1 (ℓ∞ or RNM), c/s (clipped-logit average over s prompts), 1 (PE nearest-neighbour histogram). The privacy unit is always one example. PMixED is the exception: its unit is one *partition*, and it argues this gives user-level privacy "if each user's data lies in one subset". No paper analyzes a user whose records are spread over τ partitions. That case is exactly (PATE-τ).

### Cited Findings

**Duan, Dziedzic, Papernot, Boenisch — "Flocks of Stochastic Parrots: Differentially Private Prompt Learning for Large Language Models", NeurIPS 2023** ([NeurIPS poster](https://neurips.cc/virtual/2023/poster/70167); [arXiv 2305.15594](https://arxiv.org/abs/2305.15594))
- PromptPATE: teacher prompts are built from disjoint private examples: 1-shot for GPT-3 with 200 teachers; for Claude 400 teachers with 1–4 shots. The appendix says "assigning disjoint data points... to all teachers", so sensitivity stays one. Aggregation is Confident-GNMax: if max_j n_j + N(0,σ₁²) ≥ T, release argmax_j(n_j + N(0,σ₂²)), otherwise ⊥. Example parameters for GPT-3: T = 180, σ₁ = 1, σ₂ = 20. Accounting follows CaPC/PATE. Results include ε = 0.147 at δ = 10⁻⁶ for GPT-3 on SST-2 (92.7% vs 95.2% non-private). — [arXiv HTML](https://arxiv.org/html/2305.15594); [abs](https://arxiv.org/abs/2305.15594)
- PromptDPSGD: DP-SGD on a soft prompt P ∈ ℝ^{s×e}, with clip c (≈0.1) and noise N(0,σ²c²I). The theorem is the Abadi et al. moments accountant (restated): (ε,δ)-DP when σ ≥ c₂ q √(T log(1/δ))/ε for ε < c₁q²T. Example-level unit; no user-level discussion. — [arXiv HTML](https://arxiv.org/html/2305.15594)

**Wu, Panda, Wang, Mittal — "Privacy-Preserving In-Context Learning for Large Language Models" (DP-ICL), ICLR 2024** ([arXiv 2305.01639](https://arxiv.org/html/2305.01639); [OpenReview forum id x4OPJ7lHVU per search](https://openreview.net/pdf/09be8703beef4187bc79c928d6e2482368daaff7.pdf))
- Exemplars are Poisson-subsampled at rate q and split into N disjoint subsets; each subset plus the query forms one prompt. RNM-Gaussian: the vote histogram has Δ₂ = √2, and σ = 2√(log(1.25/δ))/ε (Theorem 3). ESA: a noisy mean of unit-norm embeddings with Δ = 1 (Theorem 4, same σ). KSA: joint exponential mechanism (Theorem 9: ε-DP and ε_EM(α)-RDP), or PTR (Theorems 10–11). Theorem 12 is subsampling amplification for δ-approximate RDP. Composition across queries uses a PRV/RDP accountant. Unit: one exemplar. The paper does not discuss user-level privacy. — [arXiv HTML](https://arxiv.org/html/2305.01639)

**Tang, Shin, Inan, Manoel, Mireshghallah, Lin, Gopi, Kulkarni, Sim — "Privacy-Preserving In-Context Learning with Differentially Private Few-Shot Generation", ICLR 2024** ([ICLR proceedings](https://proceedings.iclr.cc/paper_files/paper/2024/hash/8cb564df771e9eacbfe9d72bd46a24a9-Abstract-Conference.html); [arXiv 2309.11765](https://arxiv.org/html/2309.11765))
- At each token: sample MN examples, split them into M disjoint subsets of N, and compute p^i = LM(· | prompt(D^(i), partial output)). Gaussian variant: p̃ = (1/M)(Σ_i p^i + N(0, 2σ²I)), with ℓ₂ sensitivity of Σ p^i ≤ √2. RNM variant: ℓ∞ sensitivity ≤ 1, with Expo noise (Theorem A.4: Expo(ε/(2Δ)) gives ε-DP). Theorem A.5: amplification with ε′ = log(1 + γ(e^ε − 1)), δ′ = γδ, at γ = MN/|D_priv|. **Theorem 4.2:** Algorithm 1 is (ε,δ)-DP via per-step DP, then amplification, then numerical composition (Gopi et al.) over T_max tokens. Unit: one record z_i = (x_i, y_i). The analysis assumes Poisson sampling while the experiments sample without replacement. — [arXiv HTML](https://arxiv.org/html/2309.11765)

**Hong, Wang, Zhang, Li, Li, Wang — "DP-OPT: Make Large Language Model Your Privacy-Preserving Prompt Engineer", ICLR 2024 (spotlight per arXiv comment)** ([arXiv 2312.03724](https://arxiv.org/abs/2312.03724))
- Per token: Poisson batch S, split into J disjoint subsets; each subset votes for the next token. LimitedDomain (Algorithm 4) uses Gumbel(2Δ∞/ε₀) noise with threshold h_⊥ = h_(k̄+1) + 1 + 2 ln(min{Δ₀, k̄, d−k̄}/δ₀)/ε₀. Theorem A.1: exponential mechanism, ε_EM(α) = (α/2)ε². Theorem A.2: LimitedDomain is (ε,δ)-DP and δ-approximately ε_EM-RDP. Theorem A.3: m tokens give (O(√(m log(1/δ′))ε₀), mδ₀ + δ′). Theorem A.4: for monotone utility, (α/8)ε². Unit: add/remove one example. The validation set is disjoint, so selection costs separately. Experiments: ε = 8, δ = 1/|D|. — [arXiv HTML](https://arxiv.org/html/2312.03724)

**Flemings, Razaviyayn, Annavaram — "Differentially Private Next-Token Prediction of Large Language Models" (PMixED), NAACL 2024** ([ACL Anthology 2024.naacl-long.247](https://aclanthology.org/2024.naacl-long.247))
- D is split into N disjoint equal parts; LoRA fine-tuning on part i gives p_i. Per query, each model is sampled with probability q. Mollify each sampled model: p̄_i = λ_i p_i + (1−λ_i)p_0, with the largest λ_i such that D↔_α(p̄_i ‖ p_0) ≤ βα. Average, then sample. Lemma 4.1: a relative (α,β) mollifier is an (α,4β) mollifier. **Theorem 5.1:** if β ≤ log(N e^{(α−1)ε_G/T} + 1 − N)/(4(α−1)α) (N > 1), each query is (α, ε_G/T)-RDP. **Theorem 5.2:** T queries give (α, ε_G)-RDP. Subsampling uses Steinke (2022). **Adjacency: add/remove one subset D_i (one model).** The paper argues this is stronger than sample-level privacy and supports client-level privacy if each user's data lies in one subset. Experiments: ε_G = 8, N = 80, q = 0.03, T = 1024. — [arXiv HTML](https://arxiv.org/html/2403.15638)

**Amin, Bie, Kong, Kurakin, Ponomareva, Syed, Terzis, Vassilvitskii — "Private prediction for large-scale synthetic text generation", Findings of EMNLP 2024** ([ACL Anthology 2024.findings-emnlp.425](https://aclanthology.org/2024.findings-emnlp.425/); [arXiv 2407.12108](https://arxiv.org/html/2407.12108))
- Prompts are split into disjoint batches by a rule that depends only on the prompt (Assumption 1, e.g. hashing). Clipped logits clip_c(z)_i = max{−c, z_i − max_j z_j + c}; sample x ~ softmax(z̄/τ) with z̄ = (1/s)Σ clip_c(z), treated as an exponential mechanism. Sparse vector with a public model: d̂ = ‖(1/s)Σ p_z − p_pub‖₁ + Lap(2σ) vs θ + Lap(σ). Lemma 3: sensitivity c/s (logits) and 1/s (distance). Lemma 1: sequential zCDP composition adds. **Lemma 2 (parallel composition): disjoint batches under Assumption 1 cost the per-batch ρ.** **Theorem 1 (restated):** ρ = r·[½(c/(sτ))² + 2/(sσ)²], where r is the number of private tokens per batch; then ε = ρ + √(4ρ log(1/δ)), or the tighter inf_α conversion. Unit: add/remove one example. No user-level discussion. — [arXiv HTML](https://arxiv.org/html/2407.12108)

**Private Evolution: Lin, Gopi, Kulkarni, Nori, Yekhanin — "Differentially Private Synthetic Data via Foundation Model APIs 1: Images", ICLR 2024** ([arXiv 2305.15560](https://arxiv.org/abs/2305.15560)); **Xie, Lin, Backurs, Gopi, Yu, Inan, Nori, Jiang, Zhang, Lee, Li, Yekhanin — "... 2: Text" (Aug-PE), arXiv 2403.01749** ([arXiv HTML](https://arxiv.org/html/2403.01749)). The ICML 2024 venue is **unverified** on the page; it appears only as a keyword.
- Aug-PE: each private sample casts one vote for its nearest synthetic sample (Δ = 1), and the histogram is noised with N(0,σ²I) over T iterations. Theorem 1 is the analytic Gaussian mechanism (Balle–Wang). **Theorem 2:** T iterations with noise σ are (ε,δ)-DP iff Φ(√T/(2σ) − εσ/√T) − e^ε Φ(−√T/(2σ) − εσ/√T) ≤ δ. This is tight because it is an "iff" for the composed Gaussian with μ = √T/σ. Unit: add/remove one sample. Class labels are treated as public. — [arXiv HTML](https://arxiv.org/html/2403.01749)

### Inferences
- **PromptPATE, DP-ICL, Tang et al., DP-OPT and Amin et al. are all instances of (PATE-τ) with τ = 1.** A user (or patient or annotator) whose r records fall into τ distinct partitions changes up to τ votes or distributions:
  - vote-histogram ℓ₂ sensitivity becomes √(2τ) (and up to 2τ if votes move between the same two classes, depending on the norm);
  - clipped-logit sensitivity becomes τc/s;
  - the PE histogram ℓ₂ sensitivity becomes √r for r votes in distinct bins, or r in the worst case of the same bin.

  This is the "τ times more" result. Amin et al.'s Assumption 1 (partition by a function of the prompt) is exactly what makes a *hash-by-user* partition possible, which forces τ = 1 per user. This is the (LS) trade-off: hashing by user makes load uneven but sets spread to 1.
- **PMixED already protects a whole partition**, so it is the τ = 1 corner of (PATE-τ) at group level. Its claim "client-level if each user lies in one subset" is the (LS) zero-spread condition.
- **Aug-PE Theorem 2 composes T Gaussians into μ = √T/σ.** For a user with r samples the per-iteration sensitivity is up to r, so μ_user = r√T/σ. This is an exact group statement (GDP is tight), not covered by our pure-ε (RRk).
- DP-OPT's separate private selection on a disjoint validation set is an (MS) instance: validation records pay only the selection stage, and training records pay only the generation stage.

### Gaps
- I did not extract the data-dependent PATE accounting used in Flocks (the CaPC/PATE RDP bound) verbatim.
- I did not open the PE-1 (images) privacy theorem separately; I assume it matches Aug-PE Theorem 2, based on Aug-PE's statement that it follows Lin et al. 2024 (unverified in PE-1 itself).
- None of the papers discuss users spread across partitions; this is an absence of evidence across 7 papers, not a proof.

## Q4. DP-PEFT and multi-stage pipelines (public pre-train → private fine-tune → distill/align/synthesize)

### Takeaway
Multi-stage papers use one of three patterns: (i) disjoint data per stage plus parallel composition (Wu et al. ICLR 2024; Chen et al. 2025; PROPS); (ii) the same data in two stages plus sequential composition through a PRV accountant (Yu et al. ICML 2024: DP generator ε₁, then DP histogram filter ε₂, both on D_real, total 5.98 from 5.94 + small ε₂); (iii) a single DP stage with everything else as post-processing (DistilDP, Findings ACL 2024; Cho & Sun 2026). No paper states a per-group "pay only for the stages you appear in" theorem with sharp δ.

### Cited Findings
- **Yu, Kairouz, Oh, Xu — "Privacy-Preserving Instructions for Aligning Large Language Models", ICML 2024 (PMLR 235: 57480–57506)** ([PMLR](https://proceedings.mlr.press/v235/yu24e.html); [arXiv 2402.13659](https://arxiv.org/html/2402.13659v2)). Unit: one instruction (add/remove); δ = 5×10⁻⁷. Stage 1: DP-Adam LoRA fine-tuning of LLaMA on D_real, (ε₁,δ₁), then sampling of 1M synthetic instructions (post-processing). Stage 2: each real instruction votes for its nearest k-means centroid of the synthetic embeddings, and the histogram gets N(0,σ²I) for (ε₂,δ₂). Both stages read D_real, and the composition uses a PRV accountant (e.g. ε₁ = 5.94 gives total 5.98). There is no end-to-end numbered theorem, and the sensitivity of the histogram is not derived in the text I read. Downstream SFT and RLHF on the synthetic data are post-processing. The RLHF reward model is off-the-shelf and public. Example-level only. — [arXiv HTML](https://arxiv.org/html/2402.13659v2)
- **Flemings, Annavaram — "Differentially Private Knowledge Distillation via Synthetic Text Generation" (DistilDP), Findings of ACL 2024 (pp. 12957–12968)** ([ACL Anthology](https://aclanthology.org/2024.findings-acl.769)). Pipeline: DP-SGD fine-tuning of the teacher on private data, then teacher-generated synthetic text with control codes, then student distillation from the hard labels (synthetic text) and soft labels (teacher outputs on synthetic text). No extra DP-SGD in distillation, because only DP artifacts are used (post-processing). +9.0 PPL improvement at ε = 2 on Big Patent. — [search summary of ACL Anthology / arXiv 2403.00932](https://arxiv.org/abs/2403.00932v3)
- **Wu et al. ICLR 2024**: three stages on disjoint D1/D2/D3 with parallel composition, valid only if a user is in one stage. — [arXiv HTML](https://arxiv.org/html/2310.16960v2)
- **Chen et al. 2025**: P phases on disjoint 𝒟_p. They claim no added cost, without a formal proof. — [arXiv HTML](https://arxiv.org/html/2505.08849v1)
- **Charles et al. 2024 / Chua et al. 2024**: user-level DP fine-tuning (ELS vs ULS; group privacy vs user-wise DP-SGD). These are the main LLM papers with an explicit unit change. — [Charles](https://arxiv.org/html/2407.07737v1); [Chua](https://arxiv.org/html/2406.14322v1)

### Inferences
- **(MS) covers patterns (i) and (ii) in one statement.** For Yu et al., every instruction is read by both stages, so the per-record cost is ε₁ + ε₂ under basic composition and δ = 1 − (1−δ₁)(1−δ₂). They report a tighter PRV-composed value instead. For Wu et al. and Chen et al., (MS) gives the cost for a user who *does* cross stages, which those papers leave open.
- **Caveat on parallel-composition claims:** Wu et al. and Chen et al. claim parallel composition over a split *by record*. This is valid for record-level DP, but for user-level DP it holds only if the split is by user. That is the (LS) "spread" condition.
- DistilDP and Cho & Sun are trivial (MS) cases with one reading stage.

### Gaps
- The DistilDP privacy accounting (ε of teacher DP-SGD only?) was taken from the abstract and search summary, not the full text.
- I did not search for DP-PEFT benchmark papers (e.g., DP-LoRA variants) in depth; their composition is usually single-stage DP-SGD.

## Q5. Medical / clinical NLP: patient-level vs note-level guarantees

### Takeaway
I found no 2023–2026 clinical-LM paper that states a clean, formal **patient-level** DP theorem for patients with many notes. The Microsoft/Gretel synthetic-clinical-note paper defines neighbours by "the data pertaining to a single user" but does not say how multi-note patients are handled. Empirical studies report that DP-fine-tuned note generators can still leak PHI. Annotator-level protection in clinical NLP was not found.

### Cited Findings
- **Baumel, Manoel, Jones, Su, Inan, Bornstein, Sim — "Controllable Synthetic Clinical Note Generation with Privacy Guarantees", arXiv 2409.07809 (Sep 2024; no venue stated).** Definition 1 uses "the data pertaining to a single user". The text says training is "relatively invariant to the presence or absence of a single patient". DP-SGD (dp-transformers/Opacus) on PHI-2 at ε ∈ {2,4,8}; δ is not reported; multi-note handling is not addressed; the rMIA audit gives AUC ≈ 0.5 for all models. — [arXiv HTML](https://arxiv.org/html/2409.07809v1)
- A McGill study (2026, per search snippet) reports that some notes from DP-fine-tuned synthetic generators leaked PHI. — [PDF](https://dmas.lab.mcgill.ca/fung/pub/SSMFM26iswa.pdf) (**unverified**: not opened)
- 2021 background: Jagannatha et al., "Membership Inference Attack Susceptibility of Clinical Language Models", finds that group-level (patient-level) MIA leaks more than sample-level MIA on MIMIC-III. — [arXiv 2104.08305](https://arxiv.org/pdf/2104.08305.pdf) (summary from search snippet)
- Other 2025–2026 clinical DP items appeared only in search snippets (an Imperial College ICD-9 DP distillation study; Term2Note; a 2026 contextual-privacy evaluation). — [arXiv 2509.10882](https://arxiv.org/pdf/2509.10882v1); [arXiv 2511.14936](https://www.arxiv.org/pdf/2511.14936) (**unverified**)

### Inferences
- Clinical data is the clearest motivation for (PATE-τ) and (LS). A patient's notes spread across τ partitions (by note date or by hospital) multiply sensitivity by τ, and a patient-hash split sets τ = 1. The group-level MIA finding (2021) is empirical support that the unit matters.
- Clinical pipelines often combine a label stage (ICD codes from coders, who are annotators) with an input stage (note text). (CR) directly gives patient-level full-record DP from label-DP on codes plus input-DP on text.

### Gaps
- I did not find a peer-reviewed 2023–2026 clinical LM paper with a formal patient-level DP theorem. The search was limited to two queries, so a targeted search (MIMIC, i2b2, "patient-level differential privacy") may still find one.
- No annotator-level clinical DP paper was found.

## Q6. Limitations the authors state about the privacy unit (cross-paper summary)

### Takeaway
Almost every paper uses an example-level or label-level unit and explicitly or implicitly leaves user-, labeler- or patient-level protection open. The few that address it use generic group privacy (kε; δ inflated by (e^{kε}−1)/(e^ε−1)), per-user clipping, or partition-level adjacency.

### Cited Findings
- Wu et al. (ICLR 2024): the main result needs "a single user can contribute to at most one of three datasets". The all-stages case is left open. — [arXiv HTML](https://arxiv.org/html/2310.16960v2)
- PROPS (TMLR 2025): "labeler-level guarantees weaken as k grows"; prompts and responses are unprotected. — [arXiv HTML](https://arxiv.org/html/2508.06783v2)
- LabelDP-Pro (ICLR 2024): user-level (ε,δ) ↔ item-level (ε/k, δ/(k e^ε)) by group privacy; small ε is "essential for user-level privacy". — [PDF](https://proceedings.iclr.cc/paper_files/paper/2024/file/00153f90d9177dd3a872133972bc8dea-Paper-Conference.pdf)
- AUP-RLHF (2025): existing methods' guarantees "deteriorate as user participation increases". RR user-level error carries the factor (e^{ε/m}+1)/(e^{ε/m}−1). — [arXiv HTML](https://arxiv.org/html/2502.17515v1)
- Cho & Sun (2026): label DP matches annotator privacy, but end-users need full-tuple DP. — [arXiv HTML](https://arxiv.org/html/2603.22563v1)
- Chua et al. (2024): the privacy unit is dataset-specific (email sender; book). — [arXiv HTML](https://arxiv.org/html/2406.14322v1)
- Charles et al. (2024): shuffling versus sampling mismatch, so the reported bounds "should not be used as real guarantees". — [arXiv HTML](https://arxiv.org/html/2407.07737v1)
- PMixED (NAACL 2024): partition-level adjacency; client-level privacy only if each user is in one subset. — [arXiv HTML](https://arxiv.org/html/2403.15638)
- Yu et al. (ICML 2024): example-level only; annotators still see real instructions. — [arXiv HTML](https://arxiv.org/html/2402.13659v2)
- Tang et al., DP-ICL, DP-OPT, Amin et al., Aug-PE, Flocks: example-level only, with no user-level discussion. — see the Q3 citations.

### Inferences
Coverage map against the framework (my synthesis):

| Paper | Unit | Framework result it instantiates | Not covered |
|---|---|---|---|
| Wu et al. ICLR'24 | record in one stage | (MS) with \|S\| = 1 | users across stages (MS gives the answer) |
| Chowdhury et al. AISTATS'24 | one label | (RRk) with k = 1; objective perturbation is central label DP | — |
| PROPS TMLR'25 | label; labeler with k labels | (RRk) exact kε; (LS) disjoint stages | non-standard advanced-composition formula |
| AUP-RLHF '25 | user's m labels | (RRk) explains why the RR baseline needs ε/m | adaptive-clipping user-level SGD |
| LabelDP-Pro ICLR'24 | label; user with k | (RRk) for the RR baseline | DP-SGD per-user path (Gaussian) |
| Busa-Fekete ICML'23 | label with conditional features | (CR) is the positive counterpart | Rényi / attack-utility statements |
| PromptPATE / DP-ICL / Tang / DP-OPT | exemplar | (PATE-τ), τ = 1 | Gaussian/GNMax data-dependent accounting |
| PMixED NAACL'24 | partition | (PATE-τ) at group level; (LS) zero spread | RD-mollifier RDP |
| Amin et al. EMNLP-F'24 | prompt | (PATE-τ) and (LS) via hash partition; zCDP parallel composition | zCDP and sparse vector |
| Aug-PE / PE | sample | (PATE-τ)-like histogram sensitivity | tight GDP composition |
| Yu et al. ICML'24 | instruction | (MS) with both stages read | PRV accountant tightness |
| PSA ICLR'25 | demonstration | (MS) over layers (sharper δ) | — |
| Chua / Charles '24 | user | group-privacy reduction (generic) | Charles' tight Gaussian group accountant |

### Gaps
- The verification depth differs: for Flocks, DP-OPT, Tang, DP-ICL, PMixED, Amin, Aug-PE, PSA, PROPS and AUP-RLHF the theorems come from arXiv HTML extractions summarized by a fetch tool, not a line-by-line read of the PDF. Formulas marked "restated" should be checked against the PDF before Lean formalization.
- Busa-Fekete Theorem 5.2's exponent placement came from pdftotext output and may be garbled.
