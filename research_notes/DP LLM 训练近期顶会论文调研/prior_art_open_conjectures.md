# Prior art check: open conjectures in DP-SGD accounting (2022–2026)

> **Correction, 2026-12-23.** This note is out of date in one point: Conjecture 4.3 of 2403.17673 and Conjecture 12 of 2405.20769 both have an earlier public proof with Lean code (SOTA project of Continuable Intelligence, 5 December 2026). See `prior_art_single_crossover.md`.

Checked 2026-12-21 by web search and reading primary sources (arXiv HTML/PDF, Zenodo, GitHub). Out of scope: σ_ELS ≤ K·σ_ULS (Charles et al., 2407.07737), which a separate note covers.
Conventions: quotes are verbatim from the primary source unless marked. UNVERIFIED means not confirmed in a primary source, or not peer reviewed and not checked by us. "Status" means status as of 2026-12-21.

---

## 1. Shuffled DP-SGD (ABLQ_S) and related sampling schemes

### 1a. Chua et al., Conjecture 3.2 (tight dominating pair for shuffling)
- Source: Chua, Ghazi, Kamath, Kumar, Manurangsi, Sinha, Zhang, "How Private are DP-SGD Implementations?", ICML 2024. arXiv 2403.17673 has v1 (26 Mar 2024) and v2 (6 Jun 2024). https://arxiv.org/abs/2403.17673
- Pair (Eqs. 1–2): P_S := Σ_{t=1}^T (1/T)·N(2e_t, σ²I), Q_S := Σ_{t=1}^T (1/T)·N(e_t, σ²I). https://arxiv.org/html/2403.17673v2
- Quote: "We conjecture that this pair is in fact tightly dominating for ABLQ𝒮 for all instantiations of query methods 𝒜 (including adaptive ones)."
- Conjecture 3.2: "The pair (P𝒮,Q𝒮) tightly dominates ABLQ𝒮 for all adaptive query methods 𝒜."
- What the paper proves: only that the pair is dominated by ABLQ_S, so it gives a lower bound on δ_S. The paper says: "The results in this paper do not rely on this conjecture being true, as we only use the dominating pair (P𝒮,Q𝒮) to establish lower bounds on δ𝒮(⋅)." Both versions say the same.
- Later restatement: Balls-and-Bins (Chua et al., arXiv 2412.16802 v2, 31 Mar 2025), Prop. 2.6: "it is unclear whether a tightly dominating pair for 𝖠𝖡𝖫𝖰𝒮 even exists". https://arxiv.org/html/2412.16802
- **STATUS: RESOLVED (refuted), UNVERIFIED.** Y. Shmalo (Hebrew University), "The conjectured dominating pair for DP-SGD with shuffled batches is not dominating". The Zenodo record has v2 (11 Nov 2026), and the newest is v4 (14 Nov 2026). https://zenodo.org/records/24215419 , https://zenodo.org/records/24128341 , code and certificates at https://github.com/yspennstate/shuffled-ablq-dominating-pair
  - Claim: "We show that the conjecture fails for every number of steps $T\ge2$ and every batch size." The counterexample is an adaptive query method that changes only the last query, based on the earlier outputs. At T=2, σ=1, ε=1/2 its hockey-stick value is 0.22323, against 0.22127 for (P_S, Q_S). An Arb interval certificate gives an excess of at least 1.04e-4. The method also beats the pair in KL and in Rényi divergence (orders 1/4 to 5).
  - Caveats: the paper is not on arXiv (our search found no arXiv copy) and is not peer reviewed. The repository says the review was done by Codex (an AI system) and "does not constitute external human peer review". The all-T extension is described as "reviewer-derived" and still waiting for another review.
  - Still open, as the repository states: "exact/tight shuffled privacy accounting remains open." This open problem is also stated in Lebeda et al. §9 ("Computing tight privacy guarantees for the shuffled Gaussian mechanism remains an important open problem", https://arxiv.org/html/2405.20769v2) and in Scalable DP-SGD §5 ("providing a tight (non-vacuous) upper bound … remains an open challenge", https://arxiv.org/html/2411.04205).
- Difficulty and smallest piece: do not attack the original conjecture. Two tasks remain. (i) Independently verify the T=2 counterexample: this is a finite 2-D integral, so a formal or interval check is cheap. (ii) Still open: is the pair tight for **non-adaptive** query methods? Chua et al. never proved this, and the counterexample needs adaptivity. Tight dominance over non-adaptive 𝒜 at T=2 is a concrete and small open target. We found no source that states or resolves it.

### 1b. Chua et al., Conjecture 4.3 (single crossover between deterministic and Poisson batching)
- Note: this conjecture is in **2403.17673 itself**, Section 4.2, not in "Scalable DP-SGD". Our notes had the wrong source. https://arxiv.org/html/2403.17673v2
- Definitions: δ_D(ε) = Φ(−σε + 1/(2σ)) − e^ε·Φ(−σε − 1/(2σ)), from the tight pair N(1,σ²) vs N(0,σ²) (Prop. 3.1). δ_P is the T-fold product of A = (1−q)N(0,σ²)+qN(1,σ²) vs B = N(0,σ²) with q = 1/T.
- Theorem 4.2: "For all σ>0 and T>1, there exist ε0, ε1 ≥ 0 such that," (a) "∀ε∈[0,ε0), it holds that δ𝒟(ε)>δ𝒫(ε), and" (b) "∀ε>ε1, it holds that δ𝒟(ε)<δ𝒫(ε)."
- Conjecture 4.3: "Theorem 4.2 holds for ε0=ε1." Preceding sentence: "we conjecture that it holds for ε0=ε1." The only evidence is numerical (σ=0.3, T=10, Fig. 2, computed with dp_accounting).
- Scalable DP-SGD (arXiv 2411.04205 v1, 6 Nov 2024) has **no** numbered conjecture and does not mention Conjecture 3.2 or 4.3. https://arxiv.org/html/2411.04205
- **STATUS: OPEN.** We found no follow-up that cites, proves or disproves it. A close analogue was posed later for a different pair: Che & Xu (arXiv 2609.01944, Sep 2026), Conjecture 6.3 / open problem O1 ("Δ>0 on (0,γ⋆) and Δ<0 on (γ⋆,∞)"), for random allocation vs rate-matched Poisson. They prove that a finite crossover exists (Thm 6.2) but not that it is unique, and they suggest "total-positivity tools". https://arxiv.org/html/2609.01944v1
- Difficulty and smallest piece: medium. The statement is a sign-change property of a 1-D Gaussian closed form against a T-fold product of mixtures. The natural first piece is T=2, where δ_P is an explicit 2-D integral. Possible tools are variation-diminishing / total positivity, or log-concavity of the PLD. A proof for T=2 (or for all T with σ in a range) is a plausible small paper result. This is the **most promising "clean and still open" item**.

### 1c. Balls-and-bins (Chua, Ghazi, Harrison, Kamath, Kumar, Leeman, Manurangsi, Sinha, Zhang; arXiv 2412.16802)
- Proved (Thm 3.1): (P_B, Q_B), with P_B the uniform mixture over t of N(e_t, σ²I_T) and Q_B = N(0, σ²I_T), tightly dominates ABLQ_B for all σ>0, T≥1. https://arxiv.org/html/2412.16802
- Open: "The main open problem is to obtain a tight provable privacy accounting for" ABLQ_B, meaning efficient certified computation of δ for this mixture. This was **PARTLY RESOLVED** by Feldman & Shenfeld, "Privacy amplification by random allocation" (NeurIPS 2025, arXiv 2502.08202), which upper-bounds random allocation by Poisson with rate k/t "up to lower order terms" and gives efficiently computable, nearly tight bounds. https://arxiv.org/html/2502.08202v4 ; https://proceedings.neurips.cc/paper_files/paper/2025/hash/8a724af64e891da5c84078af2c308a72-Abstract-Conference.html . Further work: van Dijk & Ertan, tight f-DP trade-off bounds for random allocation (arXiv 2605.06259, v3 Oct 2026), https://arxiv.org/abs/2605.06259 ; Schuchardt & Kalinin, sampling-free accounting for matrix mechanisms under random allocation (arXiv 2601.21636), https://arxiv.org/html/2601.21636v2 .
- Venue: we could not confirm the AISTATS 2025 venue. The arXiv page lists none (UNVERIFIED).

### 1d. Feldman & Shenfeld numerical observation (remove vs add for random allocation)
- Quote (§4.3/4.4): "numerical analysis seems to indicate the bound on the remove direction always dominates the one for the add direction." https://arxiv.org/html/2502.08202v4
- STATUS: OPEN. It is not stated as a conjecture and we found no proof. Che & Xu O5 asks a related question for the add direction at real Rényi orders.

### 1e. Annamalai, Balle, De Cristofaro, Hayes, "To Shuffle or not to Shuffle" (arXiv 2411.10614, NDSS 2026)
- Empirical audit: shuffled DP-SGD models overestimate privacy by up to 4x. The paper states no conjecture. Its context sentence is that tight upper bounds for DP-SGD (Shuffle) are not known. https://arxiv.org/html/2411.10614v3 ; https://www.ndss-symposium.org/ndss-paper/to-shuffle-or-not-to-shuffle-auditing-dp-sgd-with-shuffling/

### 1f. Choquette-Choo, Ganesh, Haque, Steinke, Thakurta, "Near Exact Privacy Amplification for Matrix Mechanisms" (ICLR 2025, arXiv 2410.06266)
- Lemma 3.2: dimension reduction for balls-in-bins, under "Suppose C is a lower-triangular matrix with non-negative entries." The result "is a dominating pair for the correlated noise mechanism with balls-in-bins batching". (Schuchardt & Kalinin note that add and remove appear to be swapped there.) https://arxiv.org/html/2410.06266
- Open idea (App. A): the counterexample C = [[1,0],[−1,1]] shows the "same entry every iteration" reduction fails for general C. The paper continues: "Noting that this example hinged on the inner product between the two columns being negative, it is possible that" [C^⊤C ≥ 0] "entry-wise is sufficient to show that a user may as well only input the same vector."
- §1.4: Lemma 3.2's pair "is potentially too loose", and they hope to use sums of columns of C instead of |C|.
- STATUS: OPEN. We found no proof. Che & Xu (2609.01944) prove a Rényi integer-order dominance for NA schemes with nonnegative or "sign-balanced" Gram matrices, and pose O7(b), mechanism-level dominance "holds for every PSD G and integer α≥2", as a conjecture. This is a related result, not the same statement.
- Difficulty and smallest piece: medium-hard because adaptivity is involved. The smallest piece is the 2×2 case with C^⊤C ≥ 0 and one epoch, i.e. showing the single-vector input is worst case for hockey-stick divergence.

### 1g. Ganesh, truncated Poisson (arXiv 2508.15089, Aug 2025)
- Quote: "We conjecture that for distinguishing" (1−q)N(0,σ²I)+qN(v,σ²I) vs (1−q)N(0,σ²I)+qN(u+v,σ²I) "(1) a tightly dominating pair does not exist, (2) this pair is (ε,δ)-indistinguishable if one of P" is (1−q)N(0,σ²)+qN(2,σ²) or N(0,σ²) and Q is (1−q)N(0,σ²)+qN(1,σ²). The constraints come from the surrounding text: ‖v−w‖₂ ≤ 1 with w = u − v, so the precise hypotheses need re-reading. https://arxiv.org/html/2508.15089v1
- STATUS: OPEN (no follow-up found). The author calls the gain "likely be relatively small".
- Difficulty and smallest piece: part (2) is a finite-dimensional (2-D after reduction) mixture comparison and looks provable. Part (1), non-existence of a tight pair, is subtler.

### 1h. Che & Xu, "Privacy Amplification Without Independence" (arXiv 2609.01944 v1, Sep 2026)
- Numbered open problems O1–O7 (§9). Quoted fragments: O1 "asks for a single sign change; total-positivity tools are the natural route"; O5 "Does dominance extend from integers to all real α≥3/2, and to general NA schemes?"; O7(b) mechanism-level dominance "holds for every PSD G and integer α≥2". https://arxiv.org/html/2609.01944v1
- STATUS: OPEN. This is a very recent preprint and not peer reviewed (UNVERIFIED). Its proofs were not checked by us.

---

## 2. Multi-epoch matrix factorization (Choquette-Choo, McMahan, Rush, Thakurta, ICML 2023, arXiv 2211.06530)

### 2a. Vector vs scalar sensitivity (footnote 2)
- Main text: "One might hope to show sensDdΠ (C) ≤ sensD1Π (C), and the authors in fact initially conjectured this to be true. To our surprise, while this inequality holds under a variety of assumptions, it does not hold in general (App. H.2 gives a counterexample)." Footnote 2: "We conjecture it is “almost” true; tightly bounding the necessary error term is an interesting open question." https://arxiv.org/pdf/2211.06530 (text extracted by pdftotext)
- App. H.2: "Theorem H.1 indicates the possibility of the following conjecture being true … If max_{u∈{±1}^k} ∥Cu∥2 ≤ 1, then ∥CG∥F ≤ 1 for all G with row ℓ2-norm at most one. Unfortunately, we show that the conjecture is not true when k > 2". Counterexample: n=k=3, d=2, C = (1/√24)·[[2,1,1],[1,2,−1],[1,−1,2]], giving ∥CG∥F ≈ √1.1 ≈ 1.049.
- What is already known, **in the same paper** (App. H, credited to Denisov 2023): "∥CG∥F ≤ π/2 without assuming conditions (1)-(4)". This uses Grothendieck's inequality for symmetric X = C^⊤C, "and this constant is known to be sharp". Cor. 2.1 shows equality of the two sensitivities when C^⊤C ≥ 0 elementwise. Note: the π/2 applies to the quadratic form ∥CG∥F² vs max‖Cu‖², which needs checking. Since X = C^⊤C is PSD, the classical positive-semidefinite Grothendieck constant π/2 (Rietz 1974) applies and is sharp as k, d → ∞ (our reading; check the squared vs unsquared convention).
- Later work: the monograph Pillutla, Upadhyay, Choquette-Choo, Dvijotham, Ganesh, Henzinger, Katz, McKenna, McMahan, et al., "Correlated Noise Mechanisms for Differentially Private Learning" (arXiv 2506.08201, v1 only, 9 Jun 2025), §5.9 restates the problem as Question 5.9: "Are there settings of A, Π pairs in which loosening structure on C permits significantly improved solutions? In the case of nontrivial Π, are there large classes of matrices for which K can be lowered and yield useful extensions of the space of permissible C matrices? If not, why not?" It also says: "Whether optimal or near-optimal C satisfy C⊤C ≥ 0 is in many cases not known". https://arxiv.org/abs/2506.08201
- **STATUS: PARTLY RESOLVED.** The dimension-free worst case is π/2 (an upper bound in the paper itself; sharpness comes from classical Grothendieck theory). Fine-grained constants for fixed (k, d), or for specific Π such as (k,b)-participation, are OPEN. We found no later paper that bounds them (searched the banded-MF and BLT papers and the monograph).
- Difficulty and smallest piece: the exact worst ratio for k=3, d=2 (is √1.1 optimal?), and the k-dependent constant sup_C ratio(k) for d = ∞ (a finite PSD Grothendieck constant for k×k, related to Briët–Oliveira–Vallentin's rank-constrained results). This is a well-posed, small target. Caution: it may follow directly from known results in the Grothendieck literature, so check that literature before attacking.

### 2b. X = C^⊤C ≥ 0 for the optimal prefix-sum factorization
- Quote (§3): "that X ≥ 0 holds for the optimal solution for the prefix-sum workload A (proving this conjecture is an interesting open problem). However, this conjecture does not hold in general, and in particular it fails for momentum workloads; see App. I.3." https://arxiv.org/pdf/2211.06530
- STATUS: OPEN for the prefix-sum workload with (k,b)-participation (no proof found). Refuted for momentum workloads by the paper itself. The monograph (2025) still lists it as not known (§5.9).
- Difficulty: hard. The optimal solution of the SDP has no closed form for multi-epoch participation. A small piece would be k=2 (two epochs) with small n.

### 2c. Monograph Conjecture 4.7 (equality vs inequality sensitivity constraints)
- Quote: "Conjecture 4.7. For every participation schema Π and workload A, the unique solution M⋆ of Problem 4.6 remains optimal when the first constraint of Eq. (4.6) is replaced with the inequality constraint Σ_{t∈π} M[t,t] ≤ 1 ∀π ∈ Π." It is restated as Question 5.6. The text says: "in the streaming setting, this replacement is provably without loss of generality. Whether the same holds in the multiepoch setting remains an open question." https://arxiv.org/abs/2506.08201
- STATUS: OPEN (no follow-up found).
- Difficulty and smallest piece: medium. This is a convex-optimization / KKT question: show the dual multipliers of the diagonal constraints are positive. The smallest piece is cyclic (k,b) participation with b dividing n and the prefix-sum A, possibly k=2. Problem 4.6 also forces M[t,τ]=0 within a participation, so the exact problem needs re-reading.

### 2d. Monograph Question 5.10 (BLT buffers)
- Quote: "how many buffers d are necessary to achieve the optimal rate of log(n)/π? Empirically evidence leads us to conjecture d = Θ(log n) is sufficient." Known so far: d = Θ(log² n) suffices (Dvijotham, McMahan, Pillutla, Steinke, Thakurta 2024, arXiv 2404.16706). https://arxiv.org/abs/2506.08201 ; https://arxiv.org/html/2404.16706
- STATUS: OPEN (no proof found). Difficulty: hard (rational approximation theory). The smallest piece is a lower bound showing d = Ω(log n) buffers are necessary.

### 2e. Monograph Question 5.7 (max-loss gap for prefix sums)
- Quote: "The gap between best known upper and lower bound on max loss for differentially private prefix sum for n updates is log1/2(n) dependence. Can we close this gap?"
- **STATUS: RESOLVED (UNVERIFIED peer review).** Bairaktari, Dahl, Larsen, "The Binary Tree Mechanism is Optimal for Differentially Private Continual Counting" (arXiv 2607.00876, v4 21 Oct 2026). It proves Ω(log^{3/2} n) for fixed ε∈(0,1) and sufficiently small fixed δ, and Ω(log² n) for pure DP. https://arxiv.org/abs/2607.00876 . The sparse-stream part of Q5.7 was not checked.

### 2f. Kalinin, McKenna, Upadhyay, Lampert, "Back to Square Roots" (arXiv 2505.12128 v3, Mar 2026)
- Quote (§4): "Moreover, we conjecture that optimal multi-epoch participation can always be achieved on a banded lower triangular matrix with bandwidth b." The setting is b-min-separated participation, where "optimal" means the minimum expected error. https://arxiv.org/html/2505.12128
- Proved: matching Θ(√k log n + k) bounds, up to constants. Constant-level optimality is open.
- STATUS: OPEN. Follow-up "Beyond Square Roots" (arXiv 2605.18379) does not address it. https://arxiv.org/abs/2605.18379
- Difficulty: hard in general. The smallest piece is small n (e.g. n = 2b) with k=2.

### 2g. Monograph §3.4: amplification for correlated noise
- Quote: "It remains an open question to give efficiently computable and near-tight privacy guarantees for general correlated noise mechanisms under amplification by sampling." It is partly addressed by 2410.06266 (Monte Carlo), 2601.21636, and Che & Xu. It is a research direction, not a checkable conjecture.

---

## 3. Last iterate / hidden-state DP-SGD (non-convex)
- Open problem as posed: Cebere, Bellet, Papernot (arXiv 2405.14457 v3, May 2025; ICLR 2025 per search snippets, UNVERIFIED): "The existence of privacy amplification for non-convex problems in this threat model is an open problem" (citing Altschuler–Talwar 2022). https://arxiv.org/html/2405.14457
- Negative (general losses): Annamalai, "It's Our Loss" (arXiv 2407.06496 v3). It builds a non-convex loss, under Poisson sampling, for which the final iterate leaks as much as all iterates. Still open there: "it is currently unclear if our results apply specifically to more commonly used (natural) non-convex loss functions". https://arxiv.org/html/2407.06496v3 . Steinke et al. "The Last Iterate Advantage" (ICLR 2025, arXiv 2410.06186) gives similar pathological counterexamples and violations of the linear-loss heuristic of at most 3%. Their stated aim: "theoretical work should aim to match it". https://arxiv.org/html/2410.06186v1 (this HTML page contains embedded text addressed to LLM readers, which we ignored).
- Positive (bounded domain): Chien & Li, "Convergent Privacy Loss of Noisy-SGD without Convexity and Smoothness" (arXiv 2410.01068 v2). This gives a convergent RDP bound on a bounded domain under Hölder-continuous gradients. https://arxiv.org/abs/2410.01068 . Kong & Ribero (arXiv 2407.05237 v3, Feb 2025) prove last-iterate RDP for weakly convex composite losses with cyclic (deterministic) batches. They state no conjecture. https://arxiv.org/html/2407.05237 . A paper by Liang et al. (AAAI 2026) on L-smooth non-convex losses with bounded or unbounded domain exists (UNVERIFIED, only search snippets seen).
- Cebere et al. Remark 4: Annamalai "implicitly assumes" a batch size that is large relative to the noise.
- **STATUS: PARTLY RESOLVED.** For general non-convex losses there is no amplification (resolved negatively). For bounded domains with Hölder or smooth gradients, convergent bounds exist. **OPEN:** amplification in the unbounded-domain smooth case, and the small-batch regime that Cebere et al. observe. No precise, checkable conjecture is stated anywhere, so this is a poor target.

---

## 4. One-run auditing
- Steinke, Nasr, Jagielski, "Privacy Auditing with One (1) Training Run" (NeurIPS 2023, arXiv 2305.08846 v1). The paper has no explicit open question or conjecture. It says: "Our theoretical analysis is fairly tight; there is little room to improve Theorem 5.2. We argue that the inherent problem is a mismatch between “realistic” DP algorithms and the “pathological” DP algorithms for which our analysis is nearly tight." https://arxiv.org/abs/2305.08846
- Mahloujifar, Melis, Chaudhuri, "Auditing f-Differential Privacy in One Run" (arXiv 2410.22235; ICML 2025 per user notes, UNVERIFIED): "we still observe a gap between the empirical and theoretical privacy reported in the “one run” setting." https://arxiv.org/html/2410.22235
- Keinan, Shenfeld, Ligett, "How Well Can Differential Privacy Be Audited in One Run?" (NeurIPS 2025, arXiv 2503.07199 v3). It notes Steinke et al. "leaves open the question of how precisely one-run auditing can uncover the true privacy parameter". It proves that one-run auditing has fundamental gaps (interference between simultaneously audited inputs) and proposes the adaptive variant AORA. https://arxiv.org/html/2503.07199v3
- Xiang, Wang, Wang, "Privacy Audit as Bits Transmission: (Im)possibilities for Audit by One Run" (arXiv 2501.17750). It characterizes when single-run audits are feasible or infeasible. https://arxiv.org/abs/2501.17750
- **STATUS: PARTLY RESOLVED** (impossibility results in general). No precise conjecture exists. The remaining question, an optimal one-run audit for DP-SGD / Gaussian mechanisms specifically, is vague. Low priority.

---

## 5. Composition / subsampling (other precise conjectures)

### 5a. Lebeda, Regehr, Kamath, Steinke, Conjecture 12 (SaTML 2025, arXiv 2405.20769 v2, 8 Apr 2025)
- Note: the authors are not Kaissis/Balle. https://arxiv.org/html/2405.20769v2
- Quote: "Conjecture 12. Let ℳ be the Gaussian mechanism with any σ. Then for all k>0, γ∈[0,1], and ε≥0 we have δ^{∼A/R}_{ℳ_Poisson^k}(ε) = δ^{∼R}_{ℳ_Poisson^k}(ε) ≥ δ^{∼A}_{ℳ_Poisson^k}(ε)" (math transcribed from the HTML rendering). In words: for the k-fold composed Poisson-subsampled Gaussian, the remove direction dominates the add direction for all ε≥0. Context: "We searched a wide range of parameters and were unable to produce a counterexample." For subsampled Laplace the corresponding statement fails (curves cross at k=2).
- Companion (§8): "we conjecture that the privacy curve of the composed subsampled Gaussian mechanism under ∼S matches the curve under ∼R for ε≥0." This is for substitution and sampling without replacement.
- **STATUS: OPEN** (no proof or refutation found; citing papers 2601.21636 and 2609.01944 do not address it).
- Difficulty and smallest piece: medium. The k=1 case is a 1-D mixture computation, probably classical, but check whether it is stated anywhere. k=2 is a 2-D integral inequality, and a proof for k=2, or for all k in a range of (q, σ), is a realistic first piece. The general proof likely needs a structural property of the PLD (e.g. the remove PLD stochastically dominates the add PLD in a sense preserved under convolution). Note the link to Feldman–Shenfeld's remove ≥ add observation for random allocation (§1d). **High-value, clean, checkable.**

### 5b. Tight dominating pairs under composition, label DP, user-level DP
- We did not find a precise, explicitly stated conjecture in 2023–2026 papers on label DP or on user/group-level DP-SGD (other than the excluded ELS/ULS conjecture). For group-level DP, Ganesh's MoG paper (arXiv 2401.10294) and Schuchardt et al. (arXiv 2403.04867) were seen only in search results, and their texts were not read for conjectures (NOT CHECKED).

---

## Ranking (most promising first)
1. Chua et al. Conj. 4.3 (single crossover D vs P): OPEN, 1-D vs T-fold, T=2 first.
2. Lebeda et al. Conj. 12 (remove ≥ add under k-fold composition, subsampled Gaussian): OPEN, k=2 first.
3. Non-adaptive tightness of the Chua shuffle pair (P_S, Q_S) at T=2: OPEN, never stated; the adaptive version is refuted (Shmalo 2026, UNVERIFIED). Also independently verify the refutation.
4. Ganesh truncated-Poisson conjecture part (2): OPEN, 2-D mixture.
5. MF vector/scalar sensitivity constant for fixed k (footnote 2): PARTLY RESOLVED (π/2 dimension-free); finite-k constants OPEN (check Grothendieck literature first).
6. Monograph Conj. 4.7 (equality constraint): OPEN, KKT argument for a structured Π.
7. 2410.06266 App. A (C^⊤C ≥ 0 ⇒ single-vector worst case): OPEN, 2×2 first.
8. Che & Xu O1 (allocation vs Poisson crossover uniqueness): OPEN, very recent.
Not worth attacking: Conj. 3.2 (refuted), Q5.7 (resolved), hidden-state non-convex (no precise statement), one-run auditing (no precise statement), BLT d=Θ(log n), banded-optimality conjecture, X≥0 for prefix-sum (hard).
