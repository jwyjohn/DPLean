# Privacy units in DP training (user-level, group-level, several units at once), 2023–2026

Scope note: every paper below was checked on arXiv / the proceedings / an official page during this session (2026-12-21). Items marked **unverified** were not confirmed against a primary source. Notation is kept close to each paper. "AR" = add/remove adjacency, "RP" = replace (substitution) adjacency.

Mapping to the Lean "multi-grouping DP" framework is in each *Inferences* block (my own reasoning, not claims of the papers).

---

## Q1. User-level DP fine-tuning of LLMs (Chua et al. 2024; Charles et al. 2024/2025; follow-ups): ELS vs ULS, and record-to-user conversion

### Takeaway
Two recipes exist. (a) **ELS / "Group Privacy"**: cap each user at k (=G_ELS) records, run ordinary example-level Poisson DP-SGD, and account at user level with a *tight* mixture-of-Gaussians dominating pair N(0,σ²)^{⊗T} vs N(Binom(k,p),σ²)^{⊗T} (Charles et al. Thm 1/3, built on Ganesh 2024). (b) **ULS / "User-wise DP-SGD"**: Poisson-sample users with rate q, average each user's (≤k) per-example gradients, clip the per-user average to C, add N(0,σ²C²I); accounting is the ordinary subsampled Gaussian with Bern(q) at user level (Charles et al. Thm 2). The only comparison theorem is an RDP-only lemma (σ_ELS ≤ Kσ_ULS for integer Rényi orders); the (ε,δ) version is an open conjecture.

### Cited Findings

**Paper 1. "Mind the Privacy Unit! User-Level Differential Privacy for Language Model Fine-Tuning"** — Lynn Chua, Badih Ghazi, Yangsibo Huang, Pritish Kamath, Ravi Kumar, Daogao Liu, Pasin Manurangsi, Amer Sinha, Chiyuan Zhang. **COLM 2024**. arXiv 2406.14322 (v1 20 Jun 2024, v3 16 Aug 2024). — [arXiv abs](https://arxiv.org/abs/2406.14322); [HTML v3](https://arxiv.org/html/2406.14322v3)
- Adjacency: record-level = AR one text record; user-level = "adding/removing all the text belonging to a particular user" (AR of a whole user). The paper has no numbered theorems. — [HTML v3](https://arxiv.org/html/2406.14322v3)
- Naive record→user conversion they cite (Vadhan 2017): if the mechanism is (ε,δ)-DP and each user is limited to ≤k records, it is (kε, δ·(e^{kε}−1)/(e^ε−1))-user-level DP. An earlier version used this; the final version uses the tighter Ganesh (2024) mixture-of-Gaussians accounting via `dp_accounting`, with per-step sensitivity ~ Bin(k, B/M). The accountant is abstracted as GroupPrivAccounting(k, ε, δ, M, B, T) = "any method that returns a σ such that DP-SGD with M records, batch size B, run for T iterations and with each user contributing at most k records, satisfies (ε,δ)-DP". — [HTML v3](https://arxiv.org/html/2406.14322v3)
- Group Privacy algorithm: select k records per user (users with fewer than k records are *resampled* to k), then record-level DP-SGD. Selection heuristics: Random, Longest, Shortest, Highest/Lowest perplexity; "Longest" best on Enron. — [HTML v3](https://arxiv.org/html/2406.14322v3)
- User-wise DP-SGD (Alg. 2): sample n users; for user i sample k′_i records; g_{t,i} = (1/k′_i)Σ_j ∇ℓ(θ_t,(x_j,y_j)); ĝ_{t,i} = g_{t,i}/max(1, ‖g_{t,i}‖₂/C); g̃_t = (1/n)(Σ_i ĝ_{t,i} + N(0,σ²C²I_d)). Accounting = standard DP-SGD accountant with N users and batch n (Poisson user sampling assumed). Notes that users need not even consist of pre-defined records (random contiguous chunks allowed); "Random Chunk" selection is best. Larger k "consistently improves performance" for user-wise DP-SGD. — [HTML v3](https://arxiv.org/html/2406.14322v3)
- Also evaluates the Asi & Liu (2024) outlier-removal variant (concentration score + AboveThreshold); it "relies on high user gradient concentration, which does not hold in our settings" (τ/C ≈ 1 observed, needs < 0.1). — [HTML v3](https://arxiv.org/html/2406.14322v3)
- Stated limitations: fixed k per user; resampling in Group Privacy; accounting assumes Poisson but implementation shuffles (results only "informative in a relative sense"); i.i.d. assumption of Asi & Liu "too restrictive". — [HTML v3](https://arxiv.org/html/2406.14322v3)

**Paper 2. "Fine-Tuning Large Language Models with User-Level Differential Privacy"** (arXiv title) = **"Learning with User-Level Differential Privacy Under Fixed Compute Budgets"** (published title) — Zachary Charles, Arun Ganesh, Ryan McKenna, H. Brendan McMahan, Nicole Mitchell, Krishna Pillutla, Keith Rush. arXiv 2407.07737 (10 Jul 2024); ICML 2024 workshop poster (TF2M); published at **IEEE SaTML 2025**, pp. 901–920, DOI 10.1109/SaTML64287.2025.00055 (venue confirmed only via a citation found by search and the Google blog's IEEE Xplore link). — [arXiv abs](https://arxiv.org/abs/2407.07737); [ICML 2024 workshop page](https://icml.cc/virtual/2024/37865); [Google Research blog, 23 May 2025](https://research.google/blog/fine-tuning-llms-with-user-level-differential-privacy/)
- Adjacency: AR of one user; DP defined through the symmetrized hockey-stick divergence H^sym_{e^ε}. — [HTML v1](https://arxiv.org/html/2407.07737v1)
- **DP-SGD-ELS (Alg. 1)**: each user u contributes S_u ⊆ D_u with |S_u| ≤ G_ELS; pool D_sub; Poisson-sample examples with prob p; g_t = (1/B)(Σ clip(∇f(θ_t,z),C) + N(0,C²σ²_ELS I_d)), B = p|D_sub|. — [HTML v1](https://arxiv.org/html/2407.07737v1)
- **DP-SGD-ULS (Alg. 2)**: each user included w.p. q (M = qN); per sampled user, average gradients over ≤ G_ULS examples, clip to C; g_t = (1/M)(Σ_u clip(g_u^t,C) + N(0,C²σ²_ULS I_d)). — [HTML v1](https://arxiv.org/html/2407.07737v1)
- **Theorem 1 (ELS user-level accountant)**: Alg. 1 is (ε, δ(ε)) user-level DP with δ(ε) = H^sym_{e^ε}( N(0,σ²_ELS)^{⊗T}, N(Binom(G_ELS,p), σ²_ELS)^{⊗T} ), where N(Binom(K,p),σ²) is the mixture Σ_c Pr[Binom(K,p)=c]·N(c,σ²). **Tight**: for any δ′ < δ(ε) some instance violates (ε,δ′). — [HTML v1](https://arxiv.org/html/2407.07737v1)
- **Theorem 3 (formal)**: for D′ = D ⊔ A with |A| ≤ K: H^sym_{e^ε}(M_f(D), M_f(D′)) ≤ H^sym_{e^ε}(N(0,σ²)^{⊗T}, N(Binom(K,p),σ²)^{⊗T}); "Furthermore, this is tight" (1-D construction). Proof uses a MoG lemma from Choquette-Choo et al., quasi-convexity of H_α, and adaptive PLD composition. Assumes **Poisson** sampling. — [HTML v1](https://arxiv.org/html/2407.07737v1)
- **Theorem 2 (ULS)**: Alg. 2 is (ε, δ(ε)) user-level DP with δ(ε) = H^sym_{e^ε}( N(0,σ²_ULS)^{⊗T}, N(Bern(q), σ²_ULS)^{⊗T} ) (= Thm 1 with G = 1); tight in the same sense. — [HTML v1](https://arxiv.org/html/2407.07737v1)
- **Lemma 1 (RDP comparison, Appendix C)**: with B_{K,p}(c)=Pr[Binom(K,p)=c], exp((α−1)R_α(P_K(Kσ),Q(Kσ))) = E_{x∼N(0,K²σ²)}[(Σ_{c=0}^K B_{K,p}(c) exp((2cx−c²)/(2K²σ²)))^α] ≤ exp((α−1)R_α(P_1(σ),Q(σ))), i.e. for integer α, ELS with noise Kσ is at least as private (in Rényi-α) as ULS with noise σ. — [HTML v1 (appendix)](https://arxiv.org/html/2407.07737v1)
- **Conjecture 1**: with G_ULS = G_ELS = K and p = q, σ_ELS ≤ K·σ_ULS for all ε, δ, T, p, K; "challenging to prove for (ε,δ)-DP". — [HTML v1](https://arxiv.org/html/2407.07737v1)
- Noise comparison: ζ_ELS ∼ N(0,(σ_ELS L_ELS/B)² I), ζ_ULS ∼ N(0,(σ_ULS L_ULS/M)² I); in the maximally diverse case L_ULS = L_ELS/√G_ULS. — [HTML v1](https://arxiv.org/html/2407.07737v1)
- Black-box group privacy gives ε growing roughly exponentially in G_ELS; their accountant gives "near-linear scaling of ε in G_ELS". — [HTML v1](https://arxiv.org/html/2407.07737v1); [Google blog](https://research.google/blog/fine-tuning-llms-with-user-level-differential-privacy/)
- Empirical claim (abstract): ULS "is significantly better in settings where either (1) strong privacy guarantees are required, or (2) the compute budget is large"; ELS can win in some settings. Blog: ELS contribution bound set to median #examples/user; ULS bound chosen by minimising a predicted noise function. — [arXiv abs](https://arxiv.org/abs/2407.07737); [Google blog](https://research.google/blog/fine-tuning-llms-with-user-level-differential-privacy/)
- Stated limitations: "we do not have a general theorem comparing their utility across different settings"; no theory for non-Lipschitz losses; accounting assumes Poisson while experiments use shuffling/fixed batches. — [HTML v1](https://arxiv.org/html/2407.07737v1)

**Follow-ups 2025–2026 (searched)**
- The JAIR 2026 survey "How to DP-fy Your Data: A Practical Guide to Generating Synthetic Data With Differential Privacy" (Ponomareva, Xu, McMahan, Kairouz, … Terzis; arXiv 2512.03238, v2 9 Jul 2026) discusses privacy units for text; a search snippet reports it says most DP synthetic-text papers "omit the discussion of the privacy unit", and that packing of text into examples determines the effective unit (snippet only; not read in full). — [arXiv abs](https://arxiv.org/abs/2512.03238)
- POPri (arXiv 2504.16438) requires user-level DP for federated synthetic-data training (seen in search only; not read). — [arXiv](https://arxiv.org/html/2504.16438v2)
- The 2025 monograph "Correlated Noise Mechanisms for Differentially Private Learning" (arXiv 2506.08201) defines example- vs user-level DP and says the changes for user-level "largely carry over" to correlated noise (search snippet only). — [arXiv PDF](https://arxiv.org/pdf/2506.08201)

### Inferences
- In framework terms: ELS = "record grouping sampled, user grouping protected with group size ≤ k" → user guarantee is the MoG pair with Binom(k,p) sensitivities; ULS = "user grouping sampled and clipped" → per-user sensitivity C regardless of record count, i.e. W_u = 1 for every user, giving μ = 1/σ (per step, before subsampling). Mind-the-Privacy-Unit's per-user *averaging* is exactly a weight vector w_{u,r} = 1/k′_u with Σ_r w_{u,r} = 1 ≤ W_u.
- Neither paper states the **record-level** guarantee of ULS, nor the user-level guarantee of ULS when a record belongs to several users. Under AR of one record of user u, the averaged-and-clipped user gradient changes by ≤ 2C (replace-type change inside a sampled unit), so the record guarantee comes from a subsampled Gaussian with sampling rate q and replace-sensitivity 2C (or C·w_{u,r}-weighted if one tracks weights before clipping) — this is a natural "sampling a coarse unit while protecting a fine unit" theorem the framework could state; I found no paper that states it.
- Lemma 1 / Conjecture 1 is a clean target for formalisation: an RDP-level domination proof exists; the (ε,δ)/PLD version is open.

### Gaps
- Could not read the SaTML 2025 camera-ready; whether its theorem numbering differs from arXiv v1 is unknown.
- No 2025–2026 top-venue LLM paper with a *new* user-level accountant was found; the searches returned only applications (unverified as top-venue).

---

## Q2. Tight group-level guarantees with sampling (Ganesh 2024; Schuchardt et al. 2024; Jiang et al. 2025)

### Takeaway
For Poisson-subsampled Gaussian DP-SGD with a group of k records added (or removed), the tight dominating pair is P = N(0,σ²), Q = Σ_{j=0}^{k} Binom(k,q)(j)·N(j,σ²) per step, composed T times (Ganesh Thm 3.1; tight assuming every iterate is released). Schuchardt et al. give the general mechanism-specific framework (couplings / conditional optimal transport) covering simultaneous insertions K₊ and removals K₋ (both sides become Binomial mixtures) and substitution. Jiang et al. give the Rényi version: τ_m(α) = (1/(α−1)) log Σ_k C(m,k)(1−q)^{m−k}q^k exp((α−1)αk²/(2σ²)).

### Cited Findings

**Paper 3. "Tight Group-Level DP Guarantees for DP-SGD with Sampling via Mixture of Gaussians Mechanisms"** — Arun Ganesh. arXiv 2401.10294 (v1 17 Jan 2024, v2 13 Mar 2024). No peer-reviewed venue listed on arXiv. — [arXiv abs](https://arxiv.org/abs/2401.10294); [HTML v2](https://arxiv.org/html/2401.10294v2)
- Abstract: procedure for group-level (ε,δ) for DP-SGD with Poisson or fixed-batch sampling, tight "Up to discretization errors in the implementation" if every iterate is released. — [arXiv abs](https://arxiv.org/abs/2401.10294)
- **Definition 2.8 (MoG mechanism)**: sensitivity vectors {c_i} with probabilities {p_i}, std σ; under add adjacency, on D output N(0,σ²I); on D′ sample i w.p. p_i and output N(c_i,σ²I). Remove defined symmetrically. — [HTML v2](https://arxiv.org/html/2401.10294v2)
- **Definition 2.5**: add-up-to-k (A_{add,k}) and remove-up-to-k (A_{rem,k}); add-or-remove is their union. No replace adjacency. — [HTML v2](https://arxiv.org/html/2401.10294v2)
- **Theorem 3.1 (Poisson)**: the outputs of T scalar MoG mechanisms with random sensitivity Binom(k,q) and std σ form a dominating pair for T-round DP-SGD with noise multiplier σ and sampling probability q under A_{add,k} (resp. A_{rem,k}). Concretely P = N(0,σ²), Q = Σ_j Pr[Binom(k,q)=j]·N(j,σ²) (clip norm normalised to 1). — [HTML v2](https://arxiv.org/html/2401.10294v2)
- **Theorem 3.3 (fixed batch size B, datasets of size ≥ n)**: same with sensitivities/probabilities from 2 × Hypergeom(B, n+k, k). — [HTML v2](https://arxiv.org/html/2401.10294v2)
- Composition: adaptive composition of dominating pairs (Zhu et al. Thm 10); PLD of the composition = convolution (Obs. 2.7); both add and remove hockey-stick values must be ≤ δ. Proof assumes all gradients have norm ≤ L so clipping is the identity. Tightness argued in §3.3 ("easily seen to be tight") by a 1-D loss with gradient −1 on the sensitive examples. — [HTML v2](https://arxiv.org/html/2401.10294v2)
- Classic conversion (TF Privacy, Lemma 1.1) returns ε = ∞ e.g. at k ≥ 9, σ = 1 in their experiment. Open: last-iterate analysis; author conjectures every-iterate → last-iterate improvement is "marginal" for non-convex losses. — [HTML v2](https://arxiv.org/html/2401.10294v2)

**Paper 4. "Unified Mechanism-Specific Amplification by Subsampling and Group Privacy Amplification"** — Jan Schuchardt, Mihail Stoian, Arthur Kosmala, Stephan Günnemann. **NeurIPS 2024** (arXiv comment "Accepted at NeurIPS 2024"; the request said ICLR 2024 — that is incorrect per arXiv). arXiv 2403.04867 (v3 31 Oct 2024). — [arXiv abs](https://arxiv.org/abs/2403.04867); [HTML v3](https://arxiv.org/html/2403.04867v3)
- Adjacency: insertion/removal (≃±), substitution (≃Δ), a batch relation ≃_𝕐 that may differ from the dataset relation, and a group relation via the induced distance d_𝕏 (Def. 2.4); also graph/node modification (App. G, H, K). — [HTML v3](https://arxiv.org/html/2403.04867v3)
- **Framework**: Lemma 3.1 joint convexity of Ψ_α (H_α or Rényi Λ_α); **Theorem 3.3**: for any coupling γ of subsampling pmfs s_x, s_{x′}: Ψ_α(m_x‖m_{x′}) ≤ Σ Ψ_α(b_{y(1)}‖b_{y(2)})·γ(y(1),y(2)); **Theorem 3.4**: conditional version over partitions {A_i},{E_j} of batch space (cost = divergence between small mixtures); **Prop. 3.5**: worst-case cost over batch tuples preserving pairwise batch distances; **Def. 3.6** d_𝕐-compatible couplings (optimal, App. F). — [HTML v3](https://arxiv.org/html/2403.04867v3)
- **Theorem 3.7 (group, Poisson rate r)**: for x ≃_{K₊,K₋} x′ (K₊ inserted, K₋ removed): Ψ_α(m_x‖m_{x′}) ≤ max_𝐲 Ψ_α( Σ_{i=1}^{K₋+1} b_{y_i^(1)}·Binom(i−1|K₋,r) ‖ Σ_{j=1}^{K₊+1} b_{y_j^(2)}·Binom(j−1|K₊,r) ), subject to d_𝕐(y_t^(l),y_u^(l)) ≤ |t−u| and d_𝕐(y_t^(1),y_u^(2)) ≤ (t−1)+(u−1). — [HTML v3](https://arxiv.org/html/2403.04867v3)
- **Theorem 3.8 (Gaussian, ℓ₂-sensitivity L₂)**: same mixture with univariate components f_i^(1) = N(·| i−1, σ/L₂), f_j^(2) = N(·| −(j−1), σ/L₂). §3.4: these two Gaussian mixtures form a dominating pair. With K₊ = 0 it reduces to the Ganesh pair. — [HTML v3](https://arxiv.org/html/2403.04867v3)
- Tightness: mechanism-specific tight (App. M.3); mechanism-agnostic group bound tight in the agnostic sense; qualitative gap between the two even at K = 1 for sampling with replacement. Classic baseline (Prop. 2.6): (ε,δ) ⇒ (Kε, K e^{Kε} δ). Example: σ = 5, r = 10⁻³, ε = 2, δ = 10⁻⁶, group 16: post-hoc supports < 100 iterations, tight analysis > 1000. — [HTML v3](https://arxiv.org/html/2403.04867v3)
- Without replacement (App. I.2) and a tight RDP bound for randomized response under substitution (Thm I.3). Limitations/future: finitely many conditioning events; automated event selection; shuffling / epoch-level (only a 2-fold non-adaptive preliminary in App. P); matrix mechanism under substitution. — [HTML v3](https://arxiv.org/html/2403.04867v3)

**Paper 5. "Calibrating Noise for Group Privacy in Subsampled Mechanisms"** — Yangfan Jiang, Xinjian Luo, Yin Yang, Xiaokui Xiao. **PVLDB 2025** (arXiv comment). arXiv 2408.09943. — [arXiv abs](https://arxiv.org/abs/2408.09943)
- **Def. 2.1**: m-neighboring = differ by m records; *unbounded* (AR m records) or *bounded* (replace m records). Def. 2.4 (m,α,τ)-Rényi Group Privacy (RGP); Lemma 2.2 RGP→GP: ε = τ + [log(1/δ) + (α−1)log(1−1/α) − log α]/(α−1). — [arXiv PDF](https://arxiv.org/pdf/2408.09943v2)
- **Lemma 2.3 (generic RDP→RGP, Mironov)**: (α,τ)-RDP and α ≥ 2^{c+1} ⇒ D_{α/2^c}(D‖D′) ≤ 3^c τ for 2^c-neighbors. — [arXiv PDF](https://arxiv.org/pdf/2408.09943v2)
- **Theorem 3.1**: M = A∘Subsample, Poisson rate q. If A is (k,α,τ*_k(α))-RGP for k ∈ {0,…,m}, M is (m,α,τ_m(α))-RGP with τ_m(α) = (1/(α−1)) log( Σ_{k=0}^{m} C(m,k)(1−q)^{m−k} q^k exp((α−1)τ*_k(α)) ). Shown asymptotically optimal (matching lower bound up to additive constant, via D = {0,…,0}, D′ = D ∪ {1,…,1}). — [arXiv PDF](https://arxiv.org/pdf/2408.09943v2)
- **Lemma 4.1**: sensitivity C for 1-neighbors ⇒ kC for k-neighbors (triangle inequality + induction). **Lemma 4.2**: Gaussian is (k, α, αk²/(2σ²))-RGP. **Theorem 4.1**: subsampled Gaussian is (m,α,τ_m(α))-RGP with τ_m(α) = (1/(α−1)) log Σ_{k=0}^m C(m,k)(1−q)^{m−k}q^k exp((α−1)αk²/(2σ²)). **Theorem 4.2**: for σ = Θ(m), qm > 1, saves a factor Θ(m^{log₂1.5}) over Lemma 2.3. Also Laplace (Thm 4.3), Skellam (4.4), RR (4.5). Future work: other subsampling schemes. — [arXiv PDF](https://arxiv.org/pdf/2408.09943v2)

### Inferences
- Lean-friendly chain: (i) sensitivity of a grouping = covering number × per-record bound (Jiang Lemma 4.1 is the triangle-inequality case of the covering-number argument); (ii) Gaussian at sensitivity k gives GDP μ = k/σ; (iii) subsampling a *fine* unit (records) while protecting a *coarse* unit (group of ≤k records) gives the Binom(k,q) mixture (Ganesh/Charles/Schuchardt); (iv) Jiang's Theorem 3.1 is the RDP shadow of the same mixture and is the easiest of the three to formalise (finite sum, closed form).
- Note the Jiang Thm 3.1 formula is an *upper* bound proven asymptotically tight; Ganesh/Charles claim exact tightness of the PLD pair (every-iterate release).

### Gaps
- Could not get the HTML of Jiang et al. for the remaining theorem text; formulas above are from the arXiv PDF text layer.
- No paper found that gives a tight group pair when the group's records are themselves sampled *as a unit together with other groups that overlap it*.

---

## Q3. Theory of user-level DP: generic transformations and rates

### Takeaway
Generic transform (Ghazi et al. NeurIPS 2023): any item-level (ε′,δ′)-DP learner ⇒ user-level (ε,δ)-DP learner with ~√m fewer users in the privacy term (inefficient; ε-dependence not tight). DP-SCO: optimal user-level excess risk GR(1/√(nm) + √d/(n√m ε)) (up to logs) in poly time (Asi–Liu AISTATS 2024); faster versions (Lowy–Liu–Asi NeurIPS 2024). Heterogeneous m_i handled for mean estimation (Huber, NeurIPS 2024; person-level DP, Agarwal et al.); for DP-SGD/SCO with heterogeneous m_i I found no general optimal result.

### Cited Findings

**Paper 6. "User-Level Differential Privacy With Few Examples Per User"** — Badih Ghazi, Pritish Kamath, Ravi Kumar, Pasin Manurangsi, Raghu Meka, Chiyuan Zhang. **NeurIPS 2023**. arXiv 2309.12500. — [arXiv abs](https://arxiv.org/abs/2309.12500)
- **Def. 1**: x ≍ x′ iff x_{−i} = x′_{−i} for some i ∈ [n] (i.e. **replace one user's m examples**); item-level = m = 1. — [arXiv PDF](https://arxiv.org/pdf/2309.12500)
- **Lemma 6 (group privacy)**: (ε,δ)-item DP and k-neighbors ⇒ ε′ = kε, δ′ = ((e^{kε}−1)/(e^ε−1))δ ≤ k e^{kε} δ. **Thm 7** (amplification by subsampling n of n′): ε′ = ln(1+η(e^ε−1)), δ′ = ηδ, η = n/n′. — [arXiv PDF](https://arxiv.org/pdf/2309.12500)
- **Theorem 10 (Main)**: for sufficiently small ε,δ and m ∈ ℕ, there exist ε′ = Θ̃(ε²/(√m log(1/δ)) ) [as printed: ε′ = ε²/(√m · log(1/δ) · …) with an m log(m/δ) factor] and δ′ = Θ(δ·ε/(m log(1/δ))) such that n_m^T(ε,δ; γ−o(1)) ≤ Õ( log(1/δ)/ε + (1/m)·n_1^T(ε′,δ′;γ) ). (The PDF text layer garbles the exact ε′ expression; the conclusion section describes it as roughly ε²/(√m log(1/δ)³) — treat exact exponents as **to be re-checked in the PDF**.) — [arXiv PDF](https://arxiv.org/pdf/2309.12500)
- **Theorem 11 (same-ε version)**: n_m^T(ε,δ;γ−o(1)) ≤ Õ( log(1/δ)/ε + (1/√m)·(log(1/δ)^{1.5}/ε)·n_1^T(ε,δ′;γ) ), δ′ = Θ(δ·ε/(m log(1/δ))). — [arXiv PDF](https://arxiv.org/pdf/2309.12500)
- **Corollary 3**: if item complexity is Õ((log(1/δ))^c/ε · n_priv + n_stat), user complexity is Õ( (1/√m)(log(1/δ))^{c+3/2}/ε · n_priv + (1/m) n_stat + log(1/δ)/ε ). — [arXiv PDF](https://arxiv.org/pdf/2309.12500)
- **Theorem 17 (local deletion DP)**: an (ε′,δ′)-item DP A is, w.p. ≥ 1−β over x ∼ D^{nm}, (r,ε,δ)-LDDP at x with ε = O(ε′ r √(m log(n/(βδ′)))) and δ = O(rmδ′). — [arXiv PDF](https://arxiv.org/pdf/2309.12500)
- **Theorem 4 (pure DP, PAC)**: PRDim(C)=d ⇒ n_m^{PAC(C;α)}(ε, δ=0) = Θ̃(d/ε + d/(εαm)). — [arXiv PDF](https://arxiv.org/pdf/2309.12500)
- Open problems (§5): improve item-level loss from ~ε²/(√m log(1/δ)³) to ε/(√m log(1/δ)) or show impossible; computational inefficiency (running time linear in output space); example-scarce transformation in the local model. — [arXiv PDF](https://arxiv.org/pdf/2309.12500)

**Paper 7. "User-level Differentially Private Stochastic Convex Optimization: Efficient Algorithms with Optimal Rates"** — Hilal Asi, Daogao Liu. **AISTATS 2024** (PMLR 238). arXiv 2311.03797. — [PMLR](https://proceedings.mlr.press/v238/liu24g.html); [arXiv PDF](https://arxiv.org/pdf/2311.03797)
- **Def. 2.1**: D, D′ ∈ (Z^m)^n "differ in one user" (replace a user's m items). — [arXiv PDF](https://arxiv.org/pdf/2311.03797)
- **Theorem 3.2** (private mean estimation for concentrated data, outlier removal + AboveThreshold): requires n ≥ 8 log(T/γ)+8 log(T/δ)/ε [as printed]; (ε,δ)-DP; if (q_i(Z_1),…,q_i(Z_n)) is (τ,γ)-concentrated, outputs are close to unbiased estimates with variance ~ τ²T log(T/δ)log(1/δ)/(n²ε²). — [arXiv PDF](https://arxiv.org/pdf/2311.03797)
- **Theorem 4.1 (convex)**: Θ diameter R, G-Lipschitz convex, i.i.d. items, n ≳ log(mdn/δ)/ε, T = O(m²n² + mn√d) ⇒ E L_P(θ̂) − min L_P ≤ O( GR·( 1/√(nm) + √(d log²(ndm/δ))/(n√m ε) ) ). — [arXiv PDF](https://arxiv.org/pdf/2311.03797)
- **Theorem 4.11 (μ-strongly convex)**: E L_P(θ̂) − min ≤ O( (G²/μ)·( 1/(nm) + d log²(ndm/δ)/(n²mε²) ) ). — [arXiv PDF](https://arxiv.org/pdf/2311.03797)
- Comparison (their Table 1): Bassily–Sun [BS23] rate 1/√(nm) + √d/(n√m ε), poly-time, needs n ≥ √d/ε. Open: log factors; T ≥ n²m²·min(1,n²/d) rounds; "are there linear time algorithms for user-level DP-SCO in the smooth setting?" — [arXiv PDF](https://arxiv.org/pdf/2311.03797)

**Paper 8. "User-level Private Stochastic Convex Optimization with Optimal Rates"** — Raef Bassily, Ziteng Sun. **ICML 2023**, PMLR 202:1838–1851. Central rate ≈ 1/√(nm) + √d/(εn√m) and local rate ≈ √d/(ε√(nm)) under smoothness; Asi–Liu note it needs smoothness and m ≤ max{√d, nε²/√d}. — [PMLR](https://proceedings.mlr.press/v202/bassily23a.html); [ICML poster](https://icml.cc/virtual/2023/poster/23664) (rates taken from search summary of the abstract; exact theorem text not read).

**Paper 9. "Faster Algorithms for User-Level Private Stochastic Convex Optimization"** — Andrew Lowy, Daogao Liu, Hilal Asi. **NeurIPS 2024**. arXiv 2410.18391. Linear-time algorithm with state-of-the-art risk under mild smoothness; optimal risk with ~(mn)^{9/8} gradient evaluations for smooth losses and n^{11/8}m^{5/4} for non-smooth; no polynomial-in-d user requirement. — [arXiv abs](https://arxiv.org/abs/2410.18391)

**Paper 10. "A Huber Loss Minimization Approach to Mean Estimation under User-level Differential Privacy"** — Puning Zhao, Lifeng Lai, Li Shen, Qingming Li, Jiafei Wu, Zhe Liu. **NeurIPS 2024**. arXiv 2405.13453. — [NeurIPS proceedings](https://papers.nips.cc/paper_files/paper/2024/hash/ead8e195df586b9e7c10fcd114a6b9d1-Abstract-Conference.html); [HTML v2](https://arxiv.org/html/2405.13453v2)
- Adjacency: replace all samples of one user; per-user sizes m_i treated as **public**. — [HTML v2](https://arxiv.org/html/2405.13453v2)
- Estimator: y_i = user mean; μ̂₀ = argmin_s Σ_i w_i φ_i(s, y_i) (Huber, connecting point T_i); release Clip(μ̂₀,R_c) + N(0,σ²I), σ = S(D)/α with smooth sensitivity S(D) = max_k e^{−βk} G(D,k). Imbalanced: w_i = (m_i ∧ m_c)/Σ_j(m_j ∧ m_c), m_c = γN/n, T_i = C_T √(R² ln(Nn²(d+1))/(m_i ∧ m_c)). — [HTML v2](https://arxiv.org/html/2405.13453v2)
- Thm 1/4 privacy; **Thm 2** (bounded, balanced): E‖μ̂−μ‖² ≲ R²/(mn) + (dR²/(mn²ε²)) ln(mnd) ln(1/δ); **Thm 3** (p-th moment): ≲ 1/(mn) + [d ln(nd)/(mn²ε²) + (d/(m²n²ε²))^{1−1/p} ln²(nd)] ln(1/δ); **Thm 5** (imbalanced): ≲ R²/N + (dR²γ/(Nnε²)) ln²(Nnd) ln(1/δ). Limitations: needs a minimum number of users; private m_i not analysed. — [HTML v2](https://arxiv.org/html/2405.13453v2)

**Paper 11 (heterogeneous, related). "Private Mean Estimation with Person-Level Differential Privacy"** — Sushant Agarwal, Gautam Kamath, Mahbod Majid, Argyris Mouzakis, Rose Silver, Jonathan Ullman. arXiv 2405.20405 (v3 19 Jul 2024); NSF record lists SIAM as publisher (venue likely SODA 2025 — **unverified**). Person-level adjacency = change all of one person's samples; efficient approx-DP and inefficient pure-DP estimators with nearly matching lower bounds. — [arXiv abs](https://www.arxiv.org/abs/2405.20405); [NSF PAR](https://par.nsf.gov/biblio/10582036)
- Other heterogeneous-user mean estimation work seen in search (not read): arXiv 2307.15835 "Mean Estimation with User-level Privacy under Data Heterogeneity"; arXiv 2502.04749 (2025, user-level ε-DP with different numbers of samples per user). — [2307.15835](https://arxiv.org/pdf/2307.15835); [2502.04749](https://arxiv.org/pdf/2502.04749v1)

### Inferences
- The "weights" in Huber's imbalanced estimator (w_i ∝ m_i ∧ m_c) are the statistical counterpart of per-group weight bounds W_u: contribution capped at m_c, sensitivity ∝ max_i w_i. A framework theorem "Gaussian on Σ_u w_u·clip(g_u) gives μ = max_u w_u·C/σ" covers both this and ULS/ULDP-AVG.
- All theory papers use **replace-one-user** adjacency with a fixed number n of users (and often fixed m), whereas the LLM papers use **add/remove-one-user**. The framework must keep both; conversions cost a factor 2 in sensitivity.

### Gaps
- No user-level DP-SGD/DP-SCO paper with *heterogeneous and private* m_i and optimal rates was found.
- Bassily–Sun and Lowy–Liu–Asi theorem texts were not read (only abstracts/summaries).

---

## Q4. Several units at once / non-record units; general frameworks for overlapping groupings

### Takeaway
I found **no general framework** that gives one mechanism a separate DP guarantee for each of several arbitrary, overlapping groupings. The closest work: (1) **partial DP** (Ghazi–Kumar–Manurangsi–Steinke, ITCS 2023), whose Theorem 11 gives one Gaussian mechanism two simultaneous guarantees (per-person zCDP and per-attribute zCDP) and whose general form uses a metric ε(x,x′) on records; (2) **Uldp-FL** (Kato et al., PVLDB 2024): users span silos, per-(silo,user) weights with Σ_s w_{s,u} = 1 give user sensitivity C; (3) **subject-level DP in FL** (Marathe et al. 2022): subjects span federation users; (4) **DP-OGL** (Kiani et al., JSAIT 2024): overlapping worker groups, pairwise guarantees; (5) **Schuchardt et al.**' induced group distance d_𝕏; (6) **element-level DP** (Asi–Duchi–Javidbakht, 2019, background). NLP work argues the unit should match the data (document vs sentence), but gives no conversion theorems.

### Cited Findings

**Paper 12. "Algorithms with More Granular Differential Privacy Guarantees"** — Badih Ghazi, Ravi Kumar, Pasin Manurangsi, Thomas Steinke. **ITCS 2023**, LIPIcs 54:1–54:24, DOI 10.4230/LIPIcs.ITCS.2023.54. arXiv 2209.04053. — [DROPS](https://drops.dagstuhl.de/opus/volltexte/2023/17557/); [arXiv PDF](https://arxiv.org/pdf/2209.04053)
- **Def. 4 (Partial DP)**: ε: X×X→ℝ symmetric, non-negative (WLOG triangle inequality "by group privacy"); M is ε-∇DP if for x, x′ differing only in entry i: P[M(x)∈S] ≤ e^{ε(x_i,x′_i)} P[M(x′)∈S] (replace adjacency with a record-pair-dependent ε). — [arXiv PDF](https://arxiv.org/pdf/2209.04053)
- **Def. 5 (per-attribute)**: X = X₁×…×X_d, ε(x,x′) = ε₀·‖x−x′‖₀ (Hamming). **Def. 6**: partial zCDP: D_*(M(x)‖M(x′)) ≤ ½ε(x_i,x′_i)². — [arXiv PDF](https://arxiv.org/pdf/2209.04053)
- **Theorem 11 (projection mechanism)**: Q: X→ℝ^m, Y ← N((1/n)Σ_i Q(x_i), σ²I), output projection onto conv{Q(x̌)}. Then M **simultaneously** satisfies ½ε²-zCDP and ε₀-∇₀CDP with ε = Δ/(σn) and ε₀ = Δ₀/(σn) (Δ = whole-record sensitivity of Q, Δ₀ = per-attribute sensitivity), with E[(1/m)‖M(x)−Q(x)‖²] ≤ min{σ², 2σΔ√(2 log|X|)/…}. — [arXiv PDF](https://arxiv.org/pdf/2209.04053)
- Theorem 12: M_ℓ satisfies ε₀-∇₀CDP and simultaneously ½(ℓε₀)²-zCDP. Theorems 15–16: ε-∇₀DP histogram with O(log d/ε)-type sample complexity and matching log d lower bound. — [arXiv PDF](https://arxiv.org/pdf/2209.04053)
- Future work: "a different ε_i for each attribute"; max-error (not average) guarantee for Thm 12; partial DP may not help against membership inference or when information repeats across attributes. — [arXiv PDF](https://arxiv.org/pdf/2209.04053)

**Paper 13. "Uldp-FL: Federated Learning with Across-Silo User-Level Differential Privacy"** — Fumiyuki Kato, Li Xiong, Shun Takagi, Yang Cao, Masatoshi Yoshikawa. **PVLDB vol. 17 (2024)**, p. 2826. arXiv 2308.12210 (v3 16 Jun 2024). — [PVLDB PDF](https://www.vldb.org/pvldb/vol17/p2826-kato.pdf); [HTML v3](https://arxiv.org/html/2308.12210v3)
- Setting: one user's records spread over several silos; adjacency: D′ differs from D "in at most one user's records" across all silos. — [HTML v3](https://arxiv.org/html/2308.12210v3)
- **ULDP-AVG (Alg. 3)**: Δ̃^{s,u}_t = w_{s,u}·Δ^{s,u}_t·min(1, C/‖Δ^{s,u}_t‖₂); silo sends Σ_u Δ̃^{s,u}_t + N(0, Iσ²C²/|S|); w_{s,u} > 0, **Σ_s w_{s,u} = 1** ⇒ user sensitivity C, total noise variance σ²C². — [HTML v3](https://arxiv.org/html/2308.12210v3)
- **Theorem 5**: after T rounds, (ε,δ)-ULDP with ε = Tα/(2σ²) + log((α−1)/α) − (log δ + log α)/(α−1) (minimise over α). **Theorem 3 (ULDP-NAIVE)**: same ε but noise scaled by |S|. **Remark 1**: user-level Poisson subsampling with rate q tightens it via RDP amplification. — [HTML v3](https://arxiv.org/html/2308.12210v3)
- **Theorem 4 (ULDP-GROUP-k)**: cap users at k records across silos; for α > 2^{k+1}: (3^k ρ + log((α/2^k−1)/(α/2^k)) − (log δ + log(α/2^k))/(α/2^k−1), δ)-ULDP, ρ = max per-silo RDP. Example (σ=5, q=0.01, δ=10⁻⁵): ε = 2.85 at k=1, ≈2100 at k=32, ≈11400 at k=64. **Prop. 1**: (k,ε,δ)-group DP on data with ≤k records/user ⇒ (ε,δ)-ULDP. — [HTML v3](https://arxiv.org/html/2308.12210v3)
- Better weights w^opt_{s,u} = n_{s,u}/Σ_s n_{s,u} computed under Paillier + secure aggregation. Limitations: choosing k "an open problem"; non-IID with few users; scalability of the private protocol; sub-sampling visible to server. — [HTML v3](https://arxiv.org/html/2308.12210v3)

**Paper 14. "Subject Granular Differential Privacy in Federated Learning"** — Virendra J. Marathe, Pallika Kanani, Daniel W. Peterson, Guy Steele Jr. arXiv 2206.03617 (v2 15 Jun 2023); no venue listed. — [arXiv abs](https://arxiv.org/abs/2206.03617); [HTML](https://arxiv.org/html/2206.03617)
- Def. 2.3 subject-level DP: adjacent subject sets differ by at most one subject (subject's items may lie in one or many federation users). — [HTML](https://arxiv.org/html/2206.03617)
- LocalGroupDP: noise for group size Z = max items of one subject in the batch, ε = E/Z, δ = Δ/(Z e^{(Z−1)E/Z}); Thm 3.4: if max per-subject count in a batch ≤ g, group DP ⇒ subject DP. HiGradAvgDP: clip items to C, average per subject, sum + N(0,σ²C²I); **Lemma 3.6 subject sensitivity ≤ C**; Thm 3.7: subject sampling rate q = kB/|D_i|, subject-level (ε,δ) if σ ≥ c₂ kq√(T log(1/δ))/ε. User-level LDP ⇒ subject-level DP (§3.3). "Horizontal composition" across federation users is flagged as a key unsolved cost (Thm 3.13 uses √s growth with s users per round). — [HTML](https://arxiv.org/html/2206.03617)

**Paper 15. "Controlled privacy leakage propagation throughout overlapping grouped learning" (DP-OGL)** — Shahrzad Kiani, Franziska Boenisch, Stark C. Draper. IEEE JSAIT vol. 5, pp. 442–463, 2024 (part at ISIT 2024). arXiv 2503.04054. Overlapping groups of FL workers; pairwise worker-to-worker guarantees capturing propagation delay and noise degradation. (Unit = worker/group in FL, not overlapping groupings of records.) — [arXiv abs](https://arxiv.org/abs/2503.04054)

**Background / NLP privacy unit**
- "What Does it Mean for a Language Model to Preserve Privacy?" — Hannah Brown, Katherine Lee, Fatemehsadat Mireshghallah, Reza Shokri, Florian Tramèr. FAccT 2022, pp. 2280–2292, DOI 10.1145/3531146.3534642; arXiv 2202.05520. Argues DP's record/user assumptions do not match how secrets are spread in text; a search snippet attributes to it the ideal of a "secret-level" unit. — [arXiv](https://arxiv.org/abs/2202.05520v2); [FAccT PDF](https://facctconference.org/static/pdfs_2022/facct22-3534642.pdf)
- "Granularity is crucial when applying differential privacy to text: An investigation for neural machine translation" — Doan Nam Long Vu, Timour Igamberdiev, Ivan Habernal. Findings of EMNLP 2024, pp. 507–527. Sentence-level vs document-level DP-SGD for NMT; sentence independence is violated in dialogues; document-level system more resistant to MIA; no conversion theorem. — [ACL Anthology](https://aclanthology.org/2024.findings-emnlp.29/)
- "Element Level Differential Privacy: The Right Granularity of Privacy" — Asi, Duchi, Javidbakht, arXiv 1912.04042 (2019; venue **unverified**). Protects an "element" a user has; Rényi-based. — [arXiv](https://arxiv.org/abs/1912.04042)
- Cross-silo: Lowy & Razaviyayn's inter-silo record-level DP (ISRL-DP; "Private Federated Learning Without a Trusted Server", ICLR 2023 per search summary — venue **not checked on primary page**) requires each silo's messages to be item-level DP. — [arXiv 2106.09779](https://arxiv.org/pdf/2106.09779)
- "Cross-silo Federated Learning with Record-level Personalized Differential Privacy" (arXiv 2401.16251) — record-level per-record budgets only (not read). — [arXiv](https://arxiv.org/html/2401.16251v3)
- Search for "record-level and user-level simultaneously", "multi-granular", "silo-level and record-level simultaneously" returned no paper that does this. — [search summary, Uldp-FL as closest](https://arxiv.org/html/2308.12210)

### Inferences
- The framework's "one guarantee per grouping" is directly modelled by partial DP's Theorem 11: Gaussian noise σ, and for each grouping g the sensitivity Δ_g ⇒ μ_g = Δ_g/σ. Partial DP generalises with a metric ε(x,x′); a grouping-indexed family {(G_g, ε_g)} is a different (and to my knowledge new) generalisation: adjacency is "differ in one *block* of grouping g", blocks may overlap across groupings.
- Uldp-FL's constraint Σ_s w_{s,u} = 1 and HiGradAvgDP's per-subject averaging are both instances of "per-group weight bound W_u ⇒ sensitivity max_u W_u·C". The framework theorem (max_u W_u/σ)-GDP subsumes Uldp-FL Thm 5 (W_u = 1) and Marathe Lemma 3.6.
- Marathe's "horizontal composition" problem is exactly the case where a subject's records are spread over several *sampling units*; the framework's "sampling a coarse unit while protecting a different unit" theorem would address it — open.

### Gaps
- Could not find any paper with a general theory for **arbitrary overlapping groupings** with simultaneous guarantees (searched several phrasings). This appears to be an open area.
- "Selective DP" (Shi et al. 2022) and "user-entity DP" were not verified in this session (only a patent hit "Preserving user-entity differential privacy in natural language modeling").
- Liu et al. "silo-specific sample-level DP" (cross-silo personalisation) — mentioned in a search summary; not verified.

---

## Q5. Contribution bounding and clipping at several levels; stated sensitivity bounds

### Takeaway
Stated sensitivity bounds: per-example clip C with ≤k records/user ⇒ user sensitivity kC (Jiang Lemma 4.1; implicit in ELS); per-user clip of the *averaged* user gradient ⇒ user sensitivity C (Chua Alg. 2, Charles Alg. 2, Marathe Lemma 3.6); weighted per-(silo,user) clip with Σ_s w_{s,u} = 1 ⇒ user sensitivity C across silos (Uldp-FL). Huber weights w_i ∝ m_i ∧ m_c control user influence without hard clipping. No paper analyses *two-level* clipping (e.g. per-record and per-user simultaneously) to get two guarantees.

### Cited Findings
- ELS: per-example clip C, ≤ G_ELS examples/user, sampled with p ⇒ user-level pair N(0,σ²) vs N(Binom(G_ELS,p),σ²) (sensitivity in units of C). — [Charles et al. HTML](https://arxiv.org/html/2407.07737v1)
- ULS: per-user average of ≤ G_ULS gradients, clip C ⇒ user sensitivity C, Bern(q) pair. In maximally diverse case L_ULS = L_ELS/√G_ULS. — [Charles et al. HTML](https://arxiv.org/html/2407.07737v1)
- Chua et al.: ULS-type per-user average then clip; larger k always helps ULS; smaller k helps ELS at low ε. — [Chua et al. HTML v3](https://arxiv.org/html/2406.14322v3)
- Jiang et al. Lemma 4.1: ‖f(D)−f(D′)‖ ≤ kC for k-neighbors (bounded and unbounded). — [arXiv PDF](https://arxiv.org/pdf/2408.09943v2)
- Uldp-FL: Σ_s w_{s,u} = 1 ⇒ user sensitivity C; weights w^opt_{s,u} = n_{s,u}/Σ_s n_{s,u}; ULDP-NAIVE needs noise ×|S|. — [HTML v3](https://arxiv.org/html/2308.12210v3)
- Marathe et al.: HiGradAvgDP per-subject averaging ⇒ subject sensitivity ≤ C (Lemma 3.6); sampling rate depends on max subject cardinality k. — [HTML](https://arxiv.org/html/2206.03617)
- Asi–Liu: outlier-removal mean estimation for (τ,γ)-concentrated user gradients replaces clipping; noise scale ~τ instead of C. — [arXiv PDF](https://arxiv.org/pdf/2311.03797)
- Huber: w_i = (m_i ∧ m_c)/Σ_j(m_j ∧ m_c), per-user Huber thresholds T_i ∝ 1/√(m_i ∧ m_c). — [HTML v2](https://arxiv.org/html/2405.13453v2)

### Inferences
- A two-level clip (clip each record to C_r, average within user with weights w_{u,r}, clip user to C_u) gives at once: user sensitivity C_u, and record sensitivity min(C_u·[something], max_r w_{u,r}·C_r)·(2 for replace-within-unit). Stating and proving this pair of bounds would be a clean new "multi-level clipping" lemma; none of the papers states it.

### Gaps
- No source found on "group-level clipping" for organisation/hospital level in centralized DP-SGD (only FL silo-level papers).

---

## Q6. Open problems and limitations stated by the authors (collected)

### Takeaway
The most formalisable open problems are: (1) Charles et al. Conjecture 1 (σ_ELS ≤ Kσ_ULS in (ε,δ)); (2) shuffling/fixed-batch accounting for group/user-level (Chua; Charles; Schuchardt App. P); (3) every-iterate vs last-iterate (Ganesh); (4) Ghazi's ε-loss in the generic transform; (5) heterogeneous/private per-user counts (Huber); (6) horizontal composition / units spread across sampling units (Marathe); (7) per-attribute ε_i (partial DP); (8) choosing k (Uldp-FL).

### Cited Findings
- Charles et al.: Conjecture 1; no general utility comparison; non-Lipschitz; Poisson vs shuffling gap. — [HTML v1](https://arxiv.org/html/2407.07737v1)
- Chua et al.: fixed k; resampling; Poisson-vs-shuffle; i.i.d. assumptions of Asi–Liu too restrictive. — [HTML v3](https://arxiv.org/html/2406.14322v3)
- Ganesh: last-iterate open; conjecture improvement is marginal for non-convex. — [HTML v2](https://arxiv.org/html/2401.10294v2)
- Schuchardt et al.: continuous batch spaces; automated event selection; shuffling/epoch-level; matrix mechanism under substitution. — [HTML v3](https://arxiv.org/html/2403.04867v3)
- Jiang et al.: other subsampling schemes left for future work. — [arXiv PDF](https://arxiv.org/pdf/2408.09943v2)
- Ghazi et al. (NeurIPS 2023): tighter ε′, efficiency, local model. — [arXiv PDF](https://arxiv.org/pdf/2309.12500)
- Asi–Liu: log factors; linear-time smooth algorithm (partly answered by Lowy–Liu–Asi NeurIPS 2024). — [arXiv PDF](https://arxiv.org/pdf/2311.03797); [2410.18391](https://arxiv.org/abs/2410.18391)
- Zhao et al. (Huber): minimum number of users; private m_i. — [HTML v2](https://arxiv.org/html/2405.13453v2)
- Uldp-FL: choosing k; non-IID; protocol scalability. — [HTML v3](https://arxiv.org/html/2308.12210v3)
- Marathe et al.: horizontal composition; subject-sampling amplification. — [HTML](https://arxiv.org/html/2206.03617)
- Partial DP: different ε_i per attribute; max-error guarantees. — [arXiv PDF](https://arxiv.org/pdf/2209.04053)

### Inferences (candidate angles for the thesis)
1. **Multi-grouping accountant**: generalise the Ganesh/Charles MoG pair to the case where the *sampled* unit (e.g. user/record) and the *protected* unit (e.g. hospital, annotator) are different groupings with arbitrary overlap: the protected block's contribution per step is a sum of independent Bernoulli(q)·w terms ⇒ a Poisson-binomial MoG pair; tightness by the same 1-D construction. Nobody has stated this for general overlaps (Ganesh/Schuchardt/Jiang assume the protected group is a set of records sampled independently; ULS assumes the protected unit equals the sampled unit).
2. **Simultaneous-guarantee theorem** in the style of partial DP Thm 11 but for DP-SGD with subsampling: one run, one (μ_g)-GDP or PLD guarantee per grouping g, with μ_g from max over blocks of the weighted sensitivity.
3. **Two-level clipping lemma** (record + user) with both sensitivities stated.
4. **Formal proof of Charles Lemma 1** (RDP), and a PLD attempt at Conjecture 1.
5. Replace-vs-AR bookkeeping across units (theory papers use replace-user; LLM papers use AR-user) — a Lean framework can make these conversions explicit.

### Gaps
- Whether any 2026 paper (after my search) already proposes "multi-unit" accounting: none found with the queries used; a citation crawl of Ganesh 2401.10294 and Charles 2407.07737 on Semantic Scholar was not done in this session.
