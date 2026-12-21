# Correlated-noise private training (DP-FTRL / matrix factorization): sensitivity under multiple participations, adaptivity, amplification, user/group-level guarantees

Notation used throughout (the papers' own notation): workload/query matrix A ∈ R^{n×n} (lower-triangular; prefix sums for SGD), factorization A = BC, B = "decoder", C = "encoder"/strategy matrix, Gram matrix X = CᵀC. Data stream x ∈ R^{n×d} (row t = sum of clipped gradients at step t, each of ℓ2 norm ≤ ζ). Mechanism: M(x) = B(Cx + Z), Z ~ N(0, κ²σ²)^{n×d}. Participation schema Π ⊆ 2^{[n]}; pattern π ∈ Π = set of steps where one example/user may contribute. Neighbouring streams differ only in the contributions of one unit, *with the participation pattern held fixed*.

Primary sources were read as full text (PDF/HTML) for: Denisov et al. 2022, Choquette-Choo et al. ICML 2023, Choquette-Choo et al. NeurIPS 2023, Choquette-Choo et al. ICLR 2024 (two papers), McMahan–Xu–Zhang 2024 (BLT-DP-FTRL), Kalinin–Lampert NeurIPS 2024, the ICLR 2025 near-exact amplification paper (HTML), Schuchardt–Kalinin 2026 (HTML), Andersson et al. 2026 (HTML), Ganesh et al. ICML 2025 (HTML). The 2025 monograph could only be read partly (chapters 1–2 of its arXiv HTML); see Gaps.

---

## Q1. Sensitivity of the matrix mechanism under multiple participations (exact statements)

### Takeaway
For vector contributions with per-step bound ζ = 1, sens_Π(C)² = max_{π∈Π} sup_{G} ‖C_{[:,π]} G‖_F² over G with rows of norm ≤ 1. This is always ≤ max_π Σ_{i,j∈π} |X_ij|. If X = CᵀC ≥ 0 entrywise, the bound is an equality, independent of d: sens = max_π √(1ᵀ X_{[π,π]} 1). In general, computing the sensitivity is NP-hard, even for scalars. For b-banded C under b-min-separation, sens = √k · max column norm. For non-negative non-increasing Toeplitz C, the worst pattern is π* = {0, b, …, (k−1)b}.

### Cited Findings

**Paper 1: "Multi-Epoch Matrix Factorization Mechanisms for Private Machine Learning."** Christopher A. Choquette-Choo, H. Brendan McMahan, Keith Rush, Abhradeep Thakurta. ICML 2023 (PMLR 202; the PDF header says "Proceedings of the 40th International Conference on Machine Learning"). arXiv:2211.06530 — [arXiv](https://arxiv.org/abs/2211.06530), [PMLR PDF](https://proceedings.mlr.press/v202/choquette-choo23a/choquette-choo23a.pdf)

- **Neighbouring relation.** "Two data streams x and x̃ are said to be neighboring if they differ in the contributions derived from a single example, either by zeroing out all of its contributions, or by replacing them arbitrarily subject to the norm bound ζ. Thus, the participation pattern does not change: all records contribute to the same steps in x and x̃." The paper also defines the participation schema Π as "the set of possible participation patterns π ∈ Π, with each π ⊆ [n] indicating a set of steps in which a single example might participate." — [arXiv 2211.06530 §2](https://arxiv.org/pdf/2211.06530v2)
- **(k,b)-participation.** "each example participates at most k times, with any adjacent participations exactly b steps apart" (glossary: "at most k participations, separated by exactly b"). It is realised by shuffling once and keeping the same minibatch order in every epoch. k epochs on m examples with batch B give n = mk/B steps and satisfy (k, m/B)-participation. In this schema |Π| = b. — [arXiv 2211.06530](https://arxiv.org/pdf/2211.06530v2)
- **Definition 1 (sensitivity).** sens_D(C) = sup_{(x,x̃)∈N} ‖Cx − Cx̃‖_F = sup_{u∈D} ‖Cu‖_F, where D = {x − x̃ : (x,x̃) ∈ N}. By convexity, D may be replaced by conv(D). Single participation gives the max column norm (Li et al. 2015, Prop. 3). Every-step participation gives the ℓ∞ ball. — [arXiv 2211.06530](https://arxiv.org/pdf/2211.06530v2)
- **Vector polytope:** D^d_Π = conv{G ∈ R^{n×d} : ∃π∈Π, ‖G[i,:]‖₂ ≤ 1 for i∈π, G[i,:] = 0 for i∉π}. **Scalar case:** D¹_Π = conv(⋃_{π∈Π} {u ∈ R^n : u_i ∈ {−1,1} if i∈π, 0 otherwise}). — [arXiv 2211.06530](https://arxiv.org/pdf/2211.06530v2)
- **Corollary 2.1.** "When per-step contributions bounded by ζ = 1, for any participation schema Π and dimensionality d ≥ 1, when CᵀC ≥ 0 elementwise, we have sens_{D^d_Π}(C) = sens_{D^1_Π}(C)." — [arXiv 2211.06530](https://arxiv.org/pdf/2211.06530v2)
- **Eq. (3), exact sensitivity when X ≥ 0.** sens_{D^d_Π}(C) = max_{u∈D¹_Π} ‖Cu‖_F = max_u √(uᵀXu) = max_{π∈Π} √(1ᵀ X_{[π,π]} 1). "The max over u must be achieved by the maximum-magnitude nonnegative vector u, specifically 1_k". For (k,b)-participation this costs O(bk²). — [arXiv 2211.06530](https://arxiv.org/pdf/2211.06530v2)
- **NP-hardness (stated in the text, not as a numbered theorem).** "In general, computing sens(C) is a convex quadratic maximization problem over a convex set, which can be NP-hard. Even the simple case of computing the sensitivity for an arbitrary matrix C under every-step participation with scalar (d = 1) contributions is NP-hard—it is exactly the problem of computing the ℓ∞−ℓ2 operator norm (Tropp, 2004)." — [arXiv 2211.06530](https://arxiv.org/pdf/2211.06530v2)
- **Theorem 2.1 (upper bound).** "Let C ∈ R^{n×n}, and take some participation schema Π, with k = max_{π∈Π}|π| … let λ = max_{π∈Π} ‖C_{[:,π]}‖₂. Then sens_{D¹_Π}(C) ≤ λ√k." Here ‖·‖₂ is the spectral norm. — [arXiv 2211.06530](https://arxiv.org/pdf/2211.06530v2)
- **Theorem H.1 (scalar to vector).** Let C ∈ R^{n×k} with ‖Cu‖₂ ≤ 1 ∀u ∈ {−1,1}^k, and let G ∈ R^{k×d} have rows of norm ≤ 1. If any of the following holds, then ‖CG‖_F ≤ 1:
  1. k = 1 or k = 2;
  2. all entries of CᵀC are non-negative;
  3. the rows of G are co-linear;
  4. the rows of G are orthogonal.

  Without these conditions, the paper states a constant bound, rendered in the PDF text as "‖CG‖_F ≤ π2". This is probably π/2 or √(π/2); the exact constant could not be read reliably. With ℓ1 row bounds, ‖CG‖_F ≤ 1. The proof uses ‖CG‖_F² = tr(CᵀC GGᵀ). — [arXiv 2211.06530 App. H](https://arxiv.org/pdf/2211.06530v2)
- **Counterexample (App. H.2).** For k > 2 the scalar-to-vector conjecture fails. With n = k = 3, d = 2, C = (1/√24)[[2,1,1],[1,2,−1],[1,−1,2]] and G = (1/√5)[[2,1],[2,−1],[1,2]]: max_{u∈{±1}^3} ‖Cu‖₂ = 1 but ‖CG‖_F = √1.1 ≈ 1.049. The paper says: "One might hope to show sens_{D^d}(C) ≤ sens_{D^1}(C) … it does not hold in general". Footnote: "We conjecture it is 'almost' true; tightly bounding the necessary error term is an interesting open question." — [arXiv 2211.06530](https://arxiv.org/pdf/2211.06530v2)
- **Optimisation (Eq. 6 / Theorem 3.1).** Minimise tr(AᵀAX⁻¹) s.t. X ≻ 0 and max_{u∈D¹_Π} uᵀXu ≤ 1. Theorem 3.1 gives the closed-form Lagrangian minimiser X(v) = U^{-1/2}(U^{1/2}AᵀAU^{1/2})^{1/2}U^{-1/2}, with U = H_v H_vᵀ and H_v = [u₁,…,u_k] diag(v)^{1/2}. — [arXiv 2211.06530](https://arxiv.org/pdf/2211.06530v2)

**Paper 2: "(Amplified) Banded Matrix Factorization: A unified approach to private training."** Christopher A. Choquette-Choo, Arun Ganesh, Ryan McKenna, H. Brendan McMahan, Keith Rush, Abhradeep Thakurta, Zheng Xu. NeurIPS 2023 (PDF header: "37th Conference on Neural Information Processing Systems (NeurIPS 2023)"). arXiv:2306.08153 — [arXiv](https://arxiv.org/abs/2306.08153), [NeurIPS PDF](https://papers.nips.cc/paper_files/paper/2023/file/ecc28b4ce9b39f5f23c3efb03e25b7bf-Paper-Conference.pdf)

- **Definition 1 (b-min-sep-participation).** Π_b = {π ⊆ [n] | {i,j} ⊆ π, i ≠ j ⇒ |i − j| ≥ b}. |Π_b| = O(exp(n)), so brute force over π is impractical. Devices can enforce it locally: each device remembers its last step i and participates only when the current step is ≥ i + b. — [arXiv 2306.08153 §3](https://arxiv.org/pdf/2306.08153v2)
- **Eq. (5) / Prop. E.1 (general bound, independent of d).** sens_Π(C)² ≤ max_{π∈Π} Σ_{i,j∈π} |X_{[i,j]}|. Prop. E.1 gives the exact form: sens_Π(C)² = max_{π∈Π} sup_{u∈D} tr([P_π CᵀC P_π][uuᵀ]), with P_π the diagonal projection onto π. The paper flags as subtleties both the exponential size of Π_b and the tightness of Eq. (5) ("how much are we losing by effectively ignoring any cancellation in the matrix X?"). — [arXiv 2306.08153](https://arxiv.org/pdf/2306.08153v2)
- **Banded matrices.** "X is b̂-banded if for all i,j ∈ [n], |i − j| ≥ b̂ implies X_[i,j] = 0." Banded matrices make Eq. (5) "both exactly computable and tight (independent of dimension d)". — [arXiv 2306.08153](https://arxiv.org/pdf/2306.08153v2)
- **Theorem 2.** "Let C ∈ R^{n×n} be a lower-triangular matrix, and Π_b the b-min-sep-participation schema. Further, suppose k′ upper-bounds the actual maximum number of participations … (at worst … k′ ≤ ⌈n/b⌉). Then: (1) If κ is an upper-bound on the column norms of C … and C is b-banded, then the sensitivity is bounded by κ√k′. (2) If C is b-banded, Alg. 5 invoked with Gram matrix X = CᵀC … exactly computes sens(C) under schema Π_b in polynomial time for any dimension d." Alg. 5 returns √(VecSens(b, diag(X), k)). — [arXiv 2306.08153](https://arxiv.org/pdf/2306.08153v2)
- **Theorem 3.** "For an arbitrary (non-banded) C … Alg. 4 … upper-bounds sens(C) under schema Π_b in polynomial time for any dimension d." Alg. 4 runs the dynamic program VecSens twice on |X|: first v_i = VecSens(b, |X[i,:]|, k), then VecSens(b, v, k). VecSens is the DP F[i,m] = max(v_i + F[i+b, m−1], F[i+1, m]). — [arXiv 2306.08153 App. E](https://arxiv.org/pdf/2306.08153v2)
- **Theorem 4 (amplification for BandMF).** "Suppose C is b-banded and lower triangular, and the examples participating in each step are chosen according to Alg. 2. Then BAND MF satisfies any standard DP guarantee satisfied by performing k sensitivity-κ queries on a dataset of size m̌ using the Gaussian mechanism, where each query is run on a random subset of examples of size B. κ is the maximum column norm of C." Alg. 2 partitions the data into b subsets D_j; step i samples B examples from D_{i mod b}. The proof reduces adaptive queries to non-adaptive ones via the band structure, which partitions the rows of C into disjoint blocks R_j, R_{b+j}, …. — [arXiv 2306.08153](https://arxiv.org/pdf/2306.08153v2)
- **Theorem 5 (general version).** Same as Theorem 4 for any sampling choice S, including shuffling, with κ = max_i ‖Ce_i‖₂ = max_i √X_ii. Practical guidance: for small ε, b̂ = 1 (DP-SGD) becomes optimal. — [arXiv 2306.08153 App. F](https://arxiv.org/pdf/2306.08153v2)

**Paper 3: "Banded Square Root Matrix Factorization for Differentially Private Model Training."** Nikita Kalinin, Christoph Lampert. NeurIPS 2024. arXiv:2405.13763 — [arXiv HTML v3](https://arxiv.org/html/2405.13763v3), [NeurIPS poster](https://neurips.cc/virtual/2024/poster/95662)

- **Π_{k,b}:** index sets with at most k elements whose distinct elements are ≥ b apart. **Bound (2):** sens_{k,b}(C) ≤ max_{π∈Π_{k,b}} √(Σ_{i,j∈π} |(CᵀC)_{ij}|), which "holds even with equality if all entries of CᵀC are non-negative". — [arXiv 2405.13763](https://arxiv.org/html/2405.13763v3)
- **Theorem 2.** Let M be a lower-triangular Toeplitz matrix with decreasing non-negative entries m₀ ≥ m₁ ≥ … ≥ m_{n−1} ≥ 0. Then under b-min-separation, sens_{k,b}(M) = ‖Σ_{j=0}^{k−1} M_{[:,1+jb]}‖₂ = √(Σ_{i=0}^{n−1} (Σ_{j=0}^{min(k−1,⌊i/b⌋)} m_{i−jb})²). Lower bound used in Thm 8: sens_{k,b}(C) ≥ (√k/n)‖C‖_F. — [arXiv 2405.13763](https://arxiv.org/html/2405.13763v3); same formula restated as Theorem 1 in [arXiv 2612.25604](https://arxiv.org/html/2612.25604)
- **Stated limitations.** The asymptotic optimality of BSR without weight decay is unresolved (upper and lower bounds do not match). Variable learning rates make the workload non-Toeplitz, and analytic guarantees are left open. — [arXiv 2405.13763](https://arxiv.org/html/2405.13763v3)

**Paper 4: BLT for multiple participations.** "A Hassle-free Algorithm for Private Learning in Practice: Don't Use Tree Aggregation, Use BLTs." H. Brendan McMahan, Zheng Xu, Yanxiang Zhang. EMNLP 2024 Industry Track. arXiv:2408.08868 — [arXiv](https://arxiv.org/abs/2408.08868), [ACL Anthology PDF](https://aclanthology.org/2024.emnlp-industry.64.pdf)

- **Note on the title.** The brief calls this paper "A Hassle-free Algorithm for Strong Differential Privacy in Federated Learning Systems". The arXiv v3 PDF title is the one above. The ACL Anthology version may carry the brief's title; I did not confirm this.
- **Adjacency (§3.1).** (x, x̃) ∈ N_Π iff ∃π∈Π with x_t = x̃_t for t∉π and ‖x_t − x̃_t‖₂ ≤ ζ for t∈π. In FL with user-level DP, x_t = Σ_i Δ_t^i sums per-user model deltas, and adjacency is "zeroing out" all of one user's contributions (Kairouz et al., Defn 1.1). — [arXiv 2408.08868](https://arxiv.org/pdf/2408.08868v3)
- **Schema.** Π_{b,k} = {π ⊆ [n] : |π| < k, {i,j} ⊆ π, i≠j ⇒ |i−j| ≥ b}. "|π| < k" is as printed and is presumably meant as ≤ k. — [arXiv 2408.08868](https://arxiv.org/pdf/2408.08868v3)
- **Eq. (6).** "In this work, we only consider C ≥ 0 (elementwise) … The non-negativity also implies CᵀC ≥ 0, and hence following Corollary 2.1 of Choquette-Choo et al. … sens_{N_Π}(C) = ζ max_{π∈Π} ‖C u(π)‖₂ when C ≥ 0", with u(π) ∈ {0,1}^n the indicator of π. — [arXiv 2408.08868](https://arxiv.org/pdf/2408.08868v3)
- **Theorem 3.1.** For Toeplitz C = LtToep(c) with c non-increasing and non-negative, sens_{Π_b}(C) can be computed in O(kn) as ‖C u(π*)‖₂ with π* = (0, b, 2b, …, (k−1)b).
- **Remark 3.2.** For any C, sens_Π(C) ≥ ‖C u(π*)‖₂ (a lower bound only). The authors found it tight for binary-tree matrices; "proving this is an interesting open problem." — [arXiv 2408.08868](https://arxiv.org/pdf/2408.08868v3)

**Paper 5: "Continual Counting on Unbounded Streams with User-Level Differential Privacy."** Joel Daniel Andersson, Pavel Arkhipov, Ben Jacobsen, Nikita Kalinin, Lena Wurzinger. arXiv:2612.25604, submitted 15 Dec 2026, preprint (no venue) — [arXiv](https://arxiv.org/abs/2612.25604)

- **Setting.** User-level DP with b-min-separated participation (≤ k participations, consecutive ones ≥ b apart). Neighbouring streams differ only in one user's contributions. sens_{k,b}(R) = sup ‖Rx − Rx′‖₂.
- **Results.** For Toeplitz R: sens_{k,b}(R) ≤ k‖R_{:,1}‖₂. The paper restates "computing sensitivity under multiple participation is NP-hard for general strategy matrices … even for scalar contributions". Theorem 10 is a lower bound: RMSE_n ≥ k(ln n/π − O(ln(2kb))) for n ≥ 4kb. — [arXiv 2612.25604 HTML](https://arxiv.org/html/2612.25604)

### Inferences
- **Weighted generalization for the Lean framework.** This is my derivation, not found stated in any paper. Group u has a fixed (public) per-step weight W_u(t) ≥ 0, so the difference Δ ∈ R^{n×d} satisfies ‖Δ_t‖₂ ≤ W_u(t)·ζ. Then:
  - ‖CΔ‖_F² = tr(X ΔΔᵀ) = Σ_{s,t} X_st ⟨Δ_s, Δ_t⟩ ≤ ζ² Σ_{s,t} |X_st| W_u(s) W_u(t). This is Cauchy–Schwarz, exactly the weighted analogue of BandMF Eq. (5) / Prop. E.1.
  - If X = CᵀC ≥ 0 entrywise, equality holds. It is attained by Δ_t = ζ W_u(t) e for one fixed unit vector e, so sens_u = ζ √(W_uᵀ X W_u) = ζ ‖C W_u‖₂.
  - The per-group Gaussian-DP parameter of B(Cx + σζZ) is then μ_u = √(Σ_{s,t} W_u(s) W_u(t) (CᵀC)_{st}) / σ.
  - C = I recovers the framework's independent-noise result √(Σ_t W_u(t)²)/σ.
  - The ICML 2023 result (Cor. 2.1 + Eq. 3) is the special case W_u = indicator of π, with the maximum over unknown π.
- **Why no maximum over π.** When the group's participation is fixed and known (fixed-hypergraph adjacency, see Q4), no maximum over π is needed. The maximum appears only because the schema allows any pattern in Π. Equivalently, the papers' sens_Π = max over admissible weight vectors W ∈ {u(π)}.
- **Without X ≥ 0.** The exact value sup_{‖Δ_t‖ ≤ W_t} ‖CΔ‖_F is a weighted ℓ∞→ℓ2-type norm. Setting W ≡ 1 recovers the NP-hard every-step scalar case. Scalar-to-vector can fail (App. H.2 counterexample), and only the bound Σ|X_st| W_s W_t (and a Grothendieck-type constant from Thm H.1) is safe.
  - Lean consequence: state the exact theorem under the hypothesis ∀ s t, 0 ≤ (CᵀC) s t, and a general upper-bound theorem using |X|.
- **Many groupings at once.** For several simultaneous groupings g (patient, annotator, hospital), the same single mechanism gives per-grouping μ_g = max_{u∈g} ‖C W_u‖₂ / σ under X ≥ 0. Each μ_g needs only its own weight vectors. This mirrors the independent-noise multi-grouping result exactly.

### Gaps
- No paper found states the weighted (non-indicator) sensitivity √(W_uᵀ X W_u), or a sensitivity theorem for arbitrary overlapping groups with heterogeneous multiplicities. The derivation above is an inference.
- The exact constant in Thm H.1 ("π2" in the extracted text) could not be confirmed. It is likely π/2 (squared form) or √(π/2); check in the PMLR PDF.
- The NP-hardness is stated in the text with a citation to Tropp (2004), not as a numbered theorem.

---

## Q2. Adaptivity: when does the non-adaptive Gaussian analysis extend to adaptive streams?

### Takeaway
Denisov et al. (NeurIPS 2022), Theorem 2.1: for any factorization A = BC of a lower-triangular full-rank A, with Gaussian noise, any non-adaptive (ε,δ)/zCDP/μ-GDP guarantee transfers with the same parameters to adaptively chosen rows. The hypothesis is the sensitivity bound over all neighbouring streams. ICML 2023 Theorem 2.2 extends this verbatim to multiple participations. The transfer fails for some non-Gaussian additive mechanisms. It is also not automatic under amplification: MMCC needs lower-triangular C, and for balls-in-bins the single-column reduction fails adaptively.

### Cited Findings

**Paper: "Improved Differential Privacy for SGD via Optimal Private Linear Operators on Adaptive Streams."** Sergey Denisov, H. Brendan McMahan, Keith Rush. NeurIPS 2022 (PDF: "36th Conference on Neural Information Processing Systems (NeurIPS 2022)"). arXiv:2202.08312 — [arXiv](https://arxiv.org/abs/2202.08312)

- **Adaptive game.** The adversary adaptively defines G and H round by round. They must remain completable to neighbouring datasets. A hidden bit selects which stream is fed. The requirement is that the views be (ε,δ)-indistinguishable; CDP, Rényi DP, or Gaussian DP may be substituted. — [arXiv 2202.08312 §2](https://arxiv.org/pdf/2202.08312)
- **Proposition 2.1.** "Every mechanism that is (ε, 0) nonadaptively DP in the continual release model satisfies the adaptive version of the definition, with the same parameters." There exist additive-noise mechanisms that are non-adaptively (ε,δ)-DP but not adaptively private (App. D.1, Props D.1–D.2). — [arXiv 2202.08312](https://arxiv.org/pdf/2202.08312)
- **Theorem 2.1.** "Let A ∈ R^{n×n} be a lower-triangular full-rank query matrix, and let A = BC be any factorization with the following property: for any two neighboring streams of vectors G, H ∈ R^{n×d}, we have ‖C(G − H)‖_F ≤ κ. Let Z ~ N(0, κ²σ²)^{n×d} with σ large enough so that M(G) = AG + BZ = B(CG + Z) satisfies (ε, δ)-DP (or ρ-zCDP or µ-Gaussian DP) in the nonadaptive continual release model. Then, M satisfies the same DP guarantee (with the same parameters) even when the rows of the input are chosen adaptively." Proof idea: rotational invariance of the spherical Gaussian, giving an orbit BUU*C of equivalent mechanisms. — [arXiv 2202.08312](https://arxiv.org/pdf/2202.08312)
- **Proposition 2.2.** Any factorization of a lower-triangular A has a distributionally equivalent factorization with B̂, Ĉ lower triangular, obtained via an LQ decomposition. It is unique under a non-negative-diagonal normalisation. — [arXiv 2202.08312](https://arxiv.org/pdf/2202.08312)
- **Theorem 3.1 (single participation, adapted from Li et al.).** With γ = max_i ‖C_{[:,i]}‖₂ and rows of G of norm ≤ ζ, outputting B(CG + Z) with Z ~ N(0, γ²ζ²(2 log(1/δ) + ε)/ε²)^{n×d} is (ε,δ)-DP. The loss is L(B,C) = γ²(C)‖B‖_F². — [arXiv 2202.08312](https://arxiv.org/pdf/2202.08312)
- **ICML 2023, Theorem 2.2.** Identical statement for multiple participations: "The proof is identical to (Denisov et al., 2022), except we replace the sensitivity bound with that for multiple participations obtained via Cor. 2.1." — [arXiv 2211.06530](https://arxiv.org/pdf/2211.06530v2)
- **ICLR 2024 (MMCC).** "Under adaptivity, we will only consider encoder … and decoder matrices … that are lower triangular". Stated limitation: "we are not able to prove adaptivity for non-lower triangular C, which captures important matrix mechanisms like the 'fully efficient' binary tree mechanism … It is an important future direction to fully understand what combinations of privacy amplification and correlated noise allow the same privacy for non-adaptive and adaptive inputs." — [arXiv 2310.15526 §1.2, §7](https://arxiv.org/pdf/2310.15526)
- **ICLR 2025 (near-exact amplification).** The single-column reduction valid without amplification does not hold for balls-in-bins under adaptivity. App. A gives a counterexample with C = [[1,0],[−1,1]]. — [arXiv 2410.06266](https://arxiv.org/html/2410.06266v2)
- **2025 monograph.** Theorem 1.3.1 ("Adaptive vs. Non-Adaptive Gaussian mechanism", credited to Denisov et al.) and Theorem 1.3.6: DP-SGD with correlated noise is 1/σ-GDP under replace-one adjacency in the streaming setting. Lemma 1.3.2: replace-one sensitivity = 2‖C‖_col. Lemma 1.7.2: zero-out sensitivity = ‖C‖_col. — [arXiv 2506.08201 HTML](https://arxiv.org/html/2506.08201v1)

### Inferences
- **Lean hypotheses for the adaptive multi-grouping statement:**
  - Gaussian noise;
  - an encoder sensitivity bound ‖C(G−H)‖_F ≤ κ_u that holds for every pair of neighbouring streams under the grouping's adjacency, including adaptively generated ones; this holds automatically if the bound depends only on per-step norm bounds W_u(t) fixed in advance;
  - lower-triangular A (or C) so the mechanism is "online";
  - a participation pattern and weights that are data-independent (not chosen adaptively).

  Denisov's theorem is stated per adjacency relation, so it applies to each grouping's adjacency separately.
- **Data-dependent patterns.** If W_u(t) itself could depend on earlier outputs (e.g. adaptive client selection), the existing theorems do not cover it. The FL papers bound it by worst-case schemas (b-min-sep) instead.

### Gaps
- No paper found proves adaptivity for per-group heterogeneous weights explicitly. It follows from Denisov Thm 2.1 as long as the per-adjacency bound holds; this is my inference.

---

## Q3. Amplification for correlated noise; BLT mechanisms; dominating pairs

### Takeaway
- BandMF (NeurIPS 2023) gets DP-SGD-style amplification for b-banded lower-triangular C via partitioned sampling.
- MMCC (ICLR 2024) handles generic (non-negative, lower-triangular for adaptivity) C under Poisson sampling via conditional composition of mixture-of-Gaussians mechanisms. It is tight as ε → 0.
- ICLR 2025 gives an exact dominating pair, P = (1/b) Σ_i N(m_i, σ²I) vs Q = N(0, σ²I), for balls-in-bins batching with non-negative lower-triangular C, plus Monte Carlo accounting.
- 2026 follow-ups give sampling-free accountants for random allocation.
- "Correlated noise provably beats independent noise" (ICLR 2024) is a utility paper, not an amplification paper.

### Cited Findings

**Paper: "Privacy Amplification for Matrix Mechanisms."** Christopher A. Choquette-Choo, Arun Ganesh, Thomas Steinke, Abhradeep Thakurta. ICLR 2024 (Spotlight). arXiv:2310.15526 — [arXiv](https://arxiv.org/abs/2310.15526), [ICLR proceedings](https://proceedings.iclr.cc/paper_files/paper/2024/hash/a6ec568ede6584b20dccfb6c2e4f2b58-Abstract-Conference.html), [poster](https://iclr.cc/virtual/2024/poster/17452)

- **Setup.** x_i(D) = Σ_{d∈S_i} g_i(d) with ‖g_i(d)‖₂ ≤ 1. "We assume C is non-negative for simplicity." Sampling is either uniform (each x_i selects each record w.p. p) or shuffling. — [arXiv 2310.15526](https://arxiv.org/pdf/2310.15526)
- **Theorem 3.1 (conditional composition).** Take an adaptive sequence M₁,…,M_n and "bad events" E_i with Pr_{x∼M(D)}[∃i: (x₁..x_i) ∈ E_i] ≤ δ. Suppose that on good prefixes the PLD of M_{i+1}(·, D) vs M_{i+1}(·, D′) is dominated by (P_{i+1}, Q_{i+1}). Then H_ε(M(D), M(D′)) ≤ H_ε(P₁×…×P_n, Q₁×…×Q_n) + δ. — [arXiv 2310.15526](https://arxiv.org/pdf/2310.15526)
- **Def. 4.1 (MoG mechanism).** Probabilities {p_i} and sensitivities {c_i}; the output is a mixture of N(c_i, σ²) vs N(0, σ²). PMoG is the product version.
- **Lemma 4.3 (monotonicity).** For non-negative c_i ≤ c′_i entrywise, the PLD of the c′ mechanism dominates.
- **Lemma 4.5 / Cor. 4.7 (vector-to-scalar).** The PLD of the vector MoG M_VMoG({p_i},{c_i}) is dominated by the PLD of M_MoG({p_i},{‖c_i‖₂}). — [arXiv 2310.15526](https://arxiv.org/pdf/2310.15526)
- **Theorem 4.8.** "Let ε be the output of MMCC(C, p, σ, δ₁, δ₂). The matrix mechanism with matrix C, uniform sampling probability p, and noise level σ satisfies (ε, δ₁ + δ₂)-DP."
- **Theorem A.1.** Generalized-MMCC handles b-min-sep sampling; the guarantee is stated "(for examples in D₁)". For Toeplitz C, the examples in D₁ are the worst case. — [arXiv 2310.15526](https://arxiv.org/pdf/2310.15526)
- **Stated limitations.**
  - No adaptivity for non-lower-triangular C.
  - The tail bounds on the conditional probabilities p̃_{i,j} are loose for finite σ.
  - Runtime: "running MMCC for n ≈ 2000 still took several hours".

  — [arXiv 2310.15526 §7](https://arxiv.org/pdf/2310.15526)

**Paper: "Near Exact Privacy Amplification for Matrix Mechanisms."** Christopher A. Choquette-Choo, Arun Ganesh, Saminul Haque, Thomas Steinke, Abhradeep Thakurta. ICLR 2025. arXiv:2410.06266 — [arXiv HTML v2](https://arxiv.org/html/2410.06266v2), [ICLR proceedings](https://proceedings.iclr.cc/paper_files/paper/2025/hash/f4e5cd2079f5a6cf5176818add841531-Abstract-Conference.html). A search snippet noted that the ICLR PDF and the poster page list different numbers of authors; I did not resolve this.

- **Def. 3.1 (balls-in-bins).** b batches per epoch, E epochs, n = bE. Each example goes independently and uniformly into one of B₁..B_b. Iteration i uses B_{i mod b}.
- **Lemma 3.2 (dominating pair).** For lower-triangular non-negative C: P = (1/b) Σ_{i=1}^b N(m_i, σ²I), with m_i = Σ_{j=0}^{E−1} |C|_{1:n, bj+i}, and Q = N(0, σ²I). This is a dominating pair for add; (Q, P) for remove.
- **Accounting.** Monte Carlo estimate of H_ε via δ̂ = (1/m) Σ (1 − e^{ε−Y_j})₊, with Estimate-Verify-Release (Thm 2.1) and the tail bound Thm 2.2: Pr[δ̂ < δ] ≤ exp(−s(τ−1)²δ/(8τ/3 − 2/3)).
- **Stated limitations.** Poisson sampling gives 2ⁿ mixture modes. Using |C| may be loose. Sample complexity scales as 1/δ. — [arXiv 2410.06266](https://arxiv.org/html/2410.06266v2)

**Paper: "Sampling-Free Privacy Accounting for Matrix Mechanisms under Random Allocation."** Jan Schuchardt, Nikita Kalinin. arXiv:2601.21636 (v4 dated 06 Nov 2026), preprint with no venue listed — [arXiv HTML](https://arxiv.org/html/2601.21636)

- **Def. 2.7 (random allocation).** A record contributes to iterations (i, b+i, …, (k−1)b+i) with i ~ Unif{1..b}.
- **Lemma 2.8.** For non-negative lower-triangular C and Δ = 1: P = uniform mixture of N(m_i, σ²I) with m_i = Σ_j |C|_{:, i+jb}, and Q = N(0, σ²I). This dominates under remove (swapped under add). A footnote says the earlier source swapped the directions.
- **Further results.** Lemma 4.3: the Rényi accountant is exact for p-banded C. Thm 5.5/5.6: analytic conditional-composition bounds.
- **Stated limitations.** Cost is exponential in bandwidth ("provably unavoidable"), and the RDP→hockey-stick conversion is lossy. — [arXiv 2601.21636](https://arxiv.org/html/2601.21636)

**Paper: "Correlated Noise Provably Beats Independent Noise for Differentially Private Learning."** Christopher A. Choquette-Choo, Krishnamurthy Dvijotham, Krishna Pillutla, Arun Ganesh, Thomas Steinke, Abhradeep Guha Thakurta. ICLR 2024. arXiv:2310.06771 — [arXiv](https://arxiv.org/abs/2310.06771), [ICLR poster](https://iclr.cc/virtual/2024/poster/17459)

- **Algorithm.** DP-FTRL: θ_{t+1} = θ_t − η(clip(∇f(θ_t; z_t), G) + ∇r(θ_t) + Σ_{τ≤t} B_{t,τ} w_τ), with w_t ~ N(0, σ_dp² G² I_d).
- **Theorem 1.1 (Denisov et al.; Bun & Steinke).** ρ-zCDP if σ_dp² = γ_T²(B)/(2ρ), with γ_T(B) = max_{t<T} ‖(B⁻¹)_{:,t}‖₂. This is single participation (batch size 1, one pass), under zero-out adjacency.
- **Theorem 2.1.** On mean estimation, DP-SGD has asymptotic suboptimality Θ(ηρ⁻¹ + ησ_sgd²), and DP-FTRL with ν-DP-FTRL correlations is strictly better.
- **Scope.** This is a utility paper and contains no amplification theorem. — [arXiv 2310.06771](https://arxiv.org/pdf/2310.06771)

**Paper: "Efficient and Near-Optimal Noise Generation for Streaming Differential Privacy" (introduces BLT).** Krishnamurthy Dvijotham, H. Brendan McMahan, Krishna Pillutla, Thomas Steinke, Abhradeep Thakurta. arXiv:2404.16706 (2024). The arXiv page lists no venue; the FOCS 2024 venue is **unverified**. It uses a rational approximation of the square root to get O(log)-space Toeplitz noise generation; the abstract covers single participation (per-increment privacy). — [arXiv](https://arxiv.org/abs/2404.16706)

**BLT-DP-FTRL.** Extends BLT to multiple participations via Theorem 3.1 above. Compared with BandMF, it is robust to misestimated n and min-sep b. Memory is d ≈ 4 buffers vs ⌈log₂ n⌉ ≈ 11 for TreeAgg. — [arXiv 2408.08868](https://arxiv.org/pdf/2408.08868v3)

### Inferences
- All amplification dominating pairs (MMCC, balls-in-bins, random allocation) assume C ≥ 0 and use per-example column sums of |C| over the example's possible participation slots. For a group u with weights W_u, the natural analogue would be means m_i = |C| W_u^{(i)} for each possible shift i.
  - No paper states this.
  - Group-level amplification is genuinely harder: a group's records are sampled independently, so the mixture is not a single-shift mixture. Ganesh et al. (ICML 2025) list "tight amplification guarantees for user-level DP-MF with example-level sampling" as open (Q4).
- For a Lean formalisation, the unamplified Gaussian (GDP) statement is the clean target. Amplification results are accounting algorithms (MMCC, Monte Carlo), not closed-form μ.

### Gaps
- The FOCS 2024 venue of 2404.16706 was not verified.
- I did not find the ACL Anthology title variant "…Strong Differential Privacy in Federated Learning Systems" by reading the Anthology page; only the arXiv title was verified.
- Other 2025–2026 amplification follow-ups (e.g. "cyclic Poisson" sampling and general BandMF amplification) were not exhaustively searched.

---

## Q4. User-level and group-level guarantees with correlated noise (including multiple units at once)

### Takeaway
User-level DP-FTRL in production FL (Gboard) and BLT-DP-FTRL treat the user as the unit, with b-min-sep participation. The sensitivity is the indicator-pattern formula.

The closest result to "arbitrary overlapping groups" is Ganesh et al., ICML 2025, "It's My Data Too". It defines fixed-hypergraph adjacency, where examples are attributed to several users. It uses contribution bounding (each user ≤ k examples, (k,b)-min-sep) so that DP-MF is a Gaussian mechanism with noise multiplier σ/√k.

No paper found states a per-group sensitivity √(W_uᵀ CᵀC W_u) with heterogeneous weights. No paper found gives simultaneous guarantees for several groupings (e.g. example-level and user-level) from one correlated-noise run.

### Cited Findings

**"It's My Data Too: Private ML for Datasets with Multi-User Training Examples."** Arun Ganesh, Ryan McKenna, H. Brendan McMahan, Adam Smith, Fan Wu. ICML 2025 (PMLR 267). arXiv:2503.03622 — [PMLR](https://proceedings.mlr.press/v267/ganesh25a.html), [arXiv HTML](https://arxiv.org/html/2503.03622)

- **Definition 2.1 (fixed-hypergraph adjacency).** Datasets have the same hypergraph, and "there is a user u such that x_i = x′_i for all indices i such that u ∉ e_i". Only the examples attributed to u may change.
- **Contribution bounding.** Select S so each user has ≤ k examples. Maximising |S| is NP-hard (reduction from independent set). It stays hard for k = 1, hard to approximate within a constant factor, and hard even with ≤ 3 users per example. The NP-hardness is stated in the text, not as a numbered theorem.
- **DP-MF.** Under (k,b)-min-sep, "DP-MF is a Gaussian mechanism" with noise multiplier σ/√k. For fixed-graph DP "it suffices if the sets of examples" of each user satisfy (k,b)-min-sep: they may not appear more than once in any b consecutive batches, and at most k times in total.
- **DP-SGD.** The group-level bounds of Charles et al. apply after bounding the max degree by k.
- **Stated open problems.** Tight amplification for user-level DP-MF with example-level sampling; node-DP vs fixed-graph DP; the optimality of the greedy algorithm for DP-MF. — [arXiv 2503.03622](https://arxiv.org/html/2503.03622)

**"Federated Learning of Gboard Language Models with Differential Privacy."** Zheng Xu, Yanxiang Zhang, Galen Andrew, Christopher A. Choquette-Choo, Peter Kairouz, H. Brendan McMahan, Jesse Rosenstock, Yuanbo Zhang. ACL 2023 Industry Track. arXiv:2305.18465.

- Uses DP-FTRL to get formal DP without uniform client sampling, with "a new client participation criterion".
- Reports ρ-zCDP between 0.2 and 2. — [arXiv](https://arxiv.org/abs/2305.18465)

**"Fine-Tuning Large Language Models with User-Level Differential Privacy."** Zachary Charles, Arun Ganesh, Ryan McKenna, H. Brendan McMahan, Nicole Mitchell, Krishna Pillutla, Keith Rush. arXiv:2407.07737 (July 2024); the arXiv page lists no venue.

- DP-SGD only, with example-level sampling (ELS) vs user-level sampling (ULS).
- New user-level accountant "provably tight" for ELS.
- No DP-FTRL / correlated noise in the abstract. — [arXiv](https://arxiv.org/abs/2407.07737)

**"Matrix Factorization for Practical Continual Mean Estimation Under User-Level Differential Privacy."** Nikita P. Kalinin, Ali Najar, Valentin Roth, Christoph H. Lampert. arXiv:2601.22320 (Jan 2026; v2 May 2026), preprint.

- User-level DP "protects each user's entire dataset even when they contribute multiple data points".
- Uses a mean-estimation-specific factorization. — [arXiv](https://arxiv.org/abs/2601.22320)

**2025 monograph, §1.6 "The Privacy Unit: Example-level vs. User-level DP".**

- User-level gradient: g_t = clip_ζ(∇ℓ(θ_t, D_{u_t})).
- No formal user-level theorem appears in the part I could read.
- A search summary (not verified in the text) says the monograph presents the mechanisms as largely agnostic to the privacy unit. — [arXiv 2506.08201 HTML](https://arxiv.org/html/2506.08201v1)

**User-level FL adjacency (BLT-DP-FTRL).** Zero out all of one user's per-round deltas, with sensitivity ζ max_π ‖Cu(π)‖₂ for C ≥ 0. — [arXiv 2408.08868](https://arxiv.org/pdf/2408.08868v3)

**Background, not re-verified in this session (unverified).**
- Kairouz et al., "Practical and Private (Deep) Learning without Sampling or Shuffling", ICML 2021: introduced DP-FTRL with tree aggregation and multi-participation via a dynamic program.
- It is cited (in the multi-epoch paper's bibliography, "ICML, 2021") and referenced by BLT-DP-FTRL as "Kairouz et al. [25]". The bibliographic entry was seen only in the references.

### Inferences
- **Mapping to multi-grouping.** In the framework's language:
  - each grouping g induces an adjacency relation of the fixed-hypergraph type (Ganesh et al. Def. 2.1);
  - each unit u ∈ g has a per-step contribution profile W_u(t) = ζ · (number of u's records in batch t), or a weighted version;
  - with X = CᵀC ≥ 0, the exact per-unit sensitivity is ζ√(W_uᵀXW_u) (Q1 inference);
  - the per-grouping GDP parameter is μ_g = max_{u∈g} √(W_uᵀXW_u)/σ.

  The ICML 2025 DP-MF rule (noise σ/√k under (k,b)-min-sep) is the special case of b-banded C, W_u ∈ {0,1}^n with ≤ k ones separated by ≥ b, giving sens = √k · max-col-norm (BandMF Thm 2).
- **Multiplicities > 1 per step.** If several records of a unit fall in the same batch, then W_u(t) > 1. The indicator formula then under-estimates the sensitivity, and the weighted form is needed. No paper found treats this for correlated noise. Ganesh et al. avoid it via contribution bounding (≤ 1 per b consecutive batches).
- **Breakthrough angle.** This is a candidate: a theorem "one correlated-noise mechanism gives μ_g = max_u ‖C W_u‖₂/σ for every grouping g simultaneously, under CᵀC ≥ 0, adaptively". It is a direct, apparently unstated, generalization of ICML 2023 Cor. 2.1, NeurIPS 2023 Prop. E.1, and Denisov Thm 2.1. The general (non-non-negative) case can be stated with |X| as an upper bound. Exact computation in general is NP-hard (it generalises the scalar every-step case).

### Gaps
- No source found states the per-group sensitivity for arbitrary overlapping groups with weights, or a simultaneous multi-unit guarantee for correlated noise. The closest results are listed above.
- The venue of Charles et al. 2407.07737 was not verified (the arXiv page lists none).

---

## Q5. Survey/tutorial sources and the key theorems they contain

### Takeaway
The 2025 monograph "Correlated Noise Mechanisms for Differentially Private Learning" collects the theory. Only its chapters 1–2 were readable in the arXiv HTML (v1 is the only version), so its multi-participation and amplification chapters are not summarised here.

### Cited Findings
- **Bibliographic data.** "Correlated Noise Mechanisms for Differentially Private Learning". Krishna Pillutla, Jalaj Upadhyay, Christopher A. Choquette-Choo, Krishnamurthy Dvijotham, Arun Ganesh, Monika Henzinger, Jonathan Katz, Ryan McKenna, H. Brendan McMahan, Keith Rush, Thomas Steinke, Abhradeep Thakurta. arXiv:2506.08201, 9 June 2025, 212 pages, monograph with no venue listed. The abstract says it surveys "promising theoretical and applied open problems". — [arXiv](https://arxiv.org/abs/2506.08201)
- **Chapter 1.** §1.1 Gaussian DP; §1.3.1 Privacy guarantees; §1.6 privacy unit; §1.7 adjacency notions; §1.8 zCDP.
- **Chapter 2.** Dense, Toeplitz, Banded Toeplitz, BLT, Tree aggregation. — [arXiv HTML](https://arxiv.org/html/2506.08201v1)
- **Key statements read.**
  - Theorem 1.3.1: adaptive vs non-adaptive Gaussian mechanism.
  - Lemma 1.3.2: replace-one sensitivity = 2‖C‖_col.
  - Theorem 1.3.6: correlated-noise DP-SGD is 1/σ-GDP under replace-one in the streaming setting.
  - Lemma 1.7.2: zero-out sensitivity = ‖C‖_col.
  - Theorem 1.7.4: 1/σ-GDP under zero-out with ν = σ‖C‖_col.
  - Def. 1.7.5: add-or-remove adjacency.
  - Lemma 1.8.3: μ-GDP ⇒ μ²/2-zCDP.
  - Theorem 2.1.2: max loss = 2√m σ‖B‖_row‖C‖_col.
  - Def. 2.1.4: normalised max loss ‖B‖_row‖C‖_col.

  — [arXiv 2506.08201 HTML](https://arxiv.org/html/2506.08201v1)
- **Tables 1–2 notation.** b = "Minimum separation between the participations of an example/user"; k = "(Maximum) number of times an example/user participates in training". — [arXiv HTML](https://arxiv.org/html/2506.08201v1)
- **Search-snippet claim (not verified in the text).** The multi-participation section expresses the squared sensitivity via Σ_{t,τ} ⟨g_t, g_τ⟩(CᵀC)_{t,τ}, notes dimension dependence, and observes that C = I gives squared sensitivity = number of participations. — [search result pointing to arXiv 2506.08201 PDF](https://arxiv.org/pdf/2506.08201)
- **Gradient Descent with Linearly Correlated Noise.** Koloskova, McKenna et al., NeurIPS 2023. This is an optimisation-theory companion that appeared in the search but was not read. — [NeurIPS PDF](https://proceedings.neurips.cc/paper_files/paper/2023/file/70255afc962aca0930327c090eb7d8c5-Paper-Conference.pdf)

### Inferences
- The monograph's GDP formulation (μ = 1/σ after normalising ν = σ‖C‖_col) matches the Lean framework's GDP-per-grouping style. Replacing ‖C‖_col with the multi-participation (or weighted-group) sensitivity is the only change needed.

### Gaps
- The monograph chapters on multiple participations, amplification, and the open-problem list could not be read: the HTML text stops after chapter 2, and the PDF is above the fetch size limit. Theorem numbers for those chapters are therefore missing. Get the PDF manually.
- Gboard (ACL 2023), Charles et al., and Kalinin et al. 2026 were verified at abstract level only. Their theorem statements were not extracted.

---

## Summary of open problems / limitations stated by the authors (verbatim or close)
- **ICML 2023.** Whether sens_{D^d} ≤ sens_{D^1} holds "almost": "tightly bounding the necessary error term is an interesting open question". In general, computing the sensitivity is NP-hard. — [arXiv 2211.06530](https://arxiv.org/pdf/2211.06530v2)
- **NeurIPS 2023.** Tightness of the |X| bound for non-banded C ("how much are we losing by effectively ignoring any cancellation"). — [arXiv 2306.08153](https://arxiv.org/pdf/2306.08153v2)
- **ICLR 2024 MMCC.**
  - No adaptivity for non-lower-triangular C.
  - Loose tail bounds.
  - Runtime: hours at n ≈ 2000.

  — [arXiv 2310.15526](https://arxiv.org/pdf/2310.15526)
- **ICLR 2025.**
  - The Poisson-sampling mixture has 2ⁿ modes.
  - Using |C| may be loose.
  - Cost scales as 1/δ.
  - No adaptive balls-in-bins.

  — [arXiv 2410.06266](https://arxiv.org/html/2410.06266v2)
- **BLT-DP-FTRL.** Tightness of the π* lower bound for tree matrices is open. — [arXiv 2408.08868](https://arxiv.org/pdf/2408.08868v3)
- **NeurIPS 2024 BSR.** Variable learning rates (non-Toeplitz workloads); the optimality gap. — [arXiv 2405.13763](https://arxiv.org/html/2405.13763v3)
- **ICML 2025 multi-attribution.**
  - Tight amplification for user-level DP-MF with example-level sampling.
  - Node-DP vs fixed-graph DP.
  - Greedy optimality.

  — [arXiv 2503.03622](https://arxiv.org/html/2503.03622)
- **Random-allocation accounting (2026).** Exponential cost in bandwidth is unavoidable; the RDP conversion is lossy. — [arXiv 2601.21636](https://arxiv.org/html/2601.21636)
