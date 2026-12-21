# Prior-art check: ELS vs ULS noise-multiplier conjecture (Charles et al. 2024, "Conjecture 1")

Checked 2026-12-21. Web-only search. Exact quotes are in quotation marks. The quotes come from the arXiv HTML v1 (math is LaTeX alttext from that HTML).

## 0. Bibliographic facts

- arXiv 2407.07737 has **only v1** (10 Jul 2024). No v2 or v3 exist. https://arxiv.org/abs/2407.07737
- Authors (correcting our survey notes, which listed Mishchenko and Wang): Zachary Charles, Arun Ganesh, Ryan McKenna, H. Brendan McMahan, Nicole Mitchell, Krishna Pillutla, Keith Rush. https://arxiv.org/abs/2407.07737
- Workshop version: ICML 2024 Workshop on Theoretical Foundations of Foundation Models (TF2M), poster. https://icml.cc/virtual/2024/37865 (seen in search results only; I did not open the page.)
- Published version, **retitled**: "Learning with User-Level Differential Privacy Under Fixed Compute Budgets", IEEE SaTML 2025, DOI 10.1109/SaTML64287.2025.00055, same 7 authors. Sources: Crossref API (https://api.crossref.org/works?query.title=Learning+with+User-Level+Differential+Privacy+Under+Fixed+Compute+Budgets), Semantic Scholar (DBLP key conf/satml/CharlesGMMMPR25), and the Google Research blog of 2025-05-23, which links https://ieeexplore.ieee.org/abstract/document/10992505 (https://research.google/blog/fine-tuning-llms-with-user-level-differential-privacy/). The SaTML abstract (from Semantic Scholar) matches the arXiv abstract in substance.
- **UNVERIFIED: whether the SaTML 2025 version keeps, changes, proves or removes Conjecture 1.** IEEE Xplore returned HTTP 418. Semantic Scholar marks the paper "CLOSED" access. An OpenReview copy exists at https://openreview.net/pdf?id=Pb7TFHQtjw (search engines index it with the same title and the σ_ELS notation, and show the snippet "We conjecture that when"). It is behind a browser-challenge page, and I did not try to get around that. The blog post does not mention the conjecture: its ELS vs ULS comparison is empirical.

## 1. Exact statements (arXiv v1, Section 3, "Comparison under maximal group sizes")

Context sentence before the conjecture: "We conjecture that when $L_{\text{ELS}}=L_{\text{ULS}}$ , $\variance(\zeta_{\text{ELS}})\leq\variance(\zeta_{\text{ULS}})$ . This is worst-case for ULS, as it means that all gradients within a user point in the same direction. This conjecture is empirically supported by Figures 2 and 9, …"

**Conjecture 1 (verbatim):** "Let $G_{\text{ULS}}=G_{\text{ELS}}=K$ , and $p=q$ . For all $\varepsilon,\delta,T,p$ , and $K$ , $\sigma_{\text{ELS}}\leq K\sigma_{\text{ULS}}$ ."
- No ranges are stated. There is no "practical", "sufficiently small" or ε > 0 restriction. Theorems 1 and 2 are stated "For all $\varepsilon\geq 0$", so ε = 0 is in scope. The ranges of δ and K are not given. σ is implicitly in (0, ∞).

**Why the (ε,δ) version is hard (verbatim, this is all the paper says):** "While this conjecture is challenging to prove for $(\varepsilon,\delta)$ -DP, we show a weaker version of the conjecture holds for “one-sided” $\alpha$ -RDP where $\alpha$ is an integer." The paper gives no further reason.

**Rényi definition used:** "$R_{\alpha}(P,Q)=(\nicefrac{{1}}{{\alpha-1}})\log\mathbb{E}_{x\sim Q}\left[\left(\nicefrac{{P(x)}}{{Q(x)}}\right)^{\alpha}\right]$"

**Lemma 1 (verbatim):** "Let $P_{K}(\sigma)=\mathcal{N}(\bin(K,p),\sigma^{2})$ and $Q(\sigma)=\mathcal{N}(0,\sigma^{2})$ . For integers $\alpha>1$ , $K\geq 1$ : $R_{\alpha}\big(P_{K}(K\sigma),Q(K\sigma)\big)\leq R_{\alpha}\big(P_{1}(\sigma),Q(\sigma)\big).$"
- Only one direction is covered: the divergence of the mixture from N(0, ·). Only one step: there is no T. Only integer α.
- Follow-up text: "the RHS is approximately the Rényi-DP parameter of one iteration of ULS with noise multiplier $\sigma$ and the LHS is the Rényi-DP parameter of one iteration of ELS with noise multiplier $K\sigma$". The paper itself says "approximately".
- Intuition (verbatim): "Intuitively, $\bern(p)$ only takes on its extreme values while $\bin(K,p)/K$ is more well-concentrated around $p$ . Privacy is approximately a convex function of sensitivity, so the latter is better for privacy by Jensen’s inequality."
- Proof (Appendix C): expand the α-th moment as an α-fold sum over c_i ~ Binom(K,p), write each c_i as a sum of Bernoullis, then apply Jensen's inequality to exp of a uniform average over the index choice j_i. The step needs the α-th power expansion, so it needs integer α.

**Definitions of σ_ELS and σ_ULS (verbatim):** "$\sigma_{\text{ELS}}=\inf\{\sigma:H^{\sym}_{e^{\varepsilon}}\big(\mathcal{N}(0,\sigma^{2})^{\otimes T},\mathcal{N}(X,\sigma^{2})^{\otimes T}\big)\leq\delta\}\qquad\text{for}\qquad X=\bin(G_{\text{ELS}},p),$" and "$\sigma_{\text{ULS}}=\inf\{\sigma:H^{\sym}_{e^{\varepsilon}}\big(\mathcal{N}(0,\sigma^{2})^{\otimes T},\mathcal{N}(Y,\sigma^{2})^{\otimes T}\big)\leq\delta\}\qquad\text{for}\qquad Y=\bern(q).$"
- $\mathcal N(X,\sigma^2)$ with random X means the mixture E_X N(X, σ²). This follows from the proof of Theorem 3, where Q'_S has mean equal to the sum of the sampled clipped gradients, and from the dp_accounting code `MixtureOfGaussiansDpEvent(sigma, range(K+1), binom.pmf)`.
- H^sym: "symmetric hockey-stick divergence", the maximum over both directions. Adjacency: add/remove of a whole user ("When each user has a single example, this recovers the add-or-remove notion of example-level DP"). Accountant in practice: PLD (`dp_accounting.pld.PLDAccountant`, `calibrate_dp_mechanism`), Appendix A.1. https://arxiv.org/html/2407.07737v1

**Dominating pairs:**
- Theorem 1 (ELS, verbatim): "For all $\varepsilon\geq 0$ , Algorithm 1 satisfies $(\varepsilon,\delta(\varepsilon))$ user-level DP with $\delta(\varepsilon):=H^{\sym}_{e^{\varepsilon}}(\mathcal{N}(0,\sigma_{\text{ELS}}^{2})^{\otimes T},~\mathcal{N}(\bin(G_{\text{ELS}},p),\sigma_{\text{ELS}}^{2})^{\otimes T})$". It is followed by a tightness clause. In the arXiv HTML the "<" was eaten, so the source reads "For any $\delta^{\prime}1 does not satisfy …".
- Theorem 2 (ULS, verbatim): "For all $\varepsilon\geq 0$ , Algorithm 2 satisfies $(\varepsilon,\delta(\varepsilon))$ user-level DP with $\delta(\varepsilon):=H^{\sym}_{e^{\varepsilon}}(\mathcal{N}(0,\sigma_{\text{ULS}}^{2})^{\otimes T},~\mathcal{N}(\bern(q),\sigma_{\text{ULS}}^{2})^{\otimes T}).$" It is "follows directly from Theorem 1 by setting $G_{\text{ELS}}=1$" and is also tight.
- Theorem 3 (Appendix A) is the exact form of Theorem 1: $D'=D\sqcup A$, $|A|\le K$, bound $H^{\sym}_{e^\varepsilon}(\mathcal N(0,\sigma^2)^{\otimes T},\mathcal N(\bin(K,p),\sigma^2)^{\otimes T})$, tight. The remove direction comes "by Lemma 28 of [80]". It uses Lemma 4.5 of Ganesh 2401.10294 (stochastic dominance of the sensitivity norm) and quasi-convexity.
- Clip norm and noise scale: Algorithm 1 is $g^t=\frac1B(\sum_{z\in S^t}\clip(\nabla f,C)+\mathcal N(0,C^2\sigma_{\text{ELS}}^2I_d))$, a **sum** of per-example clipped gradients. Algorithm 2 is $g^t=\frac1M(\sum_{u\in U^t}\clip(g_u^t,C)+\mathcal N(0,C^2\sigma_{\text{ULS}}^2I_d))$, where $g_u^t$ is the **average** over at most G_ULS examples, clipped once per user. In units of C, the ELS sensitivity is the count of sampled user examples, Binom(K,p), and the ULS sensitivity is Bern(q). Section 3 sets C = L_ELS and C = L_ULS. Eq. (7): "$\variance(\zeta_{\text{ELS}}^{t})\leq\variance(\zeta_{\text{ULS}}^{t})\iff L_{\text{ELS}}\sigma_{\text{ELS}}\leq G_{\text{ULS}}L_{\text{ULS}}\sigma_{\text{ULS}}$". This is why the conjecture is stated with the factor K.

## 2. Does our modelling match?

Yes. Rescale the ELS pair at noise Kσ by 1/K. This is a bijection, so H^sym is unchanged (the paper's Observation 1). The ELS pair becomes P = N(0,σ²) against Q_E = E_J N(J/K, σ²), J ~ Binom(K,p). The ULS pair at σ is P against Q_U = (1−p)N(0,σ²) + pN(1,σ²). The same rescaling appears inside the paper's Lemma 1 (P_K(Kσ) against P_1(σ)). Points to watch:
- The paper uses **H^sym** (the maximum of the add and remove directions). Item (c) of our candidate covers only the add direction, so it does not yet give the conjecture's direction. The remove direction H(Q_E,P) ≤ H(Q_U,P) also has to hold, or the maximum has to be handled.
- ε = 0 is allowed by the paper's own theorems ("For all ε ≥ 0"). The conjecture puts no range on δ, so counterexamples with large δ (item b) also fall within the literal statement. A statement that holds only in a "practical" regime is the authors' evident intent (their Fig. 2 and 9 use δ = 1e-6, T = 1000, so that reading is our interpretation, not theirs).
- σ_ULS is defined as an infimum. In item (b), with δ ∈ [p, 1−(1−p)^K), the ULS value is at most TV ≤ p for every σ > 0, so σ_ULS = inf (0,∞) = 0, while σ_ELS > 0. This is a degenerate but literal violation.
- To go from "H_E(σ) > H_U(σ) at a fixed σ" to "σ_ELS > Kσ_ULS", we need H to be monotone (non-increasing) in σ and continuous. Both hold for these Gaussian-mixture pairs, because adding noise is post-processing. Our notes should state this step.
- Quick numerical sanity check (pure-Python quadrature, T = 1, symmetric H): (K,σ,p,ε) = (2,1,0.3,0) gives ELS 0.11667 > ULS 0.11488. Here ULS matches p(2Φ(1/(2σ))−1) = 0.1149. (2,0.3,0.5,0) gives 0.5027 > 0.4522. **(2,0.3,0.5,0.5) gives 0.4330 > 0.4291.** So the failure also occurs at ε > 0 with low noise, which agrees with (b). (2,1,0.3,0.5) gives 0.0185 < 0.0304, which is the conjectured direction. These are my own computations, not from a paper.

## 3. Search for resolution: what I searched and what I found

- Semantic Scholar citations of arXiv:2407.07737 (54 citing papers, with citation contexts) and of the SaTML version (corpus 278823056, 6 citing papers). No citation context mentions the conjecture, σ_ELS ≤ Kσ_ULS, or a comparison of the Binomial-mixture pair with the Bernoulli-mixture pair. Relevant citers that I read in full text (arXiv HTML grep for "conjectur", "Charles et al", "ELS", "ULS"):
  - Chua et al., "Mind the Privacy Unit!" arXiv 2406.14322v3 (COLM 2024). It switched to the tight accounting "following Charles et al. (2024)". It gives no theoretical ELS/ULS comparison and no conjecture. https://arxiv.org/html/2406.14322
  - "It's My Data Too" arXiv 2503.03622 (ICML 2025). It only cites Charles et al. for "tight group-level (ε,δ)-DP guarantees". https://arxiv.org/html/2503.03622
  - Schuchardt et al., "Privacy Amplification by Structured Subsampling…" arXiv 2502.02410. It discusses DP-SGD-ELS/ULS ("their privacy analysis only leverages the randomness induced by one of the sampling levels"). It does not address the conjecture. https://arxiv.org/html/2502.02410
  - "Privacy Amplification for BandMF via b-Min-Sep Subsampling" arXiv 2602.09338. It cites [CGM+25] for group privacy of Poisson DP-SGD. Its own Conjecture 6.2 is unrelated. https://arxiv.org/html/2602.09338
  - JAX-Privacy arXiv 2602.17861, the expert-level-privacy paper arXiv 2411.13598, arXiv 2409.17144, and the correlated-noise tutorial arXiv 2506.08201: none contains a conjecture-related statement.
- Ganesh, arXiv 2401.10294 (v1 17 Jan 2024, v2 13 Mar 2024, which "Added links to open-source implementation of PLD accounting for MoG mechanisms"). It predates the conjecture. Its only conjecture is about the last-iterate analysis. No ULS comparison. https://arxiv.org/abs/2401.10294
- Schuchardt, Stoian, Kosmala, Günnemann, arXiv 2403.04867 (v3, NeurIPS 2024). It does not cite Charles et al. and makes no ELS/ULS comparison. https://arxiv.org/html/2403.04867
- Liu, Selvi, Wiesemann, "Mind the Gap: Mixtures of Gaussians in Approximate DP", arXiv 2605.28078 (May 2026). It designs mixture *noise* mechanisms. Unrelated. https://arxiv.org/abs/2605.28078
- Web searches (standard and extended) with these queries: "example-level sampling" "user-level sampling" conjecture proof; σ_ELS / σ_ULS conjecture; group privacy + Binomial mixture of Gaussians + hockey-stick; convex order / trade-off dominance of MoG vs subsampled Gaussian; Binom(K,p)/K vs Bern(p) TV/hockey-stick counterexample; the retitled SaTML version. None returned a proof, a disproof, a crossing of trade-off curves, or statements (a), (b) or (c). A chatpaper.com summary (https://chatpaper.com/paper/38911) only restates the conjecture.
- Not searched or not reachable: Google Scholar "cited by" (I did not attempt it, because bot detection is likely). arXiv full-text search (arXiv has no full-text search, so I only checked metadata and HTML greps). The SaTML/IEEE and OpenReview full texts were blocked (see §0). Literature not indexed by Semantic Scholar is a residual risk.

## 4. Our candidate (a), (b), (c) against the literature

- (a) TV at K = 2, T = 1, where ELS is strictly worse: **not found in any source.**
- (b) As σ → 0, ELS H → 1−(1−p)^K and ULS ≤ p: **not found.** It is elementary, but I found no source that uses it against the conjecture.
- (c) For large ε (e^ε ≥ the ELS likelihood ratio at 1), the add direction δ_ELS ≤ δ_ULS by convexity of θ ↦ Φ((θ−t)/σ): **not found.** The closest relative is the paper's own Lemma 1, which is a Jensen/convexity argument for integer-order RDP, one direction, one step.
- No paper reports that the ELS and ULS trade-off curves cross.

VERDICT: OPEN. No proof, disproof or partial resolution found beyond the paper's own Lemma 1. I searched the Semantic Scholar citations of both versions (54 + 6) with their contexts, full-text greps of the relevant citers, Ganesh 2401.10294 v1/v2, Schuchardt et al. NeurIPS 2024, Chua et al. COLM 2024, and many web queries. The SaTML 2025 full text (retitled "Learning with User-Level Differential Privacy Under Fixed Compute Budgets") could not be read, so any change to the conjecture there is UNVERIFIED.
MODELLING: matches the paper (sum sensitivity Binom(K,p) at noise Kσ, rescaled by 1/K, against Bern(p) at σ; H^sym; ε ≥ 0 allowed; no range on δ). Caveat: the paper uses the symmetric (max of add and remove) hockey-stick, so (c) as stated covers only the add direction.
