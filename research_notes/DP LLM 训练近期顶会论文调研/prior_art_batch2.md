# Prior-art check, batch 2: random-shift Gaussian mixtures (S1–S5)

Date of check: 2026-12-22. Checker: Opus 5.6 subagent (web search, arXiv, Semantic Scholar, GitHub, paper full texts).

Companion note: `prior_art_remove_dominates_add.md` covers Conjecture 12 of Lebeda et al. It is not repeated here.

**Verdicts.** KNOWN: a paper proves the statement or a stronger one. PARTLY KNOWN: the object, a weaker form or a parallel form is known. NOT FOUND: my search found no source. NOT FOUND is not a proof of novelty.

**Evidence labels.** [read]: I read the relevant statements in the full text. [skimmed]: I searched the text by keyword and read some parts. [search only]: I saw only a search result, an abstract or a citation context. [mine]: my own derivation or remark, not from a source. Check it before use.

**Notation.** M = law of V + N(0,σ²I), V any random shift. N = N(0,σ²I). H_ε(P‖Q) = sup_S P(S) − e^ε Q(S). δ_G(ε;μ) = Φ(−ε/μ+μ/2) − e^ε Φ(−ε/μ−μ/2). "Remove" = (M‖N). "Add" = (N‖M). ψ = log dM/dN, a convex function.

## 0. Summary

| Claim | Verdict | Confidence |
|---|---|---|
| S1. μ_imp(ε) is nondecreasing; one-point certificate | **PARTLY KNOWN.** The function is known. The Rényi form of the monotonicity is a published theorem. The hockey-stick form and the certificate: not found. | DP: medium-high. Finance: medium. |
| S2. Φ⁻¹(TPR) − Φ⁻¹(FPR) is nonincreasing in FPR | **NOT FOUND** as a theorem. Known as a qualitative fact in psychophysics. Short consequence of Ehrhard. | Medium |
| S3. Remove ≥ add for ε ≥ 0 after composition, any shift law | **NOT FOUND** for hockey-stick curves. Rényi form **KNOWN** (corollary). Domination of each direction **KNOWN**. | High for the DP papers that I read |
| S4. Group-level domination by C·Binomial(n,q) | **KNOWN**, both directions, adaptive, tight. No Kahane needed. | High |
| S5. Refutation of the substitution conjecture | **NOT FOUND** (no refutation, proof or restriction) | Medium-high |

Three facts to act on:

1. **The Rényi/KL consequence is not new.** It follows from Liu–Xie, arXiv 2609.12820, Theorem 1.1, by a change of notation (Section 1.2).
2. **The group-level statement is not new.** Cite Ganesh 2401.10294 and Choquette-Choo et al. 2310.15526 (Section 4).
3. **Ehrhard's inequality and Kahane's interpolation inequality already have public Lean proofs** (Section 6). Do not write "first formalisation" for either.

---

## 1. S1: implied GDP parameter

**Verdict: PARTLY KNOWN.**

### 1.1 The function μ_imp is known

- **Liu, Sun, Jiang, Kong, "Identification, Amplification and Measurement: A bridge to Gaussian Differential Privacy", NeurIPS 2022**, https://arxiv.org/abs/2210.09269 [read]. This is the nearest DP paper.
  - Definition 4.1, the "GDP transformation" (GDPT): G_f(ε) = μ_GDP(ε, f(ε)). For ε ≥ 0 this **is** μ_imp.
  - Theorem 4.1 and Corollary 4.1: the tight μ is the supremum of the GDPT, also on a range [0, ε_h] ("head GDP").
  - Theorem 4.2: 0 ≤ ∂μ_GDP/∂ε ≤ √(2π)/2 at **fixed δ**. This is not monotonicity along a privacy profile.
  - Theorem 4.3: bounds from a grid of ε. Theorem 3.3: the tail limit decides if a mechanism is GDP.
  - Figures 2, 5, 6 plot the GDPT of subsampled SGD. Appendix E.2 remarks that Poisson subsampling lowers μ near ε = 0 and has little effect on the tail. This is our monotonicity in qualitative form.
  - **Difference.** They do not state or prove that the GDPT is monotone for any class of mechanisms. They need a grid search where S1 needs one point. They treat ε ≥ 0 only.
  - Of its 12 citing papers in Semantic Scholar, none states monotonicity (title and context check).

### 1.2 The Rényi form of S1 is a published theorem

- **Liu and Xie, "Moments Comparison Inequalities for Critical 2d Stochastic Heat Flow, Polymers and GMC", 2026**, https://arxiv.org/abs/2609.12820, **Theorem 1.1** [read]. Let X be "Ehrhard-type" (Φ⁻¹ of its distribution function is concave; X is not bounded above). Let L = e^X and E L = 1. Then log E[L^p] / (p(p−1)) is nondecreasing in p on ℝ∖{0,1}.
- **Translation [mine].** Take X = ψ under N, so L = dM/dN. By Ehrhard, ψ is Ehrhard-type.
  - p = α > 1 gives D_α(M‖N)/α. So **D_α(M‖N)/α is nondecreasing in α**. For the Gaussian pair this quantity is μ²/2, so this is exactly "the implied Rényi parameter is monotone".
  - p = 1−α gives D_α(N‖M)/α. Since 1−α < α, we get **D_α(N‖M) ≤ D_α(M‖N) for α > 1**. The limit α → 1 gives KL.
  - This covers every shift law V with the necessary moments.
  - Numerical check: 0 violations in 300 random two-dimensional mixtures.
- **Sources of that theorem.**
  - Wei-Kuo Chen, https://arxiv.org/abs/2311.08351, Theorem 1 [read]: λ⁻¹ log E e^{λF(g)} is convex on ℝ for convex F.
  - Fernández-Unzueta, Melbourne, Palafox-Castillo, "On Convex Functions of Gaussian Variables", https://arxiv.org/abs/2510.06676 [read]. Theorem 3.1 is the same convexity for all Ehrhard-type variables. Its proof uses a **line-crossing argument**: a concave function minus a line is positive on an interval. Lemma 3.1 is the Ehrhard step. Theorem 4.3: Ehrhard-type ⇔ convex image of one Gaussian.
  - The same paper, Theorem 5.1: D_β ≤ (β/α) D_α for a **strongly log-concave** X against a Gaussian. This is the mirror case (concave log-ratio). For our mixtures the log-ratio is convex and the inequality is reversed.
- **Consequence.** The method (Ehrhard, then compare a convex function with a line) is known for exponential moments. The new part of S1 is the payoff (L − e^ε)₊, that is, the hockey-stick curve. The Rényi form does not imply the hockey-stick form.
- None of these papers mentions privacy.

### 1.3 One-point certificate and the converse

No paper found states that one certified point gives a GDP bound for all ε ≤ ε0. Near neighbours:

- **Gomez, Kulynych, Kaissis, Hayes, Balle, Honkela, "Gaussian DP for Reporting DP Guarantees in ML"**, https://arxiv.org/abs/2503.10945 (v3, June 2026) [read]. Equation (5) and Algorithm 1 take μ from the **whole** trade-off curve. Proposition VI.2: one (ε,δ) pair does not give GDP in general. S1 is a positive result for a class that their negative statement does not separate.
- **Modi, Balaji, Zhu, Kamath, Tian, "Revisiting the Provable-Auditable Privacy Gap of DP-SGD"**, https://arxiv.org/abs/2608.28934, Appendix A [read]. They name the practice "GDP extrapolation": estimate μ at one trade-off point, then use the full GDP curve. They call it a heuristic. Lemma 7 and Corollary 2 show that the Poisson-subsampled Gaussian is not a GDP curve. They do not say on which side the extrapolation is wrong. **S1 and S2 give that side.** This is a good motivation to cite.
- **Nasr, Hayes, Steinke, Balle, Tramèr, Jagielski, Carlini, Terzis, "Tight Auditing of DP ML"**, https://arxiv.org/abs/2302.07956, Section 5.4–5.5 and Figure 5 [read]. One numerical example (q = 1/4, δ = 1e-5): the GDP curve with an equivalent ε is above the observed attack, with a larger gap at higher FPR. A footnote says that the GDP approximation is conservative in practice. This is an empirical instance of the certificate. No proof and no range of ε.
- **Kaissis, Kolek, Balle, Hayes, Rueckert, "Beyond the Calibration Point"**, https://arxiv.org/abs/2406.08918 (ICML 2024) [read]. Subsampled Gaussians with the same (ε,δ) have different profiles that cross. Figures 5–7 show numerical trends. No single-crossing theorem.
- **Bu, Dong, Long, Su**, https://arxiv.org/abs/1911.11607 [read]: CLT approximation, asymptotic. **Gopi, Lee, Wutschitz**, https://arxiv.org/abs/2106.02848 [read]: the CLT accountant can underestimate ε. This is an empirical relative of our converse.
- **Kulynych et al., attack-aware calibration**, https://arxiv.org/abs/2407.02191 [read]: calibrates to advantage from the full curve. **Koskela et al.**, https://arxiv.org/abs/2209.15596 [read]: numerical GDP upper bounds. **Feldman–Shenfeld**, https://arxiv.org/abs/2610.33333 [skimmed]: "shifted GDP" bounds with additive errors. None has the one-point certificate.

### 1.4 Finance

For a finite prior, H_ε(M‖N) = E(L − e^ε)₊ is a **basket call in the multi-asset Black–Scholes model**, and μ_imp is its implied volatility. S1 says that this implied volatility is nondecreasing in the strike. I did not find this theorem.

- Gulisashvili–Tankov, https://arxiv.org/abs/1406.0394 [read]: limits of basket implied volatility at large and small strikes. No monotonicity. Its five citing papers do not change this (titles only).
- C. Borell, "Geometric Inequalities in Option Pricing", MSRI Publ. 34, https://library.slmath.org/books/Book34/files/borell.pdf [read]. Theorems 4.2 and 4.3 use a Gaussian isoperimetric bound and a single-cut argument to compare convex payoffs with a call on the most volatile asset. This is the **closest finance technique**. The hypothesis is Lipschitz, not convex, and the reference is the maximal volatility, not the implied one.
- Fukasawa, https://arxiv.org/abs/1008.5055, Propositions 2.1 and 2.2 [read]: d₁ and d₂ are monotone for all arbitrage-free smiles. Different statement. Tehranchi, https://arxiv.org/abs/1701.03897 [read]: log-concave densities. Different class.
- Ertan, van Dijk, https://arxiv.org/abs/2610.09651 [skimmed]: a closed-form bound on the accuracy of membership inference for random allocation, from the χ² divergence. This is a neighbour of the advantage bound in S1, by another method.
- **Not opened:** C. Borell, "Isoperimetry, log-concavity, and elasticity of option prices" (Wiley, 2002, pp. 73–91). Section 1.5 reports what other papers say about it. Also not opened: "Implied volatility as a quantile" (doi 10.1080/14697688.2026.2721562, HTTP 403). The companion note lists Glasserman–Pirjol 2023 (abstract only).

### 1.5 Borell 2002 (follow-up, 2026-12-22)

**Answer: I could not open the chapter. The indirect evidence says that it does not contain S1 or S2.** Confidence: medium-high. This is not a direct check.

**Access.** The Internet Archive copy is for registered lending only, and its search function refused my request (HTTP 403). Google Books: request limit. Borell's archived home page lists no preprint of the chapter. zbMATH: no entry found.

**What the sources say about its content.**

| Source | What it attributes to the chapter |
|---|---|
| Table of contents in the Internet Archive record | Three sections: a review of isoperimetry in option pricing, log-concavity, and log-concavity applied to option pricing |
| Ekström, Tysk, "The American put is log-concave in the log-price", J. Math. Anal. Appl. 2006, https://www2.math.uu.se/~johantys/science.pdf [read]. They thank Borell for the question. | European options: if the payoff is log-concave in the log-price, then the elasticity decreases in the **stock price**. They cite the 1999 paper and the chapter together. |
| Ekström, Tysk 2007, https://arxiv.org/abs/math/0702435 [read] | Source for "elasticity" only |
| Frazzini, Pedersen, "Embedded Leverage", https://doi.org/10.1093/rapstu/raab022 [read] | Elasticity of European options as a function of moneyness and maturity |
| Eldan 2018, https://arxiv.org/abs/1612.04346 [read] | A stochastic-control proof of the Prékopa–Leindler inequality |
| Eldan–Lee, https://arxiv.org/abs/1410.3887; Eldan–Ledoux, https://arxiv.org/abs/1903.07093 [read] | The same control method, for functional inequalities |

No source mentions implied volatility, monotonicity in the strike, or an order between calls and puts.

**The 1999 paper** (https://library.slmath.org/books/Book34/files/borell.pdf, read) has the same two topics, and the chapter reviews the first one. It does not contain S1 or S2:

- Theorem 3.1(a): if the payoff is log-concave in the log-price vector, then the price is log-concave in the log-price vector. This is Prékopa's theorem.
- Theorems 4.3 and 5.3: comparison with a call or a put on the most volatile asset. No comparison of calls with puts.

**What Theorem 3.1(a) gives for our curves [mine].**

- The add profile H_ε(N‖M) = E(1 − e^ε L)₊ is a basket **put**. Its payoff is log-concave in the log-prices. So **ε ↦ H_ε(N‖M) is log-concave** for each finite prior. This is a known-type result. Do not claim it as new.
- The remove profile is a basket **call**. Its payoff is not log-concave in general, so the theorem does not apply. Numerically the remove profile was not log-concave in 53 of 120 random mixtures; the add profile was log-concave in all 120.
- Log-concavity does not imply S1. Example: the Laplace profile 1 − e^{(ε−s)/2} on [0,s) is log-concave, but its implied μ decreases (s = 1: 1.03 at ε = 0, 0.56 at ε = 0.97).

**Recommendation.** Cite Borell 1999 as the nearest finance technique. A library copy of the 2002 chapter is still a good idea before a strong claim. It is no longer a likely precedent.

---

## 2. S2: probit slope

**Verdict: NOT FOUND as a theorem.** It is a short consequence of known tools.

- **Signal detection.** S2 says that the z-ROC of the optimal test has slope at most 1. Mixture signal-detection models (DeCarlo 2002) are known to give z-ROC slopes below 1 for equal-variance mixtures [search only]. I found no general proof for all mixing laws or for n dimensions. Cheam–McNicholas, https://arxiv.org/abs/1406.1245 (ROC with Gaussian mixtures): not read.
- **Ehrhard corollary.** "Φ⁻¹ ∘ CDF is concave for a convex function of a Gaussian" is standard: 2510.06676 Lemma 3.1 and Theorem 4.3; Paouris–Valettas, https://arxiv.org/abs/1706.09446. S2 adds one step: the tangent line and the concavity of φ∘Φ⁻¹.
- **DP auditing.** Nasr et al. 2302.07956 use Φ⁻¹(1−α) − Φ⁻¹(β) as the estimate of μ at one threshold. This is our μ_eff(α). They do not study its monotonicity for mixtures.
- **Use [mine].** S2 makes one-sided extrapolation valid for the pair (M,N): a lower bound on μ_eff at α₀ stays valid for all α ≤ α₀, and can fail for α > α₀. This applies to the worst-case pair, not to each real training run. Check this before use.
- Numerical check: 0 violations of S1 and of S2 in 200 random one-dimensional mixtures with nonnegative shifts.

---

## 3. S3: mechanism level and general shift laws

**Verdict: NOT FOUND** for "remove ≥ add for ε ≥ 0 after composition", for any sampling scheme. **KNOWN** for domination of each direction by its product pair, and for the Rényi form.

### 3.1 What is known

| Source | Content | Limit |
|---|---|---|
| Zhu, Dong, Wang, https://arxiv.org/abs/2106.08567 [read] | Theorem 11: dominating pairs for Poisson sampling. Proposition 30: remove ≥ add for **one** step. | Composition: they advise to compute both directions and to take the maximum. |
| Lebeda et al., https://arxiv.org/abs/2405.20769 [read] | Same one-step fact. Counterexample to the general principle after composition (Laplace, k = 2). Conjecture 12 for the Gaussian. | See the companion note. |
| Mironov, Talwar, Zhang, https://arxiv.org/abs/1908.10530 [read] | Theorem 5, Corollary 7: Rényi form, Poisson, all k. | Rényi only. Needs a symmetry that swaps the two components. |
| Liu–Xie 2609.12820 Theorem 1.1, or Chen 2311.08351 Theorem 1 [read] | **Rényi form for every shift law** (Section 1.2). | Rényi only. Not stated in DP language. |
| Che, Xu, https://arxiv.org/abs/2609.01944 [read] | Theorem 3.2: integer Rényi orders, remove direction, negatively associated samplers against Poisson. Proposition 7.1: add below remove for k = 1, asymptotic. | Open problem O5 asks for the add side at finite parameters. Settled for real α ≥ 2, see Section 3.3. |
| Feldman, Shenfeld, https://arxiv.org/abs/2502.08202 (NeurIPS 2025) [read] | Random allocation: numerical remark that remove is always larger. | No proof. |
| Schuchardt, Kalinin, https://arxiv.org/abs/2601.21636 [read] | Matrix mechanisms with random allocation: numerical comparison. Appendix H corrects an add/remove swap in Lemma 3.2 of 2410.06266. | No proof. |
| Andrew, Ganesh, "Tractable Importance Sampling for Monte Carlo Privacy Accounting", https://arxiv.org/abs/2611.17596 [skimmed] | Lemma 3: explicit upper bound on the **add** direction for a uniform Gaussian mixture. Numerics: add is 0.2–0.6 of remove in one small case. | They say that both directions must be computed, because the bound is weak at small ε. S3 would remove that work. |
| Choquette-Choo et al., https://arxiv.org/abs/2410.06266 (balls-in-bins, Lemma 3.2); Chua et al., https://arxiv.org/abs/2412.16802 (Theorem 3.1) [read] | Exact pairs. Use the worse of the two directions. | No comparison. |

Other papers that keep both directions: 2310.15526, 2401.10294, 2411.04205, 2403.17673, 2503.03043, 2508.15089, 2602.17284, 2610.33333, 2610.42117, 2611.37850. None states the comparison.

### 3.2 Remarks

- **Open problem O5 of Che–Xu:** partly settled. See Section 3.3.
- **Limit of the shift-law statement.** N must be pure noise. In the pair of Chua et al. for shuffling, **both** sides are mixtures. So S3 does not cover shuffled DP-SGD, except when the other records are zero. Do not list shuffling without this condition.
- Choquette-Choo et al. 2310.15526, Lemma 2.4, says that domination of (P,Q) and of (Q,P) are equivalent. That is not the comparison "remove ≥ add".

### 3.3 Open problem O5 of Che–Xu (follow-up, 2026-12-22)

Source: https://arxiv.org/abs/2609.01944, version 1 (the only version), Section 9 [read].

**What O5 asks** (my paraphrase). The title names two topics: real orders α ≥ 3/2, and the add direction.

- (a) Does the dominance of Theorem 3.2 extend from integer orders to all real α ≥ 3/2?
- (b) Does this extension hold for general negatively associated (NA) samplers?
- (c) Add direction: Proposition 7.1 is asymptotic (t → ∞) and only for k = 1. Find a version with finite parameters, and extend it beyond k = 1.

Proposition 7.1 is the inequality D_α(Q‖P_alloc) ≤ D_α(P_Pois‖Q) for integer α ≥ 2, fixed σ, k = 1 and all large t.

**Answer: PARTLY.** The Rényi inequality for the add side settles (c) fully, and more. It does not settle (a) or (b).

**Proof of (c) [mine; check before use].** For a random-shift mixture P with bounded shifts, let g_P(p) = log E_Q[(dP/dQ)^p] / (p(p−1)). By Liu–Xie Theorem 1.1, g_P is nondecreasing on ℝ∖{0,1}. For α > 1: g_P(α) = D_α(P‖Q)/α and g_P(1−α) = D_α(Q‖P)/α. Let P_π be any NA sampler and P_π′ its independent version with the same marginals. For each **real** α ≥ 2:

D_α(Q‖P_π)/α = g_π(1−α) ≤ g_π(2) ≤ g_π′(2) ≤ g_π′(α) = D_α(P_π′‖Q)/α.

The middle step is Theorem 3.2 at order 2 only. The other two steps are Liu–Xie. So D_α(Q‖P_π) ≤ D_α(P_π′‖Q).

- This holds for all t, all k, all σ, all NA samplers in Theorem 3.2 (G symmetric and nonnegative), and all real α ≥ 2. Their Proposition 7.1 has integer α ≥ 2, k = 1 and large t.
- For integer α the two-step chain (add ≤ remove, then Theorem 3.2 at order α) is also sufficient.
- Mechanism level, in their fixed-gradient model with sign-balanced G: the same chain holds for each Gram matrix W, so it holds for the supremum [mine].

**What stays open.**

- (a) and (b), the **remove** direction at real non-integer α ≥ 3/2. The monotonicity gives only a bound with a loss: D_α(P_π‖Q) ≤ (α/m) D_m(P_π′‖Q) with m = ⌈α⌉. This is valid for accounting, but it is not the dominance that they ask for.
- The add side for 1 < α < 2. The chain gives only D_α(Q‖P_π) ≤ (α/2) D₂(P_π′‖Q). Near α = 1 the inequality of Proposition 7.1 is **false**: t = 2, k = 1, σ = 1, α = 1.05 gives 0.3046 (add, allocation) against 0.2945 (remove, Poisson). This does not contradict them: they claim integer α ≥ 2 only.

**Numerical check.** Exact quadrature for t = 2, 3, 4, all k < t, σ from 0.7 to 3. For each tested α ≥ 2 (integer and real) the inequality holds, with a relative margin of at least 1.3%. Below α ≈ 1.4 it fails for some parameters.

**Prior work.** Semantic Scholar lists no paper that cites 2609.01944. McKenna–Ganesh 2610.12712 and Ertan–van Dijk 2610.09651 [skimmed] do not treat this question. So I found no earlier solution of (c). The proof is short and uses two published theorems. Present it as a remark or a corollary, not as a main result.

**Safe wording.** "This settles the add-direction part of open problem O5 of Che and Xu, for all real orders α ≥ 2. The question about non-integer orders in the remove direction stays open."

---

## 4. S4: group or patient level

**Verdict: KNOWN**, for both directions, with adaptive composition, and with tightness.

- **Ganesh, "Tight Group-Level DP Guarantees for DP-SGD with Sampling via Mixture of Gaussians Mechanisms"**, https://arxiv.org/abs/2401.10294 [read]. **Theorem 3.1**: T scalar mixture-of-Gaussians mechanisms with random sensitivity Binomial(k,q) dominate T rounds of Poisson DP-SGD, for "add up to k" and "remove up to k". Section 3.3: tightness. Theorem 3.3: fixed batch size (hypergeometric).
- **Choquette-Choo, Ganesh, Steinke, Thakurta, "Privacy Amplification for Matrix Mechanisms"**, https://arxiv.org/abs/2310.15526 [read].
  - Lemma 4.6: a vector mixture is dominated by the scalar mixture of the **norms**. The proof is a "sum of maxima" argument.
  - Lemma 4.5: adaptive rows. Lemma 4.3 and Corollary 4.4: monotone coupling. Lemma 2.4: the other direction.
- **Schuchardt et al.**, https://arxiv.org/abs/2403.04867 (NeurIPS 2024), Theorems 3.7 and 3.8 [read]: insertions and removals at the same time, by an optimal-transport method. Appendix M has tightness results.
- The pair is implemented in Google `dp_accounting` as `MixtureOfGaussiansDpEvent`.

**Comparison with our proof.** Our shorter proof uses the bound ‖a_j‖ ≤ w_j and one common half-line. It is the same idea as Lemma 4.6 of 2310.15526. Cite that lemma.

**Kahane in DP.** I found no DP paper that uses Kahane's inequality. Evidence: 0 hits for Kahane, Slepian or Sudakov–Fernique in about 385 cached DP papers, an arXiv abstract query, and web search. The Kahane version needs only ⟨a_i,a_j⟩ ≤ ⟨b_i,b_j⟩ for all pairs. This is more general than the norm condition. Only this generality can be new, and it needs an example where it gives a better pair.

---

## 5. S5: substitution conjecture

**Verdict: NOT FOUND.** No refutation, proof or restriction.

- **Source.** https://arxiv.org/abs/2405.20769 has two versions: v1 (May 2024) and v2 (April 2025). Both contain the same paragraph at the end of Section 8 [read]. The authors state it explicitly as a conjecture (not numbered): the composed substitution curve equals the remove curve for ε ≥ 0. They add that this seems likely if Conjecture 12 holds, and that it fails if Conjecture 12 fails.
- **Consequence.** If Conjecture 12 is true and our counterexample is correct, then the expected link between the two claims is wrong. State this clearly in the paper. The words "refutes a conjecture" are correct, but say that it is the unnumbered conjecture at the end of Section 8, not Conjecture 12.
- **Citing papers.** Semantic Scholar: 23, checked by title and context. OpenAlex: 34 records, checked by title. The companion note reports a text search in 33 of the 34 and also found nothing for this version.
- **Closest papers.**
  - Bok, "Can Rényi Accountants Beat Lossless Accountants for DP-SGD?", https://arxiv.org/abs/2610.17120 [read]. Fixed-size batches with replace adjacency need at least two dominating pairs. It cites Section 7 of the source paper. It does not address the Section 8 claim. **Cite it**: its message is in the same direction.
  - Birrell et al., https://arxiv.org/abs/2408.10456 [skimmed]: Rényi bounds for fixed-size sampling, Theorems 3.3 and 3.4.
  - Saha et al., https://arxiv.org/abs/2611.37840 [skimmed]: uses Proposition 13 for Poisson sampling with substitution.
- **Not opened:** the IEEE SaTML version of the source paper. Its Section 8 can be different.
- I did not verify the counterexample itself. The project review file has the numbers (k = 2, σ = 1, ε = 0, n = 20, b = 19).

---

## 6. Machine-checked proofs

I searched public GitHub code. **I did not build any repository and did not run `#print axioms`.** "0 sorry" means a text search for `sorry`, `axiom` and `admit` in the named files only.

| Result | Status | Where |
|---|---|---|
| Ehrhard, both sets convex | Found (Lean) | `LeanPool/lean-pool`, folder `LeanPool/EhrhardGaussian`: `ehrhard_inequality`, `ehrhardType_representation`, `gaussian_convexity` (Chen's theorem). The companion note has details. |
| **Kahane, interpolation form** (E F(X) ≤ E F(Y) from a sign condition on the Hessian of F) | **Found (Lean), two independent proofs** | (1) `NLA-lib/NLAlib`, `NLAlib/Probability/Distributions/GaussianComparison.lean`, theorem `integral_comp_le_integral_comp_of_hasGaussianLaw` (October 2026), F is C² with bounded Hessian, 0 sorry. (2) `DBosch0/Gaussian-Comparison-Formalization` (branch `master`), `FrozenCGMT/Gaussian/Kahane.lean`, theorem `kahane` (December 2026), F is C² with polynomial growth, 0 sorry in this file. |
| **Kahane, convexity form** (E f(Σ p_i e^{X_i − σ_i²/2}) for convex f) | **Not found** | The growth conditions of both files above exclude the exponential. An extra limit argument is necessary. |
| Slepian | Found (Lean) | `google-deepmind/formal-papers-2024`, `arxiv/2408.08240/.../SlepianComparison.lean`, theorems `slepian_finset` and `slepian_Icc`, 0 sorry. |
| Sudakov–Fernique | Found (Lean) | NLAlib (same file); `RemyDegenne/Maiti2026Power`, `SudakovFernique.lean`. |
| Gordon | Found (Lean) | NLAlib (same file, expectation form); `DBosch0/...`, files `FrozenCGMT/Gaussian/Gordon*.lean` (`gordon_minmax`, `gordon_prob`), 0 sorry in the eight files that I checked. The repository has `sorry` stubs in another part. |
| Isabelle, Rocq | Nothing found | GitHub code search only. |

**Safe wording.** "To our knowledge, the first machine-checked proof of Kahane's convexity inequality for log-normal sums." **Unsafe wording.** "The first formalisation of Kahane's inequality."

---

## 7. Suggested claims for the paper

- S1: "The GDP transformation of Liu et al. (2022) is nondecreasing for every random-shift pair. The Rényi analogue follows from Liu and Xie (2026, Theorem 1.1)."
- S2: "To our knowledge, no general proof was stated before." Cite the z-ROC literature.
- S3: "The Rényi order was known. The hockey-stick order was a conjecture (Poisson) or a numerical observation (random allocation, matrix mechanisms)."
- S4: Present it as a formalisation of a known result.
- S5: "To our knowledge, this claim was not resolved before."

## 8. Limits of this check

- **Not opened:** Borell 2002 (book chapter; indirect evidence in Section 1.5); "Implied volatility as a quantile" (HTTP 403); the SaTML version of 2405.20769; DeCarlo 2002; Cheam–McNicholas 1406.1245.
- **Only skimmed:** 2611.17596, 2610.33333, 2408.10456, 2611.37840, 2302.07225.
- **Citation lists** are checked by title and context, not by full text. Semantic Scholar and OpenAlex are incomplete, mainly for papers from November and December 2026.
- **Google Scholar** was not used. arXiv API queries use abstracts, not full texts.
- **Finance and psychophysics** are large fields that use other words. A precedent for S1 or S2 there is possible. Ask a specialist before a strong novelty claim. A library copy of Borell 2002 would close the last known gap.
- **Numerical checks** are sanity checks on random mixtures. They are not proofs.
- **Lean repositories** were read as text only.
