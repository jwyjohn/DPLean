# Prior art for F4, F5, F7, F9, F11, F12: subsampling and nested clipping (adversarial novelty check, 2026-12-21)

Method: web search, then text read from the arXiv PDFs (pdftotext) for every primary source quoted below. Quotes are copied from the PDF text layer; math symbols may be flattened. Items marked UNVERIFIED were not read in a primary source in this pass. "Earlier notes" = `accounting_amplification.md`, `prior_art_own_results.md`. Three formula identifications were also checked numerically (marked CHECKED); these are sanity checks, not proofs.

Verdict legend: KNOWN = stated in a source (or an obviously equivalent form). IMMEDIATE FROM X = a short step from a named known result. NOT FOUND = no statement found in this search (this is not a proof of novelty).

**Bottom line.** Do not label any of these items "new theorem". The most important source is Hasırcıoğlu and Gündüz (2022), which the earlier notes do not cite: it analyses the hidden-carrier Gaussian mixture of F5 in a federated setting. The only statements for which no source was found are: the lower end of the F5 sandwich for all c ≥ 0, the F9 formula at the fixed ε′ = log A, and the F12 refinement with its attainment. Each has a short proof.

---

## F4. No carrier: (log(1 + q(e^ε − 1)), q·δ) iff (ε, δ) — **KNOWN**

- Balle, Barthe, Gaboardi, "Privacy Amplification by Subsampling" (NeurIPS 2018), arXiv 1807.01647. **Theorem 2** (Advanced Joint Convexity) is an equality: D_{α′}(µ‖µ′) = η·D_α(µ1 ‖ (1−β)µ0 + βµ′1), with α′ = 1 + η(α − 1), β = α′/α. Put µ′1 = µ0 (no carrier): D_{α′}(µ‖µ0) = η·D_α(µ1‖µ0). This is the iff, for any two distributions. — https://arxiv.org/pdf/1807.01647
- Same paper: **Theorem 8** is the Poisson upper bound; **Theorem 13** (through Lemma 12) says a randomized membership mechanism "attains the bounds in Theorems 8, 9, 10". Theorem 13 is worst-case tightness; the pairwise iff is Theorem 2.
- Dong, Roth, Su, arXiv 1905.02383, Appendix F, Eq. (16) and (48): the same identity for trade-off functions, f_p = pf + (1−p)Id. — https://arxiv.org/pdf/1905.02383
- What remains ours: the formal proof only.

## F5. Sampled unit larger than the protected unit (carrier analysis)

Main sources for all sub-claims:

- **[HG] Hasırcıoğlu, Gündüz, "Privacy Amplification via Random Participation in Federated Learning", arXiv 2205.01556 (May 2022).** Clients are Poisson-sampled with probability p, records inside a sampled client with probability q, Gaussian noise is added to the sum, and one record is protected. This is F5 with a random carrier. With local rate q = 1, the carrier is exactly dC (all the other d records of the client) and the client rate p is our q. — https://arxiv.org/pdf/2205.01556
  - The proof of Thm 4.1 uses Balle et al. Thm 2 and reduces the problem to one dimension, Eq. (27). At local rate 1 its right side is p·D_{α′}(N((d+1)C, σ²) ‖ (1−β)N(0, σ²) + βN(dC, σ²)). CHECKED: with c = dC/σ, a = C/σ this equals our δ*(c) for c from 0 to 20 (q = 0.2, ε = 0.5, a = 1). It is evaluated through one threshold z* that is solved numerically (Eqs. 7, 29).
  - Thm 5.2 ("weak client sampling", WCS): the same scheme when "the identities of the participating clients are disclosed". At local rate 1 its ε″ equals the final ε, so it reads (ε, p·δ_Gauss(ε; C/σ)): no ε amplification, δ multiplied by p.
  - §5.2: the guarantees "converge to those of WCS as d → ∞". The paper calls this "intuitive"; it gives no proof.
- **[Bun]** Bun, Drechsler, Gaboardi, McMillan, Sarathy (FORC 2022), arXiv 2007.12674: the pure-DP version, sampling without replacement (item C4 of `prior_art_own_results.md`). For large clusters: "converges very quickly to ε, giving essentially no amplification" (earlier notes). — https://arxiv.org/pdf/2007.12674
- **[Girgis]** Girgis, Data, Diggavi, Kairouz, Suresh, "Shuffled Model of Federated Learning", arXiv 2008.07180, Remark 7 (pure-LDP randomizers plus shuffling, sampling without replacement): for s > 1 records per client, amplification comes from sampling data points, "not from sampling of clients". — https://arxiv.org/pdf/2008.07180
- **[Schuchardt]** Schuchardt et al. (NeurIPS 2024), arXiv 2403.04867: Thm 3.7 bounds the subsampled divergence by a worst case over batches under pairwise distance constraints; Appendix O gives the geometric tools for worst-case Gaussian mixtures. — https://arxiv.org/pdf/2403.04867
- Steinke, "Composition of DP & Privacy Amplification by Subsampling", arXiv 2210.00597, §6.1: all-or-nothing sampling "do[es] not yield meaningful privacy amplification". — https://arxiv.org/pdf/2210.00597

Verdicts per sub-claim:

- **(i) Sandwich q·δ_Gauss(b; a) ≤ δ*(c) ≤ q·δ_Gauss(ε; a).**
  - Right side: **KNOWN.** It is standard joint convexity (Balle et al., remark after Thm 2: amplification "for the δ privacy parameter, but not for the ε"), and the Gaussian form is [HG] Thm 5.2 at local rate 1.
  - Left side, for every c ≥ 0: **NOT FOUND** as a statement. Short proof: use the half-line test that is optimal at c = 0; the unsampled branch has less mass there than the sampled branch. A referee can call it an exercise.
- **(ii) c = 0 attains the left value.** **KNOWN** (F4: Balle et al. Thm 2 plus the exact Gaussian curve). [HG] also says that d = 1 is almost the same as central sampling.
- **(iii) c → ∞: δ*(c) → q·δ_Gauss(ε; a).** **KNOWN as a claim** ([HG] §5.2, by figures and intuition); a proved limit was **NOT FOUND**, and it is **IMMEDIATE FROM** [HG] Eq. (27) or Balle et al. Thm 2, because the unsampled branch separates from the others. Pure-DP analogue: [Bun].
- **(iv) The worst carrier direction is the direction of the fine unit's shift.** **IMMEDIATE FROM** [HG] and [Schuchardt] App. O. [HG] goes from vector means with ‖µ1‖ ≤ iC, ‖µ2‖ ≤ (i+1)C to collinear means (Eq. 23 → 27) with little argument. [Schuchardt] Lemmas O.1 and O.6 and Thm O.7 supply the proof technique (reflect the means, then push them apart). The scalar reduction for a mixture against one Gaussian is Lemma 2.9 in Ganesh, arXiv 2401.10294 (credited there to Choquette-Choo et al. 2023). Our exact form ("sup over directions = scalar value for each finite c, attained") was not found as a separate statement.
- **(v) Visible carrier: best δ = q·δ(unsampled mechanism).** Upper bound **KNOWN** ([HG] Thm 5.2). Equality is **IMMEDIATE FROM** joint convexity: the hockey-stick integral splits over disjoint supports. Wang et al. (NeurIPS 2023), arXiv 2310.19973, Lemma 3.1, is proved by releasing the mixture index, and App. F.2 lists disjoint-support cases of equality. — https://arxiv.org/pdf/2310.19973
- **(vi) T visible steps: Σ_k C(T,k) q^k (1−q)^{T−k} δ_Gauss(ε; a√k/s).** The closed formula was **NOT FOUND** as a statement. It is **IMMEDIATE FROM** (v) applied to the pattern, plus µ-GDP composition (√k·a/s, Dong–Roth–Su) and the exact Gaussian curve.

Other work checked, no carrier statement found: Schuchardt et al. ICML 2025 (structured subsampling, earlier notes); Dong, Chen, Ozgur, arXiv 2503.03043 (random partitioning; skimmed by keyword); MUST, arXiv 2312.13389 (multi-stage sampling of records, generic (ε, δ); skimmed by keyword); Fang and Yi (SIGMOD 2024, https://juanru-fang.github.io/Sampling.pdf: record sampling with user-level DP, the opposite direction); Noble et al., arXiv 2111.09278 (user sampling and record-level DP; it refers to Girgis et al. for the non-uniform case). No 2024–2026 Gaussian extension of Bun et al. was found.

- **What remains ours:** the left inequality for all c ≥ 0, a rigorous limit and direction theorem, the equality and T-step formula written out, and the formal proofs. Safe wording: "a machine-checked, exact version of an effect known from Bun et al. 2022 and Hasırcıoğlu–Gündüz 2022".
- **Correction to consider in `docs/新结论.md` F5:** it says that no explicit formula for finite c is proved in the framework. That is true of the framework, but [HG] already gives a semi-explicit formula (Gaussian CDFs at one numerical root). Cite it there.

## F7. Capacity LP: maximal total weight = minimal fractional cover cost — **KNOWN**

- This is the **strong duality theorem of linear programming** applied to the packing LP max{1ᵀw : Aw ≤ C, w ≥ 0} and the covering LP min{Cᵀy : Aᵀy ≥ 1, y ≥ 0}. With unit capacities it is the textbook identity "fractional matching (packing) number = fractional covering number" of a hypergraph.
- Sources read (relevant passages): arXiv 1907.12775, Table 1 and Figure 1, lists the covering LP and the packing LP of a hypergraph as LP duals. — https://arxiv.org/pdf/1907.12775 . Basit et al., arXiv 2110.10095: "by the LP duality principle, τ∗(H) = ν∗(H)". — https://arxiv.org/pdf/2110.10095 . The textbook Scheinerman and Ullman, *Fractional Graph Theory*, ch. 1, is UNVERIFIED (the download failed). The capacitated form is the same theorem with a different right-hand side.
- What remains ours: the formal proof and the reading in terms of privacy units.

## F9. R versus (1−q)R + qQ: δ′ = max(0, 1 − A(1−q))·δ at ε′ = log A, A = 1 + q(e^ε − 1) — **IMMEDIATE FROM Zhu–Dong–Wang Thm 11; this explicit formula NOT FOUND**

- Zhu, Dong, Wang, "Optimal Accounting of DP via Characteristic Function" (AISTATS 2022), arXiv 2106.08567, **Thm 11(1)**: if (P, Q) dominates M for add neighbours, then (P, (1−γ)P + γQ) dominates the Poisson-subsampled M for add neighbours, and the reversed mixture pair holds for removal. A remark in the appendix says that these pairs are tight. Insert the canonical (ε, δ) pair (Kairouz–Oh–Viswanath randomized response) and compute D_A: the result is max(0, 1 − A(1−q))·δ. CHECKED on four parameter sets. — https://arxiv.org/pdf/2106.08567
- One-line derivation: R − A·mix = (1 − A(1−q))·R − A·q·Q, and the ratio A·q/(1 − A(1−q)) is at least e^ε when the denominator is positive.
- Steinke, arXiv 2210.00597, §6.2 (proof of Thm 29 for Poisson, add/remove): treats this direction separately. Its second-last line is P[M^U(x) ∈ S] ≥ (1 − p + p·e^{−ε})·P[M^U(x′) ∈ S] − p·e^{−ε}·δ. Rearranged, it gives the natural pair ε″ = −log(1 − p(1 − e^{−ε})), δ″ = p·δ/(p + (1−p)e^ε). The last line then relaxes it to (log A, p·δ), which is our old bound. So a sharper bound for this direction is already inside a published proof. — https://arxiv.org/pdf/2210.00597
- Dong, Roth, Su, Thm 4.2 and Cor 4.3: C_p(f) = min{f_p, f_p^{−1}}**; the two directions are f_p and its inverse. For f = f_{ε,δ} our formula is the conjugate of the other branch. — https://arxiv.org/pdf/1905.02383
- Lebeda, Regehr, Kamath, Steinke, "Avoiding Pitfalls…", arXiv 2405.20769: "need to analyze the add and remove cases separately to get tight results"; restates Zhu et al. as Thm 10. No (ε, δ) closed form. — https://arxiv.org/pdf/2405.20769
- Ghazi et al., "Individualized Privacy Accounting via Subsampling", arXiv 2405.18534, Lemma 3.1: ε = ln max{1/(1−p), 1 + p(e^{ε₀} − 1)} from a one-sided premise. It uses the same fact as our "δ is 0" regime: if A(1−q) ≥ 1, the (1−q) copy of R already covers R. — https://arxiv.org/pdf/2405.18534
- **Two warnings.**
  1. Naming. The comparison "R against the mixture" (R in the numerator) is what Zhu et al. call the *add* direction (D has no record, D′ has it). Our text calls it "remove". Define the direction by the formula, not by the word.
  2. ε′ = log A is not the natural ε for this direction. The smaller ε″ above is, with δ″ < q·δ when 0 < q < 1, ε > 0 and δ > 0. A referee will ask why we do not state that pair.
- What remains ours: the closed form at ε′ = log A, the attaining instance, and the formal proof. Write "sharper than the usual q·δ; follows from Zhu et al.", not "new bound".

## F11. (ε, δ) group privacy: δ·Σ_{i<k} e^{iε} is attained for small δ — **IMMEDIATE FROM Dong–Roth–Su Thm 2.14; the explicit small-δ condition NOT FOUND stated**

- Dong, Roth, Su, Thm 2.14: f-DP gives 1 − (1−f)^{∘k} for groups of size k, and this "in general cannot be improved". Put f = f_{ε,δ}: on the first linear piece 1 − f(x) = δ + e^ε·x, so k iterations from 0 give exactly δ·Σ_{i<k} e^{iε} (CHECKED). The first piece ends at x = (1−δ)/(1+e^ε). For ε > 0, our condition (e^{2ε} − 1)·p_i ≤ (e^ε − 1)(1 − δ) is equivalent to p_i ≤ (1−δ)/(1+e^ε). For ε = 0 the condition holds automatically, and the normalisation condition becomes k·δ ≤ 1. So the "explicit condition" is the kink of f_{ε,δ}. — https://arxiv.org/pdf/1905.02383
- The upper bound is textbook. Example: Manurangsi, "Tight Bounds for Differentially Private Anonymized Histograms", arXiv 2111.03257, Fact 4, with factor (e^{kε} − 1)/(e^ε − 1). — https://arxiv.org/pdf/2111.03257
- Vadhan 2017, Lemma 2.2, is the looser (kε, k·e^{kε}·δ), as quoted in Ganesh, arXiv 2401.10294, Lemma 1.1. Vadhan's own text is UNVERIFIED (no PDF was reached), so whether it mentions tightness is not known. — https://arxiv.org/pdf/2401.10294
- No source was found that states tightness of the (ε, δ) sum directly.
- What remains ours: one explicit chain mechanism, the condition written for (ε, δ), and the formal proof. Label: "folklore, consistent with DRS Thm 2.14".

## F12. Nested clipping, removal of a whole secondary unit: Σ_u min(c₀W_{u∩t}, C₁ + min(c₀V_u, C₁)) — **older bound KNOWN; refined bound and attainment NOT FOUND (short step from DP-BREM Lemma 5)**

- **Older bound, KNOWN for one record.** Gu, Li, et al., "DP-BREM: Differentially-Private and Byzantine-Robust Federated Learning with Client Momentum", arXiv 2306.12608. Records are clipped to R, then the client's update is clipped to C, with record-level DP. **Lemma 2**: the sensitivity is S_i = min{2C, R/(p_i|D_i|)}. **Lemma 5**: ‖Clip_C(x) − Clip_C(x+δ)‖ ≤ min{2C, ‖δ‖} for any x and δ. Summed over users with ‖δ‖ ≤ c₀W_{u∩t}, Lemma 5 is exactly Σ_u min(c₀W_{u∩t}, 2C₁). — https://arxiv.org/pdf/2306.12608
- PRECAD, arXiv 2110.11578, also clips per record (R), then per client (C). It uses R for record-level privacy and C for robustness; no combined minimum was seen. — https://arxiv.org/pdf/2110.11578
- "2C, not C, on partial removal" is known: Ponomareva et al., "How to DP-fy ML", arXiv 2303.00654, §5.6: "The per-example sensitivity changes to 2C" when an average over a microbatch is clipped, under add-or-remove. — https://arxiv.org/pdf/2303.00654
- **Refined term C₁ + min(c₀V_u, C₁): NOT FOUND.** The step from Lemma 5 is one line: replace ‖Clip(o)‖ ≤ C₁ by ‖Clip(o)‖ ≤ min(‖o‖, C₁) ≤ min(c₀V_u, C₁).
- Checked, no such formula found: Uldp-FL (arXiv 2308.12210: per-user, per-silo weighted clipping, one level); "It's My Data Too" (arXiv 2503.03622: several users per example, handled by contribution bounding and per-example clipping); Hybrid-PDP (arXiv 2611.40750: record and user level at once, by truncating the user's data, for queries); DPolicy (arXiv 2505.06747: several privacy units, by contribution bounding); Chua et al. and Charles et al. (ELS and ULS, one clipping level each; earlier notes and search summaries). These were read by keyword search, not line by line.
- **What remains ours:** the V_u-dependent refinement, its attainment on every instance, the crossed-groupings setting (users × annotators), and the resulting Gaussian iff. This is the best candidate for a contribution in this list, but it is a small lemma. Safe wording: "we did not find this formula in the literature; it refines the min(·, 2C) bound (cf. DP-BREM Lemma 2)".

---

## Limits of this check

- Search engine: general web search only; no citation-graph search (Google Scholar, Semantic Scholar) was done. Papers that cite [HG] were searched by title only.
- Not reached: Vadhan's chapter (the Harvard pages returned HTML, not the PDF) and Scheinerman–Ullman (the download failed). No CAPTCHA was met.
- Not read: Mahloujifar, Sablayrolles, Cormode, Jha, "Optimal group privacy for DP-SGD" (IEEE Data Engineering Bulletin 2025); only search summaries were seen. Relevant to F11.
- The version of [HG] read is arXiv v1; its publication venue is UNVERIFIED.
