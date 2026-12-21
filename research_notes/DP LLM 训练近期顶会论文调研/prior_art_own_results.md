# Prior art for our own results C1–C9 (adversarial novelty check, 2026-12-21)

Method: web search, then full text read (arXiv PDFs converted with pdftotext) for every primary source quoted below. Quotes are copied from the PDF text layer; math symbols may be flattened. Items marked UNVERIFIED were not read in a primary source in this pass. Earlier notes in this folder (`accounting_amplification.md`, `auditing.md`, `correlated_noise.md`, `privacy_units.md`, `post_training_dp.md`) were reused where marked.

Verdict legend: KNOWN = stated in a source (or an obviously equivalent form). IMMEDIATE FROM X = one line from a named known theorem. NOT FOUND = no statement found.

---

## C1. Guess accuracy ≤ Φ(μ/2) under μ-GDP, reached by two Gaussians — **KNOWN**

- Dong, Roth, Su, "Gaussian Differential Privacy" (JRSS-B 2022), arXiv 1905.02383. Thm 2.7 proof: "T(M(S), M(S′)) = T(N(θ(S),σ²), N(θ(S′),σ²)) = G_{|θ(S)−θ(S′)|/σ}". Appendix (proof on p. 46 of arXiv v): "TV(N(0,1), N(ε,1)) = 1 − 2Φ(−ε/2)", i.e. TV = 2Φ(μ/2) − 1. — https://arxiv.org/pdf/1905.02383
- Kulynych, Gomez, Kaissis, du Pin Calmon, Troncoso, "Attack-Aware Noise Calibration for Differential Privacy" (NeurIPS 2024), arXiv 2407.02191. §2: advantage "η ≜ sup … 1 − β_φ − α_φ"; "The advantage η is a linear transformation of the maximum attack accuracy". Corollary G.2 / Eq. (51) for the Gaussian mechanism: "η⋆ = Φ(μ/2) − Φ(−μ/2) = 2Φ(μ/2) − 1", so accuracy = (1+η)/2 = Φ(μ/2). Cites Prop. 2.2 (Kairouz et al. 2015) for the (ε,δ) version. — https://arxiv.org/pdf/2407.02191
- Ertan, "Closed-Form Noise Calibration Against Membership Inference for Random-Allocation DP-SGD", arXiv 2610.09651 (Oct 2026): "Acc*(…) → Φ(µ/2)" (limit theorem) and "2Φ(s/2) − 1" as the TV of N(0,1), N(s,1). — https://arxiv.org/pdf/2610.09651
- Pure-DP analogues (UNVERIFIED in primary text this pass): Yeom et al. CSF 2018 membership advantage ≤ e^ε − 1; Humphries et al. accuracy ≤ e^ε/(1+e^ε); Kairouz–Oh–Viswanath 2015 hypothesis-testing region P_FA + e^ε P_MD ≥ 1 − δ (this one is in https://arxiv.org/pdf/1311.0776, read).
- What remains ours: only the machine-checked proof (and the "for every guess" quantifier over arbitrary measurable decision rules, which is the definition of TV).

## C2. AUROC ≤ Φ(μ/√2) under μ-GDP; N(0,1) vs N(μ,1) attains it — **IMMEDIATE FROM f-DP ROC domination + the classical binormal AUC formula; explicit DP statement NOT FOUND**

- The binormal ROC area is classical signal-detection theory: Chakraborty, RJafroc book, Eqn. 13.18: "A_z = Φ(a/√(1+b²)) = Φ(μ/√(1+σ²))"; with equal variances (b = 1) this is Φ(μ/√2). — https://dpc10ster.github.io/RJafrocBook/binormal-model.html (standard since Green & Swets 1966 / Dorfman & Alf 1969, UNVERIFIED in those primary sources).
- f-DP bounds the whole ROC: every test has TPR(α) ≤ 1 − G_μ(α) (definition of μ-GDP, DRS Def. 2.1/2.6). Integrating gives AUC ≤ ∫(1 − G_μ) = Φ(μ/√2). One line.
- DP papers that mention an AUROC bound only qualitatively: Kandpal et al. "User Inference Attacks on LLMs" (EMNLP 2024) App. F: the attack AUROC "is provably bounded as function of the parameters (ε, δ) (Kairouz et al., 2015)" — no formula. — https://arxiv.org/pdf/2310.09266
- Checked, no AUC formula found by grep of full text: Leemann et al. GMIP (NeurIPS 2023, https://arxiv.org/pdf/2306.07273); Gomez et al. "Gaussian DP for Reporting DP Guarantees in ML" (https://arxiv.org/pdf/2503.10945); Kulynych et al. 2024 (above); Kulynych & Honkela "On Choosing the μ Parameter in GDP" arXiv 2606.09582 (metrics: multiplicative advantage, precision at recall, privacy profile; no AUC) (https://arxiv.org/pdf/2606.09582); Ertan 2610.09651.
- What remains ours: the explicit DP statement "μ-GDP ⇒ AUROC ≤ Φ(μ/√2), tight" (and its proof that any score's AUC is the integral of a ROC dominated by 1 − G_μ, including ties). Expect a referee to call it folklore; cite the binormal formula.

## C3. Optimal (ε′,δ) profile of RR on h labels — **KNOWN (Kairouz–Oh–Viswanath Thm 3.3 with δ = 0; the composed mechanism there is exactly RR); in-between formula IMMEDIATE**

- KOV, "The Composition Theorem for Differential Privacy", ICML 2015 / IEEE T-IT 2017, arXiv 1311.0776 v4. Thm 3.3: "the class of (ε, δ)-differentially private mechanisms satisfies ((k − 2i)ε, 1 − (1 − δ)^k (1 − δ_i))-differential privacy under k-fold adaptive composition, for all i = {0, 1, . . . , ⌊k/2⌋}, where δ_i = Σ_{ℓ=0}^{i−1} C(k,ℓ)(e^{(k−ℓ)ε} − e^{(k−2i+ℓ)ε}) / (1 + e^ε)^k." Tightness: "we provide a set of mechanisms such that the privacy region under k-fold composition is exactly the region". The achieving mechanism (§6.1, Eqs. 17–18) with δ = 0 is binary RR: P̃0 = ((1−δ)e^ε/(1+e^ε), (1−δ)/(1+e^ε)) on {1,2}. Hockey-stick used: "d_ε̃(P0, P1) ≡ max_S {P0(S) − e^ε̃ P1(S)}". — https://arxiv.org/pdf/1311.0776
- Our general sum Σ_j C(h,j)·max(0, p^j(1−p)^{h−j} − e^{ε′}p^{h−j}(1−p)^j) is exactly d_{ε′} of the h-fold RR product (KOV §6.1 computation). For i = 1, KOV gives δ_1 = (e^{hε} − e^{(h−2)ε})/(1+e^ε)^h at ε′ = (h−2)ε; our formula (e^{hε} − e^{ε′})/(1+e^ε)^h for ε′ ∈ [(h−2)ε, hε] is the same sum with only the j = h term positive. IMMEDIATE.
- Heterogeneous version: Murtagh & Vadhan, TCC 2016, Thm 1.5 (UNVERIFIED wording; snippet only). — https://salil.seas.harvard.edu/resource/tcc2016-apdf
- Label-DP papers use the loose kε group bound, not this profile: LabelDP-Pro (Ghazi et al., ICLR 2024) §6: "We use group privacy (see e.g. Vadhan, 2017) for randomized responses"; "a user-level DP guarantee of (ε, δ) translates into an item-level DP guarantee of (ε/k, δ/ke^ε) by group privacy". — text read from the ICLR 2024 PDF copy (arXiv ID 2310.03634 UNVERIFIED). User-level RLHF paper arXiv 2502.17515: RR "to make it satisfy ε/m-DP, where m is the number of samples per user" (search snippet, UNVERIFIED in full text). — https://arxiv.org/pdf/2502.17515
- What remains ours: the reading "group of h labels = h-fold composition of RR" and its use as the annotator/user-level profile in label DP (no label-DP paper found that uses it); the formal proof.

## C4. Poisson cluster sampling, pure DP, ε′ = log(1 + q(e^ε−1)/(q + (1−q)e^{−κ})), exact for Laplace counting — **KNOWN in the without-replacement form (Bun et al. FORC 2022); Poisson form NOT FOUND stated but the same proof**

- Bun, Drechsler, Gaboardi, McMillan, Sarathy, arXiv 2007.12674 v2 (theorem numbers 5.1/5.2 in arXiv v2; 7/8 in the LIPIcs FORC 2022 version per earlier notes). Setting: "the sampling mechanism C_ℓ chooses a random subset I ⊂ [k] of size ℓ < k" (simple random sampling WITHOUT replacement of clusters); adjacency C′_i = C_i ∪ {x}; M is ε-deletion DP.
  - Thm 5.2 (upper): "ε′ ≤ ln(1 + (ℓ/k)/(ℓ/k + (1 − ℓ/k)e^{−(n_i+n_max)ε}) (e^ε − 1))".
  - Thm 5.1 (lower, matching when cluster sizes are equal): same formula with n_min; witness "M(S) = Σ_{x∈S} x + Lap(1/ε)" with C_1 = {1,…,1}, C_j = {−1,…,−1} (a Laplace sum/count query).
  - Thm 5.3 (abstract form): if a test distinguishes "C_i ∈ C_ℓ(P)" with ratio e^{ε′}, then "ε̃ ≥ log(1 + (e^{ε″} − 1) (ℓ/k)/(ℓ/k + e^{−ε′}(1 − ℓ/k)))" — this is our three-distribution formula with κ = ε′.
  - Proof of 5.2 is the R/P/Q decomposition: "conditioned on cluster 1 ∉ I, the distribution of outputs of M_C(P) and M_C(P′) are identical".
  - Poisson: only mentioned for sampling INSIDE a chosen cluster ("if each subject within the chosen clusters is sampled with probability r … approximately rε"). Clusters themselves are never Poisson-sampled. — https://arxiv.org/pdf/2007.12674
- Why our κ differs: under Poisson, R vs P differ only by the target's own cluster (κ = cε); under WOR the swap brings in another cluster, hence n_i + n_max.
- Related, other regime: Schuchardt et al. NeurIPS 2024 (group of independently sampled records; tight Gaussian dominating pairs), https://arxiv.org/abs/2403.04867; Schuchardt et al. ICML 2025 structured (series → subsequence) sampling, element-level privacy, Thm 4.4 effective rate ρ·r, https://arxiv.org/html/2502.02410v3; Jiang et al. PVLDB 2025 (group privacy under subsampling), https://arxiv.org/abs/2408.09943 (all from earlier notes).
- What remains ours: Poisson (independent inclusion) cluster version with explicit κ = cε, its exactness for Laplace counting, and the abstract (R,P,Q; ε, κ) lemma stated as an upper bound. Small step from Bun et al.; must be cited as such.

## C5. Record-level guarantee under user-level Poisson sampling — **IMMEDIATE (both parts); and the "ε is not amplified" remark is CONTRADICTED by known results**

- Part 1, (ε, q·δ): Balle, Barthe, Gaboardi, "Privacy Amplification by Subsampling" (NeurIPS 2018), arXiv 1807.01647, after Thm 2: "applying joint convexity directly … yields a weaker bound which implies amplification for the δ privacy parameter, but not for the ε privacy parameter." Same mixture with common component R. — https://arxiv.org/pdf/1807.01647
- Part 2, (2ε₁, δ₁(1+e^{ε₁})): group privacy of size 2 (Vadhan 2017 Lemma 2.2) applied to the add/remove-user guarantee: record change = remove user, add modified user. Chua et al. (COLM 2024) Prop. 1 states the same group-privacy formula (from earlier notes, `post_training_dp.md`).
- Adversarial point: ε CAN be amplified. With per-user clipping to C, ‖v‖, ‖v′‖ ≤ C, so the record change is a user-level substitution, and R (user absent) is within distance C of both P and Q. Balle et al. Thm 2 (advanced joint convexity) "D_{α′}(µ‖µ′) = η D_α(µ1‖(1 − β)µ0 + βµ′1)" then gives ε′ = log(1 + q(e^ε − 1)) with δ computed against the mixture; the tight Poisson-substitution dominating pair is in Schuchardt et al. NeurIPS 2024 Thm 3.8 with K+ = K− = 1 (from earlier notes). The amplification is lost only when the not-sampled output R is far from P (e.g. Bun et al. clusters with large κ), not in clipped ULS.
- Record-level guarantee of ULS itself is not stated in Chua et al. or Charles et al. (earlier notes, `privacy_units.md` Q1). NOT FOUND as a stated theorem, but it is the user-substitution guarantee.
- What remains ours: little. Restate as "record-level ≤ user-substitution guarantee"; drop or qualify "ε is not amplified".

## C6. Matrix mechanism with weighted participation — **0/1 version KNOWN; weighted (real/integer W_u) version NOT FOUND, IMMEDIATE FROM the same Cauchy–Schwarz proof**

- Correlated-noise monograph (Pillutla, Upadhyay, Choquette-Choo, Dvijotham, Ganesh, Henzinger, Katz, McKenna, McMahan, Rush, Steinke, Thakurta), arXiv 2506.08201 (Jun 2025). Lemma 3.15: "(a) … sens(C, Π, m)² ≤ max_{π∈Π} Σ_{t,τ∈π} (CᵀC)[t, τ]. (b) Suppose that min_{t,τ∈π} (CᵀC)[t,τ] ≥ 0 for all π ∈ Π … sens(C, Π)² = max_{π∈Π} Σ_{t,τ∈π} (CᵀC)[t, τ]." Def. 3.13 adjacency: rows "contributed by one data point" (0/1 participation). Grep for weight/multiplicity in a step found nothing. User level: "it is also possible to promote example-level DP guarantees to user-level DP guarantees by using generic group privacy reductions [Vadhan, 2017, Lemma 2.2]". — https://arxiv.org/pdf/2506.08201
- Choquette-Choo et al. ICML 2023 Cor. 2.1/Eq. 3; NeurIPS 2023 (BandMF) Eq. 5; Kalinin–Lampert NeurIPS 2024 bound "holds even with equality if all entries of CᵀC are non-negative"; McMahan–Xu–Zhang BLT (EMNLP 2024 Industry) Eq. 6 "sens = ζ max_π ‖C u(π)‖₂ when C ≥ 0", Remark 3.2 lower bound ‖C u(π*)‖₂ for any C (all from earlier notes `correlated_noise.md`, read in full there).
- Partial DP (Ghazi, Kumar, Manurangsi, Steinke, ITCS 2023) Thm 11: one Gaussian projection mechanism "simultaneously satisfies ½ε²-zCDP and ε₀-∇₀CDP" — one noise, two adjacency levels. — https://arxiv.org/pdf/2209.04053
- What remains ours: weights W_u(t) ≥ 0 (multiplicity/sampling weights) in place of indicators u(π), the fixed known pattern (no max over Π), and the "one noise, one μ per grouping" statement for arbitrary overlapping groupings.

## C7. One run, audit value Δ_j/σ per adjacency — **IMMEDIATE FROM DRS Thm 2.7 (Gaussian is exactly (Δ/σ)-GDP); multi-unit audit NOT FOUND**

- DRS Thm 2.7: "ξ ∼ N(0, sens(θ)²/µ²). Then, M is µ-GDP", with trade-off exactly G_{|θ(S)−θ(S′)|/σ}; so the best audit for relation j is Δ_j/σ. — https://arxiv.org/pdf/1905.02383
- Andrew et al. ICLR 2024 Thm 3.3: the one-shot user-level estimate converges to "the exact ε of the Gaussian mechanism" (user level only; an estimate, not a bound). — https://arxiv.org/pdf/2302.03098
- Kandpal et al. EMNLP 2024: example-level DP "can somewhat mitigate user inference" but fails at ε = 32 (earlier notes) — empirical version of "record-level audit cannot certify user-level". — https://arxiv.org/pdf/2310.09266
- Steinke–Nasr–Jagielski NeurIPS 2023 avoid group privacy by independent canaries ("Naïvely, analyzing the addition or removal of multiple data elements would rely on group privacy"). — https://arxiv.org/pdf/2305.08846
- Searches (2025–2026: UniAud 2507.04457, Aketi et al. 2609.13499 user-level PE auditing, Mitchell et al. 2606.10481) found no audit of several units in one run with a bound per unit. UniAud content UNVERIFIED.
- What remains ours: the explicit per-relation statement (k records ⇒ 1/σ vs k/σ, all at once) and the formal proof; mathematically trivial.

## C8. Multi-stage pipeline, user-level cost = composition over stages touching the user — **KNOWN (personalised DP); δ form IMMEDIATE FROM KOV Thm 3.3 (i = 0)**

- Ebadi, Sands, Schneider, "Differential Privacy: Now it's Getting Personal" (POPL 2015). Sequential: "if Q1 and Q2 are E1 and E2-differentially private … they yield a λx.E1(x) + E2(x)-differentially private query". Selection principle: "If Q is E-differentially private, then Q ∘ select_A is E[r ↦ 0 | r ∉ A]-differentially private … a query which operates on A is perfectly private for individuals outside of A". Generalised parallel principle: "E(r) = E_i(r) if r ∈ R_i". — https://ebadi.github.io/Publications/POPL2015.pdf
- Feldman & Zrnic, "Individual Privacy Accounting via a Rényi Filter" (NeurIPS 2021), arXiv 2008.11193: adaptive version; they note "Ligett et al. [26] tightens individuals' personalized privacy loss by taking into account subsets of analyses in which an individual does not participate. Our work naturally captures this setting while allowing full adaptivity." [26] = Ligett, Peale, Reingold, "Bounded-leakage DP", FORC 2020. — https://arxiv.org/pdf/2008.11193
- δ = 1 − Π(1 − δ_s): KOV Thm 3.3 at i = 0 gives (kε, 1 − (1 − δ)^k); heterogeneous analogue in KOV/Murtagh–Vadhan (UNVERIFIED for the exact heterogeneous δ wording). — https://arxiv.org/pdf/1311.0776
- Single-stage case (max ε_s, max δ_s) = parallel composition (McSherry, PINQ, SIGMOD 2009; UNVERIFIED primary read this pass). Wu et al. ICLR 2024 setting as before.
- What remains ours: the user-level (not record-level) phrasing for LLM pipelines and the formal proof; cite Ebadi et al. as the cleanest source.

## C9. Partition-based private prediction, user-level sensitivity = τ × record-level; hashing users gives τ = 1 — **KNOWN**

- Papernot et al., PATE (ICLR 2017), arXiv 1610.05755, abstract: "multiple models trained with disjoint datasets, such as records from different subsets of users". ICLR 2018 (scalable PATE), arXiv 1802.08908: "multiple teachers are trained on disjoint sensitive data (e.g., different users' data)". — https://arxiv.org/pdf/1610.05755, https://arxiv.org/pdf/1802.08908v1
- Boenisch et al., "Individualized PATE" (PoPETs 2023) Prop. 2 (Upsampling Sensitivity): "Let u_d ∈ N be the number of duplicates of d … the individual sensitivity of the vote count, regarding d, in upsampling PATE is Δ_{upsampling,d} = u_d." Same statement with u_d = τ (number of teachers a unit touches). — https://petsymposium.org/popets/2023/popets-2023-0010.pdf
- What remains ours: only the explicit transfer to DP-ICL / PromptPATE / private-evolution votes and the formal proof.
