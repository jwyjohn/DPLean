# Referee check of round 13: a second moment bound for importance sampling with correlated noise (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that chose the targets and coordinates this work. The candidates under review came from a search by a different model (gpt-6.3-astra); the Lean proofs were written later by that model. The work belongs to round 15; the title and the file name keep the numbering of round 13. The scouting notes and brief files that the review names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. A short list of the claims is `reviews/claims_scan15.md`; the claim names of the review differ from the theorem names of the final text (section 3.17 of `README.md`). Claims that are not in the final text were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan13_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. Where the review reads the code of a public program, that is the reviewer's reading of the source pages (the program was not run); this repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

Programs (all mine): `scratch/night13/opus_s13_secondmoment/{small_mix,settings,cert,extra}.py`, outputs `small.out`, `settings.out`, `band.out`. Source notes: `source_notes.md`.

## Short verdict

- The inequality is **correct**. The two counts 391,192,272 and 563,694 are **reproduced**.
- It answers the printed question in form. It does **not** help in the experiment that stands directly before the question (§7.2, 256 bands, 7000 modes). There the new term alone is about 7 times the target. The gain is zero.
- In the scout's example the true forward divergence at σ = 0.42 is 4.71·10⁻¹⁰ (± 1.4 %). The scout's threshold is b = 4·10⁻¹⁰. The test with 563,694 draws would therefore almost surely **reject**. My one run gave 4.78·10⁻¹⁰.
- The deterministic corollary is the better result. In that example it gives 6.8·10⁻¹⁰ with no sampling. The sampling test can only certify about 2b.

## 0. What the source prints (written before the note was opened)

I read the pages through a page tool that restates the text. I did not see the raw page.

arXiv 2611.17596, "Tractable Importance Sampling for Monte Carlo Privacy Accounting", Galen Andrew and Arun Ganesh, 12 November 2026. Only v1 exists on 30 December 2026.

- **Pair (§2.1, §3).** Q = N(0, σ²I). P = (1/T) Σ N(c_i, σ²I). A footnote allows weights π_i. κ = max ‖c_i‖²/σ² (Eq. 3).
- **Proposal (Eq. 4).** R = (1/T) Σ N(α c_i, σ²I), α > 1. The reverse direction uses the factor 1−α.
- **Estimator (Eq. 5).** Y = (1 − e^ε Q/P)₊ · P/R under R. Its mean is δ.
- **Lemma 1.** For α > 1, both directions: Y ≤ B(α) = (α−1)^{α−1} α^{−α} exp(κ(α²−α)/2 − (α−1)ε). The bound is tight for T = 1.
- **Sample count (§4, §7).** Chernoff in KL form for variables in [0, B]. n = ln(1/δ)/KL(δ/B ‖ 2δ/B). The factor is τ = 2 and the failure probability is q = δ.
- **§7.1.** The authors compare the empirical variance with Bδ. They use the fact that a variable in [0, B] with mean δ has variance at most Bδ.
- **Open question (end of §7.2).** They point to a lower tail bound of Maurer (2003), which needs only E Y². They say that E Y² ≤ Bδ gives back the present rate. They leave a provable bound on the average E_R Y² to future work. They ask for no special form.

## 1. Does the scout answer the printed question?

Yes, in form. It is a proved bound on E_R Y² for the printed proposal and any mixture.

The first part, Bδ, is **already in the source**, and the source's count already has that rate. In the limit the KL count is ln(1/q)·B/(0.307 b). The scout's rule with F = 1 is 4B ln(1/q)/b, which is 23 % **worse**. So the whole gain is the factor F = c + d/(2b), that is, the second part only. The scout's note does not say this clearly.

## 2. Proof, line by line

Notation: A = e^ε, L = Σπ_i r_i, D = dR/dQ, u_i = π_i r_i/L, H = Σu_i², J = Σπ_i r_i^a / L^a.

| Step | Check |
|---|---|
| D ≥ e^{−Ka(a−1)/2} Σπ_i r_i^a | Right. The exponent of term i is a⟨v_i,z⟩ − a²‖v_i‖²/2. |
| J ≥ 1 | Jensen, needs Σπ_i = 1. |
| J ≥ p*^{1−a} Σu_i^a | Right, since π_i r_i^a = π_i^{1−a}(π_i r_i)^a. |
| a ≥ 2: Σu_i^a ≥ H^{a−1} | Jensen with weights u_i. Right. |
| 1 < a < 2: Σu_i^a ≥ H^{a/2} | Right, since u_i² ≤ H. The power a/2 is the right one (one large u_i, many small). |
| Exponent max(a−1, a/2) | Right in both ranges. |
| max (x−A)/x^a = (a−1)^{a−1}/(a^a A^{a−1}) at x = aA/(a−1) | Right. It gives Y ≤ B/J. |
| Part H ≥ h costs ≤ B c δ | Right: E_R Y² = E_Q[Y (L−A)₊]. |
| W = L²(1−H), (L−A)₊ ≤ 27L⁴/(256A³) | Right. Maximum at x = 4A/3: (A/3)·81/(256A⁴) = 27/(256A³). |
| Part H < h costs ≤ B·27M/(256A³(1−h)²) | Right. |
| Count 4BF ln(1/q)/b | Right. The optimum at δ = 2b gives b/(4BF). It is monotone for δ ≥ 2b. |

No gap found. The step uses A > 0 only, not ε ≥ 0.

**Attempt to refute.** Trapezoid grids, 2 to 6 modes, unequal weights, a from 1.05 to 4.3, ε from 0 to 6, h optimised on a grid. 1500 mixtures in dimension 1, 250 in dimension 2, 50 in dimension 3. Then a local search (12 starts in dimension 1, 4 in dimension 2). Largest ratio of E_R Y² to B·(cδ + d): random 0.884, 0.874, 0.657; after the search **0.949** (dimension 1) and 0.866 (dimension 2). No violation.

## 3. Is the bound useful?

"True" is my simulation (100,000 to 200,000 draws; 20,000 for the last rows). M uses the circular extension, as in the note. ε = 10 in all rows. All rows except the last two are settings of Table 1. My δ at the printed (rounded) σ differs a little from the printed δ.

| T, σ | δ | B·δ | B(cδ+d), best h | true E Y² | new/true | gain in E Y² | gain in count |
|---|---|---|---|---|---|---|---|
| 10, 0.44 | 2.6e−6 | 2.4e−9 | 3.3e−10 | 5.2e−11 | 6.3 | 7.3 | 7.7 |
| 10, 0.57 | 7.4e−11 | 7.4e−17 | 2.9e−17 | 7.8e−20 | 369 | 2.6 | 3.6 |
| 100, 0.40 | 7.3e−7 | 3.8e−9 | 8.1e−11 | 1.2e−11 | 6.8 | 46 | 50 |
| 100, 0.49 | 9.7e−11 | 7.9e−15 | 1.3e−16 | 6.3e−19 | 204 | 62 | 88 |
| 1000, 0.35 | 1.3e−6 | 4.6e−8 | 8.1e−10 | 1.3e−10 | 6.4 | 56 | 62 |
| 1000, 0.42 | 4.7e−10 | 1.0e−12 | 1.7e−15 | 7.0e−17 | 25 | 600 | 770 |
| 10, 100, 1000 at σ = 0.32, 0.27, 0.25 | 0.004 to 0.011 | – | larger than Bδ by 10³ to 10⁷ | – | – | none | 0.76 to 0.80 (a loss) |
| **7000, 256 bands, 0.40** | 1.5e−9 (± 24 %) | 7.7e−12 | 4.3e−11 | 2.5e−15 (± 37 %) | 17,000 | **none** (0.18) | **none** (0.82) |
| 7000, 256 bands, 0.35 | 4.1e−7 (± 12 %) | 1.4e−8 | 2.3e−6 | 4.9e−11 | 47,000 | none | none |

The scout's rule uses min{…}, so a value below 1 in the last column is only the loss of the factor 4 against the KL count.

**The 256-band row is the important one.** It is the paper's one realistic experiment. I rebuilt the column by minimising ‖A C⁻¹‖_F²‖c‖² for n = 7000. My optimiser stopped after 10 iterations, so the column is approximate. My δ agrees with the printed 1.2·10⁻⁹ within the simulation error, and my KL count agrees (2.9·10⁸ at b = 1.2·10⁻⁹). At h → 0 the term d is already 8.3·10⁻⁹, that is 7 times b, so F ≥ 3.5. The reason: neighbouring columns have correlation 0.88. The posterior mass is then spread over neighbours, H is small, and the pair sum is not a rare event.

With other optimised columns at T = 7000, σ = 0.40, b chosen as half of the deterministic bound U of point 5, the gain in the count falls with the number of bands: 32 (4 bands), 5.8 (8), 2.8 (16), 1.8 (64). For 256 bands at larger σ (0.45, 0.50, 0.60) it is 1.6, 1.2 and 0.9. **The bound is for short correlation.**

**Can M be computed?** Yes. M = Σ_{i≠j, k≠l} π_iπ_jπ_kπ_l exp(⟨v_i,v_j⟩+⟨v_i,v_k⟩+⟨v_i,v_l⟩+⟨v_j,v_k⟩+⟨v_j,v_l⟩+⟨v_k,v_l⟩).
- General Gram matrix: O(T⁴) direct. This is not possible at T = 7000.
- Toeplitz columns with nonnegative entries and uniform weights: the circular extension gives an upper bound. Fix one index and use one FFT for each second index. Cost O(T² log T): a few seconds at T = 7000. My FFT formula agrees with a brute-force sum at T = 10. The circular value is 34 to 36 % above the truncated one at T = 10. For T much larger than the number of bands the difference should be small.
- So cost is **not** the obstacle for the paper's sizes. Size of M is.

## 4. The headline numbers

Rebuilt with 40 digits: B = 0.002218871467, M = 29.670929, c = 4.47856·10⁻⁴, d = 5.809·10⁻¹³, F = 0.00117398536.

- 391,192,272 = KL-Chernoff for the range [0, B] (the paper's rule, b = q = 4·10⁻¹⁰, factor 2).
- 563,694 = the one-sided second moment inequality (Maurer), same b, same q, same factor 2.

The comparison is fair: same error probability and same target. The setting is **not** specially invented: (T, σ, ε) = (1000, 0.42, 10) with these coefficients is the last row of Table 1, printed count 3.9·10⁸. But it is the row with the **largest** gap in the table. The note calls it "my example" and does not say this. At other settings of the paper: gain 62 (T = 1000, σ = 0.35), 50 (T = 100, σ = 0.40), 3.6 (T = 10, σ = 0.57), none (256 bands).

**Problem with the example.** A long run (1.5 million draws) gives δ = (4.71 ± 0.07)·10⁻¹⁰ at σ = 0.42. This is **above** b = 4·10⁻¹⁰. (The table prints 3.6·10⁻¹⁰ for a rounded σ.) The test accepts only if the average is ≤ b. With 563,694 draws the standard error is 0.11·10⁻¹⁰, so b is about 6 standard errors below the mean. One full run gave 4.78·10⁻¹⁰: rejected. The count is "sufficient" for the error probability only. A usable threshold is b ≈ 5·10⁻¹⁰ to 5.5·10⁻¹⁰, with 388,000 to 332,000 draws, and it certifies 1.0·10⁻⁹ to 1.1·10⁻⁹. That is **weaker** than the deterministic certificate below.

## 5. The deterministic certificate

Claim: for this comparison pair both hockey-stick divergences at ε = 10 are below 8·10⁻¹⁰, with no sampling. **Correct.**

- On H ≥ r some u_i ≥ r, since H ≤ max u_i. So L ≤ π_i r_i/r and (L−A)₊ ≤ Σ(π_i r_i/r − A)₊. On H < r use the pair term. Right.
- The closed form with Φ is right, and it increases with the norm.
- My values at r = 0.92: exact Φ gives **6.842·10⁻¹⁰**; Mills bounds give **7.477·10⁻¹⁰**; the pair term is 4.58·10⁻¹¹. With the rounded constants of the note (5.875, 8.257, 2.449, M < 30) I get 7.68·10⁻¹⁰ < 7.8·10⁻¹⁰ by hand. The best r gives 6.72·10⁻¹⁰, which is 1.43 times the true δ.
- Reverse: log bound −1710.8. Right.
- I checked the constants. I did not run the scout's rational program.

The same bound U in other settings of Table 1, as a multiple of δ: 1.7 (1000, 0.35), 1.7 (100, 0.40), 2.4 (100, 0.49), 2.5 (10, 0.44), 7.5 (10, 0.57). Useless at the three large-δ settings. For 256 bands at σ = 0.40: 13 times δ.

**Consequence.** The sampling test certifies 2b with b > δ. Where the second moment bound gives a gain of 50 or more, U is at most 2.4 δ. So in the tested settings the sampling step is almost not needed where the new sampling bound helps. The reason is simple: one mode dominates. At (1000, 0.42) the one-mode part alone is 4.73·10⁻¹⁰.

## 6. Prior art

| Item | Status | What I read |
|---|---|---|
| E Y² ≤ Bδ and its rate | KNOWN | in the source, §7.1 and §7.2 |
| Count from a second moment bound | KNOWN | Wang et al. 2304.07927, Theorem 13: m ≥ (2ν/Δ²) log(τ/δ). With ν = 2BFb, Δ = b it is exactly the scout's rule. Also Maurer, named by the source. |
| Second moment bounds for an importance sampler in privacy accounting | PARTLY KNOWN | Wang et al., Corollary 22 and Theorem 23: other tilt, Poisson composition |
| Closed form of M | KNOWN type | Schuchardt and Kalinin 2601.21636, Lemma 3.2: the same sum over tuples of Gram exponentials, for integer Rényi order, with a dynamic program for banded matrices |
| The split by H and the bound B(cδ + d) | NOT FOUND | – |
| The deterministic bound U | NOT FOUND as stated; FOLLOWS EASILY (one large term plus pairs) | – |

**The scout does not cite 2601.21636** (v4 of 6 November 2026, accepted at NeurIPS 2026). It gives sampling-free accounting for the same mechanism (random allocation, banded matrices). It must be cited. I compared only with integer orders: from E L², E L³, E L⁴ and the scalar maximum the best bound at (1000, 0.42) is 5.9·10⁻⁹, about 9 times weaker than U; at (100, 0.49) it is 7.2·10⁻¹⁰, 3 times weaker. I did not run their accountants. Their conditional composition or higher orders may do better.

Search: arXiv history of the source (v1 only); OpenAlex (0 citing works); web searches on the topic; Zenodo (0 records for the two terms together); the commit titles of the public JAX Privacy library (importance sampling module added on 14 October 2026, sampling-free reverse bound on 27 October 2026; no title about second moments).

## 7. Value and collision

Importance **medium**, not high. For short correlation (up to about 8 bands) and small δ the bound U gives a certificate without sampling, which is useful. For long bands, which matrix factorisation training prefers, both bounds fail at the paper's operating point. Collision risk **medium to high**: the authors name the tool, ask for the bound, and maintain active code.

## 8. Lean

A clean abstract statement exists. It needs no Gaussian measure. I recommend it with **medium to low priority**, with U as the headline and the second moment as the second theorem. Do not formalise the number 8·10⁻¹⁰: a 1000-term circular sum and normal tails cost much and add little.

**Pointwise lemma.** Let ι be a finite type, π, x : ι → ℝ, π_i > 0, π_i ≤ p, Σπ_i = 1, x_i > 0, A > 0, a > 1. Put
L = Σπ_i x_i, S = Σπ_i x_i^a, W = L² − Σ(π_i x_i)², β = (a−1)^{a−1}/(a^a A^{a−1}), g = max(L − A, 0). Then
1. g ≤ β S.
2. For 0 < h < 1: g² ≤ β S ( p^{a−1} h^{−max(a−1, a/2)} g + 27 W²/(256 A³ (1−h)²) ).
3. For 0 < r < 1: g ≤ Σ_i max(π_i x_i/r − A, 0) + 27 W²/(256 A³ (1−r)²).

**Theorem 1 (second moment).** Let Q be a measure on Ω. Let x_i : Ω → ℝ and D : Ω → ℝ be measurable, x_i > 0, D > 0, k ≥ 0 and D ≥ e^{−k} Σπ_i x_i^a pointwise. Let L and W² be Q-integrable, δ = ∫ g dQ, M = ∫ W² dQ. Then g²/D is integrable and
∫ g²/D dQ ≤ e^k β · min( δ, p^{a−1} h^{−max(a−1,a/2)} δ + 27M/(256A³(1−h)²) ).
(For the paper: k = Ka(a−1)/2, D = dR/dQ, and ∫ g²/D dQ = E_R Y².)

**Theorem 2 (no sampling).** With the same data (D not needed) and 0 < r < 1:
∫ g dQ ≤ Σ_i ∫ max(π_i x_i/r − A, 0) dQ + 27M/(256A³(1−r)²).

**Theorem 3 (Gaussian instance).** E a finite-dimensional real inner product space, Q = `stdGaussian E`, x_i(z) = exp(⟨v_i,z⟩ − ‖v_i‖²/2). Then W = Σ_{i≠j} π_iπ_j x_i x_j, W² is integrable, and
M = Σ_{i≠j} Σ_{k≠l} π_iπ_jπ_kπ_l exp(⟨v_i,v_j⟩+⟨v_i,v_k⟩+⟨v_i,v_l⟩+⟨v_j,v_k⟩+⟨v_j,v_l⟩+⟨v_k,v_l⟩).

**Proof.**
- (S1) For y > 0, b > 1: y − A ≤ (b−1)^{b−1}/(b^b A^{b−1}) y^b. Put y₀ = bA/(b−1). Bernoulli gives (y/y₀)^b ≥ 1 + b(y/y₀ − 1) = (b−1)(y−A)/A. Rearrange. With b = 4 the constant is 27/(256A³).
- (S2) L^a ≤ S by the power mean inequality with weights π_i. With (S1), b = a: item 1.
- (S3) Put u_i = π_i x_i/L, H = Σu_i². Then Σu_i = 1, 0 < H ≤ 1, W = L²(1−H).
- (S4) S = Σπ_i^{1−a}(π_i x_i)^a ≥ p^{1−a} L^a Σu_i^a.
- (S5) If a ≥ 2: Σu_i·u_i^{a−1} ≥ H^{a−1} (power mean, weights u_i, exponent a−1 ≥ 1). If a < 2: t_i = u_i²/H lies in [0,1], so t_i^{a/2} ≥ t_i, and the sum gives Σu_i^a ≥ H^{a/2}.
- (S6) Case H ≥ h: Σu_i^a ≥ h^{max(a−1,a/2)}, since h ≤ 1. So L^a ≤ p^{a−1} h^{−max} S. With (S1): g ≤ β p^{a−1} h^{−max} S. Multiply by g.
- (S7) Case H < h: W ≥ (1−h)L² ≥ 0, so L⁴ ≤ W²/(1−h)². With (S1), b = 4: g ≤ 27W²/(256A³(1−h)²). Multiply by item 1.
- (S8) Item 3. Case H ≥ r: H ≤ max u_i, so some i has π_i x_i ≥ rL. Then g ≤ max(π_i x_i/r − A, 0). Case H < r: as in (S7).
- (S9) Theorem 1: divide items 1 (times g) and 2 by D, use S/D ≤ e^k, integrate. g ≤ L gives integrability of the right side. Theorem 2: integrate item 3; max(π_i x_i/r − A, 0) ≤ L/r is integrable.
- (S10) Theorem 3: expand W². Each product of four factors is exp(⟨w,z⟩ − ‖w‖²/2)·exp(Σ_{s<t}⟨v_s,v_t⟩) with w the sum of the four shifts. The first factor has integral 1.

**Minimum deliverable.** The pointwise lemma, Theorem 1 and Theorem 2. This keeps the content. Theorem 3 is a cheap and valuable addition, because it makes M explicit.

**Lines (estimate).** Pointwise lemma 130 to 180, Theorems 1 and 2 80 to 120, Theorem 3 80 to 120. Total 300 to 420. A link to `hockeyStick` for the mixture: 80 to 150 more. The scout's 600 to 900 is not needed for the abstract form. The Lean cost is acceptable; the value is the limit.

**Library lemmas.** `mixLR`, `integrable_mixLR`, `integral_mixLR` in `DPLean/OneDirection/Kahane.lean` (use a one-point index type for (S10)); `hockeyStick`, `hockeyStick_le_iff` in `DPLean/OneDirection/RandomShift.lean`. Mathlib: `one_add_mul_self_le_rpow_one_add` for (S1), `Real.rpow_arith_mean_le_arith_mean_rpow` for (S2) and (S5).

**Honest text for a docstring.** Say that the bound can be larger than Bδ, and that it is so for strongly overlapping modes (256 bands, 7000 modes, σ = 0.40).

## Verdict table

| Claim | Correct? | Status | Importance | Collision risk |
|---|---|---|---|---|
| E_R Y² ≤ B·δ | yes | KNOWN (source) | – | – |
| E_R Y² ≤ B(cδ + d) | yes | NOT FOUND | medium | medium to high |
| "Useful bound" as asked | in part: gain 4 to 770 at small δ and short bands; none for 256 bands | – | – | – |
| 391,192,272 → 563,694 | arithmetic yes; the test would reject at this b | count rule KNOWN | small | – |
| Certificate below 8·10⁻¹⁰, both directions | yes | NOT FOUND; FOLLOWS EASILY | medium | medium |
| Closed form of M | yes | KNOWN type (2601.21636) | – | – |
| Importance "high" (scout) | too high; I say medium | – | – | – |

## Not checked

- The raw text of the source (I used a page tool). The proof of Lemma 1 beyond my own derivation of B; Lemmas 2 and 3 of the source.
- The exact optimised 256-band column of the library (mine is an approximation).
- The accountants of 2601.21636, their code, and pages after the first 100,000 characters. 2502.08202, 2602.17284, 2609.01944 and 2412.16802 were not opened.
- arXiv listings of November and December 2026: the arXiv query page did not answer or refused (too many requests). Only web searches. OpenReview, ePrint, Google Scholar, Project Euclid, Semantic Scholar: not checked. pith.science returned an empty page.
- The reduction from adaptive training to the pair. Several epochs (more than one participation).
- The scout's scripts were read in part and not run. No Lean was run.

Order of work: I read the source and wrote `source_notes.md` before I opened the scout's note; the task message had already told me the scout's claims.
