# Prior-art check: "remove dominates add" (Conjecture 12 of Lebeda et al.)

> **Correction, 2026-12-23.** This note is out of date in one point: Conjecture 4.3 of 2403.17673 and Conjecture 12 of 2405.20769 both have an earlier public proof with Lean code (SOTA project of Continuable Intelligence, 5 December 2026). See `prior_art_single_crossover.md`.

Date of check: 2026-12-22. Checker: Opus 5.6 subagent.

**Claim checked (C12).** arXiv 2405.20769, Conjecture 12. For the Poisson-subsampled Gaussian, for all k, γ, σ and all ε ≥ 0:
H_{e^ε}(P^k ‖ Q^k) ≥ H_{e^ε}(Q^k ‖ P^k), with P the mixture and Q pure noise.

**Stronger claim (S).** N = N(0, s²I_d), M = π * N, any π. Then H_{e^ε}(M ‖ N) ≥ H_{e^ε}(N ‖ M) for all ε ≥ 0.

In this note "remove" means mixture first, (M ‖ N). "Add" means (N ‖ M).

## 1. Verdicts

| Question | Verdict | Confidence |
|---|---|---|
| Q1. C12 proved, disproved, or partly proved by a work that addresses it | **NOT FOUND** | High for indexed citing papers. Medium for work from the last weeks. |
| Q1b. Substitution version (Section 8 of the same paper) | **NOT FOUND** | Medium-high |
| Q2. "Remove dominates add" in another form | **PARTIAL.** Hockey-stick: k = 1 only. Rényi: all k for Poisson. Rest: numerical remarks. | High |
| Q3a. Ehrhard (or a similar tool) used in DP accounting | **NOT FOUND** | Medium-high |
| Q3b. Key lemma "convex function of a Gaussian vector = convex function of one Gaussian, in law" | **FOUND** in mathematics | High |
| Q3c. Rényi form of (S) | **PARTIAL.** Quick corollary of a known theorem. No paper found that states it. | High for the theorem. The corollary is my own derivation. |
| Q3d. Same comparison in ROC or option-pricing literature | **NOT FOUND** | Low-medium. Search was shallow. |
| Q4. Ehrhard, Gaussian isoperimetry, Prékopa–Leindler in Lean | **FOUND** in public GitHub repos, not in Mathlib | High that the files exist. I did not build them. |
| Q4b. The same in Isabelle or Rocq | **NOT FOUND** | Medium |

**What looks new:** the hockey-stick inequality for k ≥ 2, the extension to any π, and the use of Ehrhard for DP accounting.

**What is not new:** Ehrhard's inequality, its Lean proof, the one-Gaussian representation lemma, the k = 1 case, and the Rényi order for Poisson subsampling.

## 2. Closest works

| Work | What it proves | What it does not cover |
|---|---|---|
| Lebeda, Regehr, Kamath, Steinke, arXiv 2405.20769 (v2, April 2025; no v3) | Proposition 11: the order can fail after composition for some mechanisms (randomized response and Laplace examples). States C12 as a conjecture. Reports a parameter search with no counterexample. | C12 itself. Section 8 says the substitution version is likely if C12 holds, and false if C12 fails. |
| Zhu, Dong, Wang, arXiv 2106.08567 | Proposition 30: for one Poisson-subsampled step, H_α(mixture, Q) bounds both directions for α ≥ 1. Theorem 11 treats add and remove separately. | k ≥ 2. They say the regions α > 1 and α < 1 mix under composition. |
| Mironov, Talwar, Zhang, arXiv 1908.10530 | Theorem 5: D_α((1-q)P+qQ ‖ Q) ≥ D_α(Q ‖ (1-q)P+qQ) for α ≥ 1, if an involution swaps P and Q. Corollary 7: the Gaussian case. Rényi divergence adds over steps, so this gives the Rényi order for all k. | Hockey-stick order. Rényi order does not imply it. Mixtures not built from one swap (random allocation, group-level). |
| Steinke, arXiv 2210.00597 | Theorem 35: one-step Rényi bound of the add direction by a maximum of two remove-type terms, for general P, Q. | Hockey-stick order. |
| Koskela, Jälkö, Honkela, arXiv 1906.03049 | Lemma A.9, Corollary A.10: identity between the two privacy loss distributions. Appendix B.2 says this "supports the numerical observation" that remove is larger. | A proof. It is a heuristic remark. |
| Feldman, Shenfeld, arXiv 2502.08202 | Random allocation. Theorems 4.6, 4.8, 4.9 bound each direction separately. After 4.6 and after 4.9 they say numerics "seem to indicate" that remove is larger. | A proof of the order. A footnote says an earlier version wrongly used the remove bound for both directions. |
| Schuchardt, Kalinin, arXiv 2601.21636 | Matrix mechanisms with random allocation. Lemma 4.2 (remove, exact) and Lemma 4.4 (add, bound). Appendix A.4.2: remove was larger in their experiments. | A proof of the order. |
| Che, Xu, arXiv 2609.01944 | Theorem 3.2: Rényi order between negatively associated samplers and Poisson, remove only, integer α ≥ 2. Proposition 7.1: add side, k = 1, asymptotic. | Open problem O5 asks for a finite-parameter add-side version. |
| Ganesh, arXiv 2401.10294 | Theorems 3.1 and 3.3: exact mixture-of-Gaussians pairs for group-level DP-SGD. | Computes both directions and checks both. No order. |
| Choquette-Choo et al., arXiv 2410.06266 | Lemma 3.2: dominating pair for balls-in-bins with correlated noise. | Takes the worse of the two directions. No order. |
| Feldman, Shenfeld, arXiv 2602.17284 | Numerical accounting for subsampling and random allocation. Says the remove profile is "typically larger". | A proof of the order. |

Other checked works that keep both directions or symmetrize: Dong–Roth–Su (1905.02383), Bu et al. (1911.11607), Wang et al. (2310.19973), Koskela et al. (2006.07134, 2102.12412), Schuchardt et al. (2403.04867, 2502.02410), Dong et al. (2503.03043), Chua et al. (2403.17673, 2412.16802, JPC 998), van Dijk–Ertan (2605.06259), f-DP filters (2602.06756), Gaussian approximation (2610.33333), multiscale FFT (2610.42117). None states the order for composed hockey-stick curves.

Google's `dp_accounting` library keeps ADD and REMOVE curves apart. A comment in `privacy_loss_mechanism.py` states the order for one mechanism, and uses it to choose a parameter.

Note: 2601.21636 and 2609.01944 say that Mironov et al. proved that remove "always dominates" for Poisson. That is true for Rényi only. A reader could take it as a proof of C12. The paper should explain the difference.

## 3. The proof tools

**Key lemma: known.** Fernández-Unzueta, Melbourne, Palafox-Castillo, "On Convex Functions of Gaussian Variables", arXiv 2510.06676 (October 2025).
- Lemma 3.1 (credited to Ehrhard): Φ⁻¹ of the Gaussian measure of the level sets of a concave function is concave.
- Theorem 4.3: Φ⁻¹(μ{f ≤ t}) is concave if and only if f(X) has the law of φ(Z), with φ convex and Z standard normal.
- Section 5 compares Rényi divergences of different orders for a log-concave density relative to a Gaussian. That is a different case and a different comparison. No privacy content seen.

**Rényi form of (S): short corollary.** W.-K. Chen, arXiv 2311.08351, Theorem 1: Λ(λ) = (1/λ) log E e^{λF(g)} is convex on ℝ for convex F (with finite exponential moments).
My derivation, please check it:
1. Take F = log dM/dN. It is convex, and Λ(1) = 0.
2. For α > 1, write 1 = θα + (1-θ)(1-α) with θ = α/(2α-1).
3. Convexity gives αΛ(α) + (α-1)Λ(1-α) ≥ 0.
4. This is D_α(M ‖ N) ≥ D_α(N ‖ M).

So the new content is the hockey-stick form, not the Rényi form.

**Possible extra result.** Step 4 together with Theorem 3.2 of 2609.01944 gives D_α(N ‖ alloc) ≤ D_α(alloc ‖ N) ≤ D_α(Poisson ‖ N) for all t, k, σ and integer α ≥ 2. This seems to answer the add-side part of their open problem O5. This is my remark and needs a check.

**Closest use of Ehrhard in statistics.** Fogarty, "Gaussian comparison above the median", arXiv 2607.06874, Theorem 2.1. It uses Ehrhard–Borell to compare X and X + W on closed convex sets, for symmetric W, when the probability is at least 1/2. It does not compare the two orders of a likelihood-ratio test. I saw no DP content.

**ROC and finance.** Asymmetric ROC curves are well known in signal detection theory. In option pricing, the claim says that a call at strike e^ε is worth at least the matching put at e^{-ε}. I found no theorem of this form for a log-convex function of a Gaussian. Glasserman and Pirjol, "Total Positivity and Relative Convexity of Option Prices" (2023), is the nearest title. I read only its abstract.

## 4. Formalisation status

| Result | Where | Notes |
|---|---|---|
| Ehrhard, both sets convex, any Gaussian measure on ℝⁿ | `LeanPool/lean-pool`, `EhrhardGaussian.ehrhard_inequality` | S. Armstrong, Apache-2.0, Lean v4.36.0. 126 files, about 12,700 lines. Ported from `scottnarmstrong/Critical2DKPZ` (repo created 2026-10-25). |
| Key lemma: convex F of a Gaussian vector has the law of h(G), h monotone and convex | Same folder, `EhrhardGaussian.ehrhardType_characterization` | Needs F finite and convex on all of ℝⁿ. |
| Gaussian log-MGF convexity (Chen) | Same folder, `EhrhardGaussian.gaussian_convexity` | This is the tool for the Rényi corollary. |
| Ehrhard, two measurable sets | `benblackthorn/formalizations`, `ehrhard_inequality_one_convex` | Vendored from `SkidanovAlex/leaneval-deepseek`. The statement asks only for measurable sets. |
| Gaussian isoperimetry (blow-up form) | Same repo, `gaussian_isoperimetric_blowup` | Derived from Ehrhard. |
| Ehrhard–Borell for finitely many sets | `lingium/EMC`, `LargeKT/Ehrhard.lean` | Repo created 2026-12-17. |
| Prékopa–Leindler | Many repos | Mathlib PR #44928 is open, not merged. One-dimensional Brunn–Minkowski PR #44802 is also open. |
| Mathlib itself | No Ehrhard or Prékopa–Leindler theorem found | One hit for "Ehrhard", in `docs/references.bib` only. |
| Isabelle, Rocq | None found | GitHub code search only, plus one web search. |

Checks I did on the LeanPool folder: text search for `sorry`, `axiom`, `native_decide`. The only `sorry` hits are in `Challenge.lean`, the statement file. I did not build it and did not run `#print axioms`. DPLean uses Lean v4.34.1, so reuse needs a port.

**Consequence.** DPLean must not claim the first formal proof of Ehrhard or of the key lemma. I found no Lean file that states C12.

## 5. Suggested wording

- Safe: "To our knowledge, this is the first proof of Conjecture 12 of Lebeda et al."
- Safe: "The one-step case is due to Zhu et al. The Rényi analogue for Poisson subsampling is due to Mironov et al."
- Safe: "The representation lemma is known (Ehrhard; Fernández-Unzueta et al.)."
- Avoid: "first formalisation of Ehrhard's inequality".
- Avoid: "first result that remove dominates add" without the words "hockey-stick" and "composition".

Scope limit of (S): N must be pure Gaussian noise. (S) does not cover pairs where both sides are mixtures. Examples are substitution adjacency, and shuffling when the other records are not zero.

## 6. Search log

**Citing papers of 2405.20769.** Semantic Scholar listed 23. OpenAlex listed 34. The union is 34 real works, after I dropped one wrong record from 2003. I opened 33 of them and searched the text by keyword. I read the relevant sections of the closest ones. TriSAFE (IEEE Access 2026) was not opened. Two more citing works were missing from both indexes: 2602.06756 and the UvA thesis of R. Romijnders. So the indexes are not complete.

**Theses searched by keyword:** Annamalai (UCL), Gomez (Harvard), Romijnders (UvA), Kodeiri (Waterloo), Yaghini (Toronto). No proof found. I did not find a thesis by Regehr.

**Authors' later work:** OpenAlex author lists from 2025 on (Lebeda, Regehr, Kamath, Steinke, Shenfeld, Ganesh, Schuchardt, Kalinin) and Lebeda's home page. No follow-up on C12.

**Zenodo preprints on shuffled Gaussian accounting (October–December 2026):** 23244257, 24064360, 24451489, 24451495, 25102315, 25130979, 25136478. Several refute the conjecture of Chua et al. on shuffling. That is a different conjecture. None treats C12.

**Web searches (about 20).** Main topics:
- C12 by author names, "remove direction", "add direction", "resolved", "proved"
- trade-off function asymmetry for the subsampled Gaussian
- Ehrhard, Caffarelli, Gaussian rearrangement with differential privacy
- put-call symmetry, implied volatility skew, convex function of Brownian motion
- zROC slope, ROC asymmetry, Gaussian mean mixtures
- Lean, Isabelle, Rocq with Ehrhard, Prékopa–Leindler, Gaussian isoperimetry

**OpenAlex full-text queries.** "Ehrhard" with "differential privacy" gave 37 hits. I saw the first 25 titles. Most are about linear logic (T. Ehrhard, another person). "Ehrhard" with "trade-off function" and with "Neyman-Pearson" gave 0 hits. "Remove direction" with "add direction" gave 15 hits; I opened the DP accounting ones except SSRN 7695458.

**arXiv API.** Queries on Poisson subsampling, subsampled Gaussian, dominating pair, Ehrhard. The API refused some early calls (HTTP 429). I repeated the main ones later.

**GitHub code search.** "ehrhard" in Lean files (135 hits), "prekopa" (413 hits), "Lebeda" (0 hits).

**Numerical sanity check of (S).** 400 random one-dimensional mixtures with 1 to 5 components, seven values of ε, four Rényi orders. No violation beyond grid error (smallest difference -2.9e-9).

**Not done.** Google Scholar was not used. Lean Zulip was reached only through web search. SSRN 7695458 ("Privacy Amplification under Temporal Dependence") was not opened.

## 7. Links

- C12: https://arxiv.org/abs/2405.20769
- One step: https://arxiv.org/abs/2106.08567
- Rényi: https://arxiv.org/abs/1908.10530 , https://arxiv.org/abs/2210.00597
- Numerical remarks: https://arxiv.org/abs/1906.03049 , https://arxiv.org/abs/2502.08202 , https://arxiv.org/abs/2601.21636 , https://arxiv.org/abs/2602.17284
- Negative dependence and O5: https://arxiv.org/abs/2609.01944
- Mixture pairs: https://arxiv.org/abs/2401.10294 , https://arxiv.org/abs/2410.06266
- Convex functions of Gaussians: https://arxiv.org/abs/2510.06676 , https://arxiv.org/abs/2311.08351
- Ehrhard in statistics: https://arxiv.org/abs/2607.06874
- Lean: https://github.com/LeanPool/lean-pool , https://github.com/scottnarmstrong/Critical2DKPZ , https://github.com/benblackthorn/formalizations , https://github.com/lingium/EMC
- Mathlib PRs: https://github.com/leanprover-community/mathlib4/pull/44928 , https://github.com/leanprover-community/mathlib4/pull/44802
