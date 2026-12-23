# Prior-art recheck: the SOTA repository and similar repositories

Date of the check: 2026-12-23. Checker: Opus 5.6 subagent.
Second pass on the same day: sections 5 to 8 are added. Changes in the table have the mark **[changed in pass 2]** or **[added in pass 2]**.
The claims A1 to A8 and B1 to B16 are in `prior_art_recheck_claims.md`.

"NOT FOUND" means only that this search did not find the claim. It is not a proof of novelty.

Labels:
- [read] = I read the statement in the README, the paper source or the Lean statement list. I read it through a web tool that summarises pages. I did not check proofs. I did not build any Lean code.
- [index only] = I saw only a title, a one-line summary, a file name or a record page.
- [mine] = my own derivation. Nobody checked it.

Short names:
- SOTA = `continuable-intelligence/continuable-intelligence-mathematical-results`
- DPTV = `mfine15/dp-theory-verified`
- FP = `google-deepmind/formal-papers`

## 1. What I enumerated

**SOTA repository.** The list is complete.
- `problems/` has **184** folders. The GitHub tree listing says 184 and "not truncated". The names in the contents listing also add to 184.
- The newest commit that I saw is `e18ec6c6a4`, 2026-12-22 03:32 UTC.
- Its title says: "Withdraw the publication of 21 December 2026: 13 results, 184 in the collection".
- The repository was created on 2026-12-02 22:11 UTC. The README gives 27 November for the first 45 results. The first commit on GitHub is of 2 December.
- Three commits brought the 184 folders:
  - `dc2042a728`, 2026-12-02, 45 folders
  - `99d5fe0f8f`, 2026-12-05, 50 folders
  - `13e636ec9a`, 2026-12-11, 89 folders

**The 13 withdrawn results.** They were public on 21 December (commit `b520eda591`). They are still in the public history. I compared the two folder lists. None touches a claim. The folders are:
`borcea-one-variance-degree-four`, `bordered-horn-copositive-six-parrilo`, `casas-alvero-support-f1`, `column-two-pencil-separated-regime`, `g1-absolute-stability-exact`, `g1-odd-zames-falb-threshold`, `g1-window-hierarchy-reaches-margin`, `harmonic-interval-value-two-count`, `lundberg-family-column-two-cap`, `pair-mortality-finitely-many-bases`, `pair-mortality-orbit-padic-trap`, `ppt-squared-four-cptp-bridge`, `symmetrized-tridisc-parrott-four-by-four`.

**How I screened.** I read a one-line summary of the catalogue entries, all sections. I opened the README of 17 folders. The section "Learning theory and privacy" has 9 entries. Only one entry is about privacy.

**Same owner.** The account has one other public repository, `RNT-LIGHT`. Its subject is "Resonant Nilpotence Theory" [index only]. It was last pushed on 2026-09-07. The README gives no website. It asks readers to open an issue. The issue page showed no open issue.

## 2. Selected problems in the SOTA repository

| Folder | Statement in one line | Date | Claim that it touches |
|---|---|---|---|
| `subsampled-gaussian-privacy` [read] | Poisson and deterministic curves cross exactly once. Remove dominates add for Poisson subsampled Gaussian products. Ehrhard for convex functions. | 5 Dec | A7, B16. It says that substitution, sampling without replacement and random allocation are not treated (A1, A4, A8, B1 to B5). |
| `threshold-entropy-product-measures` [read] | Fourier entropy of threshold functions is at most C(influence − variance). | 5 Dec | None. Checked for A6, B4. |
| `seidel-volume-sampling` [read] | Sharp ratio 6/(3+√5) between the volume-sampling error and the worst-matrix error, n = 4, k = 2. | 11 Dec | None. It uses e_{k+1}/e_k, but no moment inequality. Checked for B4, B5. |
| `volume-sampling-gap` [read] | Exact two-column error for a double spectrum. | 2 Dec | None. Checked for B4, B5. |
| `two-column-equality` [read] | Some spectra of n ≥ 5 distinct numbers give equality with volume sampling. | 11 Dec | None. Checked for B4, B5. |
| `toeplitz-splitting-explicit` [read] | Singular values of banded Toeplitz matrices, explicit constants. | 11 Dec | None. No workload and no optimal strategy. Checked for A3, B7, B8. |
| `rational-plateau-gap` [read] | Rational numbers near a quadratic irrational end point. | 11 Dec | None. It is not approximation by rational functions. Checked for A3. |
| `gaussian-ridge-approximation` [read] | Ridge-function sums cannot approximate some radial functions. | 11 Dec | None. Checked for A7, B16. |
| `posterior-compression-regret` [read] | Regret of Lipschitz posterior responses in a signaling game. | 2 Dec | None. Checked for A6, B15. |
| `quantum-reset-speed-limit` [read] | Least reset time equals the max-relative entropy of two quantum states. | 11 Dec | None. Checked for B10. |
| `vicinal-prefix-counting` [read] | Counts vectors in graphs for token jumping. | 2 Dec | None. It is about graphs. Checked for B7, B8. |
| `witsenhausen-cheap-control-rate` [read] | Lower bound for the gap in a Gaussian control problem. | not checked | None. Checked for B13. |
| `qutrit-superactivation-certificate` [read] | A quantum channel with positive coherent information. | not checked | None. Checked for A6. |
| `affine-recovery-gap` [read] | Affine recovery can be worse by √(N/24). | not checked | None. |
| `small-noise-recovery` [read] | A decoder that is not minimax at small deterministic noise. | not checked | None. Checked for B13. |
| `ssm-function-composition` [read] | Size bounds for state space models. | not checked | None. Checked for A3, A6. |
| `nuclear-bias-dimension` [read] | A nuclear-norm conjecture holds exactly for n ≤ 2. | not checked | None. Checked for B7. |
| `nuclear-bias-pairs`, `matrix-completion-threshold`, `sinkhorn-uniform-contraction`, `barycenter-support-three`, `pointwise-noise-multipliers`, `adversarial-estimation-radius`, `ridge-depth-separation`, `wigner-dilation-bounds` [index only] | Titles and one-line summaries only. | not checked | None from the summary. |

## 3. Verdict for each claim

| Claim | Verdict | Closest source | Date and link |
|---|---|---|---|
| A1 | NOT FOUND IN THESE REPOSITORIES | SOTA `subsampled-gaussian-privacy` proves the other conjecture of the paper. It says that substitution is not treated. [read] | 5 Dec 2026, link S |
| A2 | NOT FOUND IN THESE REPOSITORIES | `Tongji708A/verified-clonereduction`: simple lemmas for the 2021 clone theorem with probability e^(−eps0). It is not the stronger clone. [read: README] | 8 Dec 2026, link T |
| A3 | NOT FOUND IN THESE REPOSITORIES | DPTV paper 14 cites Conjecture 9.1 as a reason for an open question: do O(log T) buffers reach the sharp constant? It proves an upper bound: 2⌈log2 T⌉ poles give the optimum up to a constant factor. It proves no lower bound for BLT buffers. [read] | 16–17 Dec 2026, link D |
| A4 | NOT FOUND IN THESE REPOSITORIES | DPTV paper 19 treats zero-out adjacency for shuffling, not for independent fixed batches. [read] | 16–17 Dec 2026, link D |
| A5 | NOT FOUND IN THESE REPOSITORIES | DPTV paper 22 is about user-level DP with other questions. [read] | 16–17 Dec 2026, link D |
| A6 | Main constant: NOT FOUND IN THESE REPOSITORIES. Binary constant: PARTLY KNOWN (one ingredient) | DPTV `Paper14_LDPHierarchy`: eps-DP gives chi-square ≤ 4 sinh²(eps/2). A quarter of this is the binary constant sinh²(eps0/2) [mine]. The limit for shuffling is not there. DPTV paper 08 has mutual-information bounds without sharp constants. [read] | 16–17 Dec 2026, link D |
| A7 (a) | FOLLOWS EASILY FROM SOTA | SOTA Theorem 2 is the Poisson case. SOTA Theorem 3 (Ehrhard) covers every convex function. The log-likelihood ratio of any shift law is convex, so the same proof works [mine]. The general statement is not written there. FP `SubsampledGaussian.lean` has the Renyi form for one Poisson step and integer orders. [read] | 5 Dec 2026, link S; FP: 4 Dec 2026, link F **[date added in pass 2]** |
| A7 (b) | FOLLOWS EASILY FROM SOTA | Lemmas 10 and 11 of the SOTA note give the Poisson case. See `prior_art_single_crossover.md`. The words "monotone implied GDP parameter" are not there. | 5 Dec 2026, link S |
| A7 (c) | NOT FOUND IN THESE REPOSITORIES | SOTA treats only pairs of measures. It cites the step from mechanisms to pairs. [read] | 5 Dec 2026, link S |
| A8 | NOT FOUND IN THESE REPOSITORIES | DPTV paper 19 says that a scalar pair does not dominate adaptive **shuffled** training. It cites Mausberg. This is another sampler. [read] | 16–17 Dec 2026, link D |
| B1 | NOT FOUND IN THESE REPOSITORIES as stated | Vats: for k = 1 and real orders > 1, Poisson has the smaller reverse Renyi divergence (paper proof). This is an integrated comparison, not the curve at each eps. [index only: record page] | 22 Dec 2026, link V |
| B2 | PARTLY KNOWN | Vats: chi-square and integer Renyi comparisons for k = 1, finite alphabets, in Lean [index only]. DPTV `exact_shuffled_R2`: exact order-2 value E log(1 + (e^(w²) − 1)/n). The case k = 1, order 2 follows from it with the Bernoulli inequality [mine]. Real orders, general k and strongly Rayleigh samplers: not found. | 22 Dec 2026, link V; 16 Dec 2026, link D |
| B3 | NOT FOUND IN THESE REPOSITORIES | DPTV paper 19 has limits for n → ∞ of shuffling against Poisson. It has no least order. [read] | 16–17 Dec 2026, link D |
| B4 | PARTLY KNOWN | Vats: k = 1, integer orders, finite alphabets. General k and real orders p: not found. [index only] | 22 Dec 2026, link V |
| B5 | PARTLY KNOWN (only the special case k = 1, integer orders, remove direction) | Vats, as above. Two Lean repositories on negative association have no moment comparison: `jbkjr/binary-negative-dependence`, `SatoriYoukai/generalized-interval-urns`. [read: README] | 22, 21 and 20 Dec 2026, links V, N1, N2 |
| B6 | NOT FOUND IN THESE REPOSITORIES | DPTV paper 30 only cites Dong and Ganesh. [read] | 17 Dec 2026, link D |
| B7 | NOT FOUND IN THESE REPOSITORIES | DPTV papers 14 and 30 on matrix factorization. They have no equality against inequality constraint. [read] | 16–17 Dec 2026, link D |
| B8 | NOT FOUND IN THESE REPOSITORIES | DPTV paper 14, hierarchy theorem, part A: a b-banded factor of the prefix matrix has error at least √⌊T/b⌋. It has no min-separation. It is near our side remark on the cost of banding (`docs/更多结论与反例.md`, section 2) for one participation. It is not the claim. [read] | 16–17 Dec 2026, link D |
| B9 | NOT FOUND IN THESE REPOSITORIES | No auditing theorem in any repository that I read. | – |
| B10 | **[changed in pass 2]** Validity of the order beta and of the multiplier: PARTLY KNOWN. It FOLLOWS EASILY from a known inequality. Sharpness (no larger order, no smaller multiplier at beta): NOT FOUND IN THESE REPOSITORIES | DPTV paper 18, Lemma `gen-weak-triangle`, in Lean as `renyiDiv_gen_weak_triangle`. Repeated use gives exactly our order and our multiplier [mine]. See section 6. The older source is Mironov 2017, Proposition 11. Our document names it already. Old text of this row: DPTV core and FP `GroupPrivacy.lean` have group privacy for pure and approximate DP. The three FP Renyi files have no group privacy with a loss of order. [read] | DPTV 16–17 Dec 2026, link D; FP: 4 Dec 2026, link F |
| B11 | NOT FOUND IN THESE REPOSITORIES | None | – |
| B12 | NOT FOUND IN THESE REPOSITORIES | FP `LocalContraction.lean` and DPTV `Paper14_LDPHierarchy` have no private sampling. [read] | links F, D |
| B13 | NOT FOUND IN THESE REPOSITORIES | DPTV paper 07: every median-zero mu-GDP noise has P[W ≥ kΔ] ≥ Φ(−k mu). So its tails are not lighter than the Gaussian tails at multiples of Δ. It says nothing on exponential moments. **Near our "integer" idea. Cite it.** [read] **[added in pass 2]** The exact statement is in section 6. FP `LaplaceOptimality.lean` proves that Laplace noise has the least variance for pure metric privacy. This is another noise and another cost. | 16–17 Dec 2026, link D |
| B14 | NOT FOUND IN THESE REPOSITORIES | FP `ReportNoisyMax.lean`: Laplace noise and pure DP only. `Tongji708A/verified-patedp`: vote sensitivity only. [read] | FP: 4 Dec 2026, link F **[date added in pass 2]**; 7 Dec 2026, link P |
| B15 | NOT FOUND IN THESE REPOSITORIES | DPTV core has the exponential mechanism, but not permute-and-flip. [read] | 16–17 Dec 2026, link D |
| B16 | PARTLY KNOWN | SOTA Theorem 1: exactly one crossing for Poisson products at rate 1/T with the 1/σ-GDP curve. "At most one crossing" for a general shift FOLLOWS EASILY from the SOTA method. The two radii and the exact range of mu: not found in these repositories. See `prior_art_single_crossover.md` for the known limits (arXiv 1406.0394). | 5 Dec 2026, link S |

Links:
- S: https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/tree/main/problems/subsampled-gaussian-privacy (commit `99d5fe0f8f`)
- D: https://github.com/mfine15/dp-theory-verified (first commit 16 Dec 2026, last commit `601fabc29b`, 17 Dec 2026; papers 30 to 32 came on 17 Dec)
- V: https://zenodo.org/records/25511848 (version 1.1.0)
- F: https://github.com/google-deepmind/formal-papers/tree/main/PaperLib/InformationTheory/DifferentialPrivacy
- T: https://github.com/Tongji708A/verified-clonereduction
- P: https://github.com/Tongji708A/verified-patedp
- N1: https://github.com/jbkjr/binary-negative-dependence
- N2: https://github.com/SatoriYoukai/generalized-interval-urns

### Other repositories that I looked at

None of these has a collision.

| Repository | Content | Date (last push) |
|---|---|---|
| `Ezrnest/FormalDP` [read: README] | Efficiency of private estimators, van Trees bounds | 22 Dec 2026 |
| `RoaminS/dp-filter-threshold-lean4`, `RoaminS/adaptive-dp-filters-lean4` [read: README] | Privacy filters for adaptive composition | 13 Dec 2026 |
| `sdeepaknarayanan/pure-privacy-lean` [read: README] | Pure DP for structured problems | 20 Dec 2026 |
| `leanprover/SampCert` [read: README] | Discrete Gaussian, zCDP | 20 Dec 2026 |
| `Tongji708A/verified-shuffledp`, `verified-privacyblanket`, `verified-plddp` [read: README] | Simple algebraic lemmas | 7–8 Dec 2026 |
| Cycle-path assignment for local DP (anonymous account) [read: README] | A graph problem | 12 Oct 2026 |
| `12fn/open-math-progress` [index only] | About 200 results. No privacy result seen. | 23 Dec 2026 |
| `incrediblecrab/armchair-mathematics` [index only] | No privacy result | 20 Dec 2026 |
| `yuiyuiui/AI4MResearch` [index only] | Two papers on private density estimation | 23 Dec 2026 |

**Source papers in the FP collection.** I asked for the folder of each of these papers: 2403.17673, 2404.16706, 2405.20769, 2407.07737, 2412.16802, 2208.04591, 2502.08202, 2505.12128, 2506.08201, 2508.15089, 2602.09338, 2609.01944, 2612.00407. All gave "not found" (404). 2010.12603 is not in the sorted list of 2020. A control query for a folder that exists worked. So that collection has no formal version of these papers under these names.

## 4. What I could not read

- **PDF notes and guides of the SOTA repository.** I read the README files. For the privacy folder I also read statement summaries of three Lean files. For Lemmas 10 and 11 I rely on the earlier project note.
- **The other 167 SOTA folders.** I have a one-line summary only.
- **The Vats repository** (`jagritvats/shuffle-tradeoff-lean`): "not found" (404). I read the Zenodo record page only. I did not download the archive or the PDF.
- **DPTV:** I read the README, the sources of papers 07, 08, 14, 19, 22, 24, 30, 31, and four Lean statement lists in full or in most parts. For the other 24 papers I read one line each. **[Pass 2: now read, see section 5.]**
- **`haowang94/DPlean4`:** no README at the usual address (404). Not read. **[Pass 2: now read, see section 8.]**
- **FP:** I read 9 of the files in the folder on differential privacy. I did not read the rest, such as `RenyiMoments.lean`, `GaussianDifferentialPrivacy/` and `MomentsAccountant.lean`. **[Pass 2: all 48 files are now read, see section 7.]** I did not list all papers of the year collections.
- **GitHub code search** needs a login. I did not use it. I used repository search, which reads names, descriptions and topics by default. A proof inside a repository with an unclear name can be missed.
- **Long search results** were cut. Example: one query gave 1367 hits and I saw 18. Another gave 121 hits and I saw 18. The query "privacy, language Lean, pushed after 1 November" gave 47 hits. I saw almost all of them.
- **Near the end** the GitHub API refused some requests (403, probably the rate limit). I read those pages on the normal web site.
- **Dates** are commit dates or the dates that GitHub shows. An author can set a commit date.

## 5. Pass 2: all 32 papers of DPTV

I read the LaTeX source of the 24 papers that were open. The web tool gives a summary of each part. I did not check proofs. Together with pass 1, all 32 papers are covered.
Dates: papers 01 to 29 came on 16–17 Dec 2026. Papers 30 to 32 came on 17 Dec 2026. Link D.

"None" means: I saw no statement that matches a claim A1 to A8 or B1 to B16.

| Paper | What it proves | Touches a claim? |
|---|---|---|
| 01 turnstile distinct count | Error about T^(1/4) eps^(−3/4) for event-level DP, with a lower bound. | None |
| 02 thresholds and VC1 | Sample size about log* N · log log* N for thresholds and VC-1 classes. | None |
| 03 marginals | Sum-of-squares width bound. Private release of odd k-way marginals. | None |
| 04 lp and Schatten optimization | Matching risk bounds for private convex optimization. | None |
| 05 Hall ratio | Hall ratio describes the sample cost of pure DP learning. | None. It uses the exponential mechanism, but not permute-and-flip (B15). |
| 06 nonlinear GLM | Private estimator with unknown covariance. Lower bounds. | None |
| 07 counting constants (pass 1, read again) | Sharp constants for continual counting. | Near B13. See section 6. |
| 08 distributed separations (pass 1) | Separations for local and shuffle DP. | A6: no sharp constant |
| 09 computational f-DP | Adaptive composition of f-DP against efficient distinguishers. | Near B1 to B5, but no collision. See below. |
| 10 two-party DP | A good private inner product gives oblivious transfer. | None. It guesses a hidden bit, but it is not auditing (B9). |
| 11 distribution testing | Rates for closeness and independence tests. Pan-private and robust shuffle bounds. | None. No private sampling (B12). |
| 12 sparse PCA | Private detection and estimation, lower bounds. | None. It uses report-noisy-max only as a tool (B14). |
| 13 online experts | Regret lower bounds, also for a user with k records. | None. No comparison of sampling at user level (A5). |
| 14 matrix factorization (pass 1, read again) | BLT with 2⌈log2 T⌉ poles is optimal up to a constant. Cost of banding. | Near A3, B8. See section 6. |
| 15 edge-DP graphs | Bounds for densest subgraph, matching, cuts and spectra. | None |
| 16 public data with shift | Sample bounds for three shift models. | None |
| 17 regression, pure DP | Sample bounds without the condition number. | None |
| 18 multi-epoch PABI | Hidden-state Renyi bounds for noisy SGD. | **B10**: weak triangle inequality for Renyi divergence. See section 6. |
| 19 shuffling SGD (pass 1) | Limits of shuffling against Poisson, zero-out. | Near A8, B2, B3 |
| 20 heavy-tailed mean | Private mean without a range, unknown covariance. | None |
| 21 causal discrepancy | Minimax error of continual release by convex programs. | None. No participation schema (B7, B8). |
| 22 heterogeneous users (pass 1) | User-level DP with different numbers of records. | None (A5 checked) |
| 23 non-convex optimization | DP-SPIDER rates, a mutual-information bound I(W;S) ≤ n rho. | None. It is not about shuffled reports (A6). |
| 24 reverse waterfilling (pass 1) | Rates by a waterfilling formula. | None |
| 25 streaming and pan-privacy | Space, accuracy and privacy trade-offs. | None |
| 26 non-smooth optimization | Query bounds. A lemma with independent inclusion. | Near B2 and A8, but no collision. See below. |
| 27 gossip | Bounds on graphs. Gossip with correlated noise. | None. The noise is over a graph, not over steps (B7, B8). |
| 28 heavy users | Rate for user-level mean of equal reports. | None |
| 29 unlearning | Bits of state for certified deletion. | None |
| 30 shuffled banded FTRL (pass 1) | Bandwidth for shuffled matrix mechanisms. | B8 checked. It excludes Poisson and balls-in-bins. |
| 31 preference privacy (pass 1) | Privacy for preference data. | None |
| 32 polar descent | Rates for a noisy polar (Muon-type) update. | None |

**Paper 09, theorem `app-pi`** (proof sketch only). Let the active set S have any law pi on subsets of [T]. The mechanism then has the f-DP curve of the scheduled product. Two examples are Poisson and k-of-T random allocation. Each example has its own curve. The paper states no inequality between the two curves. So it does not touch B1 to B5.

**Paper 26, Lemma 2 (inside the proof).** Independent inclusion with rate q. For integers k ≥ 2 and s² ≥ 100k, max(E h^k, E h^(1−k)) ≤ exp(C k(k−1)q²/s²). This is a bound for both directions with a constant C. It does not compare samplers. A proposition there shows a large privacy gap for one Poisson product pair with small noise. It has no fixed batch.

**Extra Lean modules without a paper of their own.** I read the statement lists of six: `EuclideanClusteringDP`, `MarginalReleaseBarriers`, `Paper04_VCPacking`, `Paper05_ProperPureDP`, `Paper06_Halfspaces` (first 100000 of 165208 characters), `PureDPNonEuclideanSCO` (first 100000 of 185981 characters). None touches a claim.

## 6. Pass 2: exact statements of the near parts

**Paper 18, Lemma `gen-weak-triangle` (B10).** For real alpha > 1, lambda > 1, and probability measures P, R, Q with common support:

D_alpha(P‖Q) ≤ ((alpha − 1/lambda)/(alpha − 1)) · D_(lambda·alpha)(P‖R) + D_((lambda·alpha − 1)/(lambda − 1))(R‖Q).

- Lean name: `DPTheory.Paper12.renyiDiv_gen_weak_triangle`. The case lambda = 2 is `renyiDiv_weak_triangle`.
- The paper calls this kind of inequality a standard tool. It does not use it for group privacy. It does not repeat it over k steps. I read the full statement list of this module and found no group privacy there.
- [mine] Write beta_k for the order with 1 − 1/beta_k = (1 − 1/alpha)^k. Put lambda = alpha/beta_k. Then lambda·beta_k = alpha. The second order (alpha − 1)/(lambda − 1) equals beta_(k−1). The factor of the first term equals c^(k−1), with c = alpha/(alpha − 1). Induction gives the multiplier 1 + c + … + c^(k−1) at order beta_k. This is the positive half of B10. I also checked the numbers for alpha = 5 and k = 1 to 5.
- So the positive half of B10 is a direct result of a known inequality. The project document (`docs/更多结论与反例.md`, section 4) says this already and names Mironov 2017, Proposition 11. I did not read that proposition in this pass.
- The two sharpness parts of B10 are not in these repositories.

**Paper 07, "No sub-Gaussian tail acceleration" (B13).** Let W have median 0. Let x ↦ x + W be mu-GDP (or rho-zCDP) for sensitivity Δ > 0. Then for every integer k ≥ 1:
- mu-GDP: P[W ≥ kΔ] ≥ Φ(−k mu).
- rho-zCDP: P[W ≥ kΔ] ≥ exp(−(√(k² rho) + √(ln 2))²).

- The proof uses group privacy for k steps on the event [0, ∞).
- It does **not** state that Gaussian noise is optimal for an exponential moment. I found no exponential moment E exp(L W) in the paper.
- The word "integer" is only for the number k of shifts. There is no condition like "2LΔ/mu² is an integer", and no "if and only if".
- I did not find this proposition in the Lean statement list of the module. It seems to be a paper proof only.
- It uses the same tool (group privacy at whole multiples of Δ). The verdict of B13 does not change.

**Paper 14 (A3, B8).**
- BLT theorem: T ≥ 2, completely monotone coefficients a_k, H_a = Σ a_k/(k+1). There is a BLT filter with at most 2⌈log2 T⌉ real poles and non-negative weights. Its cost E_∞ is below 12 H_a, and below 39 times the optimum. A sharper version has the constants 8 and 24 for T ≥ 2, and 7 and 23 for T ≥ 4.
- Banded L of width b, workload = prefix sums: E_∞ ≥ √⌊T/b⌋ and E_F ≥ (1 − (b−1)/T)√(T/b).
- Banded R of width b: E_∞ ≥ √⌊T/b⌋ and E_F ≥ (1/√2)(1 − (b−1)/T)√(T/b).
- Conjecture 9.1 of 2404.16706 is only cited, for the open sharp constant (1/π) ln T + O(1). The paper does not prove it and does not refute it.
- It has no lower bound on the number of poles. It has no min-separation and no participation schema. The verdicts of A3 and B8 do not change.

**The binary constant of A6 is not in paper 14.** It is in the Lean module `Paper14_LDPHierarchy`, which belongs to paper 08. The numbers of modules and papers are different. Statements:
- `chiSqDiv_le_four_sinh_sq_of_pureDP_symm`: if M is eps-DP and x, y are neighbours in both directions, then chi-square(M x ‖ M y) ≤ 4 sinh²(eps/2).
- `four_mul_sinh_half_sq_eq`: 4 sinh²(eps/2) = e^(−eps)(e^eps − 1)².
- There is no shuffling limit and no mutual information there.

**`exact_shuffled_R2` (B2, B3).** For n > 0, every real w and every number of epochs E:

renyiDiv 2 (shifted n E w) (reference n E) = ofReal(cost w n E), with cost w n E = E · log(1 + (exp(w²) − 1)/n).

- `reference`: E epochs with n independent standard Gaussians in each.
- `shifted`: in each epoch, one uniform position has mean w. So it is random allocation with k = 1.
- `reverse_R2`: renyiDiv 2 (reference) (shifted) ≤ ofReal(E · (w²/2 + w²/(2n))).
- Only order 2 and k = 1. It has no comparison with Poisson. The verdict of B2 does not change.

## 7. Pass 2: all files of the FP folder

The folder has 42 files and 2 subfolders with 6 files. This is 48 files. I read 9 in pass 1 and the other 39 now [read].
I checked the commits of six files: `SubsampledGaussian`, `LaplaceOptimality`, `ReportNoisyMax`, `GroupPrivacy`, `RenyiMoments`, `RelPrivacy`. Each has two commits: `73c76b4`, 4 Dec 2026 (first import), and `7f25530`, 20 Dec 2026 ("bump to v4.37"). I did not check the other files. The first import can be later than the real date of the work.

| File | Content in one line | Touches a claim? |
|---|---|---|
| AdaptiveAdvancedComposition | Adaptive advanced composition with explicit constants | None |
| AdaptiveComposition | Adaptive pure composition, local sensitivity, Laplace | None |
| AdvancedComposition | Subsampling amplification for (eps, delta), one step, exact for pure DP. KOV composition. | None. No comparison of samplers. |
| ApproxComposition | Basic composition | None |
| BalleWangGaussian | Exact Gaussian privacy curve, increasing in the signal | None (A7, B16 checked) |
| Basic | Markov kernels, pure group privacy, exponential mechanism tail | None (B15 checked) |
| Defs | Definitions | None |
| GaussianCalibration | Classical calibration for eps ≤ 1 | None |
| GaussianComposition | Adaptive Gaussian composition with the exact curve | None |
| GaussianDifferentialPrivacy/Composition | Adaptive GDP composition | None |
| GaussianDifferentialPrivacy/Defs | f-DP and Renyi definitions | None |
| GaussianDifferentialPrivacy/Gaussian | Gaussian trade-off functions. They decrease in mu. | None. No monotone implied parameter in eps (A7 (b)), no crossing (B16). |
| GaussianDifferentialPrivacy/Tradeoff | Basic facts, Neyman–Pearson, mixtures | None |
| GaussianMechanism | Classical calibration and a counterexample for large eps | None |
| GaussianMechanismExt | Exact Gaussian curve, probabilistic DP | None |
| GraphPrivacy | Extensions of DP mechanisms on graphs | None |
| GroupPrivacy (pass 1) | Group privacy, pure and approximate | B10 checked: no Renyi form |
| Indistinguishability | Total variation and KL bounds | None |
| IsotropicGaussian | Exact curve in several dimensions | None |
| LaplaceMechanism | Laplace mechanism | None |
| LaplaceOptimality | Laplace noise has the least variance for pure metric privacy. Tail bound P(abs(X) ≥ r) ≥ exp(−a r). | Near B13 in spirit. Another noise, another cost. No Gaussian and no exponential moment. |
| LocalContraction (pass 1) | Contraction for local DP | A6, B12 checked: none |
| LocalDifferentialPrivacy/Defs | Local DP, randomized response | None |
| LocalDifferentialPrivacy/PureProtocols | Variance of frequency oracles | None (B12 checked) |
| MaxInformation | Approximate max-information of DP mechanisms, bound n eps²/8 + … | None. Not mutual information of shuffled reports (A6). |
| MetricPrivacy | Metric privacy | None |
| MomentsAccountant | Log-moment composition, Gaussian. No subsampling. | None |
| MultivariateGaussian | Moments, Renyi composition | None |
| MultivariateGaussianMechanism | Gaussian mechanism in several dimensions | None |
| ObjectivePerturbation | Objective perturbation with Laplace noise | None |
| PointwiseMaximalLeakage | Leakage measure. No mutual-information bound. | None |
| ProbabilisticDP | Probabilistic against approximate DP | None |
| PureDecomposition | Approximate DP = mixture of a pure pair and a rest. KL bounds. | None. No clone and no shuffling (A2). |
| RelPrivacy | DP for a relation, group privacy (pure, approximate), Fano bounds | None (B10 checked: no Renyi form) |
| Renyi, RenyiDP, RenyiPrivacy (pass 1) | Renyi divergence and Renyi DP | B10 checked: none |
| RenyiMoments | Log-moments, adaptive composition, Gaussian. No subsampling and no comparison of orders. | None |
| Replicability | Couplings and replicability | None |
| ReportNoisyMax (pass 1) | Laplace noise, pure DP | B14 checked: no Gaussian noise |
| StabilityHistogram | Histogram with (eps, delta)-DP | None |
| SubsampledGaussian (pass 1) | One Poisson step: H_(n+1)(P0‖mix) ≤ H_(n+1)(mix‖P0), integer orders | A7 (a): special case, 4 Dec 2026 |
| SuitablePair (pass 1) | Conditions on pairs of functions for DP on graphs | None |
| TotalVariationAmplification (pass 1) | Amplification by total variation | None |
| TradeOffFunction | Trade-off functions and hockey-stick divergence | None. No shuffling, no crossing. |
| TrajectoryGaussianMechanism | Gaussian mechanism for trajectories | None. No participation (B7, B8). |
| TruncatedLaplace | Truncated Laplace mechanism | None |
| WeightedGaussianMechanism | Different fixed noise for each coordinate | None. The noise does not depend on the data (B11). |

## 8. Pass 2: `haowang94/DPlean4`

It works now. The branch is `master`, not `main`. I used the normal web page. The API still gave 403.
- 23 commits, from 13 Aug 2026 to 21 Aug 2026 (`5523656`). Link: https://github.com/haowang94/DPlean4
- Folders in `DPlean4/`: `Basic`, `Probability`, `Distribution`, `Privacy`, `Mechanism`, `Examples`.
- Files in `Privacy/`: `Approximate`, `Composition`, `MeasureClose`, `Postprocessing`, `Pure`, `RenyiDP`, `RenyiDivergence`, `Subsampling`, `TightZCDP`, `ZCDP`.
- I read the README and the statements of `Subsampling`, `Composition` and `RenyiDP` [read]. The other files are [index only].
- `Subsampling`: eps' = ln(1 + q(e^eps − 1)) for one mixture. `Composition`: group privacy for pure DP, and for approximate DP with two steps. `RenyiDP`: conversions and composition, no group privacy.
- Report-noisy-max has Gumbel and Laplace noise. It has no Gaussian noise (B14). It has no permute-and-flip in the README (B15).
- I found no collision.

### What is still open after pass 2

- **DPTV Lean files.** I read the paper sources. I did not read the Lean statement lists of most of the 24 papers. I read the one of paper 18 and, for paper 07 and paper 14, almost all. A theorem that is only in Lean and not in a paper can be missed.
- **Some papers of pass 1** have a middle part that the tool did not show.
- **Dates of FP files:** checked for six files only.
- **The web tool summarises.** It can leave out a statement. "None" is weaker than a full reading by a person.
