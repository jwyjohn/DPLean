# Recheck: Conjecture 1 and Lemma 1 of Charles et al. (ELS against ULS)

Checked 2026-12-23. This note adds to `prior_art_els_uls_conjecture.md` (2026-12-21). That note is unchanged.
Marks: [read] = I read the relevant statement in the full text. [keyword] = I searched the full text by keyword and read only the hits. [abstract only]. [not read]. [earlier note] = taken from the note of 2026-12-21, not checked again.

## 1. Verdicts

| Result | Verdict | Closest source |
|---|---|---|
| R1. Rényi form of Lemma 1 for every real order α ≥ 1 | **PARTLY KNOWN.** Integer orders α > 1 are known (one step, mixture-to-Gaussian direction). The extension to real orders and to KL: NOT FOUND | Charles et al., arXiv 2407.07737 v1, Lemma 1 |
| R2. Conjecture 1 is false as stated | **NOT FOUND** (no proof, refutation, restriction or restatement) | The conjecture itself, same paper, Section 3 |

"NOT FOUND" means only that this search did not find it.

## 2. What is new since 2026-12-21

Nothing that I found touches R1 or R2.

- **Citing works.** Semantic Scholar still lists 54 (arXiv version) and 6 (SaTML version). These are the same counts as on 2026-12-21. I scanned the citation contexts by keyword. No context mentions the conjecture. OpenAlex lists 69 and 8. I read both title lists.
- **arXiv 2407.07737.** Still only v1 (10 Jul 2024). [abstract only today]
- **arXiv, 19 to 23 December.** I listed the new entries that match "differential privacy". By title, only 2612.34091 (split vertical federated learning, group privacy for k fragments) is near. It compares generic group privacy with direct calibration. It has no sampling comparison of the ELS/ULS kind. [keyword]
- **Continuable Intelligence repository.** 13 results were published on 21 December and withdrawn on 22 December. I read the README entries of these 13. None is about privacy. The current README has one privacy entry (`subsampled-gaussian-privacy`: Conjecture 4.3 of Chua et al. and Conjecture 12 of Lebeda et al.). Code search gives 0 hits for "2407.07737", "user-level", "example-level", "Charles", "convex order".
- **`mfine15/dp-theory-verified`.** No commit since 20 December (last push 17 December). Paper 22 (heterogeneous users) is about estimation rates [abstract only]. Paper 30 uses convex order for likelihood ratios of shuffled batches, not for ELS/ULS [keyword].
- **`google-deepmind/formal-papers`.** Code search gives 0 hits for "2407.07737", "user-level", "example-level". It has a folder `PaperLib/InformationTheory/DifferentialPrivacy` and a general `Probability/ConvexOrder` folder. In `SubsampledGaussian.lean` I read only the theorem headings. I saw no ELS/ULS statement.
- **drewstone.github.io/research.** 11 items, newest 16 December. The only privacy item is on shuffling. [list read]
- **Zenodo.** Date-limited searches (September to December, and again 19 to 31 December). One new neighbour: "Exact order-two Rényi privacy amplification by shuffling" (23 December, 10.5281/zenodo.25568877). It is about local reports and shuffling. [abstract only]

## 3. R1: the closest sources

1. **Charles et al., arXiv 2407.07737 v1, Lemma 1 and Appendix C (10 Jul 2024).** [earlier note] Integer α > 1, one step, direction D_α(mixture ‖ Gaussian). The proof expands the α-th power and uses Jensen. So it needs an integer order. The paper already gives the intuition that Binom(K,p)/K is more concentrated than Bern(p) and that Jensen applies. **The idea of R1 is therefore in the paper. The real-order proof is not.**
2. **Che and Xu, arXiv 2609.01944 (September 2026).** [keyword] Theorem 3.2: for negatively associated participation, the Rényi divergence in the remove direction is at most that of independent sampling, at every integer order α ≥ 2. For random allocation (k = 1) the order reverses for real α < 3/2 when t is large, KL included.
   - This is a different comparison. It keeps the marginals per step and changes the dependence between steps. It does not cite Charles et al. (keyword search).
   - It matters for R1: an integer-order comparison does **not** extend to real orders in general. So the step from integer to real α is not a formality. R1 needs its own argument (convex order), and that argument should be shown in full.
   - Its Proposition 5.2 is about convex order of the likelihood ratios, not of the shift.
3. **Altschuler and Talwar, arXiv 2205.13710, Lemma 2.11 (2022).** [read] Holds for every real α ≥ 1. For a fixed sampling rate q, the worst shift law on a ball puts all mass on the boundary. The proof uses quasi-convexity.
   - It is in the other direction, D_α(Gaussian ‖ mixture).
   - It does not give R1. Applied to Binom(K,p)/K, the rate is 1 − (1−p)^K, which is larger than p. So the bound is weaker than R1 (my deduction).
4. **Ullah et al., arXiv 2605.24879 (2026), and Zhang, arXiv 2612.24559 (15 Dec 2026).** [keyword] Both use convex order or majorization for randomized clipping. There the random variable is the norm estimate (noise scale), not the number of sampled records. No binomial-Bernoulli comparison. Zhang states that convex order alone is not enough in that problem.
5. **"Can Rényi Accountants Beat Lossless Accountants for DP-SGD?", arXiv 2610.17120.** [keyword] No comparison of binomial and Bernoulli shifts in the hits.

I found no general lemma of the form "convex order of the shift law implies order of the Rényi divergence for all real α ≥ 1". The proof is short, so an unindexed or folklore version is possible. Recommended wording: "extends Lemma 1 of Charles et al. from integer to all real orders". Do not write "first".

**State the direction.** Lemma 1 and R1 concern D_α(mixture ‖ Gaussian). An earlier working note of ours (not in this repository) reports that the general convex-order statement fails in its tests for the other direction alone. A two-direction claim needs the extra fact that the remove direction is the larger one.

## 4. R2: wording of the source

- **arXiv v1.** The conjecture is stated for all ε, δ, T, p and K, with no range. Theorems 1 and 2 are stated for all ε ≥ 0. So ε = 0 is inside the literal statement. [earlier note]
- **SaTML 2025 version** (DOI 10.1109/SaTML64287.2025.00055). The full text was read on 2026-12-21. It has no Conjecture 1 and no Rényi Lemma 1. The authors give no reason. [earlier note] Today the IEEE Xplore page gave me no text, so I did not confirm this again.
- The Google Research blog (May 2025) links the SaTML version. It does not mention a conjecture. [read through a page summary]
- I found no slides or poster of the SaTML version.
- So R2 refutes a statement of the **preprint**. It is not a statement of the published paper. Say this whenever R2 is reported. Do not say that the authors withdrew it: no source says so.

Citing works that compare the two methods, and what they say:
- Chua et al., arXiv 2406.14322: uses the tight group accounting of Charles et al. No theoretical ELS/ULS comparison. [keyword]
- Schuchardt et al., arXiv 2502.02410: describes both methods in related work. No statement on the conjecture. [keyword]
- "Learning Privately from Graphs", arXiv 2611.37840: cites the paper for bi-level sampling only. [keyword]
- FaceDiP, arXiv 2612.19012 (11 Dec 2026): cites the empirical finding that user sampling is more accurate at small budgets. [keyword]
- arXiv 2607.14811: one descriptive sentence. [keyword]
- Ganesh, arXiv 2401.10294; Schuchardt et al., arXiv 2403.04867; Dong and Özgür, arXiv 2605.07072; arXiv 2602.17284, 2610.02414, 2610.07212, 2610.12712, 2612.23651: no hit for "Charles et al.", "ULS" or "user-level sampling". [keyword]

**Public copies of our own work.** A GitHub code search for the two sampling terms returns our own public repositories (Lean files dated 2026-12-21). They are not independent prior art. A later scout must not count them.
The same search returns a third-party draft on patient-level DP-SGD with a slice cap (14 December 2026). It uses the binomial mixture pair with a capped count. It has no ELS/ULS comparison. [read]

## 5. Queries

- OpenAlex: `cites:W4400601193`, `cites:W4410609246`; searches "user-level differential privacy conjecture counterexample", "example-level sampling user-level sampling differential privacy", "ELS ULS differential privacy", "Binomial mixture of Gaussians hockey-stick convex order", "user-level DP-SGD accounting", "mixture of Gaussians mechanism group privacy Renyi convex order".
- Semantic Scholar: citations with contexts, both versions.
- arXiv API: "user-level" + "example-level" + privacy; "convex order" + privacy; "user-level" + "DP-SGD"; "group privacy" + subsampl; "mixture of Gaussians" + "differential privacy"; all "differential privacy" entries of 19 to 23 December.
- Zenodo: "example-level sampling" (0 hits), "user-level sampling" (0 hits), "2407.07737" (1 unrelated hit), and field searches on privacy with conjecture, counterexample, subsampled Gaussian, DP-SGD, group privacy, convex order, hockey-stick, Rényi, Charles and Ganesh.
- GitHub code search in the three repositories: 2407.07737, "user-level", "example-level", ULS, Charles, "convex order", sigma_ELS. Global: the two sampling terms together.
- Web: "Charles Ganesh McKenna conjecture ... counterexample", "σ_ELS ≤ K σ_ULS", convex order with Rényi divergence of Gaussian mixtures, the SaTML title with slides and poster.

## 6. Limits

Not read:
- IEEE Xplore page (empty today). OpenReview copy of the workshop version (not tried, bot check). ResearchGate copy (not tried).
- Jiang et al., "Calibrating Noise for Group Privacy in Subsampled Mechanisms", arXiv 2408.09943: no HTML version, so the text is **not read**. It is on a near topic. Check it by hand before a public claim.
- "Patient Privacy in Differentially Private Diagnostic Models", DOI 10.1145/3806007.3810963 (June 2026): cites the paper, seen by title only.
- Most other citing works: by title or citation context only.
- Google Scholar: not tried.

Search limits:
- Keyword search in a text can miss a statement that uses other words.
- Zenodo free-text search is noisy. I looked only at the first 15 to 25 hits of each query.
- GitHub code search does not index PDF files. The file list of `formal-papers` was truncated.
- I did not check the proofs or the numbers of R1 and R2. This note is about prior art only.
