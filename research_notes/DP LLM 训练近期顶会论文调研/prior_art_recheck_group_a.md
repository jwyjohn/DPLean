# Prior-art recheck, Group A (claims A1 to A8)

Date of check: 2026-12-23. Checker: Opus 5.6 subagent, alone, adversarial brief.
Claims: `prior_art_recheck_claims.md`, Group A. The SOTA repository of Continuable Intelligence was not screened here. Another note covers it.

**Labels.** [read] = I read the statement in the source text. [tool] = read through a tool that summarises. [abstract] = only title, abstract or record description. [earlier note] = taken from an older note in this folder; I did not open the source again. [mine] = my own derivation, not checked by anybody.

**NOT FOUND** means only that this search did not find a source.

I did not check the correctness of any proof in the sources below.

## 0. Main result

**A2 is already public.** Drew Stone published a proof of the stronger clone theorem on 15 December 2026.
- It covers all adaptive randomizers and all measurable output spaces.
- Our first commit of `DPLean/Shuffle/StrongerClone.lean` is of 22 December 2026. So the other proof is one week older.
- The proof idea is also the same as ours (Section 2).
- The same paper refutes Theorem 5.2 of 2208.04591 with 4-ary randomized response and n = 2. This is the same family as our counterexample.
- I saw no Lean proof of it. The page says that no human expert has checked the proof.

## 1. Verdict table

| Claim | Verdict | Closest source | Date | Confidence | Collision risk |
|---|---|---|---|---|---|
| A1. Substitution = remove, without replacement, is false | NOT FOUND | arXiv 2405.20769v2, end of Section 8 (the conjecture) [earlier note]. No v3 | v2: 8 Apr 2025 | Medium-high | Medium. The SOTA project already worked on Conjecture 12 of the same paper |
| A2a. Stronger clone theorem is true (adaptive, hockey-stick) | **KNOWN** | D. Stone, "The stronger clone bound for privacy amplification by shuffling holds for every local randomizer", **Theorem 1** [read]. https://drewstone.github.io/research/shuffling-stronger-clones/ | 15 Dec 2026 | Very high that the statement is the same | It has happened |
| A2b. Parametrised form (Lemma 3.5) is false | **KNOWN** | Same work. Web page: Lemma 3.5 fails at p = 1/(e^ε₀+k−1), k = 4. Paper: **Proposition 28** (Theorem 5.2 of 2208.04591 fails) [read] | 15 Dec 2026 | High | It has happened |
| A2c. Theorem 4.7 of arXiv 2304.05007 is false | FOLLOWS EASILY FROM Stone, Proposition 28 | The table of 2304.05007 gives this theorem the parameters of k-ary randomized response [earlier note]. Stone does not state this consequence | 15 Dec 2026 | High | High |
| A2d. Corrected (p, β, q) theorem with a fourth symbol | NOT FOUND in the general form. The case p = q = e^ε₀ is KNOWN | Errata of 2208.04591v2, Lemma 7.3 [earlier note] | 30 Oct 2023 | Medium | Medium-high |
| A3. BLT Conjecture 9.1 is false | NOT FOUND as a stated refutation. The tools are classical (earlier note) | `mfine15/dp-theory-verified`, paper 14, list of open questions: still asks about Conjecture 9.1 [read] | 16 Dec 2026 | Medium-high | Medium |
| A4 (1). "No tight dominating pair exists" is false | **FOLLOWS EASILY FROM** a known theorem | Zhu, Dong, Wang, arXiv 2106.08567, **Proposition 8**: "Any mechanism has a tightly dominating pair of distributions." [read] | June 2021 | Very high | Not a new idea. Present it as a remark |
| A4 (2). Worst step is one of two scalar pairs | FOLLOWS EASILY FROM two published lemmas. The statement with a proof: NOT FOUND | 1807.01647, Theorem 2, and 2310.15526, Lemmas 4.5 and 4.6 [earlier note]. Conjecture: 2508.15089, end of Section 3.2 [read] | 2018, 2023 | High | Medium |
| A5. σ_ELS ≤ K σ_ULS is false | NOT FOUND | arXiv 2407.07737 v1, Conjecture 1. Still only v1 | 10 Jul 2024 | Medium-high | Low-medium |
| A6. Sharp constant C*(ε₀) of the mutual information | Formula NOT FOUND. **PARTLY KNOWN** structure | Stone, **Theorem 24** (sharp constant J* for the hockey-stick curve) [read]. Shvets, Zenodo 25565067, **Theorem 1** (exact order-two Rényi maximum) [read] | 15 Dec 2026 and 23 Dec 2026 | Medium-high | **Very high** |
| A6, binary alphabet: sinh²(ε₀/2) | FOLLOWS EASILY FROM known results | Shvets, 2602.09029v6 and 2603.18080v2 [earlier note] | 2026 | High | High |
| A7 (a). Any random shift V, remove dominates add | NOT FOUND in the general form. Short extension of a known proof | SOTA note, Theorem 2 [earlier note] | 5 Dec 2026 | Medium | High |
| A7 (b). Implied GDP parameter is monotone | FOLLOWS EASILY (products of the Poisson pair: SOTA note, Lemmas 10 and 11) | [earlier note] | 5 Dec 2026 | Medium-high | High |
| A7 (c). Adaptive, patient-level, multi-group DP-SGD forms | NOT FOUND | none closer than the SOTA note | | Medium | Medium |
| A8. Poisson pair is not dominating for a fixed batch, zero-out | NOT FOUND as a stated refutation. Easy to see from known material | arXiv 2508.15089, Section 3.2 [read]: for p = 1 and B < n the other record in the batch moves too, so the real pairs are not the Poisson pair. Contrary statement: a 2026 preprint [earlier note] | 20 Aug 2025 | Medium-high | Low-medium |

## 2. A2 in detail

**Dates (UTC, from the public GitHub history and build list of the site).**
- 2026-12-15 01:44: commit "the withdrawn stronger-clone shuffling bound holds for every randomizer".
- 2026-12-15 02:17: merged (pull request 100) and built with success.
- 2026-12-15 06:17: the 33-page paper replaced the first text.
- The page says that the first proof is of 14 December 2026.

**Statement.** Theorem 1 of the paper: for every n ≥ 1, every ε₀ > 0, every adaptive sequence of ε₀-DP randomizers and all neighbouring datasets:
- the hockey-stick divergence of each order is at most the one of the reference pair with clone probability 2/(e^ε₀+1);
- a Markov kernel maps the reference pair to the real pair.

This is at least as strong as our A2. It also contains the kernel form. For us that form has only a paper proof.

**Proof idea.** It is the same as ours in each main point that I compared.
- Both use the density max(R₀, R₁)/e^ε₀ as the common part.
- Both use a one-step comparison of a convex function at two end points.
- Both use backward induction over the steps.
- Both use Blackwell's theorem for the kernel.

So do not call the method new.

**Independent citation.** A. Shvets, Zenodo 25552475 (23 December 2026), p. 2, says that the clone comparison was "proved in full generality by Stone". [read]

**What I did not find for A2:** a Lean proof or another formal proof. `Tongji708A/verified-clonereduction` (December 2026) formalises small algebra steps of the 2021 paper only. [read: README]

**Effect on our texts.** These places need a correction, as for Conjecture 12:
- `docs/洗牌与缓冲区猜想.md`: Section 0 (theorems A and B), Section 1.5 and the table of Section 3.
- `docs/文献对照.md`, Section 4.1, the row on 2208.04591.
- `prior_art_shuffle_blt.md`: the verdict "NOT FOUND" for S2 and S3, and the safe wording of S2 ("no earlier proof exists").
- The public repository, where it says the same.

I did not edit any of these files.

**Safe wording.** "The first public proof that we know is by D. Stone (15 December 2026). Our proof is of 22 December 2026 and has the same main idea. Our version is checked in Lean."
Say "independent" only if the authors can confirm it. I cannot check that.

## 3. A6 in detail

**What the new sources have.**
- **Stone, Theorem 24.** One common randomizer, countable outputs. The worst hockey-stick curve is a Gaussian shift of variance J*/n, up to an explicit error of order 1/n. J* = (E−1)²·max{1/E, 2/(E+2)}, E = e^ε₀. The change is at E = 2.
- **Stone, Theorem 24 (d).** The variance is at most 1/Σ(1/J_i), where J_i uses the report law of user i. This is a harmonic-mean form. Our `shuffleChi_le` has the plain average, so the inequality of Stone looks at least as strong.
- **Shvets 25565067, Theorem 1.** For each n ≥ 2 and arbitrary other users, the exact maximum of the order-two Rényi divergence over all ε₀-DP channels. The bounds hold on each measurable space.
- **Shvets 25552475.** The exact worst privacy curve for small n.

**Why they are not A6.** They compare two inputs. A6 compares one input with the average over the input law. The words "mutual information" do not occur in the text of these three papers. C* and the change at E = 3 do not occur either.

**What they do take away.**
- `prior_art_shuffle_sharp_dp.md`, Section 2.4, has the value max{(E−1)²/E, 2(E−1)²/(E+2)} as our numerical observation. **It is now a published theorem of Stone.** Cite it.
- "The exact worst case over all ε₀-DP randomizers, to first order" is now known for the hockey-stick curve. Do not claim this type of result in general. Claim it only for mutual information.

**Short route to A6 [mine, a sketch, not checked].**
1. A mixture of rows is again an allowed row. So KL(P_x ‖ P̄) can be written as an integral of χ² terms between allowed rows.
2. The method of Shvets 25565067 bounds χ² for each n and for arbitrary other users.
3. The remaining problem over the input law is the small linear program that the older notes describe.

A specialist could do this quickly. Shvets published two papers on this subject today. Su, Cheng and Wang have announced a manuscript on the same model [earlier note]. So the risk of a parallel result is very high.

## 4. Other sources that I opened

| Source | Result for Group A |
|---|---|
| `mfine15/dp-theory-verified` (first commit 16 Dec 2026; 32 papers, Lean) | README [read]. Papers 07, 08, 14, 19, 22 and 30: keyword search. No collision. Paper 30 uses the bounds of Feldman and Shenfeld for shuffling. Paper 19 treats zero-out shuffling, not a fixed batch |
| `LUOLINGc325/EDGE-Public` (585 projects, from 25 Nov 2026) | Catalogue searched for privacy words. Project 209 (shuffled product randomized response) and `deletion-posterior-majorization` opened in part. No collision. The second one cites 2511.15051 for a fixed likelihood; it has no ε₀-DP class |
| Shvets, Zenodo 24088069, "Uniform Rényi Privacy Amplification by Shuffling" (9 Nov 2026, with Lean) | Headings and abstract. Rényi budget, not pure ε₀-DP |
| Zenodo 24215419, 24451490, 24569353, 25102316, 23244258 | Descriptions or titles only. Shuffled Gaussian DP-SGD (Conjecture 3.2 of 2403.17673). Not Group A |
| Zenodo 25334428 (Houlberg) | Description only. Another question |
| arXiv 2610.42139, 2610.17120, 2609.01944, 2610.02414, 2605.15648, 2612.24363, 2612.25604, 2606.11760, 2608.28934, 2611.37840, 2602.17284, 2604.28032, 2610.12712 | Full text searched by keyword. None settles A1, A3, A4, A5 or A8 |
| `JetBrains-Research/opake` | Accounting page and one source file read in part. The truncated form uses Theorem 3.1 of 2508.15089. No zero-out pair |
| `haowang94/DPlean4`, `Ezrnest/FormalDP` | README. No collision |

**Versions on arXiv, seen on 2026-12-23.** No new version since the older notes:
2405.20769 v2; 2208.04591 v2; 2404.16706 v3; 2508.15089 v1; 2407.07737 v1; 2511.15051 v1; 2504.07414 v6; 2304.05007 v5; 2506.08201 v1; 2611.37850 v1.

## 5. Searches

- **Zenodo API**, records from June (some from mid-September) to December 2026, about 60 queries. Words: stronger clone; clone theorem; shuffle model; amplification by shuffling; hockey-stick; local randomizer; variation-ratio; privacy blanket; mutual information with local privacy or randomized response; buffered linear Toeplitz; BLT rational; rational approximation; matrix mechanism; sampling without replacement; privacy curve; subsampled Gaussian; user-level and example-level; zero-out; dominating pair; truncated Poisson; random shift Gaussian; DP-SGD; Lean with differential privacy; conjecture or counterexample with differential privacy; others. One query timed out and was repeated. I read titles for all shown hits. For large result lists I saw only the first 25 to 50.
- **Zenodo, by author:** all 39 records of A. Shvets were counted. I read the newest descriptions, not all 39.
- **GitHub:** about 20 repository searches and about 30 code searches. Words: the arXiv numbers; stronger clone; LocalRandomizer; hockeyStick; buffered linear Toeplitz; example-level sampling; truncated Poisson with zero-out. Also issue search. Some repository searches gave no hits at all, so their words were possibly too strict.
- **Citing papers since June 2026:** Semantic Scholar for 2405.20769 (24), 2208.04591 (75), 2404.16706 (41), 2508.15089 (9), 2407.07737 (54), 2511.15051 (1), 2504.07414 (6). OpenAlex for three of them. OpenAlex lists Zenodo records; Semantic Scholar showed none.
- **arXiv API:** nine lists by date (shuffling, subsampled Gaussian, without replacement, user-level sampling, Toeplitz, Poisson sampling, mutual information).
- **Web search:** nine queries on A1 to A6, TPDP 2026 and MathOverflow. The pull request of Stone appears for the words "stronger clone shuffling errata conjecture proved".
- **differentialprivacy.org:** category page [tool]. No open problem on shuffling, BLT or user-level sampling.

## 6. What I could not read

- eprint.iacr.org, OpenReview, Project Euclid: not opened, because of bot checks. A newer version of ePrint 2026/667 can be missing here.
- The announced shuffle-DP manuscript of Su, Cheng and Wang: not found.
- The published version of 2506.08201 (Foundations and Trends in Privacy and Security, 10 Dec 2026, DOI 10.1108/ftsec-08-2025-0052): the site returned 403. It can contain an update on the number of BLT buffers. **This is the main gap for A3.**
- TPDP 2026: I found no list of accepted papers. Google Scholar: not used. MathOverflow: only one web search, nothing found.
- Stone's paper: I read the web page, the introduction, the statement of Theorem 24, Proposition 28 and Section 8. I did not check the proofs.
- Private repositories, talks, social media and theses are not covered.
