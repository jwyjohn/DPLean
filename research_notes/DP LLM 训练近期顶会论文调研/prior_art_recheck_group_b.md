# Prior-art recheck, Group B (B1 to B16)

Date of the check: 2026-12-23. Claims: `prior_art_recheck_claims.md`.

## How to read this note

- The aim was to show that a claim is already public. A hit is a success.
- "NOT FOUND" means only that this search did not find it. It does not mean that nobody has it.
- [read] = I read the statement itself. [abstract] = I read only the abstract or the record page. [tool] = a tool made the summary. [notes] = taken from an earlier project note.
- I did not check the proofs of the sources. I did not check the proofs of the project.
- "Changed" compares with the earlier notes in this folder.
- Before I wrote this note, I saw the tables in `prior_art_recheck_sota_repo.md` and `reviews/codex_recheck_prior_art.md`. My searches were separate. For B10 and B15 I used the same short argument as those files, after I checked it by hand.

## Result in short

- No source states a full claim of B1 to B16, except for special cases that the table names.
- No tracked arXiv paper has a version later than the earlier notes. Vats is still at v1.1.0. Rudd is still at v0.1.3.
- Three verdicts or labels changed: B9, B11 (context only) and B15.
- Two published statements disagree with the wording of our claims, or seem to. They are in the section "Near collisions" (B9 and B15).

## Table

| Claim | Verdict | Closest source (date, link) | Confidence | Collision risk | Changed? |
|---|---|---|---|---|---|
| B1 | PARTLY KNOWN | Che and Xu, Prop. 5.1: strict failure of the add direction for large eps only. 1 Sep 2026, https://arxiv.org/abs/2609.01944 [notes]. Vats: for k = 1, Poisson has the smaller reverse Renyi divergence at all real orders > 1. This is not the curve at each eps. 22 Dec 2026, https://zenodo.org/records/25511848 [abstract] | medium-high | high | no |
| B2, integer orders | KNOWN | Che and Xu, Thm 3.2 [notes] | high | – | no |
| B2, real orders >= 2 | FOLLOWS EASILY FROM Christofides and Vaggelatou 2004 (supermodular order), used in Che and Xu [notes] | same | medium-high | high | no |
| B2, orders in [3/2, 2) | NOT FOUND | Che and Xu, open problem O5 | medium-high | high | no |
| B3, k = 1, large T | KNOWN | Che and Xu, Thm 4.3: the crossing order tends to 3/2 [notes] | high | – | no |
| B3, exact order at finite T, general k | NOT FOUND. The lower bound is a small-signal expansion and is easy for an expert. | same | medium | high | no |
| B4, p = 2, and k = 1 with integer p | KNOWN | Second-moment calculation; Vats, Thm 4.3 [notes] | high | – | no |
| B4, real p >= 2 | FOLLOWS EASILY FROM Christofides and Vaggelatou 2004 [notes] | same | medium-high | high | no |
| B4, 1 < p < 2 with the condition | NOT FOUND | Che and Xu, open problem O4. Same family, other question: Pouly, Thm 1.3 and 19.1, 14 Dec 2026, https://zenodo.org/records/25214785 [read] | medium | high | no |
| B5 | Integer orders: KNOWN (Che and Xu, Thm 3.2). Real orders >= 2: FOLLOWS EASILY FROM the same supermodular order [notes] | same | medium-high | medium-high | no |
| B6 | NOT FOUND | Dong and Ganesh, Conjecture 6.2, v2, 11 Jun 2026, https://arxiv.org/abs/2602.09338 . No v3. No citing paper that I saw treats it. | medium-high | low-medium | no |
| B7, general statement and both criteria | NOT FOUND | Monograph, Conjecture 4.7, 9 Jun 2025, https://arxiv.org/abs/2506.08201 | medium. The published book is not read. | medium | no |
| B7, single pattern with prefix sums | KNOWN | Kalinin et al., Thm 4, v3, 26 Sep 2026, https://arxiv.org/abs/2601.22334 [notes] | high | – | no |
| B8, general statement | NOT FOUND | Kalinin et al., Section 4, v3, 1 Mar 2026, https://arxiv.org/abs/2505.12128 . The case k = 1 is already visible in print [notes]. | medium-high | medium | no |
| B9, delta = 0 | KNOWN | Steinke, Nasr, Jagielski, Thm 5.2, May 2023, https://arxiv.org/abs/2305.08846 [notes] | high | – | no |
| B9, delta > 0, upper bound | FOLLOWS EASILY FROM Mahloujifar, Melis, Chaudhuri, Thm 3.1, https://arxiv.org/abs/2410.22235 [notes] | same | medium-high | – | no |
| B9, delta > 0, closed form and attained | NOT FOUND as a statement. The simplest extremal mechanism is PUBLIC. | Xiang et al., App. C-C, v2, 18 Sep 2026, https://arxiv.org/abs/2509.08704 [read]. Keinan, Shenfeld, Ligett, App. B.2, https://arxiv.org/abs/2503.07199 [read] | medium | medium-high | **yes, closer than the claim list says** |
| B10, order and multiplier are valid | FOLLOWS EASILY FROM Mironov 2017, Prop. 11 (repeat it), https://arxiv.org/abs/1702.07476 [notes]. The tool is also in Lean: `renyiDiv_gen_weak_triangle`, 16–17 Dec 2026, https://github.com/mfine15/dp-theory-verified [notes] | same | high | medium | no |
| B10, largest order and best multiplier at beta | NOT FOUND | none. An expert can find a two-point example fast. | medium | medium (folklore) | no |
| B11 | NOT FOUND | "Better Privacy Guarantees for Larger Groups", 15 Jul 2026, https://arxiv.org/abs/2607.14406 [read]. It says that the analysis of Algorithm 1 "remains open". | medium-high | medium | **context: the wider problem has a published answer** |
| B12 | PARTLY KNOWN | Rudd, v0.1.3, 20 Dec 2026, https://zenodo.org/records/25442428 [notes]. Also "Locally Private Multi-Sampling", 14 Dec 2026, https://arxiv.org/abs/2612.22436 [notes] | medium-high | high | no |
| B13 | NOT FOUND | Kuang et al., v2, open question in Section 7, https://arxiv.org/abs/2605.29388 [notes]. Awan and Ramasethu, https://arxiv.org/abs/2308.08343 [tool] | medium | low-medium | no |
| B14 | PARTLY KNOWN | Rinberg et al., Thm 2, https://arxiv.org/abs/2506.12553 [notes]. Jin and Dai, ICML 2025, Thm 1 [notes] | medium | medium | no |
| B15 | NOT FOUND as a statement. FOLLOWS EASILY FROM McKenna and Sheldon, App. A, Lemma 1 | https://arxiv.org/abs/2010.12603 , 23 Oct 2020 [read] | medium-high | medium | **yes, "follows easily" added** |
| B16 | PARTLY KNOWN | Public note of 5 Dec 2026, Lemmas 10 and 11; Gulisashvili and Tankov, https://arxiv.org/abs/1406.0394 , for the two radii as limits [notes] | medium | medium-high | no |

## Near collisions

### B9: one-run auditing

1. Xiang et al. claim tight results for general f-DP, with delta > 0.
2. Their Theorem 1 says that independent f-DP channels dominate every audit.
3. Our maximum is larger than their bound. This looks like a contradiction.
4. It is not one. Their Appendix C-C adds Assumption 1, which limits the dependence between errors.
5. The same appendix gives a counterexample without the assumption: the mechanism releases all bits with probability delta, and nothing otherwise.
6. For eps = 0, m = r = v = 2, K = 2, that mechanism attains our formula. At delta = 1/10 both values are 13/40. The value for independent channels is 121/400.
7. So the idea of an all-or-nothing extremal mechanism is public. Keinan et al. also use it (App. B.2).
8. I found no closed form for the maximum, and no general extremal mechanism.
9. Advice: cite both papers. Do not write that Theorem 1 of Xiang et al. is false. Write that it needs Assumption 1.

### B11: larger groups

1. The paper 2607.14406 answers the wider open problem, after it repairs the case of count zero.
2. Its Theorem 1.1 gives the best rate, of order n^(-2). It uses shifted log-Gaussian noise.
3. It does not analyse Algorithm 1.
4. Azize's note (July 2023) tries Algorithm 1: https://achraf-azize.github.io/Open_problem_Better_privacy_guarantees_for_larger_groups.pdf [read].
5. That note gives only a formal bound on the KL divergence, with "TO DO" for the Renyi orders. It has no value rho/2.
6. Advice: cite both. Say "Algorithm 1", not "the open problem".

### B15: permute-and-flip

1. The short proof: given that r accepts, it wins with probability E[1/(1+N)], where N counts the other acceptors.
2. Jensen gives at least 1/(1 + S - p_r), where S is the sum of all p. S >= 1, so this is more than 1/(2S).
3. So the error of permute-and-flip is more than half of the error of the exponential mechanism, if the error is not zero.
4. This uses only Lemma 1 of the original paper and Jensen. I found no text that writes it.
5. Zhao, Li, Wang, Thm 3.1(4), https://arxiv.org/abs/2402.05864 (ICLR 2025) [read] says that some logits give a ratio of at least 2.
6. This disagrees with the strict bound, unless the error is zero or a limit is meant. Their Example 3.2 gives 2x/(1+x), which is below 2.
7. My random test (20000 score vectors, 2 to 6 items) had a largest ratio of 1.9999994.
8. Advice: say that the ratio is below 2 for a nonzero error, and that 2 is the supremum. Discuss that theorem.

### B1 to B5: Pouly, Zenodo 25214784 / 25214785

1. I searched the full text and read the introduction, Theorem 1.3 and Theorem 19.1.
2. It compares draws without replacement with i.i.d. draws from the mixture.
3. It uses total variation, chi-square and KL, directly between the two laws.
4. It has no third law (pure noise), no order threshold and no privacy statement.
5. It is not a collision.

### B13

Zenodo 25242862 (15 Dec 2026), "Sharp growth rates for e-values under approximate differential privacy" [abstract], cites Kuang et al. Its abstract has no statement on the best noise. The full text is not read.

## Seen on the way (Group A)

- Zenodo 25565067 (23 Dec 2026): exact order-two Renyi amplification by shuffling [abstract].
- Zenodo 25552475 (23 Dec 2026): how many input values determine shuffle privacy [title only].
- They can matter for A2 and A6.

## Searches

- **arXiv API.** Version check of the 13 named papers and about 10 others. Listings of 9 to 23 Dec 2026 for "differential privacy", "differentially private", "balls and bins". Topic queries in math.PR and stat.ML, and for Renyi divergence, likelihood ratio with mixture, channel simulation, group privacy, larger groups, per-record differential privacy, permute-and-flip.
- **Zenodo.** December 2026: random allocation, balls and bins, Poisson subsampling, elementary symmetric, without replacement, strongly Rayleigh, negatively associated, Shtarkov, private sampling, noisy max, private selection, Gaussian differential privacy. All records of the authors of 25511848 (28) and 25167006 (104), by title.
- **Citing works.** OpenAlex and Semantic Scholar, for the named papers. Most were screened by title only.
- **Web search.** Elementary symmetric polynomials against Bernoulli sampling; random allocation at real orders; banded strategy counterexamples; best log-concave noise for GDP; Renyi group privacy with loss of order.
- **GitHub.** 15 repository queries. Lean code queries: permute-and-flip, random allocation, group privacy, exponential mechanism, noisy max, Shtarkov, hockey stick, balls-in-bins, matrix mechanism, participation, one-run audit, permutation mixture, negatively associated. Markdown queries: permute-and-flip, random allocation, Conjecture 4.7, min-separation. No match by file name, other than the project itself. `opendp/opendp-lean` has the law and the privacy of permute-and-flip, but no file name there points to an error ratio.

## What I could not read

- eprint.iacr.org, OpenReview, Project Euclid: bot checks. Not opened.
- Google Scholar and MathOverflow: not searched.
- The published monograph (10 Dec 2026, DOI 10.1108/ftsec-08-2025-0052): the publisher returned HTTP 403. It could treat B7.
- 2408.09943 (B10) and 2201.03913: no HTML text. Not read.
- Rudd v0.1.3: I did not open the archive in this pass.
- 2608.28934, 2607.06320, 2512.00734, Zenodo 25555026, 25554306, 21881519: title only.
- One GitHub query (one training run, audit, Lean) failed with HTTP 503. GitHub code search does not index every repository.
- Semantic Scholar refused some requests (HTTP 429). OpenAlex can be late by some weeks, so very recent citing papers can be missing.
