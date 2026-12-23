> Note for this repository: this is the original text of an independent prior-art check of 23 December 2026. The claim labels are in `research_notes/` (`prior_art_recheck_claims.md`). The files in `scratch/` are working files. They are not in this repository.

Screened **184 problem folders** in the [Continuable Intelligence repository](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/tree/e18ec6c6a430dd85026b8e6f919210b4a71fa3b7/problems). The [newest commit](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/commit/e18ec6c6a430dd85026b8e6f919210b4a71fa3b7) was 22 December 2026, 03:32 UTC. It withdrew 13 additional results whose titles I also screened.

I searched all 184 READMEs, 368 accompanying PDFs, the catalogue, and the other public repository, [RNT-LIGHT](https://github.com/continuable-intelligence/RNT-LIGHT). I also screened 20,567 arXiv titles, 511 Zenodo records from dated searches, and 698 distinct citing records from OpenAlex.

**Every source in the table was read at the level of its full relevant statement.** Confidence concerns the verdict. Dates refer to the versions examined.

Detailed referee notes, including mathematical deductions and source comparisons

| Claim | Verdict | Closest source and date | Finding | Confidence |
|---|---|---|---|---|
| A1 | FOLLOWS EASILY FROM A NAMED SOURCE | [Lebeda et al., Theorem 8, Proposition 9(2), §8](https://arxiv.org/pdf/2405.20769v2), 8 Apr 2025 | Differentiate the two-step total variation comparison at sampling probability one. | High |
| A2 | **KNOWN** | [Stone, Theorem 1(a), Proposition 3](https://raw.githubusercontent.com/drewstone/drewstone.github.io/ad2a0fdc7c8f2d2a35ee70a0bd6008cdf708ca26/public/research/shuffling-stronger-clones/paper.pdf), **15 Dec 2026** | Both the adaptive theorem and the failure of Lemma 3.5 are explicit. | Very high |
| A3 | NOT FOUND | [Dvijotham et al., Conjecture 9.1](https://arxiv.org/pdf/2404.16706v3), 6 May 2024 | The recent logarithmic-memory BLT results establish different approximation guarantees. | Medium |
| A4 | FOLLOWS EASILY FROM A NAMED SOURCE | [Balle et al., Theorem 2](https://arxiv.org/pdf/1807.01647v2), 23 Nov 2018. [Choquette-Choo et al., Lemmas 4.5 and 4.6](https://arxiv.org/pdf/2310.15526v2), 4 May 2024 | Advanced joint convexity and Gaussian alignment give the scalar extrema. [Zhu et al., Proposition 8](https://arxiv.org/pdf/2106.08567v3), 31 May 2022, settles unrestricted existence. | High |
| A5 | FOLLOWS EASILY FROM A NAMED SOURCE | [Charles et al., Theorems 1 and 2, Conjecture 1](https://arxiv.org/pdf/2407.07737v1), 10 Jul 2024 | Their exact formulas yield counterexamples by elementary Gaussian comparisons. The [published version](https://doi.org/10.1109/SaTML64287.2025.00055), 2025, omits the conjecture. | High |
| A6 | PARTLY KNOWN | [Su et al., Lemma 1](https://arxiv.org/pdf/2511.15051v1), 19 Nov 2025. [Shvets, Proposition 3.4, Theorems 6.3 and 6.4](https://arxiv.org/pdf/2602.09029v6), 11 Jul 2026 | The fixed-channel coefficient and binary asymptotics have substantial prior coverage. I found no exact unrestricted \(C^*\) formula. | Medium |
| A7 | PARTLY KNOWN | [SOTA, Theorems 2 and 3, Lemmas 9–12](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/blob/99d5fe0f/problems/subsampled-gaussian-privacy/subsampled-gaussian-privacy.pdf), 5 Dec 2026. [Ganesh, Theorem 3.1](https://arxiv.org/pdf/2401.10294v2), 13 Mar 2024 | The general direction comparison and weak monotonicity follow by extending SOTA's argument. Patient-level domination was public. I found no complete multi-group statement. | High |
| A8 | FOLLOWS EASILY FROM A NAMED SOURCE | [Chua et al., equations (1) and (2)](https://arxiv.org/pdf/2403.17673v2), 6 Jun 2024 | The one-coordinate marginal and the optimal Poisson threshold give strict failure. A 2026 preprint states the contrary. | High |
| B1 | PARTLY KNOWN | [Che and Xu, Proposition 5.1](https://arxiv.org/pdf/2609.01944v1), 1 Sep 2026 | Gives strict add-direction failure for \(\epsilon\ge T\log(1/(1-k/T))\). I found no all-threshold result. | High |
| B2 | PARTLY KNOWN | [Che and Xu, Theorem 3.2, Corollaries 3.7 and 3.8, Proposition 7.1](https://arxiv.org/pdf/2609.01944v1), 1 Sep 2026 | Integer orders and selected asymptotic results are public. The real-order extension below two remains unmatched. | High |
| B3 | PARTLY KNOWN | [Che and Xu, Theorem 4.3](https://arxiv.org/pdf/2609.01944v1), 1 Sep 2026 | The limiting \(3/2\) transition for \(k=1\) is explicit. I found no finite-\(T\) exact formula for general \(k\). | High |
| B4 | PARTLY KNOWN | [Vats, Theorem 4.3](https://zenodo.org/records/25511848), 22 Dec 2026 | Covers one allocation and integer orders. The \(p\ge2\) extension follows from supermodular comparison. I found no matching condition below two. | High |
| B5 | FOLLOWS EASILY FROM A NAMED SOURCE | [Che and Xu, proof of Theorem 3.2](https://arxiv.org/pdf/2609.01944v1), 1 Sep 2026. [Liu and Xie, Theorem 1.1](https://arxiv.org/pdf/2609.12820v2), 22 Oct 2026 | Size bias, supermodular comparison and Hölder give the real-order bound. The moment comparison supplies the reverse direction. | High |
| B6 | NOT FOUND | [Dong and Ganesh, Conjecture 6.2](https://arxiv.org/pdf/2602.09338v2), 11 Jun 2026 | I found no public counterexample to the participation-based blocking conjecture. | Medium-high |
| B7 | NOT FOUND | [Pillutla and Upadhyay, Conjecture 4.7, Question 5.6](https://arxiv.org/pdf/2506.08201v1), 9 Jun 2025 | The arXiv monograph leaves it open. [Kalinin et al., Theorem 4](https://arxiv.org/pdf/2601.22334v3), 26 Sep 2026, covers a special workload and schema. | Medium |
| B8 | NOT FOUND | [Kalinin et al., §4, unnumbered conjecture](https://arxiv.org/pdf/2505.12128v3), 1 Mar 2026 | The ICLR version retains the conjecture. I found no public rational counterexample. | Medium-high |
| B9 | FOLLOWS EASILY FROM A NAMED SOURCE | [Mahloujifar, Melis and Chaudhuri, Theorem 3.1](https://proceedings.mlr.press/v267/mahloujifar25a.html), Jul 2025 | Their subset inequalities yield the formula by telescoping. A two-level reweighting of randomized response attains it. The construction is my deduction. | High |
| B10 | FOLLOWS EASILY FROM A NAMED SOURCE | [Mironov, Proposition 11](https://arxiv.org/pdf/1702.07476v3), 25 Aug 2017. [Riess et al., Proposition 2.4](https://arxiv.org/pdf/2602.04562v3), 29 May 2026 | Iterate the weak triangle inequality. A Bernoulli chain proves both sharpness statements. I found no explicit publication of the complete result. | High |
| B11 | NOT FOUND | [Fitzsimons, Theorem 3.1 and §7](https://arxiv.org/pdf/2607.14406v1), 15 Jul 2026 | Explicitly leaves [Pujol and Desfontaines, Algorithm 1](https://differentialprivacy.org/open-problem-better-privacy-guarantees-for-larger-groups/), 26 Jun 2023, open. | High |
| B12 | PARTLY KNOWN | [Rudd, Lemma 2.1 and §2.1](https://zenodo.org/records/25442428), 20 Dec 2026. [Asoodeh, Remark 4.5](https://arxiv.org/pdf/2612.00407v1), 30 Nov 2026 | The common-measure reduction is public. The finite formulas follow with additional arguments given in my notes. | High |
| B13 | NOT FOUND | [Kuang et al., Theorem 1 and §7](https://arxiv.org/pdf/2605.29388v2), 31 May 2026. [Awan and Ramasethu, Theorem 16](https://arxiv.org/pdf/2308.08343v3), 11 Nov 2024 | Both impose stronger privacy conditions for their optimality results. I found no integer criterion. | Medium-high |
| B14 | FOLLOWS EASILY FROM A NAMED SOURCE | [Rinberg et al., Theorem 2, Appendix C.3](https://arxiv.org/pdf/2506.12553v2), 2 Apr 2026. [Mironov, Proposition 1](https://arxiv.org/pdf/1702.07476v3), 25 Aug 2017 | Conditioning gives the Bernoulli comparison. Gaussian maximum concentration gives sharpness with unbounded classes. | High |
| B15 | FOLLOWS EASILY FROM A NAMED SOURCE | [McKenna and Sheldon, Appendix Lemma 1](https://arxiv.org/pdf/2010.12603v1), 23 Oct 2020 | Uniform selection among accepted candidates and Jensen's inequality give the strict factor two. | Very high |
| B16 | PARTLY KNOWN | [SOTA, Theorem 1, Lemmas 10 and 11](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/blob/99d5fe0f/problems/subsampled-gaussian-privacy/subsampled-gaussian-privacy.pdf), 5 Dec 2026 | A special crossing theorem and its general sign argument are public. I found no exact inner-radius and outer-radius classification. | High |

### Version checks

* **A2.** Stone's [first GitHub PDF](https://raw.githubusercontent.com/drewstone/drewstone.github.io/ad2a0fdc7c8f2d2a35ee70a0bd6008cdf708ca26/public/research/shuffling-stronger-clones/paper.pdf) explicitly refutes Lemma 3.5. The [second PDF](https://raw.githubusercontent.com/drewstone/drewstone.github.io/301e2fddde8fe04d21bbc7a5149e81d540a06451/public/research/shuffling-stronger-clones/paper.pdf) retains the counterexample in Proposition 28. I read both statements and reproduced the divergences \(3/125\) and \(2/125\) exactly.
* **A6.** Shvets published [Zenodo 25552475](https://zenodo.org/records/25552475) and [25565067](https://zenodo.org/records/25565067) on 23 December. I read both Theorems 1. They optimize hockey-stick and order-two Rényi divergences respectively.
* **B1 to B5.** [Vats 25511848](https://zenodo.org/records/25511848) is version 1.1.0. I read Theorems 4.1–4.5. [Pouly 25214784](https://zenodo.org/records/25214785) resolves to the 14 December paper. I read Theorems 1.3 and 19.1.
* **B12.** [Rudd 25167006](https://zenodo.org/records/25167006) has three subsequent releases. I read the original and [version 0.1.3](https://zenodo.org/records/25442428). I also read [Lee, Ghoukasian and Asoodeh, Theorem 4.6](https://arxiv.org/pdf/2612.22436v1), 14 December. That theorem concerns independent output draws.

### What I could not read

| Source | Reading status |
|---|---|
| [Published Pillutla and Upadhyay monograph](https://doi.org/10.1108/ftsec-08-2025-0052) | **Not read.** Publisher returned HTTP 403. The complete arXiv conjecture and open question were read. |
| [Latała, 1997, Lemma 5](https://duch.mimuw.edu.pl/~rlatala/papers/AOPSUMS97.pdf) | **Not read.** HTTP 403. |
| [Christofides and Vaggelatou, 2004](https://www.sciencedirect.com/science/article/pii/S0047259X03000642) | Abstract only. The supermodular comparison was also read in Che and Xu's proof. |
| Vats's linked GitHub repository | **Not read.** GitHub returned HTTP 404. The Zenodo paper was read. |
| Rudd versions 0.1.1 and 0.1.2 | Release metadata only. |
| Semantic Scholar citation API | **Not read.** HTTP 429. OpenAlex supplied the citation searches. |
| Some GitHub search result pages | **Not read.** Rate limits prevented exhaustive platform-wide coverage. The requested Continuable Intelligence repository was screened completely. |

The mathematical deductions are documented separately from the published results. I verified the small-instance B9 construction and B10 endpoint calculations in checks.py. All files I created are under `scratch/night3/codex/`. No project file was edited.