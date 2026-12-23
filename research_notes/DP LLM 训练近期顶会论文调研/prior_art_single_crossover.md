# Prior-art check: single crossover of privacy curves (S1, S2, S3)

Checked 2026-12-23 (Opus 5.6 subagent). NOT FOUND means that my search found no source. It is not a proof of novelty.

Notation. M = law of V + noise, N = noise (Gaussian), L = dM/dN, H_ε(M‖N) = E_N(L − e^ε)₊. μ(ε) = implied GDP parameter.
Labels: [read] = I read the statement in the full text. [slides] / [abstract] = only that. [mine] = my own derivation.

## 0. Verdicts

| Claim | Verdict | Exact source | Confidence |
|---|---|---|---|
| **S1.** Conjecture 4.3 of 2403.17673 is true | **KNOWN. Already proved, with the same tool (Ehrhard), and already in Lean 4** | Public repository `continuable-intelligence/continuable-intelligence-mathematical-results`, folder `problems/subsampled-gaussian-privacy`, Theorem 1; public since 5 Dec 2026 | 99% |
| **S2.** Implied GDP parameter is constant or increasing; at most one crossing, for every shift law V | **FOLLOWS EASILY FROM KNOWN.** Lemmas 10 and 11 of the same note give the non-strict form for the Poisson products, for every GDP parameter. The general V, the strict form and the statement about μ(ε) were NOT FOUND | Section 2 | 85% that the general statement is not in print; 95% that an expert calls it a short corollary |
| **S3.** Two mechanisms calibrated to one (ε₀, δ₀) are ordered in opposite ways on the two sides | **FOLLOWS EASILY** (it is S2 in other words). NOT FOUND as a stated theorem | Section 3 | 85% |

**No refutation of S1, S2 or S3 was found.** One wording error in S2 is described in Section 2.4.

**Side finding, more important than S2 and S3.** The same public note also proves **Conjecture 12 of Lebeda et al. (2405.20769)**, "remove dominates add", for the Poisson subsampled Gaussian under composition (its Theorem 2), and has its own Lean proof of Ehrhard's inequality for sublevel sets of convex functions (its Theorem 3). It is public since 5 Dec 2026. Our commit that settles Conjecture 12 is of 22 Dec 2026. Two older notes in this folder are now out of date:
- `prior_art_open_conjectures.md`, item 1b: "STATUS: OPEN" for Conjecture 4.3.
- `prior_art_remove_dominates_add.md`: "NOT FOUND" for the k ≥ 2 inequality and for the use of Ehrhard in DP accounting.

## 1. S1 is already proved

### 1.1 The source
- Title of the note: "Two conjectures on the privacy curves of the subsampled Gaussian mechanism". Author line: "SOTA PROJECT" (organisation: Continuable Intelligence, which says that it produces proofs autonomously).
- Repository: https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/tree/main/problems/subsampled-gaussian-privacy (note as PDF, guide, Lean project). [read: the note, both README files, `Main.lean`, `Statement.lean`, `Crossing.lean`]
- Dates: commit `99d5fe0f`, 2026-12-05 01:06 UTC. The date of a commit can be set by its author, but the GitHub build record (server time) of 2026-12-05 01:24 UTC lists the project. The note says that its own literature search was on 24 Nov 2026.
- I found no copy on arXiv, Zenodo or in a journal, and no peer review.

### 1.2 What it proves
- **Theorem 1.** For all σ > 0 and integers T ≥ 2 there is ε* > 0 with δ_D > δ_P on [0, ε*), equality at ε*, δ_D < δ_P on (ε*, ∞). So equality holds at exactly one point of [0, ∞). Both curves are the maximum of the two directions. This is S1 in full, with strictness.
- **Theorem 2.** Conjecture 12 of Lebeda et al., for all σ, k, γ ∈ [0, 1], ε ≥ 0.
- **Theorem 3.** Ehrhard for sublevel sets of convex functions, in every dimension, with a new proof by "angle halving".
- Method: log L is a sum of convex functions; Ehrhard gives that {P(L > t) < P(L_Gauss > t)} is an interval; a crossing lemma for call prices; two end lemmas (total variation at ε = 0, tail slopes at ∞); "implied volatility" for Theorem 2. **This is our proof idea.**

### 1.3 Is it correct?
- The Lean statement `StatementCrossing` matches Conjecture 4.3 for the pairs of measures. Quantifiers, rate 1/T and the maximum of two directions are right. [read]
- A text search of all 21 Lean files finds no `sorry`, `axiom` or `native_decide`.
- The public build log of 5 Dec 2026 shows `Built SubsampledGaussian.Main` with success (Lean 4.33.1). I did **not** build it here and did **not** run `#print axioms`.
- The step from mechanisms to pairs is cited, not formalised. That step is a theorem in the source papers.

### 1.4 What the note does not claim
Rates other than 1/T in Theorem 1, the value of ε*, a general shift law, shuffling, the substitution relation, random allocation, the Che–Xu crossover. The note lists these limits itself.

### 1.5 Status in the literature apart from that note
- The conjecture is stated again, still open, as **Conjecture 3.3 of the journal version**: Chua, Ghazi, Harrison, Leeman, Kamath, Kumar, Manurangsi, Sinha, Zhang, "Bridging the Privacy Accounting Gap in DP-SGD", J. Privacy and Confidentiality 15(3), December 2025, https://doi.org/10.29012/jpc.998 [read]. Cite this version too. It merges 2403.17673, 2411.04205 and 2412.16802.
- 2411.04205 and 2412.16802 do not state or settle it.
- The newest arXiv version of 2403.17673 is still v2 (6 Jun 2024). L. Chua has no later arXiv paper on this subject after 2412.16802 (author query, 2026-12-23).
- Papers that cite 2403.17673: 41 in Semantic Scholar, 59 in OpenAlex. Together they give 39 arXiv papers. I had the text of 36 and searched it for the conjecture number, "crossover", "cross once" and "deterministic batching". None discusses the conjecture; the only crossover result is the one of Che–Xu for another pair. 2610.12712 and 2410.06266 say only that Poisson can be worse than deterministic batching. Not checked: 2505.19183, 2506.00660, 2508.10946, and most of the 34 entries without an arXiv number.
- Y. Shmalo: 662 Zenodo records and more than 600 repositories. I read the titles of all repositories and the text fields of the newest 200 Zenodo records. The only privacy item is the refutation of Conjecture 3.2 (https://zenodo.org/records/24215419), which does not treat Conjecture 4.3.
- Other 2026 Zenodo papers on shuffled DP-SGD: 23244258 (Mausberg), 24451490, 24635067, 24635305, 25130980, 25102316, 25511848 (Vats). [searched by keyword; 24635067 pp. 1–2 read] They concern Conjecture 3.2 or random allocation. 24635067 compares shuffling with the Gaussian curve only as ε → ∞.

## 2. S2: general shift law

### 2.1 What is already covered
- The same note, **Lemma 10(c) + Lemma 11(a)**: for Q^k and P_γ^k with any γ ∈ (0, 1), any k and **any** comparison parameter a > 0, once the curve is at or above the a-GDP curve it stays there. This is "μ(ε) is non-decreasing" for the Poisson products. The words "implied volatility" are used (Lemma 12), but monotonicity of μ(ε) is not written as a theorem.
- The step to a general V is short: log E exp(⟨V, x⟩ − |V|²/2) is convex in x, and nothing else in the argument uses the product form.

### 2.2 The two general ingredients are classical
1. **Representation.** A convex function of a Gaussian vector has a law whose Gaussian quantile function is convex: Ehrhard; Lemma 3.1 and Theorem 4.3 of Fernández-Unzueta, Melbourne, Palafox-Castillo, https://arxiv.org/abs/2510.06676 [read]. In statistics this is van Zwet's convex transform order (1964) between a normal law and log L.
2. **Two crossings of the distribution functions with equal means ⇒ at most one crossing of the call (stop-loss) prices.** This is the Karlin–Novikoff–Stoyan–Taylor crossing technique. Stated as Theorem A1 in Cao, Zhao, Huang, "From Stochastic Orders to Volatility Surfaces: Revisiting the One-X Property", Risks 13(12):252, 2025, https://www.mdpi.com/2227-9091/13/12/252 [read], from Hürlimann 2008, Theorem 1.3 [not read].

Together they give S2 without strictness in about ten lines. Neither source combines them, and neither mentions privacy.

### 2.3 Finance: the closest general theorem
- **Glasserman, Pirjol, "W-shaped implied volatility curves and the Gaussian mixture model", Quantitative Finance 23 (2023) 557–577**, SSRN 3951426 [slides of the authors' talk read; abstract seen through search; full text not opened]. The number of crossings of an implied-volatility curve with a level v is at most the number of crossings of the density with the matching lognormal density, minus 2. Corollary: with three density crossings, the curve crosses the level at **at most one strike**. This is the crossing half of S2 for general laws. Not covered: that a convex image of a Gaussian has few enough crossings (Ehrhard supplies this), and the conclusion "monotone in the strike".
- Their mixtures are mixtures of the law of the log price. Our L is a sum of lognormals (a basket). The two classes are different.
- **Gulisashvili, Tankov, https://arxiv.org/abs/1406.0394** [Theorem 2, Remarks 1 and 2 read]. For a basket in the multi-asset Black–Scholes model, the implied volatility tends to min over the simplex of √(wᵀBw) at small strikes (under their Assumption (A)) and to the largest single volatility at large strikes. With B = (⟨a_i, a_j⟩) these are the distance from 0 to the convex hull of the shifts, and the largest shift norm. So **the two limits of μ(ε) in our file `CrossingRange.lean` ("inner radius", "outer radius") are known for finite mixtures** [translation mine]. General V and the no-assumption form were not found.
- Glasserman, Pirjol, "Total positivity and relative convexity of option prices", Front. Math. Finance 2 (2023), https://doi.org/10.3934/fmf.2023001 [searched, theorem list read]: "relative convexity" there is about volatility or maturity, not about the strike. Not S2.
- Ekström, "Monotonicity of implied volatility for perpetual put options" [searched]: a monotone local volatility gives a monotone implied volatility, for perpetual American puts. A second route to S2 is therefore: log E[L | F_t] is convex in the Brownian path value, so the local volatility is increasing [mine]. I found no European-option theorem of this kind.
- Fukasawa et al. 2609.38230 (basket skew at short maturity), Sun 2606.23883 and Fukasawa 1008.5055 (normalised strike coordinates), Lucic 2612.07824 [abstract or keyword search]: different statements.
- Borell, "Geometric Inequalities in Option Pricing", and Liu–Xie 2609.12820 Theorem 1.1 (the same monotonicity for Rényi moments): see `prior_art_batch2.md`, Section 1. Not checked again.

### 2.4 Corrections to the claim
1. **"Strictly increasing on all ε" is false.** If L is bounded below by c > 0, then for ε ≤ log c the curve is exactly 1 − e^ε, so μ(ε) = 0 there. Example: one Poisson step with q = 0.3, σ = 1 has μ(ε) = 0 for all ε ≤ log 0.7 = −0.357 (checked with 40 digits: μ(−0.36) = 0, μ(−0.35) = 0.081). Correct form: strictly increasing on {ε : μ(ε) > 0}, which contains [0, ∞) if V is not almost surely 0. The Lean statement `impliedGDP_strictMono_or_const` has this right (`StrictMonoOn` on the positive set); the prose of S2 does not. In the same way, "each GDP curve" must mean μ > 0.
2. **Direction.** S2 is about H_ε(M‖N). For the two-sided curve one needs ε ≥ 0 and "remove dominates add".
3. **Strictness** needs an argument about the equality case. Tools in print: analyticity of log L, or the equality cases of Ehrhard (Shenfeld–van Handel, quoted as Theorem 3.3 in 2510.06676). The public note says that it does not use equality cases.
4. Numerical test on ε ∈ [0, 6], 60 random one-dimensional mixtures with 2–4 atoms: μ(ε) strictly increasing in all cases. No counterexample.

### 2.5 DP papers near S2
- Liu, Sun, Jiang, Kong, https://arxiv.org/abs/2210.09269 (NeurIPS 2022): define μ(ε) (the "GDP transformation"). No monotonicity theorem (see `prior_art_batch2.md`). Its 12 citing papers: titles checked, nothing.
- Kaissis et al., https://arxiv.org/abs/2406.08918 (ICML 2024) [searched]: say that crossing profiles are the normal case and compare mechanisms with one shared (ε, δ). They do not say how often the curves cross.
- Che, Xu, https://arxiv.org/abs/2609.01944, Theorem 6.2 and Conjecture 6.3 [searched, Sections 6 and 9 read in part]: existence of a crossover for random allocation against Poisson; uniqueness is open (O1). Both sides are mixtures, so S2 does **not** settle it.
- Feldman, Shenfeld 2610.33333, 2611.37850, 2602.17284, 2502.08202; Kulynych, Honkela 2606.09582; Su et al. 2610.02414 [keyword search]: no crossing or monotonicity theorem.

## 3. S3: opposite orders after calibration

- Not found as a theorem. For Poisson subsampling (any γ, k) it follows from Lemmas 10 and 11 of the public note. The general form is S2 read at one point.
- Closest text: Kaissis et al. 2406.08918 (qualitative), and Modi et al. 2608.28934, who call the one-point GDP extrapolation a heuristic (see `prior_art_batch2.md`).
- **Conditions that the wording must contain.** (a) N is pure Gaussian noise and M is a Gaussian shift mixture: add/remove or zero-out adjacency. For substitution or fixed-size batches both laws are mixtures, and S3 is not proved. (b) The shift is not constant; otherwise the curves are equal. (c) The accountant is tight for the pair. An upper bound from a looser accountant need not obey S3. (d) ε ≥ 0 for the two-sided curve. (e) The order is: for ε > ε₀ the plain Gaussian has the **smaller** δ; for ε < ε₀ it has the **larger** δ.

## 4. Recommended wording and citations

**Must not be written:** "we settle Conjecture 4.3", "first proof", "first formal proof", "open since 2024", or the same words for Conjecture 12.

**Safe wording.**
- S1: "Conjecture 4.3 of Chua et al. (Conjecture 3.3 of the journal version) was proved, with a Lean proof, in a public note of Continuable Intelligence (5 December 2026). We found the same argument independently and give another Lean proof. The conjecture is the case V = shift of Poisson sampling at rate 1/T of our Theorem X."  Write "independently" only if it is true, and give our dates.
- S2: "We state the crossing property for an arbitrary shift law, with strictness, and as monotonicity of the implied GDP parameter. The ingredients are standard: Ehrhard's inequality and the Karlin–Novikoff crossing technique. We did not find this statement in the literature."
- S3: "Corollary for calibration", not "new phenomenon".

**What may still be new (NOT FOUND, medium confidence):** general V including correlated noise and random allocation; strictness; the exact range of μ(ε) for general V; the Lean proofs of these. All are small extensions, not a headline result.

**Papers and records to cite.** 2403.17673; JPC 10.29012/jpc.998; the Continuable Intelligence note (with commit hash); 2405.20769; 2510.06676 and Ehrhard 1983/1984; Karlin–Novikoff 1963 with Hürlimann 2008 or Shaked–Shanthikumar 2007; Glasserman–Pirjol 2023 (QF); Gulisashvili–Tankov 1406.0394; 2210.09269; 2406.08918; 2609.01944; 2609.12820 (Rényi form).

## 5. What I searched and what I could not read

- **GitHub code search** (this found the note): "ehrhard privacy" in Markdown, "ehrhard hockeyStick" in Lean, and about 35 other queries. The only hits for Ehrhard with privacy are that repository and our own public one. `mfine15/dp-theory-verified` and `google-deepmind/formal-papers` (folder DifferentialPrivacy): file names only.
- **arXiv API**: DP-SGD with Poisson / shuffling, hockey-stick, privacy profile, Gaussian DP, trade-off function, Ehrhard (40 newest), Ehrhard with privacy (0 results), implied volatility with monotone / basket / convex. The API refused many early calls (HTTP 429); I repeated them. "DP-SGD" with "crossover" and "differential privacy" with "crossover" give 0 results in abstracts. The author query for P. Kamath returned other people, so it is not a check.
- **Semantic Scholar**: citing papers of 2403.17673, 2510.06676, 2609.12820, 2210.09269 worked. Four topic searches returned nothing, probably because of the rate limit.
- **Web search**: 14 queries. They did not show the note until I named the organisation. So a normal web search misses it.
- **Local corpus**: about 1500 text files, searched for single-crossing words.
- **Not read**: Glasserman–Pirjol QF 2023 full text (SSRN gave HTTP 403); Hürlimann 2008; Karlin–Novikoff 1963; van Zwet 1964; Borell 2002; "Implied volatility as a quantile" (HTTP 403 earlier); the closed or off-topic citing papers (medical, 6G, federated learning, theses); the Zenodo records of Shmalo beyond the newest 200.
- The other 183 results of the Continuable Intelligence repository: I read the folder names and the text around the word "privacy". Only this one is about privacy.

## 6. State of our own Lean files at the time of the check
`StrictCrossing.lean`, `DPSGDCrossing.lean` and `CrossingRange.lean` in `DPLean/OneDirection` are not committed, and the proofs in them are `sorry` (10, 7 and 14 occurrences). So S1–S3 are statements in Lean here, not yet checked theorems. The committed files of that folder have no `sorry`.
