# Prior-art check: stronger clone, variation-ratio, BLT buffers

> **Correction, 2026-12-23.** This note is out of date in two points. The stronger clone theorem (S2) and the failure of its parametrised form (S3) have an earlier public source: D. Stone, 15 December 2026, https://drewstone.github.io/research/shuffling-stronger-clones/ (Theorem 1 and Proposition 28; not peer reviewed). See `prior_art_recheck_group_a.md`.

Date of check: 2026-12-22. Checker: Opus 5.6 subagent. Claims checked: S1 (stronger clone theorem), S2 (consequences), S3 (counterexample to the parametrised form), B (BLT conjecture).

**Labels.** [read] = I opened the full text and read the relevant statements. [skimmed] = I opened the full text and searched it by keyword. [search only] = I saw only a search result, an abstract or metadata. [mine] = my own derivation or computation.

**NOT FOUND** means that my search found no source. It is not a proof of novelty.

I did not check the proofs in the blueprint. That was not my task.

## 0. Summary

| Claim | Verdict | Closest work | Confidence |
|---|---|---|---|
| S2: original stronger clone theorem, all adaptive ε₀-DP randomizers | **NOT FOUND** (no proof, no refutation) | Shvets 2603.21197 (homogeneous case, same convex-order tool); Feldman–Shenfeld 2611.37850 | Medium-high. ePrint 2026/667: both versions were read and do not contain S2 (Section 2.1, item 6). |
| S1: four-symbol pair with (p, β, q) | **PARTLY KNOWN.** The four-symbol reduction is Lemma 7.3 of the errata. The general form, the monotonicity in β and the tightness: not found. | Errata of 2208.04591, Lemma 7.3 | Medium-high |
| S3: the parametrised version is false | **Counterexample NOT FOUND.** The proof error is **KNOWN**. | Errata §7.1; 2504.07414 §3.3 | High for the exact computation, medium-high for novelty |
| B: Conjecture 9.1 of 2404.16706 is false | **Refutation NOT FOUND.** The lower bound is **almost a corollary of classical results**. | 2404.16706 p. 10 (Newman's bound); Stahl 1993 | Medium-high |

Five facts to act on:

1. **S3 has a much simpler counterexample.** Plain 3-ary randomized response is enough. See Section 3.3.
2. **Theorem 5.2 of 2208.04591 (upper bound for kRR) is false as stated.** So S2 does not restore the whole original paper.
3. **Do not say that the four-symbol pair is new.** It is in the errata.
4. **Shvets 2603.21197 must be cited for S2.** It proves the homogeneous case with convex order.
5. **For B, the novelty is the application.** The approximation theory is from 1964–1993. Also, B does not answer Question 5.10 of the monograph 2506.08201.

---

## 1. Version histories (arXiv abstract pages opened)

| Paper | Versions | Correction? |
|---|---|---|
| 2208.04591 Feldman, McMillan, Talwar | v1 9 Aug 2022; v2 30 Oct 2023 (latest) | v2 is the errata version. No later version. |
| 2304.05007 Wang et al. | v1 11 Apr 2023 … v4 18 Jun 2023; v5 29 Jul 2024 (latest) | **None.** v5 still has the three-symbol pair. |
| 2404.16706 Dvijotham et al. | v1 25 Apr 2024; v2 26 Apr; v3 6 May 2024 (latest) | None. Conjecture 9.1 is still there. |
| 2504.07414 Su, Cheng, Wang | v1 10 Apr 2025 … v6 14 Nov 2025 | v6 still says that the problem is unsolved. |
| 2601.19154 Takagi, Liew | v4 2 Mar 2026 | Warns about the error in 2304.05007. |
| 2506.08201 Pillutla et al. (monograph) | v1 9 Jun 2025 only | — |

- GitHub `wangsw/PrivacyAmplification`: last push 27 Oct 2024. No issues. The README still gives the old parameters. No correction.
- GitHub `apple/ml-shuffling-amplification`: it is still the code of the 2021 clone paper. No note on the errata.
- OpenReview: API search by 12 terms. I read the titles only. No discussion of the stronger clone or of Conjecture 9.1.

---

## 2. S2: the original stronger clone theorem

**Verdict: NOT FOUND.** No proof and no refutation.

### 2.1 Closest works

1. **Shvets, arXiv 2603.21197** [read, v1 and v2].
   - v1, Theorem 4.9: among all ε₀-LDP channels, binary randomized response gives the largest hockey-stick divergence after shuffling. This holds for each finite n. The proof uses **convex order** (Lemmas 4.6 and 4.8).
   - v2, Theorem D.3: the same result by a simulation argument.
   - **Restriction:** all other users hold the same input as one of the two neighbours ("homogeneous" pair).
   - v2, Proposition D.5: the homogeneous bound fails for other datasets. The example is 3-RR with 3 users: TV 5/32 > 4/27.
   - S2 covers arbitrary other users and adaptive randomizers. That is the difference. The tool is the same.
   - S2 does not conflict with Proposition D.5. I checked that case exactly.
2. **Feldman, Shenfeld, arXiv 2611.37850 (27 Nov 2026)** [read].
   - Feldman is an author of the original theorem.
   - For a generic ε₀-DP randomizer, they still compare with the weaker 2021 clone bound.
   - From the 2023 paper they use only the corrected results (Lemma 7.3, Theorem 7.4).
   - They do not say that the conjecture is settled. This suggests that it was open on 27 Nov 2026.
3. **Su, Cheng, Wang, arXiv 2504.07414v6** [read].
   - Section 3.3 (pp. 10–11) explains the error and says that the problem is unsolved.
   - It names the missing step: monotonicity in p of the divergence of the corrected pair.
4. **Takagi, Liew, arXiv 2601.19154v4** [read]: asymptotic results only. No general theorem.
5. **Balle, Bell, Nissim 2019, arXiv 1903.02837, Lemma 5.3** [read]: the hockey-stick divergence is bounded by (1/(γn))·E[(Σ L_i)₊]. The formula in our proof is of this type. Cite it.
6. **Su, Cheng, Wang, ePrint 2026/667** [current version read: introduction, main results, related work, Appendix A.4 and the list of all numbered statements; proofs not checked] [older version read: the same parts and all of Section 6, the shuffle-DP model].
   - We read the PDF on 22 Dec 2026 (59 pages, file date 1 Nov 2026). The title is now "The Information-Theoretic Limits of Hiding Among Decoys in the Shuffle Model". The old title was "Which Privacy Blanket is Optimal in the Shuffle Model?".
   - **The current version does not contain S2.** It measures mutual information, total-variation information and guessing advantage. It treats the shuffle-only model. It has no (ε, δ) theorem for ε₀-DP randomizers. The body text does not mention clones, the errata, the hockey-stick divergence or adaptive randomizers.
   - Its reduction for users with different distributions is the blanket decomposition (Theorem A.1). That is a known tool, not the stronger clone theorem.
   - **The older version (6 Apr 2026, 56 pages) does not contain S2 either.** Its shuffle-DP part (Section 6) bounds mutual information only. Theorem 17: I(X₁; Z | X₋₁) ≤ (e^(ε₀/2) − 1)²/(2n) + O(n^(−3/2)), by the blanket reduction. For (ε, δ) it quotes the 2021 clone bound. It cites 2208.04591 only for the model. It does not mention the errata or the conjecture.
   - The authors say that the shuffle-DP part will be a separate paper (current version, pp. 4 and 14). We have not seen that paper.
   - **An open question in the older version (Section 8, p. 39–40):** is there a bound on I(X₁; Z | X₋₁) that holds for each n and does not depend on the randomizer or the input law? Update (22 Dec 2026): a better bound now has a Lean proof (`mutualInfo_shuffleKernel_le`): the smaller of log(1 + v/n) and v/(2n)·(1 + 2a + 4a²), with v = (e^(ε₀/2) − 1)² and a = (e^ε₀ − 1)/(n + 1). S2 gives the weaker bound ε₀(e^ε₀ − 1)/(2n) for adaptive randomizers. The prior-art checks are in `prior_art_shuffle_mi_dp.md` and `prior_art_shuffle_mi_it.md`: the statement was not found, each step of the proof is known.
   - The closest text that we can read is arXiv 2511.15051 (same authors, Nov 2025). Its Theorem 14 bounds the mutual information of an ε₀-DP randomizer by (e^ε₀ − 1)/(2n) + O(n^(−3/2)). It uses the blanket reduction. It is not a hockey-stick bound for each n. Where it discusses clones, it uses the 2021 probability e^(−ε₀). It cites 2208.04591, but it does not mention the errata or the conjecture.

### 2.2 What is new in S2, compared with these works

- The extremal step for **arbitrary** other users. The convex order and the monotonicity in β do this.
- Adaptivity.
- The result settles a conjecture that the original authors stated.

### 2.3 What S2 does not cover

- S2 restores the general results of 2208.04591 (Theorems 3.1, 3.2 and 4.3) for general ε₀.
- S2 does **not** restore Lemma 3.5 with p* < 1/(e^ε₀+1). S3 refutes that.
- S2 does **not** restore Theorem 5.2 (kRR). It is false. See Section 3.3.

---

## 3. S3: the statement that is refuted

### 3.1 Exact location in 2304.05007v5

- Properties I and II: Section 4, p. 4.
- **Theorem 4.7, p. 6.** This is the main reduction, for any divergence with data processing.
- Theorem 4.1, p. 4. This is the hockey-stick form with a formula.
- The false step is **Lemma 4.5, p. 5** (the mixture lemma). Lemma 4.4 (decomposition) and Lemma 4.6 (monotone in β) are fine.

### 3.2 The statement in my own words

Setting:
- n users. The randomizers R_1, …, R_n are independent. They may differ from user to user.
- The two datasets differ only in user 1 (inputs x_1⁰ and x_1¹).
- p > 1, 0 ≤ β ≤ (p−1)/(p+1), q ≥ 1.

Hypotheses:
- **(p, β)-variation, for R_1 only.** For **all** pairs of inputs of R_1: the likelihood ratio is at most p, and the total variation is at most β.
- **q-ratio, for all other users.** For all x_1, all i ≥ 2 and all x_i: R_1(x_1) has density at most q times the density of R_i(x_i).

Claim: the divergence of the two shuffled outputs is at most the divergence of this pair:
- r = βp/((p−1)q), C ~ Bin(n−1, 2r), A ~ Bin(C, 1/2).
- User 1 adds 1 to the first count with probability βp/(p−1), to the second count with probability β/(p−1), and to neither count otherwise. For the other dataset, swap the two counts.

The error: when user 1 draws "neither", the output shows information that this pair does not contain.

### 3.3 The counterexamples (exact fractions, [mine])

γ = e^ε. "Claimed" is computed from the pair of Theorem 4.7. For the first two rows I also used the formula of Theorem 4.1. Both agree.

| Example | Parameters | γ | True value | Claimed bound | S1 bound |
|---|---|---|---|---|---|
| Our example, four outputs, n = 2 | p = q = 4, β = 3/10 | 37/13 | 399/6500 ≈ 0.0614 | 3/260 ≈ 0.0115 | 93/1040 ≈ 0.0894 |
| **3-RR, n = 2**, datasets (0,0) and (1,0) | e^ε₀ = 4, p = q = 4, β = 1/2 | 17/5 | **1/15** ≈ 0.0667 | **1/60** ≈ 0.0167 | 19/240 ≈ 0.0792 |
| 3-RR, n = 2 | e^ε₀ = 2, β = 1/4 | 5/3 | 1/24 | 1/48 | 5/96 |
| 4-RR, n = 2, datasets (A,C) and (B,C) | e^ε₀ = 4, β = 3/7 | 3 | 3/49 ≈ 0.0612 | 2/49 ≈ 0.0408 | 11/98 ≈ 0.1122 |

**Is our example inside the hypotheses? Yes, with one condition.**
- All likelihood ratios are at most 4. TV(a, b) = 3/10.
- But the third row u has TV(a, u) = 27/50 > 3/10. So one common randomizer on {a, b, u} does **not** satisfy the "all pairs" condition.
- Fix: user 1 has input set {a, b}, and user 2 has a constant randomizer with law u. The theorem allows different randomizers. Then all hypotheses hold.
- The example is inside the original Lemma 3.5 of 2208.04591 without this change.

**The 3-RR example is better.**
- It has one common randomizer, and all pairs have TV exactly β.
- The parameters are the paper's own values for GRR in Table 2 (p. 7).
- It also refutes Theorem 5.2 of 2208.04591 (pp. 12–13).
- It contradicts the exact tightness for extremal designs that 2304.05007 claims (abstract; p. 9).
- It also shows why the claimed value is wrong. If the other user holds the third input or x_1¹, the true value at γ = 17/5 is exactly 1/60. If the other user holds x_1⁰, it is 1/15. So the same example refutes, for 3-RR, the soft conjecture in Section 7 of 2504.07414 (worst case = all other users at a third input). See item H of `open_conjectures_scan.md`.
- Hand check. Outcome counts, in units of 1/36. P: 00:16, 01:8, 02:8, 11:1, 12:2, 22:1. Q: 00:4, 01:17, 02:5, 11:4, 12:5, 22:1. At γ = 17/5 only the outcome 00 gives a positive part: (16 − 13.6)/36 = 1/15.

The 4-RR example is from an independent review. I recomputed it. It agrees.

**Size of the effect.** I tested kRR with all other users at the same input.
- The violation appears for ε near ε₀. Example: k = 3, ε₀ = 2, n = 50, ε = 1.56: claimed 5.4e−5, true 8.7e−5.
- Example: k = 3, ε₀ = 4, n = 200, ε = 3.8: claimed 1.9e−9, true 1.4e−4.
- For ε well below ε₀ I saw no violation with these datasets. So the effect in usual settings may be small. I did not test all datasets for large n.

### 3.4 Is the refutation known?

- **The proof error is known.** Errata §7.1 of 2208.04591v2 (2023); 2504.07414 §3.3 (2025); related work of 2601.19154 (2026).
- **No source says that the statement is false.** They say that the proof is wrong or that the result is not valid as proved.
- **No corrected version of 2304.05007 found.** I checked arXiv, GitHub and web search. I did not open the page of the journal version (PVLDB, DOI 10.14778/3659437.3659444).

---

## 4. S1: the corrected (p, β, q) reduction

**Verdict: PARTLY KNOWN.**

Known:
- **Lemma 7.3, p. 18 of 2208.04591v2** [read]: a reduction to a four-symbol pair. The text says that the needed decomposition always exists for a suitable second parameter.
- For p = q = e^ε₀, our pair is **exactly** this pair with that parameter. I checked the algebra.

Not found:
- The general case p ≠ q.
- **Monotonicity in β along the curve.** This is the missing step for S2. The monotonicity condition in the errata does not cover this curve [mine].
- Different β at different steps of one adaptive run.
- Tightness in the class.

Caution on "tight". The matching example uses a different randomizer for the other users. For one common randomizer with TV ≤ β for all pairs, tightness is not shown.

Numerical check [mine], exact arithmetic: S1 and S2 bounds are at least the true value for kRR with k = 3, 4, n = 2, 3, e^ε₀ = 2, 4, 8, all datasets and all break points.

---

## 5. Who used the wrong lemma? Does S2 repair it?

### 5.1 The list in 2504.07414, Section 3.3

| Paper | What it uses | Repaired by S2? |
|---|---|---|
| Wang et al. 2304.05007 (VLDB 2024) [read] | Theorem 4.7 with a table of (p, β, q) | **General ε₀ rows: yes.** Rows with β = (p−1)/(p+1) are right again (S2 for p = q, S1 for p ≠ q). **Rows with smaller β: no** (GRR with k ≥ 3, subset, hash, RAPPOR, Laplace and others; also Theorem 6.1 on parallel composition). Use S1 there. |
| Wang et al., Applied Sciences 15(3):1595, 2025 [read as web page] | Lemma 4: the same two-count pair | General row: yes. Other rows: use S1. |
| Koskela, Heikkilä, Honkela, TMLR 2023 [read: arXiv 2106.00477; the TMLR PDF could not be downloaded] | The arXiv text uses the **2021** clone theorem, which is correct. 2504.07414 says that the published version has the flaw. | If the published version uses Theorem 3.1 of 2208.04591: yes, also under composition. **Not verified.** |
| Chen, Cao, Ge, AAAI 2024, 2312.14388 [read] | Theorem 1: personal ε_i for each user | **No.** S2 has one common ε₀. |
| Yang et al., "Personalized DP in the Shuffle Model", AIS&P 2023 [search only] | Personal ε_i | Probably no. Not opened. |

### 5.2 Other papers that I found

| Paper | Use | Repaired? |
|---|---|---|
| Wang, Su, Ye, Shokri, Su, NeurIPS 2023, 2310.19973 [read] | Theorem 4.2 and Proposition 4.1 use Theorem 3.1 for all ε₀-DP randomizers | **Yes, fully** |
| 2404.11607 [skimmed] | Theorem 3.2, numerically | Yes |
| 2509.02004 [skimmed] | Theorem 1, closed form | Yes |
| 2606.09402 [skimmed] | Theorem 9, closed form, no warning about the errata | Yes |
| 2407.04884 [skimmed] | Theorem 3.1 | Yes, for the general statement |
| 2406.18145, 2407.19639 [skimmed] | Variation-ratio | Only rows with maximal β |
| 2602.09029 [skimmed] | Notes the errata; uses binary RR only | Not affected |

---

## 6. B: the number of BLT buffers

**Verdict: refutation NOT FOUND. The lower bound is almost a corollary of classical results.**

### 6.1 What is known

In 2404.16706v3 [read]:
- Theorem 4.3 and Corollary 4.4 (pp. 40–41): degree d gives uniform error about exp(−(π/2)√d) on the disc. So O(log² n) buffers give error 1/n.
- **p. 10: the authors already say that degree Ω(log²(1/η)) is necessary for uniform error η on real x. They cite Newman.** They leave one way out: use some slack.
- Conjecture 9.1 (p. 71) uses this slack: the L2 norm, on the circle of radius e^{−1/n}.

In the monograph 2506.08201 [read]: Question 5.10 (p. 198) asks how many buffers are needed for the optimal error rate. It expects that Θ(log n) is enough.

Rational approximation (Stahl, Bull. AMS 1993, math/9301217 [read]):

| Result | Statement |
|---|---|
| Newman 1964 | ½·e^{−9√n} ≤ E_nn(\|x\|, [−1,1]) ≤ 3·e^{−√n} |
| Bulanov; Vjacheslavov | ⅓·e^{−π√(2n)} ≤ E_nn(√x, [0,1]) ≤ c·e^{−π√(2n)} |
| Stahl | E_nn(√x, [0,1]) ~ 8·e^{−π√(2n)} |

Stahl notes that Newman's result also follows from Zolotarev (1877).

### 6.2 How B follows from the classical bounds [mine]

1. Steps 1–3 of the blueprint give a rational h of degree d with |√(1−x)·h(x) − 1| ≤ √(2/n) on [0, ρ′], where ρ′ = 2e^{−1/n} − 1.
2. Rescale: h̃(x) = h(ρ′x) on [0, 1].
3. |√(1−ρ′x) − √(1−x)| ≤ √(1−ρ′) ≤ √(2/n).
4. So 1/h̃ approximates √(1−x) on **all** of [0, 1] with uniform error O(n^{−1/2}).
5. The bound of Bulanov gives d ≥ (1−o(1))·(ln n)²/(8π²) for real coefficients. Newman's bound gives Ω(log² n) at once.

Numerical check with the authors' own construction, n = 10² to 10⁸: the uniform error is about 1.4·n^{−1/2}. It is below the bound of steps 1–4 in each case.

Steps 4–6 of the blueprint give the better constant 1/(4π²). They use a Zolotarev-type argument.

**So the new part is this:** the slack in the conjecture (L2 norm, smaller circle, poles inside the circle) does not help. The approximation theory is not new.

### 6.3 What B does not show

- "Ω(log² n) buffers are necessary" is true **only for the criterion of Conjecture 9.1** (squared L2 error at most 1/n).
- B does not show that O(log n) buffers cannot give near-optimal error. **Question 5.10 of the monograph stays open.**
- The bound is asymptotic. The constant is small: (ln(n/2))²/(4π²) − ½ is about 3.9 for n = 10⁶.

### 6.4 Other works

- Kapralov, Musco, Sheth, arXiv 2511.21418, Theorem 3 [skimmed]: a lower bound on the approximate rank of Hankel matrices. It is only Ω(log n + log(1/ε)). The authors expect log n·log(1/ε), and leave that open. It is a different matrix and a worst case. It does not give B.
- Epasto, Lyu, Manurangsi, arXiv 2602.12209 [skimmed]: space lower bounds for private algorithms (distinct elements). No result on BLT or matrix mechanisms.
- 2505.00181 [skimmed]: buffers for **exact** computation only.
- I also searched the full text of about 15 papers on correlated noise from 2025–2026 (list in Section 8). No lower bound on the number of buffers for approximation.
- An "open problems" page on Emergent Mind lists the conjecture as open.

---

## 7. Safe wording

**S2.**
> We prove the general upper bound (Theorem 3.1) that Feldman, McMillan and Talwar stated in 2022. They withdrew the general proof in the October 2023 errata and conjectured the result. To our knowledge, no earlier proof exists.

Also cite Shvets (homogeneous case), Balle et al., Su et al., and Feldman–Shenfeld.
Do not say: "we restore the original paper".

**S1.**
> We extend the four-symbol reduction of the errata (Lemma 7.3) to parameters (p, β, q). We prove that the bound increases with β. The bound is tight when the other users may have a different randomizer.

Do not say: "we introduce a four-symbol pair".

**S3.**
> The gap in the proof was known. We show that the statement itself is false. For 3-ary randomized response with e^ε₀ = 4, two users and e^ε = 17/5, the true divergence is 1/15 and the claimed bound is 1/60.

Add: in our tests, the violation appears for ε near ε₀. Add: the case with maximal β stays true (S2).
Do not say: "we found the error". Others found it.

**B.**
> Conjecture 9.1 is false as stated. The first bound alone forces degree Ω(log² n). The proof reduces the question to classical lower bounds for rational approximation of √x (Newman, Bulanov, Stahl).

Add: this holds for the error 1/n of the conjecture. It does not answer whether O(log n) buffers can give near-optimal error.

---

## 8. Search record

**Tools.** WebSearch (standard, then extended for the final checks), arXiv API, arXiv full texts, Semantic Scholar API, OpenReview API, GitHub.

**Citation lists read (titles, then full text for relevant ones).** 75 papers citing 2208.04591; 19 citing 2304.05007; 6 citing 2504.07414; 41 citing 2404.16706; 209 citing 2012.12803. Semantic Scholar showed no papers citing 2601.19154 or 2505.00181.

**Opened for S1–S3, besides the papers above.** 2602.09029v6, 2603.10073v2, 2603.13407v2, 2603.18080v2 (Shvets; the last one leaves heterogeneous users open); 2511.03213, 2511.15051 (Su et al.); 2604.28032 (Takagi, Liew); 2610.42117 (Feldman, Shenfeld; nothing on shuffling clones).

**Opened for B, besides the papers above.** 2609.17650, 2608.08238, 2609.28528, 2607.00876, 2605.18379, 2612.25604, 2612.24363, 2504.21413, 2408.08868, 2607.28819, 2607.28703, 2607.08963, 2509.14334, 2506.15018, 2601.22334, 2606.11760, 2505.12128, 2511.17994, 2510.07304.

**Not opened. A person should check these.**

| Item | Why it matters | Priority |
|---|---|---|
| The separate shuffle-DP paper that Su, Cheng and Wang announce in ePrint 2026/667 | It may contain new shuffle-DP bounds | Medium |
| 2504.07414, IEEE S&P 2026 version (10.1109/SP63933.2026.00151) | May differ from arXiv v6 | Medium |
| Koskela et al., TMLR version (OpenReview 11osftjEbF) | To confirm which clone theorem it uses | Medium |
| 2304.05007, PVLDB page | To confirm that no erratum exists | Medium |
| Yang et al., AIS&P 2023 | Uses the wrong lemma according to 2504.07414 | Low |

A mail to the authors of 2208.04591 is the best final check for S2. They would know of any unpublished proof.

