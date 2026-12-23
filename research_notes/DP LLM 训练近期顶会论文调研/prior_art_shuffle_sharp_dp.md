# Prior-art check: the sharp constant C*(ε₀) for mutual information after shuffling (differential-privacy side)

> **Correction, 2026-12-23.** The value max{(E−1)²/E, 2(E−1)²/(E+2)} of Section 2.4 is now a published theorem: D. Stone, 15 December 2026, https://drewstone.github.io/research/shuffling-stronger-clones/, Theorem 24. Two more sources are close to the main claim: the same paper, and A. Shvets, Zenodo 25565067 (23 December 2026). See `prior_art_recheck_group_a.md`.

**Correction (after the codex review of 2026-12-22).** Every sentence below about "two input values" means that the whole input alphabet has two values. If only the target input X₁ is restricted to two values, the constant can be larger: for 3-ary randomized response with E = 3 it is 2/5 > 1/3.

**Later result.** The final theorem has an explicit relative error of order 1/n (a two-sided bound). This is better than the n^{−3/2} remainder of Claim 4 below.

Date of check: 2026-12-22. Checker: Opus 5.6 subagent, alone. 21 web searches, 3 arXiv API lists, 15 papers opened or re-read.
This note continues `prior_art_shuffle_mi_dp.md` and `prior_art_shuffle_mi_it.md`. It does not repeat them.

**Labels.**
- [read] = I read the theorem in the full text (not always the whole paper).
- [summary] = I saw only a tool summary of the page. It can be incomplete.
- [search] = I saw only a search result or a listing.
- [mine] = my own short derivation or computation. No Lean proof.

**Notation.** E = e^{ε₀}. v = (e^{ε₀/2} − 1)². S_n and C* as in the claim. V(R, P, x₀) = E_{X~P} χ²(R(X) ‖ R(x₀)) − χ²(R̄ ‖ R(x₀)), the quantity of Claim 2.
**NOT FOUND** = my search found no source. It is not a proof of novelty.

## 0. Short answer

No source that I found settles Claim 1. No source that I found has the formula C*(ε₀), or the case change at E = 3.

| Claim | Verdict | Confidence | Reason in one line |
|---|---|---|---|
| 1. lim 2n·S_n = C* | **NOT FOUND** (value and upper bound). Parts are known | Medium-high | The limit of 2n·I for one fixed R and equal other users is known. It is exactly V(R, P, x₀). The supremum over R is not computed |
| 2. max V = C* | **PARTLY KNOWN** | High for the structure, medium-high for "formula not found" | Staircase form and the reduction to a small linear program are known. The variance step is known. The closed form is NOT FOUND |
| 3. Equal other inputs are worst at first order | **PARTLY KNOWN. Treat it as a routine extension** | High | The two-input case is a published proposition with the same proof. The matrix form is a textbook convexity fact |
| 4. Explicit remainder with constant C* | **NOT FOUND** | Medium-high | The method is standard. The April ePrint and arXiv 2511.15051 list the uniform bound as open |

Three facts to act on:

1. **The special case with two inputs follows from known results and one routine step.** If |X| = 2, then lim 2n·S_n = (E−1)²/(4E) = sinh²(ε₀/2). See Section 2.3, also for the step that I did not find in print. So the new part of Claim 1 needs three or more inputs.
2. **The word "tight" in the April ePrint is about the blanket method.** It is not a lower bound for a real randomizer. See Section 1. Claim 1 does not contradict any theorem there. It does contradict a careless reading of the abstract.
3. **The risk of a parallel result is high.** The authors of 2026/667 announce a separate shuffle-DP manuscript. They already have the exact formula for fixed R. Only the optimisation over R is missing.

## 1. What ePrint 2026/667 proves about the best constant for a fixed ε₀

Two versions have the same number but different content.

### 1.1 April 2026 version ("Which Privacy Blanket is Optimal in the Shuffle Model?") [read]

- **Lemma 1.** One signal R(X₁) and s i.i.d. samples of Q, finite alphabet, Q > 0:
  I(X₁; Z) = (E χ²(R(X₁) ‖ Q) − χ²(R̄ ‖ Q)) / (2(s+1)) + O((s+1)^{−3/2}).
  This is an equality for a fixed R. With Q = R(x₀) it gives V(R, P, x₀)/(2n). The constant in the remainder can depend on R, P and Q.
- **Lemma 2.** With Q = the generalized blanket (the pointwise infimum of R, plus one dummy symbol ⊥), the same quantity is at most v. The text adds that this bound is tight. The equality case is P̄ proportional to the blanket and γ = e^{−ε₀/2}.
- **Theorem 17.** I(X₁; Z | X₋₁ = x₋₁) ≤ v/(2n) + O(n^{−3/2}).
- **Example 6.1.** k-ary randomized response with uniform i.i.d. inputs gives (k−1)(E−1)²/(2(E+k−1)²n) + O(n^{−3/2}).

**Does the paper claim that v is tight?**
- The abstract says "a new, tight information-theoretic upper bound". The conclusion also uses the word "tight".
- The exact statement in Section 1.4 is weaker. The coefficient is "optimal under the blanket decomposition framework".
- The paper compares only the order in ε₀ with the known (ε, δ) results.
- There is **no** lower bound with constant v for a real ε₀-DP randomizer at fixed ε₀. The only lower bound is Example 6.1. Its best value over real k is sinh²(ε₀/2) for 2n·I, at k = 1 + E [mine]. This is less than C* and less than v.

So the bracket from published results is: sinh²(ε₀/2) ≤ lim 2n·S_n ≤ v. The left side is Lemma 1 for binary randomized response and a uniform bit [mine, one line]. At ε₀ = 1: 0.272 ≤ limit ≤ 0.421. Claim 1 gives 0.345.

### 1.2 Current version ("The Information-Theoretic Limits of Hiding Among Decoys in the Shuffle Model", file of Nov 2026) [read]

- It treats **only** the shuffle-only model. There is no ε₀ and no randomizer class. So it has no statement about the best constant for a fixed ε₀. The constant v is not in the paper.
- **Theorem 5.1**, eq. (22)–(24): I(K; Z) = KL(P‖Q) − χ²(P‖Q)/(2n), with an explicit error C³√(3n−2)/(2n²) for each n.
- **Theorem 5.2**: I(Y₁; Z) = (1/2n)·Σ P(y)(1−P(y))/Q(y) + O(n^{−3/2}). Appendix C.3 has an explicit remainder.
- **Theorem 5.3**: the minimax over the *blanket* Q of the worst case over the *prior* P is (d−1)/2, at uniform Q. This is a minimum over decoy laws on an alphabet of size d. It is a different problem from Claim 2.
- **Theorems 3.2, 3.3 and B.1**: lower bounds of order 1/n that hold for all independent decoys. The constants are not sharp (for example 9p(1−p)/32). They are about message secrecy, not about ε₀.
- The text says that the shuffle-DP analysis is planned for "a separate manuscript". I did not find that manuscript.

### 1.3 arXiv 2511.15051 (first version of the shuffle-DP part) [read]

Theorem 14 has the weaker constant E − 1. Lemma 1 is the same exact formula for fixed R. The last section says that a non-asymptotic, distribution-independent bound is open.

## 2. Claim 1: the sharp constant

**Verdict: NOT FOUND, with known parts.**

### 2.1 What is known

| Part of Claim 1 | Source |
|---|---|
| For fixed R (finite alphabet), all others at x₀: 2n·I → V(R, P, x₀) | 2511.15051 Lemma 1; April ePrint, Lemma 1 [read] |
| So lim inf 2n·S_n ≥ sup V | One line from the row above [mine] |
| Upper bound with v in place of C* | April ePrint, Theorem 17 [read] |
| Value of sup V | NOT FOUND |
| Upper bound that uses the true covariance of the other users, not the blanket | NOT FOUND for mutual information and all ε₀-DP R |

### 2.2 Other papers with an asymptotic parameter of shuffling

| Paper | Parameter | Supremum over all ε₀-DP randomizers? |
|---|---|---|
| Takagi–Liew, 2601.19154v4, Definition 3.1, Theorem 3.4, Theorem 3.7 [read] | Pair with a **third** reference: 1/χ_up(R)² = sup_{x₁,x₁',x} Σ (R(x₁)−R(x₁'))²/R(x). 1/χ_lo(R)² is the same with the blanket | **No.** The index is for one mechanism. ε₀ is used only for k-RR (Table 1) |
| Takagi–Liew, 2604.28032 [searched by keyword] | Same index as a constraint for mean estimation | No |
| Shvets, 2602.09029v6, Section 3, Theorems 6.3–6.5 [read] | I_π = vᵀΣ_π⁺v for two inputs and a fixed composition. JSD = I_π/(8n) + O(n^{−2}) | No, but see the next row |
| Shvets, 2603.18080v2, **Theorem 4.2** [read] | χ²(R(b) ‖ R(a)) ≤ **(E−1)²/E**, sharp. Corollary 4.3: Gaussian parameter at most (E−1)/√(E·n) | **Yes**, for the homogeneous pair (reference = one of the two inputs) |
| Shvets, 2603.21197v2, Theorem D.3 [read] | Binary randomized response dominates each homogeneous pair, for every f-divergence and each n | Yes, for the homogeneous pair only |
| Feldman–McMillan–Talwar, 2208.04591, Theorem 5.3 and Section 6.1 [read] | Exact three-point pair for k-RR, k ≥ 3. Numerical lower bound max{2RR, 3RR} | No. The upper bound for general R was withdrawn |
| Wang et al., 2304.05007, Theorem 5.1 [read] | Lower bound for a given randomizer, from extremal probability ratios | No constant over all R |
| Su et al., 2504.07414 [searched by keyword, summary] | Best bound among decomposition methods, numerical | No converse for real randomizers |
| Feldman–Shenfeld, 2611.37850 [searched by keyword; Lemma 3.2 read earlier] | Reduction to random allocation | No χ², no mutual information, no optimal constant |
| Balle et al., 1903.02837 [searched by keyword] | (ε, δ) only | No |

### 2.3 The two-input case follows from known results [mine]

Let X = {a, b}.
1. **Reduction to one channel.** Each ε₀-DP pair R(a), R(b) is a post-processing of binary randomized response (BRR). This is the classical simulation principle. The proof of Theorem D.3 in 2603.21197v2 uses it for equal other users [read]. The same kernel works for each user, so the reduction also holds when the other users differ. So for |X| = 2 only BRR matters, for each n.
2. **Leading term for BRR.** The output is binary, and its variance is E/(E+1)² for both inputs. So the coefficient of 1/(2n) is p(1−p)·(E−1)²/E for each mix of the other users. Its maximum is at p = 1/2.
3. So the leading constant for |X| = 2 is **(E−1)²/(4E) = sinh²(ε₀/2)**.

The same number follows from 2602.09029v6, Proposition 3.4 (the endpoints are worst) together with 2603.18080v2, Theorem 4.2 (each endpoint is at most (E−1)²/E). Section 6 of 2602.09029v6 says that I_π/(8n) is the mutual-information rate for a uniform bit.

**What is not in print, as far as I found:** the limit of the supremum needs a remainder for BRR that is uniform over the mix of the other users and over p. The published expansions are for equal other users, or for a mix that stays away from the ends. For one binary channel this step is routine, but I did not write a proof. An exact computation for E = 2, e, 8 and n = 50, 200, 800 (four mixes, five values of p) goes to this constant [mine, numerical].

For E ≤ 3, C* = sinh²(ε₀/2)·cosh²(ε₀/2). So C* is larger by the factor cosh²(ε₀/2).
**Say this openly when Claim 1 is presented.** The small-ε₀ behaviour of Claim 1 (C* ≈ ε₀²/4) is already in this two-input case.

### 2.4 The pair version: comparison with C*

If X₁ is uniform on {x₁, x₁'}, then V = (1/4)·Σ (R(x₁)−R(x₁'))²/R(x₀). So C* ≥ (1/4)·sup_R 1/χ_up(R)².

I found no paper with this supremum. My small linear program on a grid gives [mine, numerical, not a proof]:

sup_R 1/χ_up(R)² = max{ (E−1)²/E , 2(E−1)²/(E+2) }.

- The first value is binary randomized response. The second is 3-ary randomized response. The change is at **E = 2**, not at 3.
- The blanket or clone value is 2(E−1)²/(E+1). It is larger. So the blanket method is not sharp for this pair problem either.
- 2208.04591 compares its bound with max{2RR, 3RR} numerically. It does not say that these two are the worst case.

| ε₀ | two inputs, sinh²(ε₀/2) | pair version / 4 | C* | v | C*/v |
|---|---|---|---|---|---|
| 0.5 | 0.0638 | 0.0638 | 0.0679 | 0.0807 | 0.842 |
| 1 | 0.2715 | 0.3129 | 0.3453 | 0.4208 | 0.820 |
| log 3 | 0.3333 | 0.4000 | 0.4444 | 0.5359 | 0.829 |
| 2 | 1.381 | 2.174 | 2.689 | 2.952 | 0.911 |
| 4 | 13.15 | 25.38 | 40.17 | 40.82 | 0.984 |

The minimum of C*/v is 0.8148, at E ≈ 2.315 [mine]. This agrees with the claim (0.81).
For large ε₀ the pair version is about C*/2. So C* is really a statement about many inputs, not about a pair.

## 3. Claim 2: the extremal problem

**Verdict: PARTLY KNOWN.** The structure follows from known theorems. The closed form, the limit over the number of inputs, and the change at E = 3 are NOT FOUND.

### 3.1 What follows from known theorems

V is a sum over outputs y of μ(column y), with μ(z) = Var_P(z_X)/z_{x₀}. This μ is convex and homogeneous of degree 1. So it is sublinear [mine, one line].

1. **Kairouz, Oh, Viswanath, "Extremal mechanisms", arXiv 1407.1338, Theorems 2 and 4** [read]. For each sublinear utility a staircase mechanism is optimal (all likelihood ratios are 1, E or 1/E). The optimum is a linear program with 2^{|X|} variables. **This applies directly to V for each fixed P and x₀.** The paper names χ²-divergence between two output laws. It does not treat a third reference input. Its closed forms are for the binary mechanism and randomized response only.
2. **Nam, Park, Lee, arXiv 2605.02319v2, Theorem 11 and eq. (56)** [read]. For a utility that is invariant under a group G, the linear program has one equality constraint for each input orbit. Here G permutes X∖{x₀} and fixes x₀. So there are **two** constraints, and a vertex uses at most **two** orbits of symbols. This is the "two classes of symbols" of Claim 2, for uniform P [mine, short].
   Their closed form (Corollary 12) needs a transitive group. It does not cover this case.
3. **April ePrint, proof of Lemma 2** [read]. For fixed output y the variance is largest when R(x)(y) takes only the values m and E·m. This is the same first step.

After these steps only a problem with two constraints is left: maximise (E−1)²·Σ m·p(1−p)/b, subject to Σ m(1+p(E−1)) = 1 and Σ m·b = 1, with 1 ≤ b ≤ E and 0 ≤ p ≤ 1.
I solved it on a grid for E = 1.2, 1.5, 2, 2.7, 3, 4, 8 and 30. The result agrees with C* to 4 digits or better. For E ≥ 3 the second class has p = 0, that is, one null symbol [mine, numerical].

**Honest consequence.** Do not present the "staircase" or "block design" structure as new. The new part is the closed-form value and the change at E = 3. A specialist can derive it in about one page from items 1–3.

### 3.2 Extremal results that are close but different

| Source | What it optimises | Value | Difference |
|---|---|---|---|
| Ye–Barg, 1702.00610 and 1708.00059 [search]; Park–Nam–Lee, 2305.01261, Theorems 3.3 and 3.9 [search; quoted in 2603.21197]; Shvets, 2603.21197v2, Proposition C.2 [read] | Fisher-information trace at the **uniform** input | max_s d·s(d−s)(E−1)²/(d+s(E−1))². After division by d and with d → ∞ it is (E−1)²/(4E) [mine] | Reference = average row, not one row. Change at d = E + 1 (s = 1 is then optimal) |
| Shvets, 2603.21197v2, Theorem 4.4 [introduction version read] | Trace under a **Rényi** cap, with "visible thinning" below a threshold | One-variable formula | Different privacy constraint. Uniform reference |
| Shvets, 2603.18080v2, Theorem 8.1 [read] | Lower bound for estimation near a vertex | Uses only the pair value χ* ≤ (E−1)²/E | Right reference (one row), but no optimal trace |
| Yoon et al., 2509.24173, Theorems 3 and 4 [read] | Inverse trace for utility-optimized LDP. Two input classes, mixture of block designs, case change | Saddle point, partly closed form | Non-sensitive inputs are not protected in the same way. The privacy constraint is different |
| Ravi, 2612.28090 (17 Dec 2026) [read in part] | General f-information for m hypotheses | Algorithm, bounds within factors. No general closed form | Reference = average row. No shuffling |
| Barnes, Chen, Özgür, 2005.10783 [summary] | Trace of Fisher information | At most I₀·min{E, (E−1)²} | Upper bound only, not sharp |
| Amorino–Gloter 2603.27572 and arXiv 2507.21769 [summary] | Scalar Fisher information, staircase channels | Closed form for small ε or symmetric optimum | One-dimensional parameter |
| Pan, 2603.11523 [headings and abstract] | Variance of frequency estimation | Subset selection | Worst case or average, not one reference input |

The number 3 as a threshold for E does not appear in any of these for this problem.

## 4. Claim 3: heterogeneous other users

**Verdict: PARTLY KNOWN. Present it as a routine extension.**

- **Shvets, 2602.09029v6, Proposition 3.4** [read]: for two inputs, π ↦ I_π = vᵀΣ_π⁺v is convex on [0, 1]. So its maximum is at an endpoint, where all other users have the same input. The proof computes the second derivative of the inverse. This is Claim 3 for |X| = 2, for the leading term.
- The matrix form, tr(Σ⁻¹C) convex in Σ for C ⪰ 0, is a textbook fact. Convexity along a mixture of more than two covariances is the same argument [mine].
- Takagi–Liew, 2601.19154v4, Section 3.3, use the reference R(x) for one input x in their lower bound. They do not prove that equal other inputs are the worst case.
- 2603.18080v2 names arbitrary heterogeneous backgrounds as an open direction.

**Warning.** Always write "at first order". 2602.09029v6 says after Proposition 3.4 that the result does not identify the maximiser for finite n. 2603.21197v2, Proposition D.5, gives an example with n = 3 where a mixed background exceeds the binary randomized-response bound for equal backgrounds.

## 5. Claim 4: explicit remainder

**Verdict: NOT FOUND with the constant C*.**

- With the constant v, a bound for each n with an explicit n^{−3/2} remainder follows in one step from the November version (see the companion note, Section 1.2).
- With C*, the reference law is not a product of equal laws when the other inputs differ. The November remainder (eq. (36)) needs i.i.d. decoys. So it does not give Claim 4 directly.
- For equal other inputs, eq. (36) does give an explicit remainder for V [mine].
- The tools are standard (Taylor bound for t·log t, fourth moments). Do not present the method as new.

## 6. Reading record

**Read, in the parts that matter here:**
- ePrint 2026/667, April version: Sections 1.1–1.8, 3 (opening and 3.2.3), 6.2, 7, 8. Not read: the TV and QIF proofs and Appendices A–F.
- ePrint 2026/667, current version: Sections 1–3, 5, 8, Appendices A.3, A.4, B.9, C.2, C.3. Not read: Sections 4, 6, 7 and their proofs.
- arXiv 2511.15051: Section on shuffle-DP and the conclusion.
- 2603.21197v2: Introduction, Section 2, Section 3, Appendices C and D. 2603.18080v2: Introduction, Section 4, Section 5, Theorem 8.1. 2602.09029v6: Section 1, Proposition 3.4, opening of Section 6, Section 8 comparison.
- 2601.19154v4: Section 3. 2208.04591v2: Section 5 and 6.1. 2304.05007: Section 5.
- 1407.1338: Sections 2 and 3.1 and the start of Section 4. 2605.02319v2: Section III-C and conclusion. 2509.24173: Theorems 3 and 4. 2612.28090: Introduction and theorem list.

**Keyword search only:** 1903.02837, 2611.37850, 2603.13407, 2603.10073, 2604.28032, 2504.07414, 2603.05073. Abstract only: 2605.27278. The companion notes also cover 2310.19973, 2606.09402, 2609.01944, 2610.32822 and 2610.42139. I did not open these five again.

**Not opened:** the announced shuffle-DP manuscript of Su, Cheng and Wang; any version of 2026/667 other than the two text copies; Ye–Barg full texts; Duchi–Ruan; the citation lists (Semantic Scholar answered HTTP 429). A result that is only on eprint.iacr.org can be missing here.

**Latest submissions seen:** the arXiv lists for "shuffle" and "privacy" (to 12 Dec 2026) and for optimal local differential privacy (to 17 Dec 2026). For mutual information in the shuffle model the list shows only 2511.15051 and 2603.05073. The second is an estimation protocol; a text search of it shows no mutual-information statement.

## 7. How sure I am

| Statement | Confidence |
|---|---|
| The April ePrint has no lower bound with constant v for a real randomizer | High |
| The current version has no statement for a fixed ε₀ | High |
| Two-input case = sinh²(ε₀/2) follows from known results, up to a uniform remainder for BRR | High |
| Staircase structure of Claim 2 is known | Very high |
| Two-class structure follows from 2605.02319, Theorem 11 | High for uniform P |
| Formula C*(ε₀) is not in print | Medium-high. The main risk is the announced manuscript |
| sup of the pair version (Section 2.4) | Numerical only |

## 8. Safe wording

- **Claim 1:** "Su, Cheng and Wang proved the upper bound v/(2n) and showed that v is optimal within the blanket method. We determine the exact leading constant over all ε₀-DP randomizers. It is C*(ε₀) < v. We did not find this constant in the literature. For two inputs the constant is sinh²(ε₀/2). This case follows from the known reduction to binary randomized response."
- **Claim 2:** "The optimal channel is a staircase mechanism by the theorem of Kairouz, Oh and Viswanath, and symmetry reduces the problem to two classes of symbols (see also Nam, Park and Lee). We solve the remaining problem in closed form."
- **Claim 3:** "This extends the endpoint result of Shvets (two inputs) to many inputs, by convexity of the inverse covariance."
- **Claim 4:** "An explicit remainder, by a standard Taylor argument."
- Do **not** write: "v is wrong", "the bound of Su et al. is not tight" without the words "for real randomizers", "first exact asymptotics of shuffling", "new extremal mechanism", or "worst case" without "at first order".
- Say "we did not find" and not "no one has".
