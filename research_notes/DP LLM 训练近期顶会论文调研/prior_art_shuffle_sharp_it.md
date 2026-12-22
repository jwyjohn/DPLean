# Prior-art check: sharp constant C*(ε₀) for shuffled mutual information (information theory, statistics, combinatorics)

**Correction (after the codex review of 2026-12-22).** Every sentence below about "two input values" means that the whole input alphabet has two values. If only the target input X₁ is restricted to two values, the constant can be larger: for 3-ary randomized response with E = 3 it is 2/5 > 1/3.

**Later result.** The final theorem has an explicit relative error of order 1/n (a two-sided bound). This is better than the n^{−3/2} remainder of Claim 4 below.

Date of check: 2026-12-22. Checker: Opus 5.6 subagent. About 28 web searches (standard mode).
Another check covers the shuffle-DP papers. This note uses some of them because they hold the closest theorems.

**Labels.**
- [read] = I opened the full text and read the relevant statements (not the whole paper).
- [summary] = a tool gave me a summary of the page. I did not check the text myself.
- [search only] = I saw only a search result, or I searched the text for keywords.
- [mine] = my own derivation or computation. No Lean proof.

**NOT FOUND** means that my search found no source. It is not a proof of novelty.

**Notation.** E = e^{ε₀}. v = (e^{ε₀/2} − 1)². R̄ = E_X R(X). C* as in the claim.

## 0. Summary

| Claim | Verdict | Closest source | Confidence |
|---|---|---|---|
| 1. lim 2n·S_n = C* | Value **NOT FOUND**. The reduction to Claim 2 for equal other inputs is **KNOWN**. | Su, Cheng, Wang, arXiv 2511.15051v1, Lemma 1 | Medium-high |
| 2. Extremal value C* | Form of the best channel **FOLLOWS FROM KNOWN**. The formula is **NOT FOUND**, but it has a proof of about ten lines (Section 2.2). | Kairouz, Oh, Viswanath, arXiv 1407.1338, Thm 2 and Thm 4 | High for the form. Medium-high for the formula. |
| 3. Equal inputs are the worst case at first order | **PARTLY KNOWN**. The case of two input values is in print. The general inequality is one line (Jensen). | Shvets, arXiv 2602.09029**v6**, Prop. 3.4 | High |
| 4. Explicit n^{−3/2} remainder with C* | **NOT FOUND** with C*. The type of statement is known for equal inputs. | ePrint 2026/667, current version, Thm 5.1 (see the earlier note) | Medium |

No source that I found settles Claim 1 or Claim 2 completely.

Four facts to act on:

1. **Do not present Claim 2 as a deep result.** The structure comes from the staircase theorem of Kairouz, Oh and Viswanath. The value then needs only a small linear program.
2. **Cite Shvets v6, Prop. 3.4, for Claim 3.** It has the same convexity argument for two input values.
3. **For two input values the sharp constant follows from known results. It is (E − 1)²/(4E), not C*.** The new gain needs at least three input values.
4. **A case change at e^ε = 3 is already in print** (Ye and Barg 2017). It is for a different functional. Mention it, so that no reader thinks that it is the same result.

---

## 1. Claim 1: the sharp constant

### 1.1 What is known

1. **Su, Cheng, Wang, arXiv 2511.15051v1, Lemma 1, eq. (23)** [read].
   - One signal R(X₁) is mixed with s i.i.d. samples of a law Q.
   - Then I(X₁; histogram) = [E_X χ²(R(X)‖Q) − χ²(R̄‖Q)] / (2(s+1)) + O(s^{−3/2}).
   - With Q = R(x₀), the leading term is **exactly the functional of Claim 2**.
   - After Corollary 4, the paper says that the lemma also gives lower bounds, with Q = the output law of the other users.
   - So the lower bound lim inf 2n·S_n ≥ C* follows from Lemma 1 and the best channel of Claim 2.
   - For equal other inputs and a fixed channel, the upper bound also follows.
2. **Same paper, Thm 5 and Thm 6** [read]. The shuffle-only case: the coefficient is Σ p_i(1 − p_i)/q_i. Thm 6 finds the best q for a fixed p, with no privacy constraint. This is a different optimisation of the same functional.
3. **Two input values** [mine, from known results].
   - Shvets, arXiv 2602.09029v6 [read]: for a uniform binary target, I(X₁; Z | x₋₁) is a Jensen–Shannon divergence. The leading term is I_π/(8n).
   - Prop. 3.4 there: the largest I_π is at an endpoint. It is a χ² divergence between the two output laws.
   - Shvets, arXiv 2603.18080v2, Thm 4.2 [read]: this χ² is at most (E − 1)²/E, and the bound is reached.
   - Together: 2n·I → at most (E − 1)²/(4E) for two input values. (The boundary compositions need extra care. The paper says this.)
   - C* is larger than this by the factor (E + 1)²/(4E) for E ≤ 3. The factor is 1.125 at E = 2 and 1.333 at E = 3.
4. **All users i.i.d.** The constant is again (E − 1)²/(4E). It is the reciprocal of the sharp constant of Ye and Barg, arXiv 1708.00059, eq. (13) and Thm III.1 [read], for a large alphabet.

### 1.2 The general mechanism is classical

- The leading term is ½·tr(Σ⁻¹C)/n. Here Σ is the average covariance of the other reports, and C is the covariance of R(X₁).
- This is the classical formula for a weak input signal: information ≈ ½·tr(Fisher matrix × input covariance).
- Prelov and van der Meulen proved it for vector memoryless channels (IEEE Trans. IT, 1993) [search only].
- Ye and Yao, arXiv 2609.07150v1, Lemma V.1 and Remark V.1 [read, these passages]: a conditional version with a noise state, and the history of the formula.
- Elkordy et al., arXiv 2208.02304, Thm 1 [read, the statement]: the same effect for secure aggregation. The leading term is (d*/2)·log(N/(N−1)). No local DP and no optimal constant.

### 1.3 What seems new

- The value C*(ε₀).
- The upper bound for all fixed inputs of the other users.
- The limit after the supremum over all channels. The papers above fix the channel.

### 1.4 Places that gave nothing

- **Noisy permutation channels**: Makur (arXiv 2007.07507), Tang and Polyanskiy (arXiv 2111.00559) [search only]. They study the capacity of the whole input. I found no result on one symbol.
- **Permutation mixtures**: Han and Niles-Weed, arXiv 2408.09341v3 [summary, first half].
  - Thm 1.5 there: a change of one component changes the law by O(1/n) in squared total variation. The components can be different. The constants are not sharp.
  - Liang and Han, arXiv 2509.12584v2 [search only, list of theorems]: comparison with i.i.d. models. No information about one symbol.
- **Convex split, soft covering**: see the earlier note. Gour, arXiv 2502.06526v2, treats identical decoys only. One search for non-identical decoys with a χ² or trace form gave nothing.
- **Needle in a haystack, sparse mixtures** [search only]: no result with this constant.

---

## 2. Claim 2: the extremal problem

### 2.1 The form of the best channel follows from a known theorem

**Kairouz, Oh, Viswanath, "Extremal mechanisms for local differential privacy", arXiv 1407.1338, Thm 2 and Thm 4** [read].
- Assumption: the utility is a sum over y of μ(column y). The function μ is homogeneous and convex ("sublinear").
- Thm 2: a best mechanism exists in which each likelihood ratio is 1, E or 1/E (a "staircase" mechanism).
- Thm 4: the best value is the value of a linear program over the patterns in {1, E}^X.
- The functional of Claim 2 is Σ_y Var_X(R(X)(y)) / R(x₀)(y). For a fixed law of X and a fixed x₀, it is homogeneous and convex in each column. So both theorems apply [mine, one line].
- I did not see this functional in the paper. Its examples are f-divergences and mutual information.

In a staircase mechanism, R(x₀)(y) is either the smallest or the largest value of column y. **So the two classes of symbols are a direct result of the theorem.**

Newer general versions: Nam, Park, Lee, arXiv 2605.02319 [summary, first two thirds]; Amorino, Gloter, arXiv 2603.27572v1 [summary, first part] and 2507.21769 [search only]. They give the form of the optimum, or a formula for symmetric optima. None has C*.

### 2.2 A short proof of the value [mine]

I checked the algebra by hand and numerically on grids. I also solved the dual problem numerically for E from 1.2 to 200. The values agree with C*.

Write m = the smallest value of column y. Put R̄(y) = m·s and R(x₀)(y) = m·t. Then s and t are in [1, E].

1. Bhatia–Davis inequality: Var_X(R(X)(y)) ≤ m²(E − s)(s − 1).
2. So the functional is at most Σ_y m·(E − s)(s − 1)/t. The constraints are Σ_y m·s = 1 and Σ_y m·t = 1.
3. If (E − s)(s − 1)/t ≤ λs + μt for all s, t in [1, E], then the functional is at most λ + μ.

**Case E ≤ 3.** Take λ = (E − 1)²/(2E) and μ = (E − 1)²(E² − 6E + 1)/(16E²). Then

λst + μt² − (E − s)(s − 1) = (s − (E + 1 − λt)/2)² + ((E − 1)²/(4E))·(t − 1)(E − t) ≥ 0,

and λ + μ = ((E² − 1)/(4E))². This upper bound is true for each E.

**Case E ≥ 3.** Take λ = C*·E/(E − 1) and μ = −C*/(E − 1).
- The left side in step 3 is convex in t, and the right side is linear in t. So it is enough to check t = 1 and t = E.
- t = 1 is the inequality of the arithmetic and geometric mean for Es − 1.
- t = E needs E²·C* ≥ (E − 1)². This is equivalent to E ≥ 3.

**Equality.** Use symmetric subset designs.
- E ≤ 3: the two classes have t = 1, s = (E + 1 − λ)/2 and t = E, s = (E + 1 − λE)/2. R(x₀) gives probability 1/2 to each class.
- E ≥ 3: the class t = E has s = 1. These symbols are a private flag for x₀.
- **The case change** is the point where s = 1 in the class t = E. This is E = 3.

So Claim 2 is the Bhatia–Davis inequality plus a linear program with two constraints. No single known theorem gives the value directly.

### 2.3 Search for the formulas

I found **none** of these expressions as an LDP optimum: sinh(ε)²/4, ((E² − 1)/(4E))², ((E − 1)/(1 + √(1 + E)))².

Remark [mine]: ((E² − 1)/(4E))² = [(E − 1)²/(4E)] · [(E + 1)²/(4E)]. The first factor is the i.i.d. constant. The second factor is the Kantorovich–Schweitzer constant for the ratio E. I found no paper with this product.

**A case change at e^ε = 3 exists elsewhere.**
- Ye, Barg, "Optimal schemes for discrete distribution estimation under LDP", arXiv 1702.00610v1, **Lemma IV.6 and Thm IV.1** [read].
- Lemma IV.6 bounds Σ_j (Q(y|j+k/2) − Q(y|j))² / (Σ_i Q(y|i))². The bound is 2(E − 1)²/(k(E + 1)²) for E < 3 and (E − 1)/(4k) for E ≥ 3.
- The reason there: the best subset fraction is 1/(E − 1), and it cannot be more than 1/2. This is also E − 1 = 2.
- The functional is different. The reference is the average output law, and the denominator is squared. I see no way to get Claim 2 from it.

**Closed-form extremal values that are close, but different:**

| Source | Functional | Value |
|---|---|---|
| Shvets 2603.18080v2, Thm 4.2 [read] | max χ²(R(b)‖R(a)) | (E − 1)²/E. The proof uses Bhatia–Davis. |
| Yoshida, arXiv 2011.09960v2, Thm 2.2 [read] | max of the average pairwise Fisher information or χ², N inputs | [(f(E,1) + f(1,E))/(N − 1)] · max_k k(N − k)/(kE + N − k). It is exact, and there is no single reference input. |
| Yoshida, arXiv 2605.27278v3, Thm 3.1 [read, main text] | symmetric utilities, ε → 0 | leading ε² term only |
| Asoodeh, Zhang, arXiv 2210.13386v4, Thm 1 and 2 [read] | χ² contraction | ((E−1)/(E+1))² and e^{−ε}(E−1)²·min{4TV², TV} |
| Barnes, Chen, Özgür, arXiv 2005.10783v1, Prop. 2–5 [read] | trace of the Fisher information | order bounds, for example I₀(E − 1)² and I₀E |
| Ye, Barg, arXiv 1708.00059, eq. (13) [read] | worst-case estimation risk | reciprocal of (E − 1)²/(4E) for a large alphabet |
| Wang et al., arXiv 1607.08025, Thm 2.1 (earlier note) | mutual information, uniform input | subset selection |

Other places: Pan, arXiv 2603.11523v2 [summary]; Sason, Verdú, arXiv 1508.00335 (bounded relative information, two laws only) [search only, list of theorems]; Grosse et al., arXiv 2310.07381 and 2402.12967 (pointwise maximal leakage) [search only, list of theorems]; Cohen, Fausti, arXiv 2309.02413 (Hilbert metric) [search only]; Nuradha, Wilde, arXiv 2406.18651 (quantum LDP) [search only]. No C*.

---

## 3. Claim 3: unequal users

**Verdict: PARTLY KNOWN.**

1. **Shvets, arXiv 2602.09029v6 (11 Jul 2026), Prop. 3.4** [read, with proof].
   - Setting: two input values. A fraction π of the other users has input 1. Σ_π = (1 − π)Σ₀ + πΣ₁, and v is the difference of the two output laws.
   - Result: I_π = vᵀΣ_π⁺v is convex in π, so its maximum is at π = 0 or π = 1.
   - This is Claim 3 for two input values. There C has rank one.
   - The proof differentiates the inverse matrix twice.
   - The paper also says that this does not find the worst composition for a finite n.
   - The older version v4 does not seem to have this proposition (keyword check only).
2. **The general case is one line** [mine].
   - On the space of vectors with sum zero, uᵀΣ_q⁺u = Σ u²/q. This is in the same paper (proof of Prop. 3.2, Remark 3.3).
   - So tr(Σ_{x}⁺C) = E χ²(R(X)‖R(x)) − χ²(R̄‖R(x)).
   - The map Σ ↦ Σ⁻¹ is operator convex. This is classical. Jensen gives tr((avg_j Σ_j)⁻¹C) ≤ avg_j tr(Σ_j⁻¹C).
3. **The same step in another paper**: Ye and Yao, arXiv 2609.07150v1, eq. (IV.28)–(IV.29) [read]. They use operator convexity of the inverse and Jensen for an average of noise covariances. They connect it to the slope ½·tr(QΣ⁻¹) of the information. There is no shuffling and no privacy.
4. **Reduction for unequal users in the shuffle model**: Su, Cheng, Wang use the privacy blanket (Thm 13, Cor. 3 of arXiv 2511.15051v1) [read]. This gives v, not C*. So the step from the blanket to the trace form is the real improvement.

I found no paper that states Claim 3 for more than two input values. The expansion of the information for general fixed inputs, with error control, still needs a proof. The convexity alone is not enough.

---

## 4. Claim 4: explicit remainder

**Verdict: NOT FOUND with C*.**

- Equal other inputs: the April and later versions of ePrint 2026/667 have expansions of order n^{−3/2}. The current version has an explicit constant (Thm 5.1, see the earlier note).
- Gour, arXiv 2502.06526v2, eq. (63) (earlier note) gives log(1 + E χ²(R(X)‖R(x₀))/n) for each n. It does not subtract χ²(R̄‖R(x₀)). **This matters.** At E = 2, the best channel has E χ² of about 2 times C* [mine]. So the convex-split bound alone cannot give C*.
- Unequal inputs: I found no explicit remainder with the trace form.

---

## 5. Safe wording

**Can write:**
- "We determine the sharp first-order constant of the worst-case leakage I(X₁; Z | X₋₁ = x₋₁) for each fixed ε₀. We found no earlier source for this value."
- "For equal inputs of the other users, the leading term is due to Su, Cheng and Wang (Lemma 1)."
- "By the theorem of Kairouz, Oh and Viswanath, a staircase mechanism is optimal. We solve the resulting linear program in closed form."
- "For two input values, the convexity in the composition is Prop. 3.4 of Shvets (arXiv 2602.09029v6). We use the same idea for arbitrary inputs."
- "A threshold e^ε = 3 also occurs in Ye and Barg (2017), for a different functional."

**Do not write:**
- "We discover that subset-type mechanisms with two classes are optimal" without a citation of Kairouz et al.
- "The first proof that equal inputs are the worst case."
- "The threshold e^{ε₀} = 3 is a new phenomenon in LDP."
- "The known constant v is wrong." It is a correct upper bound. The new constant is smaller by at most 19 % (smallest ratio C*/v = 0.815, near E = 2.32) [mine, numerical].

---

## 6. Limits of this check

- I did not open: Prelov–van der Meulen 1993, Bhatia–Davis 2000, the noisy permutation papers, the quantum contraction papers, Cohen–Fausti.
- I read some papers only through a summary. These are marked.
- Search engines handle formulas badly. A paper with C* in another notation can be missed.
- Two groups are close to this result: Su, Cheng and Wang, and Shvets. Both have the main tools. Check their arXiv pages again before publication.
- I did not check the full proof of Claim 1 or Claim 4. That was not the task. Section 2.2 is a complete sketch for Claim 2, but it is not a formal proof.
