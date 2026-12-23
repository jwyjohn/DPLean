# Prior-art check: exact Renyi order for allocation against Poisson, general k

Date of the check: 2026-12-23. The goal was adversarial: find that the statement is already known.
This note continues `prior_art_general_k.md`, `prior_art_late_results.md` and `prior_art_arbitrary_noise.md`. It does not repeat them.

**Statement (Theorem 11).** Gaussian noise, a = 1/sigma. X = e_k(xi)/binom(T,k) (allocation). Y = prod(1 - q + q xi_i), q = k/T (Poisson).
For 1 <= k <= T/2, the smallest order p* such that E X^p <= E Y^p for all p >= p* and all sigma is p* = 1 + (T-k)/(2k(T-1)).

Words used here:

- **NOT FOUND**: I searched and found no source. This does not mean "new".
- **FOLLOWS EASILY**: no source states it, but a short step from known results gives it.
- [tool] = read through a web reading tool that summarizes and cuts long pages. [abstract] = abstract or search extract only. [notes] = from an earlier note. [mine] = my own derivation or computation.

## 1. Result

**Overall: PARTLY KNOWN (k = 1 and T large). For k >= 2: NOT FOUND.**

| Part | Verdict | Closest source |
|---|---|---|
| k = 1, T -> infinity, each fixed sigma: crossing order -> 3/2 | **KNOWN** | Che-Xu 2609.01944, Thm 4.3 |
| k = 1, finite T: uniform threshold is exactly 3/2 | **NOT FOUND** as a theorem | Che-Xu Remark 4.6 (numbers), O5 (open problem) |
| Lower bound p* >= 1 + (T-k)/(2k(T-1)), every k | **NOT FOUND, FOLLOWS EASILY** | Section 3 below |
| Fixed k, T -> infinity: limit 1 + 1/(2k) | **NOT FOUND, FOLLOWS EASILY** as a crossing order for fixed sigma | Same expansion as Che-Xu Thm 4.3 |
| Upper bound: E X^p <= E Y^p for every real p >= p*, every sigma, finite T, k <= T/2 | **NOT FOUND** | none. This is the real content |

**Collision risk: high for k = 1, medium-high for general k.** Reasons are in Section 5.

## 2. Hits

| Source | What it states | Implies the statement? |
|---|---|---|
| **Che-Xu, arXiv 2609.01944** (still v1, 1 Sep 2026) [tool] https://arxiv.org/abs/2609.01944 | Prop 4.2: k = 1, integer orders, coefficient alpha(alpha-1)(2 alpha-3)/4. Thm 4.3: k = 1, fixed sigma, real alpha in [1,4), difference -(2 alpha-3) v^2/(4t^2) + o(t^-2), v = e^(1/sigma^2) - 1. Thm 3.2: integer orders >= 2, all k | **Partly.** k = 1 and T -> infinity; or integer orders. Section 4 has nothing for k >= 2 |
| Same paper, Remark 4.5, O5, O6 [tool] | 4.5(ii): the root is forced by the two endpoint values (alpha = 1 and 2). 4.5(v): they expect the law for all real alpha > 1. O5: real orders >= 3/2. O6: link the small-signal law to the participation covariance | No, but this is the **method and the question** |
| **Vats, Zenodo 25511848** (v1.1.0, 22 Dec 2026, still the latest) [tool] https://zenodo.org/records/25511848 | 1-out-of-m only. No threshold, no small-signal expansion on the record page | No |
| **Dong-Ozgur, arXiv 2605.07072**, Prop 3.3 [tool] https://arxiv.org/abs/2605.07072 | sigma -> infinity: privacy loss up to 1/sigma^2 in terms of the mean and covariance of the participation vector, remainder O(1/sigma^3) | No. No Renyi order. The order-dependent term is at 1/sigma^4 |
| **Guo-Shamai-Verdu, cs/0412108**, eq. (22), (65), (93) [tool] https://arxiv.org/abs/cs/0412108 | Small-signal expansion of mutual information, and its link to D(output law || noise) | Gives the **order 1** endpoint of the expansion for every k |
| **Addario-Berry et al., arXiv 0908.3437**, Prop 3.4 [notes] | Second moment for negatively associated sets | Order 2 only |
| **Katsevich-Bandeira, arXiv 2006.15202**, Thm 2.1 [tool] https://arxiv.org/abs/2006.15202 | Low-signal expansion of KL between two Gaussian mixtures; first term is the squared difference of the first moment tensors that differ | Order 1 only. No Renyi orders |
| **Han-Niles-Weed 2408.09341 v3; 2607.23836 v1; Liang-Han 2509.12584 v2** (31 Aug 2026) [tool] | Chi-square between the permutation mixture and its i.i.d. version. Small mean: O(mu^4) | No. No third law, no order threshold |
| **Zenodo 25214784** (14 Dec 2026), "Singular values of a matrix, its permanent and the cost of sampling without replacement" [abstract] https://zenodo.org/records/25214784 | k draws without replacement against i.i.d. draws from the mixture: relative entropy, Renyi order 2, total variation | No, from the abstract. It cites the Han line of work. New since the earlier notes |
| **Repository mfine15/dp-theory-verified, paper 19** (pushed 17 Dec 2026) [keywords] https://github.com/mfine15/dp-theory-verified | Ratio of the Renyi divergence of shuffling to that of Poisson, for n -> infinity, from order 1 up | No. Shuffling, one pass per epoch, first-order ratio only. No order threshold seen |
| Bok, arXiv 2610.17120, Prop 5 [tool] | Expansion in the sampling rate for fixed-size batches of records, replace adjacency | No. Another meaning of "without replacement" |
| Birrell et al., arXiv 2408.10456, Thm 3.2 [tool] | Taylor expansion in q, fixed-size batches of records, one step | No, same reason |
| arXiv 2604.10922, Prop 5 [tool] | Low-signal alpha-mutual information, first order only | No |
| arXiv 2605.06259 v3; 2610.33333 v3 [tool] | Limits for one-out-of-T allocation. No Renyi comparison with Poisson in the parts read | No |

## 3. The small-signal expansion (search task 3)

**Not found in print for general k and general order. But it is an easy combination of known results.** Present it as a lemma or a remark, not as a contribution.

Derivation [mine]. Let q = k/T and pi2 = k(k-1)/(T(T-1)). Both samplers have the same first moments. So the a^2 terms cancel, and

E X^p - E Y^p = a^4 T(T-1) p(p-1)/2 (pi2 - q^2) [ (pi2 + q^2)/2 + (p-2) q^2 ] + O(a^6).

For the Renyi divergences of order alpha (remove direction) this is

**D_alloc - D_Poisson = - alpha k^3 (T-k) / (2 T^3) * [ alpha - 1 - (T-k)/(2k(T-1)) ] / sigma^4 + O(sigma^-6).**

- **Check the bracket.** It is alpha **minus 1** minus the fraction. The search request wrote (alpha - fraction). That form is right only if alpha means "order minus 1".
- **Why it is easy.** After division by alpha, the coefficient is linear in alpha. So two points fix it. Order 1 comes from the known expansion of mutual information. Order 2 comes from the exact second moment. The root is then p*. This is the argument of Che-Xu Remark 4.5(ii), applied to any k.
- **Large T, fixed k, fixed sigma.** The same computation gives the difference of the moments: -(p(p-1)/2) k^3 v^2 (p - 1 - 1/(2k)) / T^2, with v = e^(1/sigma^2) - 1. For k = 1 this is exactly Che-Xu Prop 4.2. So **a referee can call the limit 1 + 1/(2k) a routine extension of Thm 4.3.** I checked it at order 2 only (k = 1, 2, 3, sigma = 1; at T = 3200 the error is at most 0.2 percent).
- **What moments-accountant papers give.** They give the leading term, of order q^2 T / sigma^2 (Abadi et al. Lemma 3; Mironov et al.; the Gaussian limit of Bu et al.). This term is the same for both samplers. So it does not separate them. The Edgeworth papers (2003.04493, 2206.04236) expand in the number of steps. I found no comparison of the two samplers there.

## 4. Numerical check [mine]

Exact quadrature. Not a proof. The table gives the order where the two moments cross.

| T | k | p* | a = 0.1 | a = 0.4 | a = 0.7 |
|---|---|---|---|---|---|
| 4 | 2 | 1.16667 | 1.16606 | 1.15783 | 1.14381 |
| 5 | 2 | 1.18750 | 1.18674 | 1.17624 | 1.15752 |
| 6 | 2 | 1.20000 | 1.19923 | 1.18825 | 1.16770 |
| 6 | 3 | 1.10000 | 1.09965 | 1.09479 | 1.08628 |
| 5 | 3 (k > T/2) | 1.08333 | 1.08316 | 1.08071 | 1.07616 |
| 6 | 4 (k > T/2) | 1.05000 | 1.04997 | 1.04949 | 1.04829 |

- These rows agree with the statement: the crossing order is below p* and goes to p* when a -> 0.
- **The formula fails for some k > T/2.** (T,k) = (4,3): crossing order 1.0644 at a = 1.25, but the formula gives 1.0556. (3,2): 1.12504 at a = 0.5, but the formula gives 1.125.
- **But k <= T/2 is not the exact border.** (5,3) and (6,4) show no failure at these a. So write "we prove it for k <= T/2". Do not write "if and only if k <= T/2".

## 5. Collision risk

**High for k = 1.** The question is printed (O5). Vats works on the same comparison and published two versions in two days.

**Medium-high for k >= 2.** The earlier note said "medium". I raise it for these reasons:

- The formula is a short computation from Che-Xu. O6 points to the participation covariance, which is where the formula comes from.
- Anybody who extends Thm 4.3 to k > 1 will see 1 + 1/(2k).
- The arXiv list for "random allocation" + privacy shows 10 different works from 2026 on the topic.

It is not "high", because I found nobody who asks how the order depends on k, and no proof technique in print for real orders below 2.

**What protects the result:** the uniform upper bound (all sigma, finite T, all real p >= p*). Put the weight there.

## 6. Safe wording

> Che and Xu [2609.01944, Thm 4.3] showed that for k = 1 and T -> infinity the crossing order tends to 3/2 for every fixed noise level, and asked whether dominance holds for all real orders alpha >= 3/2 (open problem O5). For Gaussian noise and 1 <= k <= T/2, we prove that the remove-direction Renyi divergence of k-out-of-T random allocation is at most that of Poisson subsampling with rate k/T, for every noise level and every real order alpha >= 1 + (T-k)/(2k(T-1)). This order cannot be lowered: for every order strictly between 1 and this value, the inequality is reversed when the noise is large enough. The lower bound comes from a fourth-order small-signal expansion, as in their analysis of k = 1; the main point is the matching upper bound. We did not find a k-dependent order in earlier work.

Do not write:

- "Below p* the inequality is reversed" without a range. Write **"for 1 < p < p*"**. For 0 < p < 1 and large noise, E X^p <= E Y^p holds again, because p(p-1) < 0 [mine].
- "3/2 is new", or "we discover the threshold 3/2".
- "we solve O5". It also asks about general negatively associated schemes and the add direction.
- "the crossing order is p*" for a fixed sigma. p* is the worst case over sigma. The numbers in Section 4 are smaller.
- "the first small-signal expansion". Cite Guo-Shamai-Verdu, Dong-Ozgur Prop 3.3 and Che-Xu.
- "allocation is always better than Poisson". Only the remove direction and only these orders.
- "sampling without replacement" alone. In privacy papers this usually means records in one batch.

## 7. What I searched

- **Versions today (arXiv API):** 2609.01944 v1; 2602.17284 v2; 2502.08202 v4; 2412.16802 v2; 2607.23836 v1; 2408.09341 v3; 2509.12584 v2; 2605.07072 v1; 2610.33333 v3. No new version since the earlier notes.
- **arXiv API, 18 queries:** random allocation, balls-and-bins, Poisson subsampling, privacy amplification, Renyi + privacy, DP-SGD (December), permutation mixtures, elementary symmetric, negatively associated, strongly Rayleigh, without replacement (math.PR), low signal + Gaussian mixture, Lean + privacy. No December 2026 paper on this comparison.
- **Citation lists (Semantic Scholar):** 2609.01944 (0 listed), 2602.17284 (11), 2502.08202 (26), 2412.16802 (28), 2605.07072 (8), 2503.03043 (15), 2408.09341 (11), 2509.12584 (4), 2607.23836 (3), 2006.15202 (28). Titles only, except the works in Section 2.
- **Zenodo API, 14 queries; GitHub, repository and code search; OpenAlex, 3 queries.**
- **Web search, 21 queries in generic words:** all phrases of the task, plus replica moments of canonical and grand canonical sums, low-signal Renyi expansion, orbit recovery, Edgeworth accounting, and queries aimed at OpenReview, ePrint and MathOverflow.

The gap "arXiv query for permutation mixtures" of the earlier note is now closed: 6 entries, none with this statement.

## 8. What I could not open or check

- **OpenReview, eprint.iacr.org, Project Euclid, Google Scholar, MathOverflow:** not opened. I saw only search extracts. A paper that exists only there could be missed.
- **Read only in part (the tool cuts long pages):** 2609.01944 (end of Appendix B and Appendix C not seen), 2509.12584, 2408.09341, 2610.33333 (Appendix E), 2605.06259, 2610.17120, 2408.10456, 2006.15202, cs/0412108.
- **Zenodo 25214784:** abstract only. Read the full text before release.
- **Repository mfine15, paper 19:** keyword search only.
- **Abadi et al., Mironov et al., Bu et al., 2003.04493, 2206.04236:** not read again. The remarks in Section 3 use search extracts and general knowledge.
- **Semantic Scholar shows no paper that cites 2609.01944,** but Vats and mfine15 (paper 30) do cite it. The lists are late.
- **Proofs were not checked,** neither ours nor those of the sources. The derivation in Section 3 is mine. It agrees with the numbers.
