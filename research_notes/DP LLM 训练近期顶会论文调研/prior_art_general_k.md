# Prior-art check: allocation against Poisson at real orders, general k

Date of the check: 2026-12-23. The goal was adversarial: find that each statement is already known.

Words used here:

- **KNOWN**: a source states it or proves it.
- **PARTLY KNOWN**: a source has a special case or a limit case.
- **NOT FOUND**: I searched and found no source. This does not mean "new".
- **FOLLOWS EASILY**: no source states it, but a short step from a source gives it.
- "Allocation" = a random set S of exactly k of n steps. "Poisson" = each step independently, with the same marginals.
- NA = negatively associated. SR = strongly Rayleigh. Every SR law is NA. The converse is false.
- "Remove" direction = D(with the record || pure noise).
- [read] = I read the statement in the extracted text. [tool] = I read it through a web reading tool that summarizes long pages. [abstract] = abstract or search extract only. [notes] = taken from an earlier note in this folder.

## 1. Result

| Statement | Part | Verdict | Closest source | Collision risk |
|---|---|---|---|---|
| A | Order 2 | **KNOWN** | Addario-Berry et al. 2010, Prop. 3.4 and Section 4.5; Che-Xu Thm 3.2 | - |
| A | Integer orders >= 2, every NA law | **KNOWN** | Che-Xu 2609.01944, Thm 3.2 and Cor. 3.7 | - |
| A | Real orders >= 2 | **NOT FOUND** in print, but **FOLLOWS EASILY** | Christofides-Vaggelatou 2004 (see `prior_art_allocation.md`, claim A) | High |
| A | Real orders from 3/2 to 2, SR laws | **NOT FOUND** | Che-Xu open problem O5 asks for it; Thm 4.3 has the limit case k = 1, large t | **High** |
| B | k = 1: p* = 3/2 for every n | **PARTLY KNOWN** (large-n form only) | Che-Xu Thm 4.3, Prop. 4.2 | **High** |
| B | p* > 1 always | **KNOWN** (one step) | Chua et al. 2412.16802, Lemma D.2 | - |
| B | Lower bound (n-k)/(2k(n-1)), k >= 2 | **NOT FOUND**, but **FOLLOWS EASILY** | Second-order expansion, as in Che-Xu Prop. 4.2; their O6 points to it | Medium-high |
| B | Upper bound min{1/2, (sqrt(1+8/v)-1)/2} | **NOT FOUND** | None | Medium |

**Overall: A is PARTLY KNOWN. B is PARTLY KNOWN for k = 1 and NOT FOUND for k >= 2.**

The part of A that I could not find anywhere is the range 3/2 <= p < 2, and the step from integer to real orders.

## 2. Five things to correct or state in our text

1. **"p* -> 1 at the rate 1/k" is not correct without a condition.** The upper bound uses v = k(n-k)/n, and v < n-k. If n-k stays bounded, the upper bound does not go to 0. For k = n-1 it is always 1/2. Write: "if k/n stays away from 1, then p* - 1 has order 1/k".
   - The second term of the minimum is smaller than 1/2 only if v > 8/3. So it gives nothing for k = 1 or 2. For k = 3 it needs n > 27.
   - For large n with k/n = r fixed, the two bounds are about (1-r)/(2k) and 2/((1-r)k). The gap is a factor of 4/(1-r)^2.
2. **The lower bound is not the exact threshold.** My numerical check gives a larger p* when k is near n (Section 5). Do not write "sharp" for k >= 2.
3. **O5 is answered only in part.** O5 asks for *general NA schemes*. Statement A is for SR laws. For real orders in [3/2, 2), NA laws that are not SR stay open. O5 also asks about the add direction.
4. **"Sampling without replacement" can mislead a DP reader.** In DP papers this usually means a batch of fixed size drawn from the *records* in one step, often with replace-one neighbours (for example 2610.17120, 1808.00087). Our statement draws k of n *steps* for one record. Write "k-out-of-T random allocation".
5. **The Gaussian (log-normal) condition is necessary.** The inequality fails at order 3/2 for general mean-one ratios, already for k = 1 and T = 2 (Vats, Zenodo 25511848, Section 7 item 2 [notes]).

## 3. Statement A: details

### 3.1 Direct sources

**Che and Xu, arXiv 2609.01944** (v1, 1 Sep 2026; still the only version today) [tool]
https://arxiv.org/abs/2609.01944

- **Thm 3.2.** NA participation, symmetric Gram matrix with no negative entry, integer order >= 2: the remove-direction divergence is at most that of the independent scheme with the same marginals. No loss and no change of rate.
- **Cor. 3.7.** The case k-out-of-t, for all 1 <= k <= t and all integer orders >= 2.
- **Thm 4.3.** k = 1 only. For fixed alpha in [1, 4) and t -> infinity, the difference is -(2 alpha - 3) v^2/(4 t^2) + o(t^-2), where v = exp(1/sigma^2) - 1. So the crossing order goes to 3/2.
- **O5** (Section 9): "Does dominance extend from integers to all real alpha >= 3/2, and to general NA schemes?"
- **O4** suggests to see allocation as conditioned Poisson. This is the conditioned Bernoulli law, which is SR. So the authors are near our class of laws.
- **O6** asks to connect the small-signal law to the participation covariance. This is near our lower bound in B.
- I found no use of the words "strongly Rayleigh" or "determinantal" in the parts that I read. The paper cites Borcea et al. 2009 as a survey item.
- A machine review at https://pith.science/paper/2609.01944 says that the integer-order proof does not extend directly to O5. It gives no solution.

**Vats, Zenodo 25511848** (v1.1.0, 22 Dec 2026; marked as the latest version) [tool]
https://zenodo.org/records/25511848

- One-out-of-m allocation only. Integer orders in the remove direction (Thm 4.3 [notes]). Every real order above 1 in the **add** direction, where the order is reversed.
- No statement for k > 1 at real orders. No threshold in k.

**Addario-Berry, Broutin, Devroye, Lugosi, Ann. Statist. 38(5), 2010, 3063-3092, arXiv 0908.3437** [read]
https://arxiv.org/abs/0908.3437

- **Prop. 3.4.** For a symmetric class of sets with NA indicators, E exp(mu^2 |S ∩ S'|) <= ((exp(mu^2) - 1) K/n + 1)^K. This is the second moment of the same Gaussian likelihood ratio.
- **Section 4.5.** The same bound step for uniform spanning trees, through Feder-Mihail 1992. This is an SR law that is not a uniform k-subset.
- So the order-2 comparison for NA laws was in the detection literature before DP. **None of our notes cites it. A statistics reviewer will know it.**

**Dong, Chen, Ozgur, arXiv 2503.03043** [tool]
https://arxiv.org/abs/2503.03043

- Section 3.3, after Thm 3.11: the Renyi guarantee of balanced iteration subsampling "is always better than Poisson Subsampling". The basis is plots, not a proof. Integer orders only (Thm 3.1, Thm 3.8).

**Feldman and Shenfeld, arXiv 2502.08202** (Thm 4.6, 4.8, Cor. 4.10) [notes]: a delta bound with a constant loss, and integer Renyi orders. No order theorem for Renyi.

### 3.2 Classical tools near the statement

None of these gives the statement at orders in [3/2, 2).

| Source | What it gives | Why it is not enough |
|---|---|---|
| Hoeffding 1963, Thm 4 [abstract] | E f(sum) without replacement <= with replacement, f convex | Sums only. Our variable is a mean of products. A Lean proof exists: TauCeti PR 60347, merged 16 Dec 2026 |
| Shao 2000, J. Theoret. Probab. 13(2), 343-356 [abstract] | NA sum <= independent sum, f convex | Sums only |
| Christofides-Vaggelatou 2004, J. Multivariate Anal. 88(1), 138-151 [abstract] | NA vector <= independent vector in the supermodular order | Gives integer orders and real orders >= 2, not orders below 2 |
| de la Pena 1994, Ann. IHP 30(2), 197-211 [abstract] | Moment generating function bound for simple random sampling | Sums only |
| Makarychev-Sviridenko, arXiv 1404.3248, Cor. 6.2 [abstract] | Convex-order decoupling for NA variables with a Poisson(1) factor | Sums only, with a loss |
| Bertail-Clemencon, arXiv 1610.03776 (Bernoulli 2019) [abstract] | Tail bounds for conditional Poisson (rejective) sampling | Tail bounds, no moment order |
| Latala 1997, Ann. Probab. 25(3), 1502-1513, Lemma 5 [notes] | E abs(1 + sum X_i)^p <= prod E abs(1 + X_i)^p, symmetric X_i, p >= 2 | Symmetric variables; k = 1 only; p >= 2 |
| Anari et al., arXiv 2106.04105, Thm 4 [read] | Entropic independence is the same as g(z^alpha)^(1/(k alpha)) <= sum p_i z_i | A pointwise bound by a power of a mean. The product over independent coordinates does not appear |
| Kahane convexity inequality [abstract] | E F increases with the covariance, F convex | Same base measure on both sides. Here the base measures are different |
| Meszaros-Peled, arXiv 2610.11554, Thm 1, 2, 4 [tool] | Spanning trees and determinantal processes are near a product-type law | Wasserstein coupling. No Renyi or likelihood-ratio moments |
| Arxiv 2610.31164, Thm 2.3 [tool] | E psi(thinned sum) <= 40 sqrt(q) E psi(sum) | Independent thinning only, with a loss |

### 3.3 Topics with no hit

- Stochastic localization or negative-fields localization with moments of a Gaussian likelihood ratio against a product law.
- Statistical physics: E Z^p for a fixed particle number against the independent model, with log-normal weights.
- Sparse mixture or planted subset detection: E L^p for exactly k against an i.i.d. prior, p not an integer. Papers treat the two priors as equivalent by a heuristic or by conditioning on the size.
- 2610.41995 (Oct 2026) uses NA overlaps, but for chi-square and low-degree moments only [read by keyword].
- E-values: 2603.10329 compares the symmetric-polynomial e-value with the product **pointwise** after a maximum, not in moments [tool].

### 3.4 Safe wording for A

> Che and Xu [2609.01944, Thm 3.2] proved the comparison for integer orders and all negatively associated schemes with Gaussian noise. At order 2 the argument is older [Addario-Berry et al. 2010, Prop. 3.4]. They asked whether it holds for real orders alpha >= 3/2 (open problem O5) and showed that 3/2 is the limit order for k = 1 and large T. For strongly Rayleigh schemes, which include k-out-of-T allocation, we prove the remove-direction comparison for every real order alpha >= 3/2. We did not find this statement in earlier work.

Do not write:

- "we solve O5" (only a part of it);
- "for negatively associated schemes" at orders below 2;
- "the first Renyi comparison of allocation and Poisson";
- "allocation is always better than Poisson" (it is false at order 1, in the add direction, and for small thresholds).

## 4. Statement B: details

### 4.1 What is known

- **p* > 1 for every 1 <= k < n.** Chua et al. 2412.16802, **Lemma D.2** [tool]: KL(P || Q) >= KL(product of the marginals of P || Q) for a product law Q, with equality only if P is a product law. Allocation and Poisson have the same marginals. So at order 1 allocation is strictly larger, for every sigma. The paper uses it for k = 1, but the lemma has no such limit. https://arxiv.org/abs/2412.16802
- **k = 1, large n.** Che-Xu Thm 4.3: the crossing order goes to 3/2 for each fixed sigma. Prop. 4.2 gives the coefficient alpha(alpha-1)(2 alpha-3)/4.
- **k = 1, finite n.** Not found as a theorem. Che-Xu report a crossing order of about 1.355 at t = 2, sigma = 1. This agrees with B, because p* is the worst case over sigma.

### 4.2 The lower bound is easy

For small a, the leading term of (Poisson minus allocation) has the sign of (c + 1)/2 + (p - 2), where c = (k-1)n/(k(n-1)) is the ratio of the pair probabilities. This gives p* - 1 >= (1 - c)/2 = (n-k)/(2k(n-1)), which is the stated bound. I did this expansion by hand, and the numbers in Section 5 agree with it for small a. For k = 1 it is the same computation as in Che-Xu. So present the lower bound as a remark. The value of B is in the upper bound.

### 4.3 What I did not find

- Any statement about how the crossing order depends on k. Che-Xu state their order results of Section 4 for k = 1 only.
- Any upper bound of the form p(p-1) >= 2/v.
- Dong and Ozgur 2605.07072, Prop. 3.2 and 3.3, compare the two schemes only for sigma -> 0 and sigma -> infinity, and not in Renyi divergence [tool].

### 4.4 Safe wording for B

> For k = 1, Che and Xu [2609.01944, Thm 4.3] showed that the crossing order tends to 3/2 when T grows. We show that 3/2 is the exact uniform threshold for every finite T >= 2. For general k, a small-signal expansion gives the lower bound (T-k)/(2k(T-1)) for the excess over 1, and we prove the upper bound min{1/2, (sqrt(1+8/v)-1)/2} with v = k(T-k)/T. So the threshold tends to 1 at the rate 1/k when k/T stays away from 1. It is never equal to 1 for k < T [Chua et al. 2412.16802, Lemma D.2]. We did not find a k-dependent threshold in earlier work.

"Uniform" is important. For one fixed sigma the crossing order is smaller than p*.

## 5. Small numerical check

My own quadrature, equal a. These numbers are not a proof.

- **A:** 60 random conditioned Bernoulli laws with n = 4, k from 1 to 3, unequal a_i from 0.05 to 1.5, orders 1.5, 1.6 and 1.9. The inequality held in every case.
- **B:** largest crossing order over a grid of a from 0.2 to 3. The true supremum can be a little larger, because small a was not in the grid.

| n | k | lower bound for p*-1 | numerical p*-1 | upper bound |
|---|---|---|---|---|
| 2 | 1 | 0.5000 | 0.493 (a = 0.2) | 0.5 |
| 4 | 1 | 0.5000 | 0.496 (a = 0.2) | 0.5 |
| 4 | 2 | 0.1667 | 0.164 (a = 0.2) | 0.5 |
| 4 | 3 | 0.0556 | **0.064** (a = 1.25) | 0.5 |
| 5 | 2 | 0.1875 | 0.185 (a = 0.2) | 0.5 |
| 5 | 3 | 0.0833 | 0.083 (a = 0.2) | 0.5 |
| 5 | 4 | 0.0312 | **0.045** (a = 1.75) | 0.5 |

Both bounds agree with the numbers. For k = n-1 the worst a is not small, so the lower bound is not sharp there. In the other rows the worst a is the smallest one in the grid. This suggests that the lower bound can be exact when k is not near n. That is only a guess.

## 6. Collision risk

- **A: high.** The question is printed as O5. Possible authors: Che-Xu, Feldman-Shenfeld (several papers on allocation in 2026), Dong-Ozgur, and Vats, who publishes many AI-assisted Lean records in a few days. Zenodo records do not appear in Semantic Scholar.
- **B, k = 1: high**, for the same reason. **B, k >= 2: medium.** I found nobody who asks this exact question, but O6 is near it.
- Look again at arXiv 2609.01944 (new version), Zenodo and GitHub on the day of release.

## 7. What I searched

- **arXiv API:** "random allocation" + privacy; "Poisson subsampling"; privacy amplification / DP-SGD since 15 Nov 2026; Renyi + privacy since Sept 2026; balls-and-bins since Sept 2026; negative association / dependence since June 2026; strongly Rayleigh (all years); negative dependence or determinantal in math.PR since Aug 2026; sampling without replacement in 2026.
- **Citation lists (Semantic Scholar):** 2609.01944 (none listed), 2502.08202 (26), 2412.16802 (28), 2503.03043 (15), 2605.07072 (8). The new entries are 2611.37850, 2611.17596, 2610.42139, 2610.42117, 2610.33333, 2610.17249, 2610.17120, 2610.09651 and 2612.34170. From the titles and the parts that I read, none has the statement.
- **OpenAlex:** one query since Aug 2026, 19 works, no new hit.
- **Zenodo:** random allocation + Poisson subsampling; Poisson subsampling + Renyi; differential privacy + sampling words; negative dependence / strongly Rayleigh; all records of Vats (first page).
- **GitHub:** repository search for allocation, Poisson subsampling, negative association, strongly Rayleigh, Lean + differential privacy. The Lean projects mfine15/dp-theory-verified and haowang94/DPlean4 do not list this topic. Two Lean projects on negative association (jbkjr/binary-negative-dependence, SatoriYoukai/generalized-interval-urns) are about other questions, from their descriptions.
- **Extended web search:** each statement in general mathematical words, and each classical topic in Section 3.

## 8. What I could not open or check

- **Latala 1997:** the author's site refused the request (403). Project Euclid was not tried because of its bot check. Read the original before you cite Lemma 5.
- **GitHub repository of Vats:** "not found" (404).
- **eprint.iacr.org, OpenReview, Google Scholar, MathOverflow:** not opened. A paper that exists only there could be missed.
- **Originals not read:** Hoeffding 1963, Shao 2000, Christofides-Vaggelatou 2004, de la Pena 1994, Makarychev-Sviridenko, Bertail-Clemencon. I used abstracts and later citations.
- **IEEE paper 10.1109/ICCCS69761.2026.11613418** (random check-ins and data subsampling, April 2026): not opened.
- **Read only in part:** 2611.37850, 2610.12712, 2610.02414, 2610.17120, 2601.21636, 2606.25042, 2610.11554, 2610.31164. The reading tool cuts long pages, so the ends of these papers were not checked.
- **Long result lists were cut:** some Zenodo, GitHub and arXiv lists were read only in the first part (for example 41 of 93 entries on negative dependence, 17 of 99 Lean repositories).
- **Citation lists are late.** Semantic Scholar shows no paper that cites 2609.01944, but Vats does cite it.
- **Proofs were not checked**, neither ours nor those of the sources.
