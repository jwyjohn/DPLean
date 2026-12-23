# Prior-art check: allocation against Poisson for arbitrary noise, orders between 1 and 2

Date of the check: 2026-12-23. The goal was adversarial: find that the statement is already known.
This note continues `prior_art_general_k.md`. It does not repeat the searches of that note.

**Statement.** xi_1, ..., xi_T are i.i.d., nonnegative, mean 1, any law. q = k/T and v = k(T-k)/T.
X = e_k(xi)/C(T,k) (allocation). Y = prod(1 - q + q xi_i) (Poisson).
Claim: E X^p <= E Y^p for every real p with 1 < p <= 2 and p(p-1) v >= 2.

Words used here:

- **KNOWN**: a source states it or proves it. **PARTLY KNOWN**: a source has a special case.
- **FOLLOWS EASILY**: no source states it, but a short step gives it.
- **NOT FOUND**: I searched and found no source. This does not mean "new".
- [tool] = read through a web reading tool that summarizes, and that cuts long pages. [abstract] = abstract or search extract only. [notes] = from an earlier note in this folder. [mine] = my own derivation or computation.

## 1. Result

| Part of the statement | Verdict | Closest source |
|---|---|---|
| The full claim: every noise law, finite T, exact constant 1, explicit condition on p and v | **NOT FOUND** | none |
| p = 2 | **KNOWN** | Second-moment identity; Che-Xu Thm 3.2; Addario-Berry et al. 2010 [notes] |
| k = 1 or k = T-1 | **EMPTY** | Here v < 1, so no p <= 2 satisfies the condition |
| One fixed noise law, fixed p > 1, k/T fixed, T large | **FOLLOWS EASILY** (Section 3) | Chernoff bound on a polynomial coefficient; constant-composition codes |
| The same inequality with a loss factor (8v)^(p/2), all p > 1 | **FOLLOWS EASILY** (Section 3) | Same one-line bound |
| "The order cannot go below 1, and 1 itself fails" | **KNOWN** | Chua et al. 2412.16802, Lemma D.2 [notes] |

**Overall verdict: NOT FOUND. Collision risk: medium to high** (Section 6).

**The main warning.** The sentence "the sufficient order goes to 1 when v grows, for every noise law" has an easy version. For one fixed noise law and large T, a referee can prove it in a few lines. The part that I could not derive easily is the **uniform** version: one condition for all noise laws, at finite T, with constant 1. Put the weight on that.

## 2. What to state or correct in our text

1. **The claim covers only 2 <= k <= T-2.** p(p-1) <= 2, so the condition needs v >= 1. This excludes k = 1 and k = T-1. A reader can think that k = 1 (one epoch, balls-and-bins) is covered. It is not.
2. **The order does not go to 1 for fixed k.** v < k, so the smallest order is larger than (1 + sqrt(1 + 8/k))/2. The limits for large T are:

   | k | 2 | 3 | 5 | 10 | 100 |
   |---|---|---|---|---|---|
   | smallest order covered | 1.618 | 1.457 | 1.306 | 1.171 | 1.020 |

3. **The condition is sufficient, not sharp.** For large v it gives p - 1 of about 2/v. The small-signal lower bound is (T-k)/(2k(T-1)). See Section 5.
4. **Remove direction only.** In the add direction the order is reversed (Vats Thm 4.4, k = 1 [notes]).
5. **The same law in every step, and a fixed (non-adaptive) pair.** Different laws in different steps are not covered by the statement as written.
6. **It answers only one part of O4.** O4 asks for more than a moment inequality (Section 4.1).

## 3. The easy versions [mine]

**Loss version.** Let b = P(Bin(T,q) = k). All terms of Y are nonnegative, so Y >= b X at every point. A standard bound gives b >= 1/sqrt(8v). Therefore E X^p <= (8v)^(p/2) E Y^p for every p > 0. The loss grows with v, so this does not give the claim.

**Large-T version.** Let r = k/T be fixed and let xi be a fixed law, not constant, with E xi^p finite.

- For every s > 0, e_k(xi) <= s^(-k) prod(1 + s xi_i).
- Let f(s) = -r log s + (1/p) log E(1 + s xi)^p, and s0 = r/(1-r). The choice s = s0 gives Y.
- So E X^p <= b^(-p) exp(-pT (f(s0) - f(s))) E Y^p for every s > 0.
- The derivative of f in log s, at s0, is E_w[s0 xi/(1 + s0 xi)] - r, where w is the law with weight (1 + s0 xi)^p. At p = 1 this is 0. For p > 1 it is strictly positive, because the extra weight and the function both increase in xi.
- So a slightly smaller s gives a gain exp(-cT) with c > 0. This beats the polynomial factor b^(-p). **Hence E X^p < E Y^p for all large T, for every fixed p > 1.**

I checked the bound numerically for two noise laws, two orders and T up to 3000. It held each time.

**Why this does not give the claim.** The constant c depends on the noise law. It goes to 0 for weak noise signals, but the factor b^(-p) does not go to 1. Example: xi in {0.5, 1.5}, p = 1.5, k = T/2. At T = 3000 the bound is still useless (it allows a factor e^4.3), but the true ratio is e^(-2.1). So a uniform statement needs another argument.

**Known name of this step.** In information theory it is the comparison of constant-composition and i.i.d. random codes: a type class has polynomial probability. In statistical physics it is the change of fugacity between the canonical and the grand canonical ensemble. I found no source that writes it for this exact pair and for a third reference law.

**Other easy routes that fail** [mine]:

- Supermodular order: x^p gives a supermodular function of the selection only for p >= 2.
- Convexity: Y is a binomial mixture of X_0, ..., X_T. Jensen gives E Y^p <= mixture of E X_j^p. This is the wrong direction.
- Interpolation between p = 1 and p = 2: at p = 1 both moments are equal to 1, and just above 1 the order is reversed.
- Maclaurin: X <= (mean of xi)^k at every point. The right side then has moments of order kp, which are too large.

## 4. Sources

### 4.1 Differential privacy

**Che and Xu, arXiv 2609.01944** (still v1, 1 Sep 2026) [tool] https://arxiv.org/html/2609.01944v1

- **O4** ("beyond Gaussian noise"): Theorem 3.2 and the accountant are specific to Gaussian noise. They suggest an f-DP formulation of "allocation as conditioned Poisson" for Poisson, shuffle and allocation. No other noise law is worked out.
- **O5**: all real orders >= 3/2, and general negatively associated schemes.
- Section 4 is for k = 1 only. I found no statement that the crossing order changes with k or goes to 1.

**Feldman and Shenfeld, arXiv 2502.08202 v4** (14 Jan 2026) [tool] https://arxiv.org/html/2502.08202v4

- **Thm 4.6 is the closest result for a general mechanism.** k = 1, any randomizer: the hockey-stick divergence of allocation is at most a factor (about 1.6 at rate 1/t) times that of Poisson, at a changed epsilon. It has a loss and it is not a Renyi statement. It uses the same idea as the loss version in Section 3.
- **Thm 4.1**: any (eps0, delta0)-DP randomizer, k = 1, with a slightly larger Poisson rate. General k comes from composition (Lemma 3.2).
- **Thm 4.8**: exact Renyi formula for general randomizers, integer orders >= 2 only.
- They say that at very low privacy the best order is usually in [1, 2], and that their method cannot compute it exactly. **This is a good motivation to cite.**

**Feldman and Shenfeld, arXiv 2602.17284 v2** (6 Jul 2026) [tool] https://arxiv.org/html/2602.17284v2

- **Laplace noise, numerical:** allocation is better than Poisson at low privacy and slightly worse at high privacy.
- They leave the full relation between the two schemes, for other mechanisms, to future work. **So the question for general noise is printed in a second place.**
- They note that neither scheme is better at every epsilon in general. Our claim does not contradict this, because it is about moments of order p, not about each epsilon.

**Vats, Zenodo 25511848** (v1.1.0, 22 Dec 2026, marked as the latest version) [tool] https://zenodo.org/records/25511848

- k = 1, general finite pairs, integer orders in the remove direction. Our claim is empty at k = 1, so the only overlap is the question itself.
- The page has no claim for k > 1 and none for remove-direction orders between 1 and 2. The counterexample at order 3/2 (k = 1, T = 2) is in Section 7 [notes].

**Feldman and Shenfeld, arXiv 2610.33333 v3** (25 Nov 2026), Thm 5.2 [tool]: a Gaussian approximation of the allocation loss for pairs with a bounded likelihood ratio. It has error terms. No moment order.

### 4.2 Permutation mixtures: must be cited

**Han and Niles-Weed, arXiv 2408.09341 v3**, Thm 1.2 [tool] https://arxiv.org/html/2408.09341v3

- They compare a permutation mixture with its i.i.d. counterpart, for a **general family of laws**. The bounds do not depend on the dimension.
- Allocation is exactly a permutation mixture: k coordinates have the law P and T-k have the law Q. Its i.i.d. counterpart is exactly the Poisson law with rate k/T.
- So they already show, for general noise with finite chi-square capacity, that **the two output laws are close to each other in chi-square**.
- They do not compare both laws with a third law (pure noise). They give no one-sided inequality and no Renyi order in (1, 2). A step through their bound gives our inequality only with a loss.

**Liang and Han, arXiv 2509.12584**, Thm 1.3, 1.5, 1.7 [tool]: sharper bounds for the same pair, and the exact identity 1 + chi2 = (n^n/n!) Perm(A). Same limits as above.

**Han and Niles-Weed, arXiv 2607.23836** (26 Jul 2026) [abstract]: inequalities for elementary symmetric polynomials of centered vectors, with an application to permutation mixtures. The abstract shows no L^p comparison.

Older notes cite 2408.09341 for shuffling only. **A referee from statistics will point to it for this statement too.**

### 4.3 Classical probability

| Source | What it gives | Why it does not cover the claim |
|---|---|---|
| Karlin 1974; van Zwet 1983; Krafft-Schaefer 1984 [abstract] | Order of E phi(X_1, ..., X_k) for symmetric sampling plans | Compares with and without replacement. The power p is outside the average over the subset in our case |
| Halasz-Szekely, Mori-Szekely, van Es-Helmers 1988, Major 1999 [abstract] | Limit laws of e_k when k grows with T | Limit in distribution only. No moment comparison, not uniform in the law |
| Rempala-Wesolowski 1999-2005; Antunovic 1111.3454 [abstract] | Limits and variance of random permanents | Order 2 or limits |
| Gine-Latala-Zinn math/0003228, Prop 2.1; de la Pena-Montgomery-Smith math/9309211 [abstract] | Moment bounds for U-statistics with nonnegative kernels | Constants that depend on k and p. The product Y does not appear |
| Damek-Latala-Nayar-Tkocz 1404.0344 [abstract] | Two-sided L^p bounds for sums of products, every p > 0 | Nested products, with constants |
| Lamkin-Tkocz 2001.06439 [abstract] | Moments of averages of i.i.d. variables | Sums only |
| Tao 2310.05328; Gopalan-Yehudayoff 1402.3543 [abstract] | Maclaurin-type inequalities | Pointwise, no moments of Y |
| Saks-Srinivasan-Valieva 2608.04125 v3 [abstract] | Concentration from products over a random index set | Tail bounds |
| Yu 1010.2043 and related work [abstract] | Relative log-concavity and entropy order | Counts only, no Renyi order of mixtures |

### 4.4 Other fields

- **Constant-composition codes.** The search extracts give exponents and prefactors, and Renyi resolvability for orders in (0, 2] (Yu-Tan 1707.00810 and 2402.07660). I found no finite-length inequality with constant 1 for this pair. Results are for exponents, and the winner can depend on the channel (1601.04276).
- **Statistical physics.** The canonical partition function is an elementary symmetric polynomial (cond-mat/0104293). Equivalence of ensembles is studied in the limit (1403.6608, 1602.06182). No moment inequality for random weights.
- **Disordered pinning.** 2507.10707 fixes the contact number, but studies large deviations. The fractional-moment method (0712.2515) uses orders below 1.
- **Planted models and group testing.** I found no comparison of "exactly k" and i.i.d. planting for an order below 2.
- **E-values.** 2603.10329 compares the symmetric-polynomial e-value with the product, but not in moments [notes].

## 5. Numerical check [mine]

These numbers are not a proof. Two-point laws on a grid, and random three-point laws.

- **No violation of the claim**, up to rounding. Two-point laws: every (T,k) with T = 4, 5, 6, 8, 10, and selected k for T = 14, 20, 30, 60 (at T = 60 only k = 2, 3, 5). Three-point laws: about 1500 random draws, T <= 10.
- The table gives the largest order at which allocation is still worse, over the two-point grid (step 0.005 in p).

| T | k | small-signal order | largest failing order | claim starts at |
|---|---|---|---|---|
| 2 | 1 | 1.500 | 1.700 | empty |
| 3 | 2 | 1.125 | 1.375 | empty |
| 4 | 2 | 1.167 | 1.310 | 2.000 |
| 6 | 3 | 1.100 | 1.190 | 1.758 |
| 10 | 2 | 1.222 | 1.260 | 1.725 |
| 10 | 5 | 1.056 | 1.105 | 1.525 |
| 10 | 8 | 1.014 | 1.090 | 1.725 |
| 20 | 10 | 1.026 | 1.050 | 1.306 |
| 30 | 2 | 1.241 | 1.250 | 1.650 |
| 30 | 10 | 1.034 | 1.050 | 1.242 |

What this suggests:

- The condition is safe but far from the true threshold.
- In every row the largest failing order is above the small-signal order. The worst laws have an atom at 0.
- So the exact threshold for general noise is larger than the small-signal value at small T. **Do not call the condition "sharp" or "optimal".**

## 6. Collision risk

**Medium to high.**

- For a high risk: the question is printed in O4 and in the future work of 2602.17284. Vats already works with general pairs and published two versions in two days. Feldman-Shenfeld and Han-Niles-Weed have the tools.
- For a lower risk: nobody that I found asks how the order depends on k, and nobody states a condition of the form p(p-1) v >= 2.
- Look again at 2609.01944, 2602.17284, 2408.09341 and its follow-up papers, Zenodo and GitHub on the day of release.

## 7. Safe wording

> For Gaussian noise and integer orders, Che and Xu [2609.01944, Thm 3.2] proved that allocation has at most the remove-direction Renyi divergence of Poisson sampling. They ask about other noise laws (open problem O4). For general mechanisms, Feldman and Shenfeld [2502.08202, Thm 4.6] give a hockey-stick bound with a constant loss for k = 1, and Han and Niles-Weed [2408.09341, Thm 1.2] show that the two output laws are close in chi-square. We prove a comparison without loss for every noise law that is the same in each step: it holds for every real order p in (1, 2] with p(p-1) k(T-k)/T >= 2. The condition does not depend on the noise. It needs k(T-k)/T >= 1, so it says nothing for k = 1. For one fixed noise law and large T, a saddle-point argument already gives the inequality for each p > 1; the new part is that the condition is explicit and uniform. We did not find this statement in earlier work.

Do not write:

- "we solve O4";
- "for every k", or "allocation is always better than Poisson for any noise";
- "the order goes to 1 when T grows" (k must grow too);
- "sharp", "optimal" or "the exact threshold";
- "the first comparison for general noise" (2502.08202 Thm 4.6 and Vats are earlier).

## 8. What I searched

**Web search (generic words only):** L^p moments of normalized elementary symmetric polynomials; U-statistics with product kernels, fixed-size against Bernoulli sampling; canonical against grand canonical partition function with disorder; random permanents and symmetric statistics; planted models with exactly k coordinates; constant-composition against i.i.d. codebooks (three queries); Newton and Maclaurin inequalities in expectation; symmetric sampling plans (two queries); elementary symmetric polynomials of increasing order; merging e-values; pinning with a fixed number of contacts; decoupling for nonnegative kernels; permutation mixtures (three queries); fixed Hamming weight against binomial mixture; group testing designs; a MathOverflow-style query; ultra log-concavity; equivalence of ensembles in Renyi divergence; k-subset against Bernoulli selection (extended search); allocation with Laplace or general noise (three queries, one extended); Lean formalization.

**arXiv API:** "random allocation" + privacy (13 entries); "elementary symmetric" + random (24 entries); Poisson subsampling / Poisson sampling / privacy amplification since 15 Nov 2026 (18 entries seen, list cut). No new version of 2609.01944 or 2502.08202. No December 2026 paper on this comparison in these lists.

**Zenodo API:** allocation + Poisson subsampling; Poisson subsampling + Renyi; "elementary symmetric" (13 entries); the creator name Vats (15 entries seen, list cut).

**GitHub API:** three repository queries (random allocation + privacy; Lean + Poisson subsampling; Lean + differential privacy + Renyi). All gave zero results. The queries were narrow, so this is weak evidence.

## 9. What I could not open or check

- **Not opened because of bot checks:** eprint.iacr.org, OpenReview, Project Euclid. This includes the originals of Karlin 1974, Krafft-Schaefer 1984 and Major 1999.
- **PDF only, not opened** (rule: no downloads): van Zwet's report and the van Es-Helmers report at ir.cwi.nl, the Rempala-Wesolowski papers.
- **arXiv API query for "permutation mixtures"**: refused twice (error 429). So follow-up papers of 2408.09341 are covered by web search only. This is the main gap.
- **Long pages were cut** at about 100,000 characters: 2408.09341, 2509.12584, 2502.08202, 2602.17284 and 2610.33333. Their appendices were not read. The full text of 2607.23836 was not read.
- **Books not checked:** de la Pena-Gine 1999, Marshall-Olkin, Borovskikh-Korolyuk. A moment comparison can be there as an exercise.
- **Google Scholar and MathOverflow** were not opened directly.
- **Proofs were not checked**, neither ours nor those of the sources. Section 3 is my own sketch; check it before you use it.
