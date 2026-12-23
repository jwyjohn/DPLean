# Prior-art check of five late results

Date of check: 2026-12-23. The goal was adversarial: find that each claim is already known.

Words used here:

- **T** steps, Gaussian noise **sigma**. "Allocation" puts one record in exactly k of T steps. "Poisson" uses rate k/T in each step.
- **P** is the output law with the record. **Q** is pure noise.
- **Remove** direction = H(P||Q). **Add** direction = H(Q||P).
- **NOT FOUND** means only: this search did not find it. It does not mean "new".

## 1. Table

| Claim | Verdict | Closest source (theorem number) | Collision risk |
|---|---|---|---|
| 1. Allocation has the strictly larger hockey-stick divergence, add direction, every eps >= 0, every sigma, every k | **PARTLY KNOWN** | Chua et al. 2412.16802 Thm D.1. Che-Xu 2609.01944 Prop 5.1, 5.3, Remark 5.5. **Vats, Zenodo 25511848 (22 Dec 2026), Thm 4.4 and 4.5** | **HIGH** |
| 2. Both Renyi directions of allocation <= REMOVE direction of Poisson, every finite T, k, real alpha >= 2 | **PARTLY KNOWN** | Che-Xu Thm 3.2 (integer orders), Prop 7.1 (asymptotic), open problem O5. Vats Thm 4.3. Latala 1997 Lemma 5 (the moment inequality for symmetric variables) | **HIGH** |
| 3. Exact threshold 3/2 for every T and sigma (conjecture) | **NOT FOUND** for Gaussian noise. **The general inequality is FALSE** | Che-Xu Thm 4.3 (large T) and O5. Vats Section 7 item 2 (counterexample for general pairs) | **HIGH** (the question is printed in two places) |
| 4. Gaussian noisy argmax, one vote: sup over t of a Bernoulli pair, any number of classes | **PARTLY KNOWN** | 2506.12553 Thm 2 (free of the number of classes, but no one-bit gain). Jin-Dai ICML 2025 Thm 1 (the one-bit pair, for sign compression) | **MEDIUM** |
| 5. Private sampling of m dependent samples: one envelope, bound (C-1)/(e^eps+N-1), exact for large eps | **PARTLY KNOWN** | Asoodeh 2612.00407 Prop 4.2, Thm 4.3, App. C.1, Lemma A.4. **Rudd, Zenodo 25167006 (13 Dec 2026), Lemma 2.1, Thm 1.3, Section 2.1** | **HIGH** |

## 2. The most important warning

Two new Zenodo papers of December 2026 overlap four of the five claims. Both are AI-assisted and not peer reviewed. arXiv and Semantic Scholar searches do not show them.

- **Vats** (first version 21 Dec, corrected 22 Dec 2026) overlaps claims 1, 2 and 3.
- **Rudd** (first version 13 Dec 2026) overlaps claim 5.

Three direct results of this:

1. **The sharp asymptotic constant for private sampling (project result "A3") is KNOWN.** Rudd Thm 1.3 has the same constant. It is already in version 0.1.0 of 13 Dec 2026. Do not call A3 new.
2. **Claim 3 must not be stated as a general inequality.** It fails for simple two-point variables.
3. **Claim 2 must say "the REMOVE direction of Poisson".** Add against add goes the other way (Vats Thm 4.4).

Search Zenodo and GitHub again on the day of release.

## 3. Details for each claim

### Claim 1: PARTLY KNOWN

**One statement, not two.** The add direction at eps is the remove direction at -eps, up to an affine term that is the same for both schemes. So "add for all eps >= 0" and "remove for all eps <= 0" are ONE result. Do not count them as two.

What is known:

- **Chua et al. 2412.16802, Thm D.1.** For k = 1, every sigma and T > 1, there is some real eps0 at which allocation is worse. The value eps0 can be negative. The end of Appendix D leaves eps >= 0 open.
- **Che-Xu 2609.01944, Prop 5.1.** All k, all sigma: allocation is larger in the add direction for eps >= T log(1/(1-k/T)).
- **Che-Xu Prop 5.3.** The same at any fixed threshold gamma >= 1, if sigma is small enough. Remark 5.5 says that this answers the question of Chua et al. at small sigma. The rest is numerical scans.
- **Vats Thm 4.4.** k = 1, any pair of laws, every real alpha > 1: the add-direction Renyi divergence of allocation is at least that of Poisson. It is strict for T >= 2. This is an integrated form of our claim. The proof is on paper; only chi-square with T = 2 is in Lean.
- **Vats Thm 4.5.** For finite pairs with full support: allocation is strictly larger at one explicit threshold, and Poisson is strictly larger at another.
- **Vats Table 1.** Numerical values for Gaussian noise, T = 2, sigma from 0.5 to 2: allocation is larger at eps = 0 and in the add direction at eps = 1.

What I did not find: the pointwise statement for **every** eps >= 0, **every** sigma and **every** k.

**Safe wording:** "Chua et al. proved this at some real eps. Che and Xu proved it for eps >= T log(1/(1-k/T)), and for small sigma. Vats proved an integrated (Renyi) form for k = 1. We prove it for every eps >= 0, every sigma and every k. We did not find this pointwise statement in earlier work."

### Claim 2: PARTLY KNOWN

What is known:

- **Che-Xu Thm 3.2.** Integer alpha >= 2, remove direction, exact and at finite parameters. It holds for negatively associated samplers.
- **Che-Xu Prop 7.1.** The add direction of allocation against the remove direction of Poisson: integer alpha, k = 1, asymptotic only.
- **Che-Xu O5.** It asks for finite parameters, k > 1 and real orders. This is our result, written as an open problem.
- **Vats Thm 4.3.** Integer orders, remove direction, in Lean.
- **Feldman-Shenfeld 2502.08202.** They report from numerical analysis that their bound for the remove direction is always the larger one. A footnote says that an early version wrongly used one bound for both directions.
- **2503.03043.** It reports from numerical tests that k-out-of-T sampling has better Renyi parameters than Poisson.

**Classical source that must be cited.** Latala, "Estimation of moments of sums of independent real random variables", Ann. Probab. 25(3), 1997, 1502-1513, Lemma 5. For independent **symmetric** variables and p >= 2 it says E|1+sum X_i|^p <= prod E|1+X_i|^p. This is the core inequality for k = 1. Our variables are log-normal and not symmetric, so the lemma does not give our result directly. I saw the lemma only through search extracts and a later paper (arXiv math/9804068). **Read the original before you cite the exact form.**

**Warning about the direction.** Add against add is the opposite order (Vats Thm 4.4, k = 1).

**Safe wording:** "For every finite T and k and every real alpha >= 2, both directions of the Renyi divergence of allocation are at most the remove direction of Poisson. Che and Xu proved the remove direction for integer orders, and an asymptotic form of the add direction for k = 1. In the add direction alone the order is reversed."

### Claim 3: NOT FOUND for Gaussian noise; the general form is FALSE

What is known:

- **Che-Xu Thm 4.3.** k = 1, large T: allocation is worse below 3/2 and better for fixed alpha in (3/2, 4). O5 asks about real orders >= 3/2 at finite parameters.
- **Vats Section 7, item 2.** At alpha = 1.5 and T = 2 both orders occur for general pairs. The text says that the smallest safe order is not known.

**The general inequality fails.** Take L = l with probability 1/l, and L = 0 otherwise. Take T = 2. The table shows the largest alpha at which allocation is still worse:

| l | 1.001 | 1.05 | 1.2 | 1.5 | 2 | 3 | 5 | 10 |
|---|---|---|---|---|---|---|---|---|
| alpha | 1.720 | 1.712 | 1.691 | 1.653 | 1.601 | 1.525 | 1.431 | 1.321 |

So E(1+sum u_i)^alpha <= prod E(1+u_i)^alpha is false for general mean-zero u_i at alpha = 3/2, and up to about 1.72. For larger T the failure is smaller: up to about 1.62 for T = 3, 1.57 for T = 5 and 1.52 for T = 20. I computed these numbers. The two examples printed by Vats came out the same.

**Meaning for a proof.** The proof must use the log-normal form. A hand expansion suggests the reason: at alpha = 3/2 the next term has the sign of minus the third moment. Log-normal variables have a positive third moment. This expansion was not checked by a second method.

**Numerical check for Gaussian noise.** T = 2, k = 1, sigma = 0.7, 1, 2 and 5. At alpha = 1.5, 1.55 and 1.75 allocation was smaller in all cases. This agrees with the conjecture. At alpha = 1.4 allocation was larger only for sigma = 2 and 5. So 3/2 is not the crossing point for each fixed sigma. It is the smallest order that is safe for all sigma.

I found no general inequality of this kind. Known moment inequalities (von Bahr-Esseen, Cox-Kemperman, Utev, Ruzankin 1401.1007) are related, but they do not give it.

**Safe wording:** "We conjecture that for Gaussian noise 3/2 is the exact uniform threshold at every finite T. Che and Xu proved the large-T form and asked the finite question. The inequality is false for general likelihood ratios (Vats, 2026)."

### Claim 4: PARTLY KNOWN

The two halves are known. I did not find the combination.

**Half one: the cost does not depend on the number of classes.**

- **2506.12553 v2, Thm 2 and App. C.3.** Private argmax has the (eps, delta) cost of a one-dimensional mechanism with sensitivity 1, for any number of counts. The proof fixes the other noises. This is the same key step. It has no one-bit gain.
- **Koskela-Redberg-Wang 2402.06701, Thm 3.2.** Bound m times delta(eps). Thm 3.3 covers composition.
- **Zhu-Wang 2203.16100, Thm 8 and Cor 9.** Renyi bound with an extra log m term.
- **Papernot et al. 1802.08908, Prop 8.** The standard bound for a vote that **moves** between two classes.

**Half two: one released bit costs less.**

- **Jin-Dai, ICML 2025 (PMLR 267), Thm 1 and eq. (12).** The exact pair of Bernoulli laws for the sign of a value plus Gaussian noise. Thm 2 and Remark 2 give the asymptotic pi/2 gain. The end of the paper names majority vote as future work. This raises the risk.
- **Barnes-Han-Ozgur 2018.** The constant 2/pi (from the project's own earlier note).
- **Dong-Durfee-Rogers, ICML 2020.** The same form "sup over t of a Bernoulli pair" for bounded-range mechanisms. This item is from memory; I did not read it again.

Recent papers still use the plain Gaussian bound or another noise: 2612.17707, 2612.30132, 2605.29388, 2511.13502, 2602.05012. Two Zenodo papers on private selection with Gaussian queries (22739274, 22739334, Sept 2026) study accuracy. From their abstracts, they do not overlap.

**Limit to state:** one vote is added or removed. A vote that moves (standard PATE) is not covered.

**Safe wording:** "Fixing the other noises is a standard step (2506.12553, 2402.06701). The one-bit pair is known for sign compression (Jin and Dai, 2025). We combine them for the noisy argmax, for every f-divergence, and show that the bound is sharp when the number of classes grows. We did not find this combination in earlier work."

### Claim 5: PARTLY KNOWN

**Asoodeh 2612.00407 (30 Nov 2026)**

- Prop 4.2: upper bound (C-1)/(e^eps+C-1), with the Shtarkov sum C.
- Thm 4.3: the budget grows as ((k-1)/2) log m + O(1).
- App. B.4 and C.1: privacy is equal to one common vector b with b <= q <= e^eps b. The best total-variation error then has a closed form. For two symbols this gives an **exact finite linear program**.
- Lemma A.4: a packing bound. With L disjoint events it gives an error of about (L-1)/(e^eps+L-1). Our lower bound has the same shape and can look like a soft form of this lemma.
- Remark 4.5: the upper bound is not optimal for m = k = 2 at eps = 0.

**Rudd, Zenodo 25167006 (13 Dec 2026), latest 25442428 (20 Dec 2026)**

- Lemma 2.1: the same common-measure reduction for any finite output space and any eps. It credits Asoodeh.
- Thm 1.3: the budget for error alpha is (d/2) log N + log(V lambda) + o(1), with an explicit constant. **This is the constant of project result A3.**
- Section 2.1: the exact error for three binary outputs, max{7/(4(e^eps+2)), 17/(9(e^eps+3))}. The second term is our formula with C = 26/9 and N = 4. So **one special case of our large-eps formula is already printed.**
- I read all six proof files. The general formula (C-1)/(e^eps+N-1) is not there. The words "max-information" and "channel simulation" are not there.

**Other sources**

- 2612.22436 (14 Dec 2026), page 14: asks if dependence helps, and asks for the exact finite-sample risk. So the question is public.
- Park-Asoodeh-Lee, NeurIPS 2024: the exact answer for m = 1.
- 2212.11666 and 2410.08140: smooth channel max-information as a linear program, with no privacy. I found no paper that links it to private sampling.
- 2510.09485, 2612.11857, 2611.30146, 2612.34285 and 2612.12938: related topics, no overlap seen.

**What seems left:** the general finite formula for all m and k, the proof that it is exact for large eps, the one-sided envelope form, and the link to channel simulation.

**Safe wording:** "Asoodeh (2026) and Rudd (2026) reduce the problem to one common measure. Rudd gives the sharp asymptotic budget and the exact error for three binary outputs. We give the lower bound (C-1)/(e^eps+N-1) for every m and k, prove that it is exact for large eps, and link the problem to smooth channel max-information. We did not find these three points in earlier work."

## 4. Papers that cite the three key papers (newer than September 2026)

| Cited paper | Newer papers found |
|---|---|
| 2609.01944 (still v1) | Semantic Scholar lists none. Found by hand: Vats (Zenodo 25511848), and one manuscript in the GitHub repository mfine15/dp-theory-verified (it only cites) |
| 2602.17284 | 2611.37850, 2610.42139, 2610.33333, 2610.09651 |
| 2502.08202 | 2611.37850, 2610.42139, 2610.33333, 2610.17249, 2610.17120, 2610.09651 |
| Related, found by search | 2610.42117, 2611.17596, 2610.12712, 2611.37840 (not read), 2610.25636 |

**Overlap with claims 1 to 3: only Vats is direct.** Near, but with no exact order between the two schemes:

- **2610.33333 v3**, Thm 5.2 and Cor 5.3: allocation behaves as a Gaussian with variance V/t, against V/(t-1) for Poisson, up to error terms.
- **2610.09651**, Thm 4.1: the exact total variation of allocation. No comparison with Poisson.
- **2610.42117**: a fast accountant. It reports from numerical tests that allocation is slightly better in nearly all regimes.
- **2605.06259** (App. I) and **2605.07072**: asymptotic only.

## 5. What I searched

- **arXiv API:** random allocation, balls-and-bins, Poisson subsampling, privacy amplification, noisy max, majority vote, private sampling, channel simulation.
- **Semantic Scholar and OpenAlex:** citation lists.
- **Zenodo API:** the same topics, plus negative association, hockey-stick, private selection, product laws.
- **GitHub:** repository search and Lean projects on differential privacy.
- **Web search:** each claim in general mathematical words, and the moment inequality of claim 3.
- **Full text read in part:** the papers named above with theorem numbers, unless a line says otherwise.

## 6. What I could not check

- **eprint.iacr.org and OpenReview** were not opened (bot checks). A paper that exists only there could be missed.
- **Project Euclid** has a bot check and the author's site refused the request. So Latala's paper was not read in the original.
- **Google Scholar** was not used directly.
- **Citation lists are late.** Semantic Scholar did not list Vats. The list for 2610.42117 could not be obtained.
- **Not read:** 2611.37840; the Lean project haowang94/DPlean4; Zenodo items 25511847, 24961121, 25009690, 24942148, 24215419, 25102316, 25130980, 23244258 and 24484163. From titles, most are about shuffling or moment problems.
- **Proofs in Vats and Rudd were not verified.** I read the statements and parts of the proofs. The Vats repository on GitHub returned "not found".
- The arXiv queries for the noisy argmax gave few results. Coverage for claim 4 is weaker than for claims 1 to 3.
