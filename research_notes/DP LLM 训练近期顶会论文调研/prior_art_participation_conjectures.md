# Prior-art check: participation conjectures for the matrix mechanism (M1, M2, M3)

Checked 2026-12-23. Notation: workload A, strategy C, M = CᵀC, participation schema Π, model dimension m, n steps, separation b, at most k participations. All losses are sens² · ‖A C⁻¹‖_F² for the prefix-sum workload, if no other workload is named. "RMSE gain" is the square root of a loss ratio, minus 1.

## 0. Summary

| Claim | Verdict | Confidence |
|---|---|---|
| **M1**: monograph Conjecture 4.7 is false | **Not found in print. Numerically confirmed**, also under the most charitable reading | 90% that no refutation is in print (one version was not readable, Section 5); 99% that it is false |
| **M2, k = n/b**: optimal strategy is not b-banded | **Not found in print. Numerically confirmed**, but the gain is very small (0.002% to 0.21% RMSE) | 90% not in print; 99% true |
| **M2, k much smaller than n/b** | **Not new in substance.** Trivial for k = 1. For k = 2, 3 a dense mechanism already beats banded ones in published figures | 90% |
| **M3**: orthogonality inside disjoint patterns loses nothing | General theorem **not found**. But **two important special cases are in print**: one is proved (with the same proof idea), one is conjectured | 85% that the general form is new; 95% that it is correct after the wording fixes in Section 3.4 |

Four points to act on:

1. **Closest prior art for M3: arXiv 2601.22334 v3 (26 Sep 2026), Theorem 4.** It proves the case Π = {[n]} for prefix sums, over all factorizations. Its proof also uses a correlation matrix as the dual certificate. It must be cited, and the idea must be credited.
2. **M3 answers a conjecture from 2023** (arXiv 2306.08153, App. C and footnote 8). This makes M3 stronger as a story. The M2 conjecture is also stated there first.
3. **M3 looks as if it contradicts a published table** (arXiv 2211.06530, Table 6). It does not: that table uses scalar contributions (m = 1). M3 is false for m = 1 and k ≥ 3. Explain this in the text.
4. **Do not lead with n=5, b=2, k=3 for M1, or with k much smaller than n/b for M2.** Both can be called a straw man. Better examples are in Sections 1 and 2.

## 1. M1: monograph Conjecture 4.7 and Question 5.6

### 1.1 What the source says
Source: arXiv 2506.08201 v1, Section 4.2.2 (pp. 156-159) and Section 5.6 (pp. 189-190). arXiv has only v1.

- The quantifiers are explicit: every schema Π and every workload A.
- Problem 4.6 has two constraints: the sum of M[t,t] over each pattern is 1, and M[t,τ] = 0 inside each pattern. The conjecture changes only the first one. Thus M1 compares two problems that both keep the zero entries. Our numbers do this correctly.
- The authors say that they have no proof, and that numerical evidence supports the statement.
- Question 5.6 also asks for conditions on Π and A under which the statement holds. So a positive result for a class of Π is part of the question.
- The authors know that patterns have unequal sizes for min-separation (text before Proposition 4.9). They also say that an exact projection may not be possible there, and they use diag(M) = 1 instead (Problem 4.8). They do **not** say that the equality constraints can be infeasible.

### 1.2 Possible readings, from literal to charitable

| Reading | Result |
|---|---|
| R0. Literal: Definition 3.14 takes **all** patterns with at most k elements, singletons included | The equality problem is infeasible for every k ≥ 2 and n > b (M[t,t] = 1 for each t, and also M[t,t] + M[τ,τ] = 1). The conjecture has no content. Mention it in one sentence only |
| R1. Only maximal patterns | False. n=5, b=2, k=2: 21.672810 (equality) against 21.543336 (inequality) |
| R2. Equality only for patterns of size exactly k, inequality for the others | Same example. All maximal patterns have size 2 there, so R1 and R2 agree |
| R3. R2, and also k = n/b | False, but the gap is tiny. n=8, b=4, k=2: 37.084800 against 37.084219. n=10, b=5, k=2: 50.007543 against 50.003270 |
| R4. Disjoint patterns (cyclic participation) | **True**, with a one-line proof: if a pattern has slack, increase a diagonal entry. The loss goes down and no other constraint changes |

- The example n=5, b=2, k=3 (M[2,2] = 0 is forced) is correct for R1. Under R2 the problem is feasible and there is no gap (27.68375 for both). So it is a remark, not the main example.
- For general Π, a smaller example is Π = {{0,2},{2,3},{1,3}} with n = 4: 15.29526 against 15.02069. All patterns have size 2 and the equality problem is feasible. This may be the easiest one for Lean.
- At n=5, b=2, k=2 the equality constraints force M[t,t] = 1/2 for all t. So the equality optimum is the column-normalized BandMF optimum (Problem 4.8).

### 1.3 Certificates
I checked each pair with two bounds: an exactly feasible primal point (upper bound) and a dual point (lower bound), in floating point.

| (n,b,k) | lower bound, equality | upper bound, inequality |
|---|---|---|
| (5,2,2) | 21.672810 | 21.543336 |
| (8,4,2) | 37.084800 | 37.084219 |
| (10,5,2) | 50.007543 | 50.003270 |

### 1.4 Fair wording
"Conjecture 4.7 of [monograph] fails for min-separation participation, already for n = 5, b = 2, k = 2, where all maximal patterns have the same size. It holds for cyclic participation, which is the case in which the monograph uses it." Do not say that the equality constraints are wrong in practice: the effect is 0.3% RMSE in the first example and much less for k = n/b.

## 2. M2: "optimal multi-epoch strategies are b-banded"

### 2.1 What the source says
Source: arXiv 2505.12128 v1, v2, v3 (ICLR 2026), Section 4, one sentence after the BandMF settings. The wording is the same in all three versions. It says "always", and it has no formal statement, no proof, and no condition on k.

- Schema in that paper: b-min-separation with **at most k** participations, k a free parameter (Section 2.1). The theorems use k = ⌈n/b⌉ (Theorem 3 and the BISR theorem).
- The experiments use k = 4, 8, 16. I did not find the value of b in the captions.
- The conjecture has a practical motive: the authors saw no benefit from more than b bands.
- **Fair reading:** exact optimality for k = ⌈n/b⌉. A reader who says "optimal up to a small constant" is not refuted by us. The gain is below 0.22% in all our tests with k = n/b.

### 2.2 The conjecture is older
arXiv 2306.08153 v2 (NeurIPS 2023), App. C, second bullet (p. 17), already conjectures that the optimal prefix-sum matrices are banded. The text prints "k-banded". From the numbers in that bullet, I read it as b-banded and as a statement about b-min-separation. The setting is n = 2052, b = 342, k = 6, so k = n/b. Cite both papers.

### 2.3 Numbers for k = n/b
"Banded" is the best b-banded C with no condition on column norms. "Not banded" uses the bound max over π of Σ|M|. It is exact here, because the optimal M has no negative entries.

| (n,b,k) | banded | not banded | RMSE gain |
|---|---|---|---|
| (4,2,2) | 14.630358 | 14.629884 | 0.0016% |
| (6,3,2) | 25.205536 | 25.201243 | 0.0085% |
| (12,6,2) | 63.79572 | 63.77894 | 0.0132% |
| (6,2,3) | 41.980032 | 41.942412 | 0.0448% |
| (8,2,4) | 90.42822 | 90.26064 | 0.0928% |
| (15,5,3) | 138.94912 | 138.68438 | 0.0954% |
| (12,3,4) | 151.78848 | 151.35894 | 0.1418% |
| (16,4,4) | 219.4899 | 218.7257 | 0.1745% |
| (15,3,5) | 275.6596 | 274.4973 | 0.2115% |
| (14,2,7) | 418.8778 | 417.0964 | 0.2133% |

The gain increases with k. For (4,2,2), (6,3,2) and (6,2,3) a dual lower bound for the banded value confirms the gap. For the main example use (6,2,3) or (8,2,4), not (4,2,2).

### 2.4 The case k much smaller than n/b is already visible in print
- **k = 1:** the schema is single participation for every b, and the optimal strategy is dense (Denisov et al., arXiv 2202.08312). So the literal conjecture fails without any new work.
- **b = 1, k = 2:** b-banded means diagonal. The loss of the best diagonal C is n(n+1). A dense strategy has at most 4 times the single-participation loss. Values for n = 24: 600 against at most 276.5.
- **arXiv 2408.08868 (McMahan, Xu, Zhang), Section 4, Figures 2 and 3:** for k = 3, n = 2000, the text says that BLT mechanisms (dense) do better than BandMF when b is much smaller than n/k. In Figure 3 at b = 50, BandMF with 50 bands is about 20% worse than the BLTs (read from the plot by eye). Limit: their BandMF has equal column norms, so this is not a proof for all b-banded C.
- The same text says that such settings should be avoided in practice. The authors of 2505.12128 can thus say that they did not mean them.
- Our example (5,2,2) (21.543336 against 21.283654, 0.61% RMSE) is in this class, because n/b = 2.5 > k.

### 2.5 The conjecture is true in one case
For b = 1, k = n and prefix sums, Theorem 4 of arXiv 2601.22334 v3 proves that the diagonal (1-banded) strategy is optimal. Our refutation needs b ≥ 2.

### 2.6 A paper that depends on the conjecture
arXiv 2601.22320 (Table 2 text) uses numerically optimized BandMF with p = b as a lower bound for other factorizations. That is exact only if the M2 conjecture holds for its workload.

### 2.7 Fair wording
"The conjecture is not exactly true: for k = n/b and b ≥ 2, a strategy with small positive correlations inside the patterns is strictly better. In our tests (n ≤ 16) the gain is below 0.22% RMSE, so b-banded strategies stay near-optimal in this regime."

## 3. M3: disjoint patterns

### 3.1 Sources that come close, strongest first

1. **arXiv 2601.22334 v3, "DP-λCGD" (Kalinin, McKenna, Pagh, Lampert), Theorem 4 and its proof (pp. 7, 20-21).** Statement: b = 1, k = n, prefix sums; the best factorization over **all** factorizations is diagonal, with entries (n−j+1)^{1/4}; it is unique up to scale for lower-triangular C. Proof: normalized columns of A give a correlation matrix, and a random sign vector with this second moment gives the lower bound. This is the M3 argument for one pattern. It is stronger in one respect: it holds also for m = 1. v1 and v2 have only weaker statements. v1 and v2 also say that monograph Proposition 4.9 covers only the banded class, so the authors know that this restriction needs a proof. The paper says that AI tools helped to draft this proof. It is an ICLR 2027 submission.
2. **arXiv 2306.08153 v2, App. C, second bullet, and footnote 8.** Conjecture: for prefix sums, the matrices optimized for (k,b)-participation are optimal. The footnote says that this is not trivial, because a non-negativity or orthogonality constraint is imposed. **M3 proves the orthogonality version, for every invertible workload and vector contributions.**
3. **arXiv 2211.06530 v2 (ICML 2023), Section 3 "Additional constraints on X", Figure 2, App. I.3, Table 6.** The zeros in X are visible in Figure 2. The statement X ≥ 0 for the prefix-sum optimum is called an open problem. M3 does not prove X ≥ 0 outside the patterns.
4. **Monograph: Proposition 3.11** (one pattern, max loss, m = 1: C = I is optimal), **Proposition 4.9** (one pattern, inside the restricted class), and the text after Corollary 4.5, which gives numerical convenience as the reason for the zero constraints.
5. **Code: `google-parfait/jax_privacy`** (older name `google-deepmind/jax_privacy`), `matrix_factorization/dense.py`, `get_orthogonal_mask` and `optimize`. For fixed-epoch order the solver imposes zeros inside the patterns and keeps the sum of the diagonal constant (equality). The docstring says that it finds optimal strategies, with no proof and no caveat. For min-separation it uses `bands=min_sep` and `equal_norm=True`, thus not Problem 4.6. No comment about infeasible equality constraints.

### 3.2 Table 6 of arXiv 2211.06530 is not a counterexample
The table reports, for momentum 0.95 with n = 6, k = 3, b = 2, a small loss from the extra constraints. The first row uses **scalar** sensitivity. I reproduced the table and added the exact vector sensitivity (all 3 × 3 correlation matrices):

| Workload | zeros + sum = 1 | exact, vector (m ≥ 2 is enough for k = 3) | exact, scalar (m = 1) |
|---|---|---|---|
| prefix sum | 6.460885 | 6.460885 | 6.460885 |
| momentum 0.95 | 16.131315 | 16.131315 | 16.114420 |
| momentum 0.9 | 15.041243 | 15.041243 | 15.025668 |
| random lower-triangular 1 | 5.858114 | 5.858114 | 5.777946 |
| random lower-triangular 2 | 7.047076 | 7.047076 | 7.031572 |

(Values are square roots of the loss, as in the table.) So the published loss disappears for vector contributions, and M3 is false for m = 1. This is a good selling point: M3 explains the table.

### 3.3 Optimal design literature
I found no statement of M3 there, but I made only three web searches (confidence 70%). The framework is standard: M3 is an A-optimal design problem, and its dual certificate is a Kiefer-type equivalence theorem. The fact about correlation matrices is also standard: extreme k × k correlation matrices of rank r exist if and only if r(r+1)/2 ≤ k (Li and Tam 1994; Grone, Pierce, Watkins 1990; I saw both only as cited in arXiv 1605.00988 and 1604.07199). Present M3 as a short convex-duality theorem, not as a new method.

### 3.4 Corrections to our wording of M3
- **"Every workload A" is too strong.** If A has a zero column, the minimum is not attained. Say "every invertible A", or use infima.
- **Patterns must cover all steps.** A step that is in no pattern has no constraint, and its M[t,t] goes to infinity.
- **m ≥ k can be weakened** to (m+1)(m+2)/2 > k, by the rank fact above. For k = 2, m = 1 is enough. For k = 3, m = 2 is enough.
- **Possible extension:** for prefix sums the statement also held for m = 1 in our test (n = 6). A proof needs blocks that are second moments of sign vectors, as in Theorem 4 of 2601.22334. This would be the natural generalization, and those authors could do it.

### 3.5 Fair wording
"For disjoint patterns and vector contributions, the orthogonality constraints used in [2211.06530, 2306.08153, monograph, jax_privacy] are without loss of optimality. The case of a single pattern and prefix sums is Theorem 4 of [2601.22334 v3]; the prefix-sum case of cyclic participation was conjectured in [2306.08153, App. C]. We prove it for every invertible workload."

## 4. Collision risk
- **High for M3.** Kalinin, McKenna, Pagh and Lampert have the proof idea and an open submission.
- **Medium for M1 and M2.** Small semidefinite programs find the counterexamples in seconds. Authors of the conjectures are active in this area.
- No paper from Sep-Dec 2026 that I found treats these questions.

## 5. What I read, and what I could not read

**Read in the relevant sections:** 2506.08201 v1 (3.3, 4.2, 5.6, notes of Ch. 3); 2505.12128 v3 (2, 3, 4, parts of the appendix), with the conjecture sentence checked in v1 and v2; 2306.08153 v2 (3, 4, App. B, C); 2211.06530 v2 (2, 3, App. I.2, I.3); 2601.22334 v3 (full-batch part and proofs), with v1 and v2 searched; 2405.15913 v4 (1-3); 2408.08868 (Section 4, Figures 2-4); 2405.13763 (Definition 2 and discussion).

**Searched by keyword only:** 2202.08312, 2404.16706, 2410.06266, 2503.03622, 2509.14334, 2510.05416, 2510.07304, 2510.17480, 2511.17994, 2601.21636, 2601.22320, 2602.09338, 2602.17861, 2603.19465 v2, 2605.18379 v2, 2607.08963, 2610.12712 v2, 2611.11457, 2612.24363, 2612.25604, 2301.13850.

**Citation lists:** OpenAlex, for 2506.08201, 2505.12128, 2306.08153 (newest 60), 2211.06530 (newest 60), 2405.15913, 2408.08868. Also OpenAlex author searches from May 2026.

**Code:** `dense.py` and `sensitivity.py` read; `banded.py`, the README and the tests partly; titles of the newest 100 issues and pull requests only.

**Not readable:**
- **The published monograph** (Foundations and Trends in Privacy and Security 9(2-3), 141-325, 10 Dec 2026, DOI 10.1108/FTSEC-08-2025-0052). It is behind a paywall. It is newer than arXiv v1, so **Conjecture 4.7 may be changed or removed there. Check this before any public claim.**
- The full OpenReview page of 2505.12128 (forum EEr6cADbZx). The site asked for a bot check, and I stopped. I saw three reviews and four author replies through its search: none mentions the conjecture.
- The arXiv API and Semantic Scholar refused requests (rate limit). A paper that is only on arXiv and not yet in OpenAlex can be missing.

## 6. Must-cite list
1. Pillutla et al., arXiv 2506.08201, and the published version: Conjecture 4.7, Question 5.6, Propositions 3.11 and 4.9.
2. Kalinin, McKenna, Upadhyay, Lampert, arXiv 2505.12128 (ICLR 2026): the M2 conjecture.
3. Choquette-Choo, Ganesh, McKenna, McMahan, Rush, Thakurta, Xu, arXiv 2306.08153 (NeurIPS 2023): App. C conjectures, Proposition 4.1, Proposition E.1.
4. Choquette-Choo, McMahan, Rush, Thakurta, arXiv 2211.06530 (ICML 2023): the optimization problem, App. I.3.
5. Kalinin, McKenna, Pagh, Lampert, arXiv 2601.22334 **v3**: Theorem 4.
6. McMahan, Xu, Zhang, arXiv 2408.08868: Figures 2 and 3, for k much smaller than n/b.
7. Denisov et al., arXiv 2202.08312: single participation.
8. Li and Tam 1994 (SIAM J. Matrix Anal. Appl. 15(3), 903-908), for the condition on m. Verify the text first.
9. Optional: `jax_privacy` (arXiv 2602.17861) and arXiv 2601.22320.

## 7. Scripts
In a temporary folder (not in this repository) (temporary folder): `t.py` (Table 6 and all readings of M1), `cert.py` (two-sided bounds), `trend.py` (gain for k = n/b). All numbers are floating point from CLARABEL. They are not exact proofs.
