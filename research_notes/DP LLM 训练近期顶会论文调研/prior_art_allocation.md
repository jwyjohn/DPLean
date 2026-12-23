# Prior-art check: random allocation, Conjecture 6.2, vector sensitivity

> Note for this repository: the `scan2_*.md` notes that this note names are working notes. They are not in this repository.

Date of the check: 2026-12-23. The four claims are in `scan2_accounting.md` (sections 2 to 4) and `scan2_correlated_noise.md` (Candidates 1 and 2).

Words used here:
- **KNOWN**: a source states it or proves it.
- **FOLLOWS EASILY**: no source states it, but a short step from a source gives it.
- **NOT FOUND**: I searched and found no source. This is not a proof that it is new.
- RA = random allocation. B&B = balls-in-bins = RA with k = 1. NA = negatively associated.

## 0. Result

| Claim | Part | Verdict | Closest source | Confidence |
|---|---|---|---|---|
| A | Integer orders >= 2, Gaussian noise, any NA sampler, G >= 0, several epochs | **KNOWN** | 2609.01944, Thm 3.2, Cor 3.6 to 3.9 | High |
| A | A delta bound at the exact Poisson rate, with some loss | **KNOWN** (other form) | 2502.08202, Thm 4.6 | High |
| A | Every convex phi with convex derivative; real orders >= 2; any noise; integrated profiles | **NOT FOUND**, but a short proof from known tools | 2609.01944, open problems O4 and O5 | Medium-high |
| B | TV(B&B) > TV(Poisson) for all sigma > 0 and T >= 2 | **NOT FOUND** as a uniform theorem. Partial results are known | 2412.16802, Thm D.1; 2609.01944, Remark 5.5 | Medium-high |
| C | Conjecture 6.2 of 2602.09338 is false | **NOT FOUND** | 2602.09338 v2, section 6.3 | High that it is false; medium-high that nobody printed it |
| D | k = 2 and k = 3 (value 9/8) | **KNOWN** | 2607.08441 v2, Thm 2.24; Galli-Letchford 2010, Table 2; Laurent-Poljak 1995, Prop 4.2 | High |
| D | Upper bound pi^2/8 for k <= 5 | **FOLLOWS EASILY** | 0910.5765, plus the rank bound of Li-Tam 1994 | High |
| D | k = 4, k = 5, and model dimension 2 for all k | **NOT FOUND**. 2607.08441 says that n >= 4 appears open | 2607.08441 v2, text before Thm 2.24 | Medium |
| D | The formula for all k and all model dimensions | **FALSE** by our own scan (k >= 7) | `scan2_correlated_noise.md`, Candidate 2 | See section 4 |

**Three things to change in our text before we write a paper:**
1. Claim D is the *positive Grothendieck constant* for k x k real matrices. This is an active topic. A paper on it had a new version on 18 December 2026. Our note says "collision risk: low". That is wrong. It is **high**.
2. Claim D as "the exact constant with k participations" is false without limits. It holds for model dimension 2, or for k <= 5.
3. One paper (2602.17284) says in passing that claim B was already proved by Chua et al. That is not exact, but a reviewer can believe it. The paper must explain the difference.

## 1. Claim A: RA against Poisson at the same rate

### Closest source: arXiv 2609.01944 (Che and Xu, v1, 1 Sep 2026; still v1 today)
- **Theorem 3.2.** For NA participation, Gaussian noise and a Gram matrix with no negative entry, each **integer** Renyi order >= 2 is at most the order of the independent sampler with the same marginals. It is exact and holds for finite parameters.
- Corollaries 3.6 to 3.9 give noise per step, k-out-of-T, balls-in-bins in each epoch, and random check-ins.
- The proof uses the supermodular order and the theorem of Christofides and Vaggelatou (2004). Our proof for general NA samplers uses the same tool.
- Prop 5.2 shows that the increasing convex order fails. They discuss why the usual stochastic orders cannot work. They do not mention the order "phi and phi' convex".
- Their open problem O4 asks for noise that is not Gaussian. O5 asks for real orders >= 3/2 and general NA samplers. Claim A answers a part of each.

### Other sources
- **2502.08202 v4 (Feldman and Shenfeld).** Thm 4.6 bounds delta of RA by the Poisson profile at the rate 1/T, with a constant loss (about 1.58) on delta and on e^eps - 1. So "a bound with no change of rate" is **not** new alone. Thm 4.8 and Cor 4.10 compute integer Renyi orders of RA. They compare with Poisson only in plots. I read v1 to v4 by keyword and found no order theorem.
- **2503.03043 (Dong, Chen, Ozgur).** After Thm 3.8 and Thm 3.11 the authors say that the Renyi guarantee of balanced iteration subsampling is always better than Poisson. The basis is numerical. I found no proof. We must cite this statement.
- **2206.09569 (Liew and Takahashi)** has the same integer-order formula for k = 1. (The id 2206.03029, which was in the request for this check, is a different paper.)
- **2605.07072 (Dong and Ozgur)** has asymptotic results only (Props 3.2 and 3.3).
- **2610.42117** uses the convex order, but only to show that its rounding is valid.
- **2602.17284** leaves a full comparison to future work.

### What is different in our claim
1. All real orders >= 2. Integer orders do not give this: interpolation between integers loses something.
2. Any likelihood ratios that are independent and have mean 1. No Gaussian noise is needed.
3. The full class of phi, and thus the integrated privacy profiles.
4. A delta bound that uses only the integrated Poisson profile.

### What is not new in our claim
- The theorem "NA is below independent in the supermodular order" (Christofides and Vaggelatou 2004; see also Shao 2000, and Hoeffding 1963, Thm 4, for sampling without replacement).
- The step from "E (X - t)_+^2 is ordered" to a bound on E (X - t)_+ or on a tail. This is a general device of Pinelis (1998, Thm 3.11; 1999, Thm 4). I read the restatement in arXiv math/0602556, Thm 1.2, and 0902.4058, Thm 1.2. The constant is c(a,b) = [Gamma(a+1)(e/a)^a] / [Gamma(b+1)(e/b)^b]. For a = 2 and b = 1 it is **e/2**, which is our limit of the "delta factor". His theorem needs a log-concave tail. The variable L does not have this in general, so our table has factors from 1.36 to 2.77. Cite Pinelis for the device.
- The case alpha = 2.

### Risk
Medium-high. The proof for k = 1 is a few lines. A strict reviewer can say "short extension of Che and Xu". The authors of 2609.01944 and 2502.08202 are the most likely to publish it. The strong points are: real orders, any noise, and the clean delta bound.

### Safe wording
> Che and Xu [2609.01944, Thm 3.2] proved the comparison for integer Renyi orders and Gaussian noise. We extend it to every convex function with a convex derivative. This includes all real orders alpha >= 2 and any independent per-step likelihood ratios, and it answers a part of their open problems O4 and O5. The passage to delta follows a known method of Pinelis. Feldman and Shenfeld [2502.08202, Thm 4.6] have a different bound at the same rate. To our knowledge, the comparison of integrated privacy profiles was not stated before.

Do not write: "the first bound without a change of rate", "the first Renyi comparison", "RA is always better than Poisson". State that the result is for the remove direction.

## 2. Claim B: balls-in-bins is strictly worse at eps = 0

### Closest sources
- **2412.16802 v2 (Chua et al.), Thm D.1.** For all sigma > 0 and T > 1 there is a **real** eps where B&B is worse than Poisson. This eps can be negative. The last sentence of Appendix D leaves the case eps >= 0 open. The journal version (J. Privacy and Confidentiality 15(3), 31 Dec 2025, doi 10.29012/jpc.998) has the same theorem as Thm F.1 and **still** leaves this open at the end of Appendix F. I read this part.
- **2609.01944, Prop 5.3, Remark 5.5 and Table 4.** B&B and k-out-of-T are worse at eps = 0 if sigma is small enough, and at all points of a numerical grid. There is no uniform theorem.
- **2403.17673, Thm 4.2(a)** (Conference version of Thm 3.2 in the journal paper). For all sigma > 0 and T > 1, **deterministic** batches have a larger TV than Poisson. The statement has the same form as claim B, but for a different sampler. It does not give claim B, because TV(B&B) <= TV(deterministic).
- **2610.09651, Thm 4.1** gives the exact TV of RA as an integral. It does not compare it with the TV of Poisson.

### The trap
**2602.17284** (near Fig. 10) says that Chua et al. (2024) proved the behaviour for eps -> 0. Thm D.1 does not give this, because its eps can be negative. The paper must say so in one sentence.

### What is different in our claim
It holds for all sigma > 0 and all T >= 2, with a proof. It answers the question at the end of Appendix D (F in the journal). It is for k = 1 only.

### Small numerical check
T = 2, sigma = 0.3, 0.5, 1, 2, 5 (my own quadrature): TV(B&B) > TV(Poisson) in all five cases. The gap at sigma = 5 is only 3e-4, so numerical work alone is weak evidence for large sigma. The same run agreed with claim A at orders 2, 2.3, 2.5 and 3.7, and the order failed at 1.2 for sigma >= 1, as expected.

### Risk
Medium. The question is printed in two places, and a second paper gives half of the answer.

### Safe wording
> Chua et al. [2412.16802, Thm D.1] showed that the privacy profile of balls-and-bins is above that of Poisson subsampling at some real eps, and left open whether some eps >= 0 always exists. Che and Xu [2609.01944, Remark 5.5] showed this for small sigma. We prove that it holds at eps = 0 for every sigma > 0 and T >= 2.

Do not write: "we are the first to show that balls-in-bins can be worse than Poisson". Do not claim it for k > 1.

## 3. Claim C: Conjecture 6.2 of 2602.09338

### Closest source
**2602.09338 v2, section 6.3** (v2 of 11 June 2026 is still the newest version). The authors already report cases where the means are not dominated coordinate by coordinate. They say that this does not refute the (eps, delta) statement. So we must not present "domination of the means fails" as our result.

### What I checked
- I enumerated the triangle example again with my own exact code: users u, v, w; examples uv, uw, vw; n = 3, b = 2, p = 1/2, C = I, e^(1/sigma^2) = 2. The second moment of the real mechanism is 541231/65536 = 8.2585. The claimed bound has 33143/4096 = 8.0916. A valid bound cannot have a smaller second moment. So the conjecture is **false** in this case.
- I also checked by hand the difference 0.11526 v in the example of `scan2_accounting.md` (p = 0.9). It is correct.
- Semantic Scholar lists 10 papers that cite 2602.09338: 2611.17596, 2610.42117, 2610.09651, 2609.01944, 2606.26316, 2605.18379, 2605.07072, 2603.14514, 2602.17284, 2601.22334. I found no answer to the conjecture in them. A web search found no counterexample.

### Risk
Medium. The counterexample is small, and the authors were close to it. An erratum or a v3 can appear at any time. Look at the arXiv page again on the day of submission.

### Safe wording
> Dong and Ganesh [2602.09338, Conj. 6.2] conjectured that the single-user analysis stays valid for participation-based blocking. We give an exact counterexample with three users, three examples and three steps. Their proved result (Theorem 6.1, Algorithm 3) is not affected.

State the limit: our counterexamples need p that is not small. For small p the statement may still be true.

## 4. Claim D: the price of vector contributions

### The main finding
Let X = C^T C and let R = G G^T. Then the ratio is

    K(k) = sup over X >= 0 of  max{ <X, R> : R is a correlation matrix } / max{ u^T X u : u in {-1, 1}^k }.

This is exactly the **real positive Grothendieck constant K_G^{+,R}(k)** for k x k positive semidefinite matrices. (For such X the norm from l_infinity to l_1 is max u^T X u.) It is also the largest squared 2-summing norm of an operator of norm 1 from real l_infinity^k to a Hilbert space.

### Known values
- **arXiv 2607.08441 v2** (Gupta, Mal, Misra, Ray; v1 9 July 2026, **v2 18 December 2026**), Thm 2.24: the value for k = 3 is **9/8**. The value for k = 2 is 1.
- They say that 9/8 is older: **Galli and Letchford 2010** (Oper. Res. Lett. 38, 337-340, Table 2, row "sdp") and **Laurent and Poljak 1995** (Linear Algebra Appl. 223/224, 439-461, Prop 4.2). I read the first one. I could not open the second one.
- For n >= 4 they know no such result, and they say that the constant appears to be open.
- Our formula gives 1.125 for k = 3. It agrees.
- Galli-Letchford also print 9/8 for n = 4 and about 1.1306 for n = 5 to 8. This is for graphs with **non-negative weights** only. That class is smaller, so there is no conflict with our 1.1716 and 1.1936. Explain this in the paper, because a reader can see a conflict.

### Known upper bounds and tools
- The rank bound r(r+1)/2 <= k for extreme correlation matrices (Li and Tam 1994; also Christensen and Vesterstrom 1979). So rank 2 is enough for k <= 5.
- **0910.5765** (Briet, de Oliveira Filho, Vallentin), Thm 1 and 2: the constant for rank 2 and all sizes is pi^2/8 = 1.2337. With the rank bound this gives K(k) <= pi^2/8 for k <= 5.
- **quant-ph/0601107** (Nagata, Laskowski, Paterek), eq. (37) and (38): for two parties the value is (M^2/2) sin^2(pi/(2M)) / cos(pi/(2M)). It has our expression with one more factor, 1/cos(pi/(2M)), because their matrix is not positive semidefinite. The regular star of vectors is thus a known extremal example.
- My own remark, without a source: the lower bound is close to the classical inequality between perimeter and diameter of a 2k-gon (Reinhardt 1922). Do not call the example new.

### Do not mix with
- **Complex** scalars: 2305.13270 v3 (29 Nov 2026), Thm 6.7, has the value 1 for n = 2 and 3 and at least 1.1658 for n = 4. The real case is different.
- The constant for **all** matrices (not only positive semidefinite): sqrt(2) for n = 2 and 3 (Bagchi and Misra 2008) and for n = 4 (Li 2020).
- math/9403206 (Arias, Figiel, Johnson, Schechtman): real l_infinity^k has the 2-summing property only for k <= 2. It gives no exact value for k = 3, 4, 5.

### Numerical check
I ran an alternating semidefinite search (12 starts for each k).

| k | search | (k^2/2) sin^2(pi/(2k)) |
|---|---|---|
| 3 | 1.125000 | 1.125000 |
| 4 | 1.171573 | 1.171573 |
| 5 | 1.193644 | 1.193644 |
| 6 | 1.205771 | 1.205771 |

The search gives lower bounds only. For k = 6 there is no proof. For k >= 7 our scan has larger values (1.2167 against 1.2131 for k = 7), so the formula is false there if the model dimension is 3 or more. I did not run k = 7 again.

### In the privacy literature
- **2211.06530, App. H.2** has the counterexample with ratio sqrt(1.1) = 1.049 for k = 3, d = 2. The best value for k = 3 is sqrt(9/8) = 1.0607. It follows from the known constant.
- **2506.08201, Question 5.9** asks for which classes of matrices the constant can be smaller. It does not ask for the exact constant for each k. So our result is **related** to Question 5.9. It does not settle it.
- I found no privacy paper that names the finite constant or gives the exact ratio.

### Risk
**High.** A group works on this constant now and says that k = 4 is open. Our values for k = 4 and k = 5 answer them. If we want this result, it needs a quick preprint, and it should also be written for that audience.

### Safe wording
> The worst ratio of squared vector sensitivity to squared scalar sensitivity with k participations is the real positive Grothendieck constant of size k. For k = 3 its value 9/8 is known [Laurent-Poljak 1995; Galli-Letchford 2010; 2607.08441, Thm 2.24]. We show that it equals (k^2/2) sin^2(pi/(2k)) for k <= 5, and for all k if the model dimension is 2. The values for k = 4 (4 - 2 sqrt 2) and k = 5 (25(3 - sqrt 5)/16) appear to be new. For k >= 7 and larger dimension the constant is strictly larger.

Do not write: "we find the exact constant for k participations", "this settles Question 5.9", or "nobody has studied this".

## 5. What I searched

- The local text corpus of privacy papers (keyword search in all, and reading of the relevant sections of the papers above).
- arXiv API on random allocation, Poisson subsampling, privacy amplification, supermodular order and negative association, up to 19 December 2026. On 23 December the API refused three of my last four queries (rate limit), so the last days are not covered well.
- Citation lists in Semantic Scholar for 2609.01944 (0 citations), 2602.09338 (10), 2412.16802 (28), 2502.08202 (26), 2602.17284 (11), 2605.07072 (8), 2503.03043 (15), 2506.08201 (25), 2211.06530, and Laurent-Poljak 1995 (151, titles only).
- Web searches for each claim, also in the words of statistics, actuarial science and Banach space theory.
- Code and proof collections: the "continuable-intelligence" repository (it treats Poisson against deterministic batches, and says that random allocation is not treated), a Zenodo search, and GitHub. I found no Lean proof of any of the four claims.

## 6. What I could not check

- **eprint.iacr.org and OpenReview**: they have bot checks. I did not open them. Reviews or submissions there can contain any of these claims.
- **Laurent and Poljak 1995**: no open copy. I know Prop 4.2 only through 2607.08441. **Get this paper from the library before we claim k = 4 or k = 5.**
- The originals of Pinelis 1998 and 1999. I read his later restatements.
- Old books and papers on 2-summing norms (Tomczak-Jaegermann, Konig, Pietsch). The values for l_infinity^4 and l_infinity^5 can be there under a different name. This is the largest remaining risk for claim D.
- Actuarial and stochastic-order literature for "E phi(1 + sum Y_i) <= E phi(prod (1 + Y_i))". This is claim A for k = 1. I found no source, but the inequality looks classical. I searched the web only.
- Google Scholar, the full Zenodo list, theses that are not on arXiv, and papers after about 19 December 2026.
- I did not check the proofs of claims A, B and D line by line. This note is about prior art only.
