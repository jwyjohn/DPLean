# Referee check of round 13: the cost of selecting positions in a private masked decoder (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that chose the targets and coordinates this work. The candidates under review came from a search by a different model (gpt-6.3-astra); the Lean proofs were written later by that model. The work belongs to round 15; the title and the file name keep the numbering of round 13. The scouting notes and brief files that the review names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. A short list of the claims is `reviews/claims_scan15.md`; the claim names of the review differ from the theorem names of the final text (section 3.17 of `README.md`). Claims that are not in the final text were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan13_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. Where the review reads the code of a public program, that is the reviewer's reading of the source pages (the program was not run); this repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

Scripts: `scratch/night13/opus_s13_maskselect/` (`a_formula.py`, `b_numbers.py`, `c_checks.py`, `d_sec34.py`, `e_extra.py`). Pages were read through a page tool that returns a restatement, not the raw HTML.

## 0. Verdict

- The formula of Section 2 is correct. The proof is complete. My search found no excess.
- The printed Lemma 3 stays valid. The result is an IMPROVEMENT of a valid bound. Nothing fails as printed.
- **The library already has the case that the paper uses.** Theorem T10 (`DPLean/Prediction/PairSelectionOrderTwo.lean`) has the same source, k = 2, order 2. All experiments of the paper use k = 2 and order 2. For them the new formula gives the same number as T10: total ε 798.8 → 531.1. The new part (general k, m, α) changes no number of the paper.
- A much shorter theorem gives almost all of the gain for every k: `D_α ≤ min(k, m−k)·ε_BR(α, t)`. At order 2 this is `2·min(k, m−k)·log cosh(t/2)`. I recommend it as the first Lean target (Section 6, target A).

## 1. The source (written before the note was opened)

arXiv 2612.33609v1 exists: "DP-Diffuse: Differentially Private Inference for Masked Diffusion Language Models", Thareja, Wu, Vepakomma, Lukas, 20 December 2026. Only v1.

- **Private:** the document D. **Public:** its redaction D_pub, the model, the canvas. **Adjacency:** D against its own redaction. It is not a record or patient relation.
- **Observer:** all canvases, that is, at each step the set S_t and the tokens at S_t. Discarded drafts, scores and distributions are not released.
- **Drafts:** at each eligible i a token y_i is drawn from a mixture q_i of the public and private prediction. The mixture satisfies D_α ≤ αβ in both directions. Scores: a_i = p_i(y_i), s_i = q_i(y_i).
- **Equation (16):** Pr[S] ∝ μ(S)·exp(ηU(S)/(2Δ_U)), μ(S) ∝ exp(κA(S)). A(S), U(S) are the averages of a_i, s_i over S, so the divisor is |S| = k. It is one draw from all k-subsets.
- **Therefore** Pr[S] ∝ ∏_{i∈S} exp((κa_i + ηs_i/2)/k) for Δ_U = 1. This is the product law (conditional Poisson law; k-DPP with diagonal kernel). It is NOT sequential sampling and not Plackett–Luce. The scout's law is the paper's law.
- On D_pub, s_i = a_i. Hence w_i = e^{(κ+η/2)a_i/k}, r_i = e^{η(s_i−a_i)/(2k)}, and |s_i−a_i| ≤ Δ gives max r/min r ≤ e^t, t = ηΔ/k. Correct in the note.
- **Lemma 3, (27).** Hypotheses: fixed history and drafts; Δ_U = 1; μ equal for both inputs; Lemma 2 (|s_i−a_i| ≤ Δ). Bound, both directions: min{ηΔ, αη²Δ²/8}.
- **Use.** Proposition 1: step cost |E_t|αβ + (27). All drafts are charged. Proposition 2: kαβ + ((2α−1)/(α−1))(κ+η/2), for hidden discarded drafts. Theorem 2 sums the smaller one over L/k steps. The step with |E_t| = k costs kαβ.
- **§VIII:** "Tighter accounting remains open". It states no precise problem. "Partial answer to §VIII" is a fair wording; "solves the open question" is not.

## 2. Section 2 of the note

### 2.1 The statement
- It is a maximum over abstract weights (w, r) with m, k, α, R fixed, 1 ≤ k < m.
- It is attained: r_i = R and w_i = x on n positions, r_i = 1 and w_i = 1 elsewhere.
- For finite α > 1 and R > 1 the maximum over x is at a finite x > 0. The moment tends to 1 at x → 0 and x → ∞. It is above 1 inside, because the count j is not constant for 1 ≤ n < m, 1 ≤ k < m. For R = 1 the value is 0.
- For α → ∞ it is only a supremum (Section 6, C).
- "In either direction" is right for the maximum over the class: replace (w, r) by (wr, 1/r). A single pair (P, Q) does not have equal divergences in the two directions.

### 2.2 The proof, step by step
| Step | Verdict |
|---|---|
| 1. Endpoints | Correct. The unnormalised P is affine in r_i. So the normalised P moves on a segment between the two endpoint laws, with a monotone new parameter. E_Q(P/Q)^α is convex in P. So it is quasi-convex in r_i, and the larger endpoint is not smaller. (It is quasi-convex in r_i, not convex in general.) |
| 2. Reduction to the count j | Correct. p_j ∝ e_j(w_H)·e_{k−j}(w_L). Moment = E_p z^α/(E_p z)^α with z = R^j. |
| 3. Matching mean | Correct. The mean of R^j under q is strictly increasing in log x and covers the open range. |
| 4. Newton | Correct. I rechecked the identity A_iB_l − A_lB_i = (w_l−w_i)(e_{r−1}² − e_r e_{r−2}) and the counting. It gives log-concavity of e_r/C(N,r), so p_j/q_j is log-concave. |
| 5. Convex order | Correct. {p > q} is an interval. The secant (or supporting line) argument gives E_p z^α ≤ E_q z^α at equal mass and mean. |
| 6. Attainment, limits | Correct. |

The delicate claim: for fixed high set of size n, the maximum over arbitrary positive w is at w constant on each class. This is true, by steps 3 to 5.

**Search.** m = 3..8, all k = 1..m−1, α ∈ {1.5, 2, 3, 8}, R ∈ {1.5, 3, 10}: 324 cases, both directions, 150 random starts and 5 BFGS runs each.
- Largest excess over the formula: −1.8·10⁻¹¹ (no excess).
- Reached within 10⁻⁶ in 292 cases. In the other 32 the optimiser stopped early (largest shortfall 0.09). The two-class weights reach the formula by substitution, so this is not a gap.

**Two simplifications that the note does not have** (numerical, not proved here):
- α = 2, m even: the maximum is at n = m/2, x = 1/R, and equals `2·log E cosh((J − k/2)t)`, J hypergeometric (m, m/2, k). Checked for m ≤ 24, all k, t ∈ {0.1, 0.5, 1, 2, 4}, deviation below 3·10⁻¹⁴. For k = 2 it is exactly T10.
- For every α: formula ≤ min(k, m−k)·ε_BR(α, t), where ε_BR is Theorem 26 of arXiv 2510.25746. Checked, excess below 3·10⁻¹⁴. I prove the bound in Section 6, A.

### 2.3 The example
Parameters: m = 6, k = 3, α = 2, e^{2β} = 103/99, Δ = 1/10, η = 30 log 2, κ = η/2, t = ηΔ/k = log 2, R = 2.

| Number | Scout | Mine |
|---|---|---|
| Printed bound min{ηΔ, η²Δ²/4} = min{2.0794, 1.0810} | 1.081019 | 1.081019 |
| Exact value log(3969/3200) | 0.215363 | 0.215363 (formula, exact polynomials, and enumeration) |
| Step with six drafts charged, printed | 1.318674 | 1.318674 |
| Step with six drafts charged, new | 0.453018 | 0.453018 |

- The three polynomials are correct (exact rational arithmetic). n = 4, 5 give the mirror polynomials.
- 0.215363 is attained by the paper's coupled confidences here (probabilities 9/20 and 11/20). The reason is κ = η/2. The attained direction is D₂(document‖redaction). The reverse direction gives 0.210721 for the same data.
- For other κ the value is an upper bound only. At the paper's setting (κ = 10, η = 30, β = 0.01, k = 2) the natural coupled pair gives 0.3758 / 0.4848 / 0.5295 for m = 4 / 10 / 64. The formula gives 0.3761 / 0.4872 / 0.5330.
- Part of the improvement was already known: the bounded-range bound gives 2 log cosh(ηΔ/2) = 0.9287. The k-fold bound (target A) gives 0.3533.
- The example is constructed. It is not a setting of the paper.

"Conditional" means: conditional on the history and on all m drafts. What is missing for hidden drafts: the released pair (S, y_S) is a mixture over the discarded drafts, and the token law and the selection weights move together. The exact cost of that mixture can be smaller than token cost plus conditional selection cost, and nobody computes it here.

The conditional result can be used in the total guarantee. Proposition 1 charges all drafts and then the worst selection cost for given drafts; replace (27) by the formula. Release of (S, y_S) is post-processing. It does not improve Proposition 2. In the example the joint divergence with hidden drafts is 0.4013 (enumeration), below 0.4530. This is one pair, not a worst case.

### 2.4 Effect on the total guarantee
α = 2, L = 896, block 64, δ = 10⁻⁶, κ = 10. The printed values of the paper (27, 47, 166, 799, 3.6k, 10.4k, 26.8k, 80.6k, 110k, 127k) are reproduced.

| (β, η), k = 2 | ε printed | ε with the formula (= T10) |
|---|---|---|
| (0.001, 10) | 47.4 | 44.6 |
| (0.003, 20) | 166.3 | 131.8 |
| (0.01, 30) | 798.8 | 531.1 |
| (0.03, 50) | 3576.9 | 2408.8 |
| (0.1, 75) | 10423.7 | 9168.9 |
| (1, 150) | 80632 | 79377 |

Other commit sizes at (0.01, 30). These are hypothetical; the paper says that quality falls for k > 2.

| k | printed | bounded range (known) | k-fold bound (A) | exact formula | tokens only |
|---|---|---|---|---|---|
| 2 | 798.8 | 727.2 | 542.7 | 531.1 | 308.1 |
| 4 | 402.2 | 367.5 | 223.4 | 216.1 | 164.7 |
| 8 | 203.9 | 187.7 | 106.9 | 103.8 | 93.1 |
| 16 | 104.7 | 97.8 | 60.2 | 59.2 | 57.2 |

**Importance: small to medium.** ε stays far too large to have a practical meaning. The clean message is qualitative: at fixed ηΔ the selection cost falls about like 1/k, while the printed bound does not fall. For large k the token cost is almost everything. I would not call it "medium" on the evidence of the paper's own experiments.

### 2.5 Prior art
**Status: PARTLY KNOWN (k = 2, α = 2 is T10 in the library, up to odd m); the formula for general k, m, α: NOT FOUND.** The k-fold bound: FOLLOWS EASILY from the known bounded-range theorem and composition.

Read (HTML): 2612.33609 (v1 only); 2510.25746 (Theorems 24 and 26 are for any bounded-range law; nothing on k-subsets); 2201.13376 (an exponential-type mechanism on k-subsets, but with a max-type loss, pure DP only; first part read). Search results only: 2405.13677 (privacy of determinantal processes, not of fixed size), 2105.10594 (independent Bernoulli sampling), 2411.09552 (joint exponential mechanism, sequences), 1905.04273 (top-k, bounded range). The cs.CR recent listing (about the first half) has no hit. The code repository README does not describe the subset sampler.

Library: `PairSelectionOrderTwo.lean` (T10) is the only file with this quantity. It has the exact value for even m and for m = 3, and an upper bound for each m ≥ 2. The other selection files that I looked at treat other mechanisms. `Sampling/FixedBatchGroupPure.lean` treats a noisy top-m set, a different law. The note mentions T10 in one sentence. It should say clearly that T10 covers the paper's experiments.

## 3. Strict concavity for a Gaussian mixture (2610.02414v1)
The source says that concavity of Φ₁ is "supported numerically, but not proved" (Appendix C.5). It does not call it an open problem. The statement of the note is right in my tests. The largest second difference is −0.6647 on [0, 1/2], and it is negative on [0, 12] (it tends to 0). The integral identity holds at ρ = 0.1, 1, 3 to 15 digits. The certificate inequality is positive on y ∈ [1, 10⁴]. The costs 0.56482 and 0.65781 reproduce. I read the proof and found no gap, but I did not check the eleven rational coefficients. Status: NOT FOUND (scout's search; I did not search again). Importance low: one special noise law at one order. Not worth a Lean file of 1,100 lines.

## 4. Which testing curve gives the smaller power bound (2611.01218v1)
The source says that the two curves are incomparable "numerically" and shows it for bounded range 5. It does not call it open. The statement is right in my tests: t·tanh(t/2) < ρ < μ²/2 at all tested widths from 0.05 to 100. For width 5, ρ = 2.41772 and μ = 2.86699. At size 0.065989 the powers are 0.9419 (zCDP) and 0.9132 (GDP). At size 0.002072 they are 0.4054 and 0.5000. The note's 0.934 and 0.427 are valid one-sided witnesses. Status: FOLLOWS EASILY; the crossing at 5 is KNOWN. Importance low, collision risk high. No Lean file.

## 5. Table of verdicts

| Claim | Correct? | Status | Importance | Collision risk |
|---|---|---|---|---|
| Exact Rényi formula, all k, m, α > 1 | Yes | PARTLY KNOWN (T10); general case NOT FOUND | Small to medium | Low to medium |
| Example 1.081019 → 0.215363 | Yes | Improvement of a valid bound | Small | Low |
| Bound can replace (27) in Proposition 1 | Yes | FOLLOWS EASILY | Same as T10 for the paper's k = 2 | Low |
| k-fold bound min(k, m−k)·ε_BR(α, t) (mine) | Yes, proof below | FOLLOWS EASILY | Small to medium, most useful form | Medium |
| Pure limit min(k, m−k)·t (mine) | Yes, proof below | FOLLOWS EASILY | Small | Medium |
| Section 3, strict concavity | Yes (numerically; proof read) | NOT FOUND | Low | Medium |
| Section 4, crossing | Yes (numerically; proof read) | FOLLOWS EASILY / KNOWN at 5 | Low | High |

## 6. Lean targets, ranked

Notation: ι finite, m = card ι, `E k v = ∑ S ∈ univ.powersetCard k, ∏ i ∈ S, v i`. The laws are `subsetLaw w k 1` and `subsetLaw (w*r) k 1` (file `PostTraining/ReversedRanking.lean`), the divergence is `finRenyiDiv`.

### A. The k-fold bound at order two, every m and k (first choice; the minimum deliverable)
**Statement.** Let 1 ≤ k ≤ m, w_i > 0, l > 0, R ≥ 1, l ≤ r_i ≤ R·l for each i. Put C = (1+R)²/(4R). Then
`E k (w r²) · E k w ≤ C^(min k (m−k)) · (E k (w r))²`.
With R = e^t, t ≥ 0: C = cosh²(t/2), and both `finRenyiDiv 2` of the two laws are at most `2·min(k, m−k)·log cosh(t/2)`.

**Proof.**
1. *Ordinary log-concavity.* For v > 0 on a finite set, e_{j+1}² ≥ e_j e_{j+2}. (Newton gives it; it also follows by induction on the set.) Hence e_{j+1}(v)/e_j(v) is nondecreasing in each v_i: with one variable x split off it is (A_{j+1} + xA_j)/(A_j + xA_{j−1}), and the sign of its derivative is A_j² − A_{j+1}A_{j−1} ≥ 0. It has degree one. So, with v = wr and r ≤ r_max: e_{j+1}(v)e_j(w) ≤ r_max·e_j(v)e_{j+1}(w). In the same way the ratio is at least r_min.
2. *Range of the first pick.* Put p_i = v_i e_{k−1}(v without i), q_i = w_i e_{k−1}(w without i). Claim: p_i/q_i ≤ R·p_l/q_l for all i ≠ l, where R = r_max/r_min. Omit both i and l; let A', B' be e_{k−1}(v), e_{k−2}(v) and A, B the same for w. If k = 1, p_i/q_i = r_i. If B = 0 there is nothing more to prove. If A = 0 (too few positions), p_i/q_i = p_l/q_l. Otherwise put ρ = A'B/(AB'), which is in [r_min, r_max] by step 1. Then
   p_i/q_i = r_i(A'/A)·M(1, r_l/ρ), p_l/q_l = r_l(A'/A)·M'(1, r_i/ρ), with weighted means M, M'. The quotient is at most the largest of r_i/r_l, r_i/ρ, ρ/r_l, 1. Each is at most R.
3. *One step.* If p_i/q_i = ρ_i has range ratio at most R, then with a = min ρ_i, (ρ_i − a)(ρ_i − Ra) ≤ 0. Multiply by q_i and sum: Σp²/q ≤ (1+R)aΣp − Ra²Σq ≤ C(Σp)²/Σq (complete the square in a).
4. *Induction on k* over all finite sets. k = 0 is trivial. For k ≥ 1: k·E k v = Σ_i v_i E (k−1)(v without i). The induction hypothesis gives E(k−1)(wr² without i) ≤ C^(k−1)·E(k−1)(v without i)²/E(k−1)(w without i). So k·E k(wr²) ≤ C^(k−1)Σ_i p_i²/q_i ≤ C^k (k·E k v)²/(k·E k w). This is the bound with exponent k.
5. *Complement.* E k v = (∏v)·E (m−k)(1/v). Apply step 4 to 1/w, 1/r, m−k; the product factors cancel. This gives exponent m−k.
6. *Reverse direction.* Use weights wr and factors 1/r, which have the same R.

**Minimum deliverable:** steps 1 to 4 and 6, exponent k, all m ≥ k. **Length:** 250 to 400 lines (my estimate). The bound is sharp in the limit m → ∞ at fixed k (numerical: m = 2000, t = 1: 0.48024 against 0.48046 for k = 2).
For general α, step 3 becomes the one-step bounded-range constant e^{(α−1)ε_BR(α,t)}; steps 1, 2, 4, 5, 6 do not change.
Range claim of step 2: 20,000 random cases, largest quotient/R = 1.0.

### B. The exact theorem for all α (the scout's formula)
**Statement.** Let 1 ≤ k < m, α > 1, R ≥ 1, w_i > 0, l ≤ r_i ≤ Rl, l > 0. Put G_n(x) = F_n(xR^α)F_n(x)^(α−1)/F_n(xR)^α.
(B1) There are 1 ≤ n < m and x > 0 with E k (w r^α)·(E k w)^(α−1)/(E k (w r))^α ≤ G_n(x).
(B2) For each such n and x, the weights w = x, r = R on n positions and w = r = 1 elsewhere give equality with G_n(x).
(B3) For R > 1 the function G_n has a maximum on x > 0. So the set of divergences has the greatest element max_n max_x log G_n(x)/(α−1).
Stating B1 as "there are n, x" avoids the maximum in the hard part.

**Proof.** Steps 1 to 6 of the note; I checked them. For B1 with constant r the left side is 1 ≤ G_n(x) for any n, x. For the regrouping: E k v = Σ_j e_j(v_H)e_{k−j}(v_L).
**Newton:** Mathlib has `MvPolynomial.esymm`, `Multiset.esymm`, Vieta and the Newton *identities*. A text search found no Newton *inequality*. The library has it: the private lemma `newton` in `DPLean/Allocation/WeightedNewton.lean` (e_j/C(N,j) is log-concave for nonnegative numbers). Make it public. Do not use `weighted_newton` with equal weights: it loses the top degree j = N. This removes the scout's "main risk".
**Length:** 700 to 1,000 lines. Do it only if the general α or the exact constant is wanted.

### C. The pure limit
**Statement.** Under the hypotheses of A, for each k-subset S: P(S) ≤ R^(min k (m−k))·Q(S) and Q(S) ≤ R^(min k (m−k))·P(S). For R > 1 the constant is the least one for the class of all weights. It is not attained.
**Proof.** For k-subsets S, T put d = |S∖T| = |T∖S| ≤ min(k, m−k). Then ∏_S r ≤ R^d ∏_T r. Multiply by w(S)w(T) and sum over T. For sharpness take n = k high positions, S = the high set: P(S)/Q(S) = R^k F_k(x)/F_k(xR) → R^{k − max(0, 2k−m)} = R^{min(k, m−k)} as x → 0. It is not attained: equality would need every k-subset T to have the smallest value of ∏_T r, and then T = S gives a contradiction.
In the paper's terms the pure bound ηΔ becomes ηΔ·min(1, (m−k)/k). It is an improvement only for m < 2k. FOLLOWS EASILY. **Length:** 100 to 180 lines. A good addition to A.

### D. Closed form at order two, m even
Value 2·log E cosh((J − k/2)t). Attainment is easy (n = m/2, x = 1/R, and F_n(1/R) = R^{−k}F_n(R)); about 100 lines. The upper bound for all k has no proof yet (T10 proves k = 2). Do attainment only, as an addition to A or B.

### E. The numerical example
m = 6, k = 3, R = 2: moment 3969/3200, by three polynomial inequalities after B1. Without B it is only an attainment statement. Do not do it alone.

**Recommendation:** A + C in one file (350 to 550 lines), as a continuation of T10. Header text: "upper bound for the selection term at fixed drafts; the paper's bounds stay valid; no claim on the trajectory". B is optional. Skip Sections 3 and 4.

## 7. Not checked
- The raw HTML of the papers (a page tool gave restatements). No PDF.
- OpenReview, ePrint, Google Scholar, Project Euclid, Semantic Scholar, Zenodo. pith.science returned 404. The second half of the cs.CR listing; the cs.LG, cs.CL, stat.ML listings.
- The source code of the paper (only the README page was read).
- The exact worst case of the coupled confidences for κ ≠ η/2 (only one natural pair was computed) and the exact joint cost with hidden drafts.
- Closed form D: numerical only.
- The eleven rational coefficients of Section 3; the limit arguments of Section 4 beyond a reading.
- No Lean was run. All line counts are estimates.

Order of work: yes, I read the source of Section 2 before the note. For Sections 3 and 4 I read the main text of the sources before the note. I read Appendix C.5 at the same time as the note.
