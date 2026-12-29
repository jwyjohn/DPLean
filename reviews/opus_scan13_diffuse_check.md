# Referee check of round 13: sharp accounting for two selected positions in a private diffusion decoder (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that chose the targets and coordinates this work. The candidates under review came from a search by a different model (gpt-6.3-astra); the Lean proofs were written later by that model. The scouting notes and brief files that the review names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. A short list of the claims is `reviews/claims_scan13.md`; the claim names of the review differ from the theorem names of the final document `docs/高斯阈值检验、装批与抽样率、用户级均值与白化、多个词的推测解码.md`. Claims that are not in the final document were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan13_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

Source: arXiv 2612.33609v1, "DP-Diffuse" (20 December 2026), HTML. I wrote down the printed statements and derived my own proof before I opened the scout's note.
My scripts: `scratch/night13/opus_s13_diffuse/` (`check_max.py`, `cert.py`, `loose.py`, `ident.py`).

## 0. Verdict

| Question | Answer |
|---|---|
| Is the formula correct? | Yes. I re-derived it, and the proof is complete (Section 2). |
| Is it the quantity that the paper's accounting uses? | Yes: Lemma 3 and the second term of Eq. (28), for fixed drafts. |
| Is the setting used by the paper? | Yes. Order 2, k = 2, block 64 and even envelope are the settings of all experiments and of Figure 3. |
| Do the numbers reproduce? | Yes: 798.796, 727.186, 531.144. |
| Prior art | Finite-m formula: NOT FOUND. The bounded-range step (727.186): KNOWN. |
| Importance | Low to medium. A small sharpening inside a loose analysis; ε stays far too large to have a formal meaning. |
| Depth | "A small exact answer". Worth a short Lean file only if a small target is wanted. |

Corrections and additions to the scout's note:
1. Even m is not needed for the upper bound. The formula holds as an upper bound for every integer m ≥ 2 (Section 2.5). The exact value for odd m is also elementary.
2. The paper's mechanism attains the bound at κ = η/2 in one direction only: D₂(document ‖ redaction). In the reverse direction it does not attain it when η, β > 0.
3. At the paper's κ = 10, η = 30 the bound is not attained, but it is within 0.2 % of the numerical worst case at m = 4, 16, 64.
4. Most of the gain does not need the finite-m formula. As m → ∞ the bound tends to 4 log cosh(t/2), and this simpler bound already gives ε = 542.698 against 531.144.

## 1. The printed setting

- **Adjacency (Definition 2).** A document D and its own public redaction D_pub. This is not record-level or patient-level adjacency. Two different secrets are two steps apart.
- **Observer.** The full trajectory of canvases: at each step, the selected positions and their tokens. Discarded drafts, scores and distributions are never released.
- **One step (Algorithm 1).** For each eligible position i, a draft token y_i is drawn from q_i, a mixture of the public and the private prediction. The mixture weight is the largest one with D_α(q_i‖p_i) ≤ αβ and D_α(p_i‖q_i) ≤ αβ. Scores: a_i = p_i(y_i), s_i = q_i(y_i). A(S) and U(S) are averages over S, so the divisor is |S| = k. This is the "score divisor".
- **Selection, Eq. (16).** One draw of a set S of k positions, with Pr[S] ∝ exp(κA(S) + ηU(S)/(2Δ_U)) and Δ_U = 1.
- **Parameters.** β: token budget. η: weight of the private score. κ: weight of the public score. k: commit size.
- **Public envelope, Eq. (33).** m_t = B − k((t−1) mod (B/k)), an upper bound for the number |E_t| of eligible positions. For B = 64, k = 2 it is 64, 62, …, 2.
- **Lemma 2.** |q_i(v) − p_i(v)| ≤ Δ. At α = 2, Δ = √((e^{2β}−1)/(e^{2β}+3)), Eq. (26).
- **Lemma 3.** Fix the history and the drafts, Δ_U = 1. Both directions of D_α of the selection law are at most min{ηΔ, αη²Δ²/8}.
- **Proposition 1.** Step cost r⁽¹⁾ = |E_t|αβ + min{ηΔ, αη²Δ²/8}. All drafts are charged.
- **Proposition 2.** If unselected drafts are discarded and never influence later steps: r⁽²⁾ = kαβ + ((2α−1)/(α−1))(κ + η/2).
- **Theorem 2.** ρ is the sum over L/k steps of min{r⁽¹⁾, r⁽²⁾} at |E_t| = m_t, and kαβ when m_t = k. Then ε = ρ + log((α−1)/α) − (log δ + log α)/(α−1).
- **Section VIII.** It says: "Tighter accounting remains open". It gives no precise problem. It says that tighter accounting is needed for the larger budgets to have a formal meaning.

At α = 2 and with t = ηΔ/2, the paper's selection cost is min{2t, t²}.

**Object.** The candidate bounds exactly the left side of Lemma 3. It can replace the second term of Eq. (28). Theorem 2 stays valid with this replacement, because the new cost increases with m.

**A detail that the paper's schedule needs.** |E_t| can be odd or smaller than m_t, because an early end-of-sequence token cuts the block. So a proof for even |E_t| only would not be enough. The proof below covers every size.

## 2. Mathematics

### 2.1 The law and the second moment
With k = 2, Pr_pub[{i,j}] = w_i w_j / Z(w), where w_i = exp((κ+η/2)a_i/2) and Z(w) = Σ_{i<j} w_i w_j. On D the weights are w_i r_i with r_i = exp(η(s_i − a_i)/4). This is one draw from a product-weight law on pairs. It is the paper's scheme. It is not sequential sampling and not Gumbel top-2.
Since |s_i − a_i| ≤ Δ, max r / min r ≤ e^{ηΔ/2} = e^t. Then

exp D₂(P‖Q) = Σ P²/Q = Z(wr²)Z(w)/Z(wr)² =: M(w,r).

The reverse direction is M(wr, 1/r), with the same ratio bound. So one bound covers both directions. (a), (b), (f): correct.

### 2.2 Endpoint step
Let r_i ∈ [ℓ, h], h = Rℓ, R = e^t. As a function of one coordinate x = r_i, M = const·(A + Bx²)/(C + Dx)², where A, B, C, D ≥ 0 do not depend on x, B = w_i Σ_{j≠i} w_j r_j², D = w_i Σ_{j≠i} w_j r_j, C = Z of the other tilted weights. Identity:

(A+By²)(C+Dx)² − (A+Bx²)(C+Dy)² = (y−x)[BC(C(x+y)+2Dxy) − AD(2C+D(x+y))].

- If AD ≤ BCx, take y ≥ x. The right side is at least (y−x)²·BC(C+Dx) ≥ 0. So y = h is at least as good.
- If AD ≥ BCx, take y ≤ x. The bracket is at most BC(y−x)(C+Dx) ≤ 0 and y − x ≤ 0. So y = ℓ is at least as good.

M is quasi-convex in each coordinate; convexity is not needed. For m ≥ 3 and positive weights BC(C+Dx) > 0, so an interior coordinate is strictly worse. Apply the step to each coordinate in turn.

### 2.3 Endpoint classes
Scale r so that r_i ∈ {e^{t/2}, e^{−t/2}} and put v = wr. M does not change under scaling of r. Let P and N be the sums of v_i v_j over pairs inside the high and the low class, and X the sum over mixed pairs. With H = cosh t − 1 and S = P + N + X:

M·S² = (Pe^t + X + Ne^{−t})(Pe^{−t} + X + Ne^t) = S² + 2H(X(P+N) + 4PN) + 4H²PN.

Let the classes have a and b elements, a + b = m, and sums x, y. Then X = xy and, by Cauchy, 2P ≤ (1−1/a)x², 2N ≤ (1−1/b)y². So

4PN ≤ (1−1/a)(1−1/b)X² ≤ u²X², u = (m−2)/m,

because (1−1/a)(1−1/b) = 1 − (m−1)/(ab) and ab ≤ m²/4. (If a class is empty, X = 0 and PN = 0, so M = 1.)

### 2.4 Final inequality, m ≥ 4
Put c = u/(1+u) = (m−2)/(2(m−1)). The target is M ≤ (1+cH)² = 1 + 2cH + c²H². Compare coefficients. Let p = P + N.

- **H².** 2√(PN) ≤ p and 2√(PN) ≤ uX. So 2√(PN)(1+u) ≤ up + uX = uS, that is 4PN ≤ c²S².
- **H.** Show (1+u)(Xp + 4PN) ≤ uS².
  - If p ≤ uX, use 4PN ≤ p². Then (1+u)p(X+p) ≤ u(X+p)² because (1+u)p ≤ u(X+p).
  - If p ≥ uX, use 4PN ≤ u²X². Then u(X+p)² − (1+u)(Xp + u²X²) = (p−uX)(up + (u²+u−1)X), and up + (u²+u−1)X ≥ (2u²+u−1)X = (2u−1)(u+1)X ≥ 0, because u ≥ 1/2, that is m ≥ 4. ∎

So D₂ ≤ 2 log(1 + ((m−2)/(2(m−1)))(cosh t − 1)).

### 2.5 Attainment, equality case, odd m
- **Even m.** Take r = R on half of the positions, 1 on the other half, and w = 1/r. Equality holds (exact rational check for m = 4, 6, 8).
- **Uniqueness, t > 0, even m ≥ 4, positive weights.** Equality forces PN > 0 and P = N, both classes of size m/2, v constant inside each class, and equal class sums. So wr is constant and r takes its two extreme values on two halves. This is unique up to scaling and permutation.
- **Odd m ≥ 5.** The same proof works with u² = (1−1/a)(1−1/b) for the balanced split. With m = 2n+1, u = √((n−1)/(n+1)) ≥ 1/2, and the exact maximum is (1 + (u/(1+u))H)². It is slightly below the even formula.
- **m = 3.** The exact maximum is (1+cosh t)/2, which is below (1+H/4)². **m = 2.** The law is deterministic and the cost is 0.
- So the printed formula is an upper bound for every m ≥ 2, and it increases with m. This is what Theorem 2 needs.

### 2.6 Attainment by the paper's mechanism
Two tokens with public probabilities (1±Δ)/2, and q with the two values exchanged. Both D₂ values equal 2β, so mixing weight 1 is allowed. On D, wr is constant exactly when κ(1−Δ)/2 + (η/2)(1+Δ)/2 = κ(1+Δ)/2 + (η/2)(1−Δ)/2, that is κ = η/2. So D₂(document‖redaction) attains the bound for this draft vector.
The reverse direction would need constant public weights, so all a_i equal, and also s_i − a_i = ±Δ in both signs. This is impossible for β > 0. At κ = 15, m = 64 my optimiser finds 0.52671 in the reverse direction, against 0.53299.

### 2.7 Numerical checks
- Exact rational arithmetic, m = 4, 6, 8: moment formula against enumeration of pairs, both directions, equality case, 4800 random cases. No violation.
- Free optimisation over w and r, m = 3 to 9, t = 0.3, 1.06, 3, 8, 60 starts each. The maximum agrees with the exact value to a relative error of 3·10⁻⁸ or better, for even and odd m. No run exceeds it.
- Grid over every class split, m = 3 to 13: no violation. The identities of 2.2, 2.3 and 2.4 were checked symbolically.
- Worst case of the paper's own mechanism at β = 0.01, η = 30, κ = 10 (numerical search over two groups of positions, so a lower estimate):

| m | mechanism, larger direction | formula | paper |
|---|---:|---:|---:|
| 4 | 0.37575 | 0.37607 | 1.13062 |
| 16 | 0.50773 | 0.50870 | 1.13062 |
| 64 | 0.53275 | 0.53299 | 1.13062 |

## 3. The certificate

Figure 3: α = 2, L = 896, B = 64, k = 2, 448 steps, δ = 10⁻⁶, β = 0.01, η = 30, κ = 10, t = 1.0633. The numbers are ε of (ε, δ)-DP in nats, for one document against its redaction. The conversion adds 12.429. Token part 295.680 in all columns. Selection is charged in 434 steps.

| (β, η) | paper | best bounded-range bound | two sequential picks* | pair formula | change from paper |
|---|---:|---:|---:|---:|---:|
| (0.001, 10) | 47.425 | 47.414 | 44.710 | 44.560 | −6 % |
| (0.003, 20) | 166.331 | 164.761 | 133.530 | 131.767 | −21 % |
| (0.01, 30), Figure 3 | **798.796** | **727.186** | 542.698 | **531.144** | −34 % |
| (0.03, 50) | 3576.9 | 2977.1 | 2451.3 | 2408.8 | −33 % |
| (0.1, 75) | 10423.7 | 9822.0 | 9220.7 | 9168.9 | −12 % |
| (0.3, 100) | 26802.8 | 26201.2 | – | 25547.7 | −5 % |
| (1, 150) | 80632 | 80031 | – | 79377 | −2 % |
| (3, 150), (10, 150), LLaDA | 110264, 127342 | 110108, 127304 | – | 109911, 127247 | below 0.5 % |

*Cost 4 log cosh(t/2). It is the m → ∞ limit of the pair formula. It is also the known cost of a changed decoder that picks two positions one after the other with the same per-position weights: each pick has range t, and bounded range plus composition gives the total.

**Meaning.** ε = 531 has no formal meaning, and neither has 799: e^531 bounds nothing in practice. Only the first two settings with η > 0 are below 200, and there the gain is 3 and 35. The guarantee is per document and redaction, not per patient.

**The larger loss is elsewhere.** The accounting charges all drafts, although only two are released. In a test instance (independent two-token drafts, probabilities (1±Δ)/2, Figure 3 parameters) the exact step cost for m = 64 is 0.794 for the real release and 1.767 when all drafts are visible. The certificate with the pair formula charges 1.813. So the pair formula almost closes the "drafts visible" analysis. A substantial further gain needs a bound for the real release. With selection completely free, Eq. (28) would still give ε = 308 for Figure 3. The instance is an example, not a worst case.

## 4. Prior art

- **Finite-m pair formula: NOT FOUND.** Searches: arXiv (exponential mechanism with "without replacement", "subsets", "Rényi"; bounded range; private inference; masked diffusion), general web (elementary symmetric polynomials, Kantorovich inequality, noncentral hypergeometric, conditional Bernoulli, k-DPP, top-k), Zenodo, GitHub, pith.science.
- **Bounded-range bound at order 2, 2 log cosh t: KNOWN.** arXiv 2610.19573v1, Corollary 5, gives the sharp value over all variables in an interval. It does not treat pairs. This project already recorded the value 727.186 in `reviews/codex_scan6_sampling_check.md`, B2.
- **Neighbours.** arXiv 1905.04273 (top-k by peeling and Gumbel noise), 1909.13830 (composition of bounded range), 2510.25746 (exact zCDP for bounded range), 2610.37682v3 (one draw of a B-subset with product weights, pure DP). From search results, not read in full: none is reported to contain an order-2 formula for pairs.
- **Method.** One-coordinate quasi-convexity plus Cauchy is standard. The case m → ∞ is close to a Kantorovich inequality for each factor. An expert would find the proof in a short time.
- **Later versions and citations.** Only v1 exists (v2 gives 404). Semantic Scholar lists no citing work.
- **AI-written work of the last four weeks.** Zenodo 25136479 (12 December 2026, abstract read) is on adaptive composition of bounded range, not on pairs. The GitHub repository `verified-privset` is on pure local DP for subsets. The machine review at pith.science remarks that the budgets are large and that tighter accounting is needed; the parts that I read give no formula.
- **Not read or not reached.** PDFs, OpenReview, Google Scholar, OpenAlex (rate limit), citations of 2610.19573 (rate limit).
- **Collision risk: low** for the exact finite-m formula. Medium for "pair selection costs less than bounded range", because the authors name tighter accounting as open.

## 5. Lean target

**Rank 1 (only target). Depth: "a small exact answer".** I would put it below any target of this round that changes a conclusion. It is correct, self-contained and cheap, but the consequence is a smaller number that is still too large.

**Definitions.** ι a finite type with decidable equality, m = card ι. For v : ι → ℝ, `pairSum v = ((∑ i, v i)^2 − ∑ i, (v i)^2)/2`. This avoids sums over unordered pairs.

**Theorem A (upper bound).** Let 4 ≤ m, w i > 0, 0 < ℓ, 1 ≤ R, and ℓ ≤ r i ≤ Rℓ for all i. Then
`pairSum (w*r^2) * pairSum w ≤ (1 + (m−2)/(2(m−1)) * ((R + R⁻¹)/2 − 1))^2 * (pairSum (w*r))^2`.
Evenness is not needed.

**Theorem B (attained).** If m is even, there are w > 0 and r with values in {1, R} and equality.

**Theorem C (optional, maximisers).** For R > 1 and m even, equality holds iff w i * r i is constant and r takes the values ℓ and Rℓ on m/2 positions each.

**Theorem D (privacy form, optional).** For the pair laws P ∝ w_i r_i w_j r_j and Q ∝ w_i w_j, both D₂(P‖Q) and D₂(Q‖P) are at most 2 log(1 + ((m−2)/(2(m−1)))(cosh t − 1)) when R = e^t. Apply Theorem A to (w, r) and to (wr, 1/r).

**Proof.** Sections 2.2 to 2.4. Order in Lean:
1. One-coordinate lemma: for A, B, C, D ≥ 0, C + Dx > 0 and 0 < ℓ ≤ x ≤ h, M at x is at most M at ℓ or at h. Use the identity of 2.2 and `nlinarith`, or `ring` plus sign facts.
2. Induction over the set of coordinates already moved to an endpoint (`Finset.induction_on`, `Function.update`, `Finset.add_sum_erase`). This is the longest step.
3. Class sums over `Finset.univ.filter`. Cauchy: `sq_sum_le_card_mul_sum_sq`. Then 4PN·ab ≤ (a−1)(b−1)X², and (a−1)(b−1)m² ≤ (m−2)²ab from 4ab ≤ m².
4. Scalar inequality of 2.4: two cases, each with one factorisation. Put R + R⁻¹ − 2 = 2H ≥ 0 first.
5. Theorem B: `Finset.exists_subset_card_eq`, then `field_simp; ring`.

**Minimum deliverable.** Theorems A and B. Estimate: 200 to 350 lines. The scout's 350 to 600 lines is plausible with Theorem D.
**Library.** For Theorem D: `subsetWeight` and `subsetLaw` in `DPLean/PostTraining/ReversedRanking.lean`, and `Real.cosh_eq`. `DPLean/Allocation/SymmetricInequality.lean` has elementary symmetric sums, but `pairSum` as above is simpler.

**Text for the file header.** Say: exact worst case of the selection term for fixed drafts, commit size 2, order 2, over product weights. Do not say that the trajectory bound is sharp. Do not say that the certificate becomes meaningful. Say that the paper's bounds stay valid.
