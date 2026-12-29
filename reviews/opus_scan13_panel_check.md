# Referee check of round 13: the Gaussian noisy winner when one patient changes the scores of all candidates (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that chose the targets and coordinates this work. The candidates under review came from a search by a different model (gpt-6.3-astra); the Lean proofs were written later by that model. The work belongs to round 14; the file name keeps the prefix of round 13. The scouting notes and brief files that the review names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. A short list of the claims is `reviews/claims_scan14.md`; the claim names of the review differ from the theorem names of the final document `docs/高斯胜者的精确曲线、排行榜、检索过滤器、接连的批与图训练的裁剪.md`. Claims that are not in the final document were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan13_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. Where the review reads the code of a public program, that is the reviewer's reading of the source pages (the program was not run); this repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

## 0. Verdict

| Claim | Correct? | Prior art | Collision risk |
|---|---|---|---|
| Bounded formula (panel of N rows, scores in [0,1]) | Correct. Proof re-derived in Section 2; no counterexample | NOT FOUND in this form; ingredients classical | medium |
| 0.004489 and 0.006669 | Reproduced: 0.0044894811 and 0.0066690802 | | |
| Variant without a score range (coordinator's addition) | Correct. It is the limit L → ∞, and equals the bounded value as soon as the best x is inside [−L, L] | NOT FOUND in this form; a two-level example is in arXiv 2605.29388, Appendix B | medium |
| 0.05364048 and 0.12372488 | Reproduced: 0.0536404760 and 0.1237248796 | | |
| Anything printed in arXiv 2608.26324v1 contradicted | No. Eq. (26) is the point where the exact profile reaches 0 | | |

**Best Lean target:** the variant without a range. **Minimum deliverable:** exact profile for K = 2 and K = 3 plus a lower bound for every K. It needs no Efron theorem (Section 6.1).

Order of reading: rules, library, own statement and derivation, own programs, source pages, then the two notes. The task message itself contains the scout's formula and proof idea, so my expectation is not blind.

## 1. Statement (my own)

The other N − k rows are the same on both sides. Their contribution to the mean, divided by σ, is any vector b ∈ [0, L]^n, L = (N−k)/(Nσ). The patient's rows contribute u on one side and v on the other, any vectors in [0, d]^n, d = k/(Nσ). So the profile is the supremum over b, u, v and sets S of candidates of
P_{b+u}(S) − e^ε P_{b+v}(S), with P_c(S) = P(max_{i∈S}(c_i + Z_i) > max_{j∉S}(c_j + Z_j)).
A patient with fewer than k rows is a special case. Real scores are needed for attainment. With binary scores the possible b are a grid, and the formula is then only an upper bound.

Variant: score vectors n, n' ∈ ℝ^K with max_i |n_i − n'_i| ≤ Δ, noise N(0, σ²). Put s = 2Δ/σ.

## 2. Proof check

**(a) Patient scores.** Correct, for each S, both directions and each ε (in fact each multiplier λ ≥ 0). P_c(S) is nondecreasing in c_i for i ∈ S and nonincreasing for i ∉ S. So u = d·1_S maximises the first term and v = d·1_{S^c} minimises the second, at the same time and for each fixed b. No structure of S is used. Both directions are covered because S runs over all sets and the pair is unordered. S = ∅ and S = all give a value ≤ 0; this is the reason for the outer max with 0.

After this step the gain is P(W_b > −d) − λ P(W_b > d), where W_b = max_S(b_i+Z_i) − max_{S^c}(b_j+Z_j).

**(b) Baseline.** Correct. Let m = |S|, l = n − m. X = maximum of m standard normals; Y = −(maximum of l other standard normals). X and Y are independent.

1. *Quantile maps.* F(t) = ∏_{i∈S} Φ(t − b_i) and f is defined by F(f(x)) = Φ(x)^m. Then f(X) has the law of max_S(b_i+Z_i). Take h ≥ 0. `prod_Phi_shift_le` at the points f(x) − b_i gives F(f(x)+h) ≤ Φ(x+h)^m = F(f(x+h)). So f(x)+h ≤ f(x+h): f(x) − x is nondecreasing. Also Φ(t−L)^m ≤ F(t) ≤ Φ(t)^m, so f(x) − x ∈ [0, L]. By reflection the outside group gives g with g(y) − y nondecreasing and in [−L, 0].
2. So W_b has the law of X + Y + R, R = (f(X) − X) + (g(Y) − Y) ∈ [−L, L], nondecreasing in X and in Y.
3. *Only X and Y must have log-concave densities.* They are mφ(x)Φ(x)^{m−1} and lφ(y)Φ(−y)^{l−1}: yes. The maxima with unequal baselines need NOT have log-concave densities (two far baselines give two modes). A proof that replaces first one group and then the other group would therefore have a gap. The scouts' proof treats both groups at once and does not have this gap.
4. *Efron* (statement read in arXiv 1404.5886v1, Theorem 6.1): given X + Y = z, R is stochastically nondecreasing in z. Section 6.2 has an elementary proof.
5. r(z) = P(R > d − z | X+Y = z) is nondecreasing, and P(R > −d − z | z) ≤ P(R > −d − z | z+2d) = r(z+2d).
6. With p the density of X+Y, gain ≤ ∫ p(z)[r(z+2d) − λ r(z)] dz = ∫_0^1 [P(X+Y+2d ∈ R_u) − λ P(X+Y ∈ R_u)] du, R_u = {r > u}. Each R_u is a ray (or empty or everything). A ray that starts at c gives P(X+Y > c−2d) − λP(X+Y > c) = H_m(x+d) − λH_m(x−d) with x = d − c.
7. r(z) = 0 for z < d − L and r(z) = 1 for z > d + L. So c ∈ [d−L, d+L] and |x| ≤ L.

A stronger fact follows, which the notes do not state: for each b there is ONE x ∈ [−L, L] that is at least as bad for all ε together. Choose x with H_m(x−d) = P(W_b > d); then P(W_b > −d) ≤ H_m(x+d). (Neyman–Pearson with the increasing ratio p(z−2d)/p(z).)

**(c) Attained.** Yes. Baselines max(x,0) inside and max(−x,0) outside are in [0, L], and N − k rows with constant scores in [0,1] give them. The maximum over the compact interval exists by continuity. If the bracket is negative everywhere, equal data sets give 0. In the variant the supremum over t ∈ ℝ is attained and positive: the gain has nonpositive limits at ±∞, and it is positive somewhere, because H(t+s) ≤ e^ε H(t) for all t would contradict the Gaussian left tail.

**Numerical search** (own programs `scratch/night13/opus_s13_panel/core.py`, `run1.py` … `run6.py`; trapezoid rule on [−11, 16], step 0.01; `run1.py` repeats the first number with mpmath, and a simulation with 4·10⁶ draws gives 0.00443 ± 0.00026).

| Search | Runs | Largest excess over the formula |
|---|---|---|
| b, u, v all free in their boxes, n = 3, 4, 5, each event size, L-BFGS-B, 5 values of ε | 392 | 2.2·10⁻¹⁶ (n=3, m=1, d=2, L=0.3, ε=0.5) |
| One x for all ε, random and corner b, n = 3…7 | 53065 | 6.1·10⁻¹⁵ (n=4, m=2, d=0.3, all b equal) |
| Variant, free score pairs with sup-distance ≤ Δ, n = 3, 4, 5 | 313 | −4·10⁻¹³ |

All positive values are rounding errors. These are numerical tests, not certified enclosures.

**(d) Numbers.** n=8, N=10, k=2, σ=0.75, ε=1: 0.00448948, at m = 2 and x = −L = −1.0667, so the range bound is active. One-row curve at ε = 0.5: 0.00251785 (m = 2, x = −1.2); times 1 + e^{0.5} gives 0.00666908. Without the range the value would be 0.009034.

## 3. The source

The pages were read through a page tool that answers questions about the text, so formulas are as reported by this tool.

arXiv 2608.26324v1. Adjacent data sets differ in one individual's data. Δ_r is the supremum of |r̂_D(x,y) − r̂_{D'}(x,y)| over prompts, responses and adjacent pairs. Algorithm 1 draws y_1,…,y_n from a base policy that does not depend on D, adds noise to each reward, and outputs the response with the largest noisy reward (Gumbel in the main text).
**Lemma E.1.** Hypotheses: r̂_D(x,·) ∈ [0, R_max], sensitivity Δ_r, noise iid N(0,σ²). Conclusion: pure ε-DP with
ε = log( E[Φ(z − (R_max−2Δ_r)/σ)^{n−1}] / E[Φ(z − R_max/σ)^{n−1}] ), z ~ N(0,1). (26)
The paper takes this from Theorem 8 of arXiv 2402.06137 and does not claim that it is tight.

Differences of the scout's setting: fixed public list (the source draws the list from a policy and outputs a response; by conditioning the formula is an upper bound there, and equal responses can only merge outcomes); replacement of k rows with divisor N, i.e. Δ_r = k/N and R_max = 1 (the source has an abstract reward model trained on D); approximate privacy instead of pure privacy.

Nothing printed in Lemma E.1 is contradicted. In our notation (26) is ε* = log(H_1(−L+d)/H_1(−L−d)). At the parameters of (d), ε* = 1.1385712 from both formulas. The exact profile is 3.7·10⁻⁵ at 0.999·ε* and 0 at ε*. So the exact profile also shows that (26) cannot be improved for a fixed public list. The tool also reported that Appendix F.2 uses 2Δ_r/σ for ε; I did not check that part.

## 4. Prior art

- arXiv 2402.06137v2, Theorem 8 [read]: pure bound, bounded queries, all queries may change; the worst case is one low candidate against equal others. No (ε, δ) profile of the winner.
- arXiv 2402.06701v1, Theorems 3.2, 3.3, Corollary 3.4 [read]: upper bound m·δ(ε) with the additive profile at sensitivity 2 (1 if all scores move in one direction). Not exact.
- arXiv 2506.12553v2, Theorem 2 [read in part]: the winner inherits the guarantee of the full noisy vector.
- **arXiv 2605.29388, Appendix B [read in part]. The notes do not cite it for this point.** It gives a counterexample to a GDP claim for Gaussian arg-max selection. The scores are two-level: half of the 2N candidates high on one side, the other half high on the other side, under a per-coordinate bound Δ. This is our worst family with m = n/2. I could not read the end of the appendix. I saw no exact profile and no proof of optimality. A paper text must cite it for the example.
- arXiv 2503.10945, Section VI [read in part]: it calls a closed-form trade-off function or privacy profile for the general noisy-max mechanism an open problem. The present result answers one case (Gaussian noise, sup-norm sensitivity, one release). It is a finite maximum of one-dimensional integrals, not a closed form.
- arXiv 1909.13830 [abstract only]: explicit optimal δ for bounded-range (exponential) mechanisms; this is the Gumbel analogue.
- Library: `oneCountValues_isGreatest` (one changed count), `l2Values_isLUB_of_two_le` (L2 norm). Neither contains the sup-norm case.

Status: exact profile NOT FOUND, for both settings. Collision risk medium: each step is classical, the topic is active, and the worst family is already printed. Searches: arXiv and web by topic, Zenodo and GitHub by topic words only (no hit).

## 5. Importance

Yes, it matters. One patient changes the scores of all checkpoints on a private validation panel, and this is the case that the present library file excludes in its docstring. It applies to one release of the index only, with a fixed public candidate list. Repeated selection needs composition, and release of the score itself is not covered.

| n, N, k, σ, ε | exact (m, x) | group privacy from one row | Gaussian mechanism, full vector, d√n | no range |
|---|---|---|---|---|
| 8, 10, 2, 0.75, 1 | 0.004489 (2, −1.07) | 0.006669 | 0.0510 | 0.009034 |
| 2, 100, 5, 0.05, 1 | 0.2862 (1, −1.00) | 0.3405 | 0.2862 | 0.2862 |
| 4, 100, 5, 0.05, 1 | 0.4049 (2, −0.67) | 0.5074 | 0.5099 | 0.4049 |
| 8, 100, 5, 0.05, 1 | 0.5188 (4, −0.48) | 0.6913 | 0.7508 | 0.5188 |
| 32, 100, 5, 0.05, 1 | 0.7008 (17, −0.34) | 1 | 0.9924 | 0.7008 |
| 8, 100, 5, 0.1, 1 | 0.1295 (4, −0.96) | 0.1458 | 0.2862 | 0.1295 |
| 8, 1000, 10, 0.02, 0.5 | 0.2447 (4, −0.47) | 0.2641 | 0.4001 | 0.2447 |
| 64, 200, 5, 0.05, 1 | 0.3039 (35, −0.52) | 0.3692 | 0.9267 | 0.3039 |

Smallest σ/Δ for (1, 10⁻⁵), no range:

| K | winner only | full score vector |
|---|---|---|
| 2 | 5.276 | 5.276 |
| 4 | 6.217 | 7.461 |
| 8 | 6.908 | 10.552 |
| 32 | 7.956 | 21.104 |

So the noise is 35 % less at K = 8 and 62 % less at K = 32. Against group privacy the gain is small (7 % to 33 % in δ in the rows above where that bound is below 1). For K = 2 there is no gain over the full vector.

**No bound is uniform in K.** For fixed Δ/σ > 0 and ε the profile tends to 1 for K → ∞. Reason: with j = l → ∞ the difference of the two maxima tends to 0 in probability (Gaussian maxima concentrate), so at t = −Δ/σ the two terms tend to 1 and 0. The convergence is slow: at Δ/σ = 0.25, ε = 0.5 the lower bounds are 0.054, 0.133, 0.213, 0.283, 0.343 for K = 8, 64, 512, 4096, 32768. This contrasts with one changed count, where the K-uniform value is δ(ε; Δ/σ).

If all scores move in the same direction (one patient added, fixed divisor), replace 2Δ/σ by Δ/σ. The same proof applies: raise S and leave the others.

## 5b. The variant without a range (coordinator's addition)

(i) **Correct.** H_{j,l}(t) of that note equals H_m(t) with m = j, n − m = l. With t = x − d and d = Δ/σ the two formulas are the same, and x runs over ℝ. The proof of Section 2 applies without step 7. At Δ/σ = 0.25, K = 8, ε = 0.5 the bounded formula gives 0.034770 (L = 0), 0.049546 (L = 0.5) and 0.0536404760 for L = 1, 2, 3, 4, 6, because the best point is j = 4, x = −0.95564. For K = 2 it gives the known value δ(ε; √2Δ/σ) (0.0159541212, both ways).
(ii) **It is the better Lean target.** It has fewer parameters, no divisor, no active end point, and it fits next to `oneCountValues_isGreatest` and `l2Values_isGreatest`. It covers the panel as an upper bound with Δ = k/N. The bounded formula adds only the range of c in step 7; it can be a later corollary.
(iii) Minimum deliverable: Section 6.1.

Check of the one-day fallback: sets of size 1 and K−1 alone give 0.02363984 (K=3, equal to the exact value), 0.0274234 against 0.0322468 (K=4), 0.0334884 against 0.0536405 (K=8). So the fallback formula is exact for K ≤ 3 and only a lower bound for K ≥ 4.

## 6. Lean targets

### 6.1 Minimum deliverable (recommended first; about 200 to 350 lines; no Efron)

    def supValues (K : ℕ) (σ Δ ε : ℝ) : Set ℝ :=
      {x | ∃ n n' : Fin K → ℝ, (∀ i, |n i - n' i| ≤ Δ) ∧ x = winnerDelta σ ε n n'}

    theorem supValues_isGreatest_small {K : ℕ} (h2 : 2 ≤ K) (h3 : K ≤ 3) {σ Δ ε : ℝ}
        (hσ : 0 < σ) (hΔ : 0 < Δ) (hε : 0 ≤ ε) :
        IsGreatest (supValues K σ Δ ε) (referenceProfile (K - 1) σ σ (2 * Δ) ε)

    theorem referenceProfile_mem_supValues {K : ℕ} (h2 : 2 ≤ K) (hσ) (hΔ) (hε) :
        referenceProfile (K - 1) σ σ (2 * Δ) ε ∈ supValues K σ Δ ε

*Proof.*
1. `winProb σ (n + c) j = winProb σ n j` for a constant c (the defining set does not change).
2. If n_a − n_j ≤ q_a − q_j for all j then winProb σ n a ≤ winProb σ q a (inclusion of the defining sets).
3. Lower bound, any K. `oneCountValues_isGreatest` with 2Δ gives q, q' with q' = q + Pi.single a e, |e| ≤ 2Δ, and winnerDelta = referenceProfile (K−1) σ σ (2Δ) ε. Put n = q and n' = q' − e/2 (constant shift). Each coordinate of n' − n is ±e/2, so the distance is ≤ Δ. Step 1 keeps winnerDelta.
4. Upper bound. Take the set A of `winnerDelta_isGreatest`. If A = ∅ or A = univ the value is ≤ 0 (`sum_winProb`, e^ε ≥ 1), and referenceProfile ≥ 0 (it is winnerDelta of a pair, and the empty set gives 0). For K ≤ 3 each other A is {a} or {a}ᶜ.
5. A = {a}: q = n' + Pi.single a (2Δ). Then n_a − n_j ≤ (n'_a + Δ) − (n'_j − Δ) = q_a − q_j. By step 2, P_n(a) − e^ε P_{n'}(a) ≤ P_q(a) − e^ε P_{n'}(a) ≤ winnerDelta σ ε q n' ≤ referenceProfile (K−1) σ σ (2Δ) ε, by `OneCountAdj (2Δ) q n'`.
6. A = {a}ᶜ: q = n' − Pi.single a (2Δ). Then P_n(a) ≥ P_q(a), so P_n(A) = 1 − P_n(a) ≤ 1 − P_q(a) = P_q(A), and the same bound holds. ∎

Steps 1 to 5 also prove, for EVERY K, the exact bound for the probability of one named candidate and of its complement. This is a useful separate theorem.

### 6.2 Full theorem (second; about 900 to 1400 lines; more than one day is likely)

    noncomputable def groupWin (j l : ℕ) (t : ℝ) : ℝ :=
      ∫ z, Phi (z + t) ^ l ∂(law of the maximum of j standard normals)   -- density j φ Φ^(j-1)

For K ≥ 2, σ > 0, Δ > 0, ε ≥ 0:
IsGreatest (supValues K σ Δ ε) (max over 1 ≤ j < K of ⨆ t, groupWin j (K−j) (t + 2Δ/σ) − e^ε groupWin j (K−j) t).

*Proof without conditional laws.* λ = e^ε, s = 2Δ/σ, j = |S|, l = K − j, a(x) = jφ(x)Φ(x)^{j−1}, c(y) = lφ(y)Φ(−y)^{l−1}.

**Lemma A (coupling; replaces Efron).** Let z ≤ z', h = z' − z, α(x) = a(x)c(z−x)/p(z), β(x) = a(x)c(z'−x)/p(z'), p(z) = ∫a(x)c(z−x)dx. Let E, E' be measurable with: x ∈ E and x ≤ x' ≤ x+h imply x' ∈ E'. Then ∫_E α ≤ ∫_{E'} β.
Proof.
 1. For h ≥ 0, a(x+h)/a(x) and c(y+h)/c(y) are nonincreasing (`hratio` inside `powerTangent`; `cdfRatio_anti`; for c use y ↦ −y).
 2. So β/α is nondecreasing: put y = z−x in c(y+h)/c(y).
 3. And β(x+h)/α(x) = const·a(x+h)/a(x) is nonincreasing.
 4. If β/α is nondecreasing, then F_β ≤ F_α: F_β(t)(1−F_α(t)) = ∬_{x≤t<y} β(x)α(y) ≤ ∬_{x≤t<y} α(x)β(y) = F_α(t)(1−F_β(t)). In the same way step 3 gives F_α(x) ≤ F_β(x+h).
 5. F_β is continuous and strictly increasing from 0 to 1. Put τ = F_β⁻¹∘F_α. Then x ≤ τ(x) ≤ x+h, and τ maps the law α to the law β (check on the sets (−∞, y]).
 6. α(E) ≤ α(τ⁻¹E') = β(E'). ∎

**Lemma B.** The maps f, g of Section 2, step 1: continuous, strictly increasing, f − id and g − id nondecreasing (`prod_Phi_shift_le`, strict monotonicity and limits of Φ).

**Main step.** After the monotone step (move S up by Δ and Sᶜ down by Δ from n'), the gain is ≤ P(W > −s) − λP(W > 0), W = f(X) + g(Y). For real z, w let E(z,w) = {x : f(x) + g(z−x) − z > −w}, r(z) = α_z(E(z,z)).
 1. If x ∈ E(z, z+s) and x ≤ x' ≤ x+s then x' ∈ E(z+s, z+s): the residual is nondecreasing in x and in y, and z+s−x' ≥ z−x. Lemma A: α_z(E(z,z+s)) ≤ r(z+s).
 2. For z ≤ z', E(z,z) and E(z',z') satisfy the hypothesis with h = z'−z. So r is nondecreasing.
 3. Substitution (x,y) → (x, x+y) and Fubini: P(W > −s) = ∫p(z)α_z(E(z,z+s))dz ≤ ∫p(z)r(z+s)dz and P(W > 0) = ∫p(z)r(z)dz.
 4. Write r(z) = ∫_0^1 1[r(z) > u]du and use Fubini. For each u the set {r > u} is ∅, ℝ, or a ray from some c up to one point. The inner value is ≤ 0, equal to 1−λ ≤ 0, or P(X+Y > c−s) − λP(X+Y > c) = groupWin j l (s−c) − λ groupWin j l (−c). Each is ≤ the claimed maximum, which is ≥ 0 by the limit t → −∞.
 5. Attainment: n' = (σt on S, 0 outside), n = n' + Δ on S and n' − Δ outside. The maximum over t exists by `peakOfLimits` with a positive value from `grows` (or a direct tail argument). ∎

**Lemmas that help.** `StoppingTimeOnly.lean`: `prod_Phi_shift_le` (main input of Lemma B), `strictMono_add_ratio`. `FixedNoisyReference.lean` (many are private and must be made visible or copied): `cdfRatio_anti`, `powerTangent` (its `hratio` is step 1 of Lemma A), `productReal`, `drawBox`, `insideTop`, `topContinuous`, `classified`, `equalWin`, `peakOfLimits`, `Hcontinuous`, `Hlimit`. `GaussianWinnerSup.lean`: `winnerDelta_isGreatest`, `argmax_law_eq_winProb`, `oneCountValues_isGreatest`. `GaussianVote.lean`: `sum_winProb`.

**Risk.** Lemma A steps 4 and 5 (about 200 lines) and the law of the group maximum with its density (about 200 lines). The line counts are my estimates; nothing was compiled.

### 6.3 Other reductions that I considered
- L = 0 (k = N): only step (a) and the law of the winner group for equal means; easy, but narrow: a panel with one patient.
- Upper bound without sharpness: no saving, because the upper bound is the hard part.
- Bounded formula: 6.2 plus the range of c in Section 2, step 7 (about 100 lines more).

### 6.4 Ranking
1. Section 6.1 (one day, low proof risk, useful, extends the one-count theorem to a patient who changes all scores).
2. Section 6.2 (strongest result; start it only after 6.1).
3. Bounded panel formula as a corollary of 6.2.

## 7. Remarks on the two notes
- Both proofs are correct. The common points that a formal proof must add: measurability of the conditional probability (avoided above), and the case where a level set of r is empty or all of ℝ.
- units2 note, "a+b ∈ [−L, L]" and thresholds in [d−L, d+L]: correct.
- Neither note says that the profile tends to 1 with K, or that sets of size 1 are not the worst for K ≥ 4.
- Both omit arXiv 2605.29388, Appendix B, and arXiv 2503.10945, Section VI.

## 8. Not read
The end of Appendix B of arXiv 2605.29388; Appendix C.3 of 2506.12553; the body of 1909.13830; Efron's original paper; 1707.04472; 2509.08804; all PDFs; OpenReview, ePrint, Project Euclid, Google Scholar. No systematic list of citing works. The pith.science page of 2608.26324 has no review and does not mention Lemma E.1.
