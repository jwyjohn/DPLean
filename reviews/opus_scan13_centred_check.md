# Referee check of round 13: centred scores and ranking for comparison graphs (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that chose the targets and coordinates this work. The candidates under review came from a search by a different model (gpt-6.3-astra); the Lean proofs were written later by that model. The work belongs to round 15; the title and the file name keep the numbering of round 13. The scouting notes and brief files that the review names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. A short list of the claims is `reviews/claims_scan15.md`; the claim names of the review differ from the theorem names of the final text (section 3.17 of `README.md`). Claims that are not in the final text were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan13_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. Where the review reads the code of a public program, that is the reviewer's reading of the source pages (the program was not run); this repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

Files: `scratch/night13/opus_s13_centred/` (`own_derivation.md`, `enum1.py`, `fit1.py`, `rank1.py`, `order1.py`, `strict.py`, `telescope.py`).
Order kept: own derivation, then sources, then own programs, then the scout's note and script. The programs `order1.py`, `strict.py` and `telescope.py` came after the note.
Sources were read through a page reader that returns summaries, not line by line.

## 1. Verdict

| Claim | Correct | Prior art | Importance |
|---|---|---|---|
| A. Centred scores, fixed schedule: pure ε-DP iff B(G)/l ≤ ε | Yes, exact, for every schedule, every γ > 0, both parities, parallel edges | PARTLY KNOWN; graph formula NOT FOUND | Small to medium |
| B. Ranking alone: B(G)/l is the least bound uniform over public backgrounds | Yes, as a supremum over multigraph schedules | PARTLY KNOWN; statement NOT FOUND | Small |

I found no error in the scout's proof. Four facts are missing in the note:

1. **For a fixed finite schedule the ranking costs strictly less than B(G)/l** (if B > 0). The supremum in B is not attained.
2. **B needs repeated comparisons of a pair.** Mechanism (3.1) of 2611.13485v1 has at most one outcome per pair. With n models there are then finitely many schedules, so by fact 1 the uniform ranking cost inside the source's own model is strictly below B(G)/l.
3. **Most units gain nothing.** B(G) = 2·maxCut(G) as soon as some largest cut can be balanced with models that the unit does not touch. A unit that sees few of many models has no saving.
4. The saving factor 2·maxCut/B is always below 2 (Section 5).

It is more than a remark, but it is a small completion of the library file. It is not a separate main result.

## 2. Printed statements (HTML only)

**2611.13485v1.** Each pair {i,j} is observed with public probability p and has one outcome. Edge adjacency: one Z_ij differs (presence or outcome).
Mechanism (3.1): unconstrained minimiser of L_n(θ) + (γ/2)‖θ‖² + wᵀθ with independent Laplace(0, λ) coefficients.
Lemma 1: the unconstrained fit equals the sum-zero fit minus (w̄/γ)·1. So all score differences agree. Centring is called post-processing.
Proposition 1: λ > 8/ε and γ > 1/ε give (ε,0) edge DP; ranks inherit it. No smaller cost after centring is stated. User-level privacy with repeated pairs is future work.

**2507.09388v1.** Proposition 3.1: λ ≥ 8Lκ₁/ε and γ ≥ 8Lκ₂/ε give individual DP for L comparisons. A sufficient bound. No graph dependence, no centred sensitivity, no exact cost seen.

## 3. Claim A: own proof

Write v = S(y) − W for the noisy coefficient, d for the change of S(y), C for centring, g for the map from v to the fit.

1. **Fit.** The loss depends on differences only. Replacing θ by Cθ keeps the loss and ⟨Cv,θ⟩ and does not increase ‖θ‖. By uniqueness g(Cv) has mean 0. Also g(v + t1) = g(v) + (t/γ)1. So the centred fit is g(Cv). g is injective and measurable. The release is therefore equivalent to Cv, for each γ > 0.
   The mean of the fit is −mean(W)/γ. It contains no data. Its release still costs privacy, because it is correlated with the noise in the other coordinates.
2. **Upper bound.** C(W) and C(W + t1) are equal. So the loss is at most min_t ‖d − t1‖₁/l = ‖d − median‖₁/l = max{s·d}/l over balanced s. And s·d = Σ_e c_e(s_a − s_b) ≤ Σ_e|s_a − s_b| ≤ B.
3. **Lower bound (shorter than the scout's; no matched pairs, no tail integral).** Let s attain B. Set c_e toward the larger sign, so s·d = B. As Σs = 0, s·v is a function of Cv. Let F(t) = P(s·W ≥ t).
   Pure ε-DP on half spaces gives F(t) ≤ e^ε F(t + B) for all t. Iterate: F(0) ≤ e^{mε}F(mB). For 0 < λ < 1/l Markov's inequality gives F(mB) ≤ K_λ e^{−λmB}, with K_λ = Π_v E e^{λ s_v W_v} finite because |s_v| ≤ 1.
   F(0) ≥ 1/2. Let m → ∞: ε ≥ λB. Let λ → 1/l: ε ≥ B/l. ∎

This proof uses only the fixed schedule, so the words "every fixed schedule" are right.
The same argument with linear programming duality gives the exact cost min_{k ∈ ker A}‖d − k‖₁/l for any linear image A of independent Laplace noise.

**Not attained.** The density ratio of the centred noise is strictly below e^{B/l} at every point if B > 0. Reason: equality in |x_i − d'_i| ≥ |x_i| − |d'_i| would be needed for almost every common shift. It fails for large positive or large negative shifts.
Pure DP at ε = B/l still holds, so the least parameter is exactly B/l.

**The scout's proof.** Each step checked: win-count form, both directions of the projection, median, matched pairs, H(t) = (2 + t/l)e^{−t/l}/4, limit of the product. Correct. a_ij ≥ 0 follows because s is optimal for the chosen d; the note does not say why.

## 4. Claim B

Upper bound: a ranking is a function of centred scores.
Lower bound in the note: fill the schedule to R comparisons for each pair. The public objective is then symmetric, so the fit has the same order as the noisy win counts. This step is correct and exact for each R, not only in the limit.
My first derivation used a linear limit; the scout's step is better.

**Strictness for one schedule.** There are finitely many rankings. Each has positive probability under both label vectors. By the strict pointwise bound each probability ratio is below e^{B/l}. So the largest one is below it too.

**Star.** One pair is enough: d = 7 at the centre and −1 at each leaf for n = 8. The pair (centre, leaf) has d_i − d_j = 8 = B. So one released order of the reference against one model already has the full cost B/l in the limit.

## 5. How large is the gain?

| Unit graph on n models | 2·maxCut | B | factor |
|---|---|---|---|
| star on all, n = 4 / 5 / 8 / 9 | 6 / 8 / 14 / 16 | 4 / 5 / 8 / 9 | 1.50 / 1.60 / 1.75 / 1.78 |
| complete graph, n = 2..9 | 2⌊n²/4⌋ | the same | 1 |
| two references against six, n = 8 | 24 | 16 | 1.50 |
| three against five, n = 8 | 30 | 24 | 1.25 |
| star with 7 leaves, n = 14 | 14 | 14 | 1 |

* Star with k leaves on n models, n even: B = 2·min(k, n/2). A gain needs a reference compared with more than half of all public models.
* Random units with L distinct pairs (300 each): (n,L) = (8,3), (10,5), (12,6): no gain in any draw. (8,7) and (8,14): gain in 12 % of draws, mean factor 1.02 and 1.01.
* Bound, by averaging over balanced s: B ≥ |I|·n/(n−1) for even n and |I|(n+1)/n for odd n (distinct endpoints). With maxCut ≤ |I| the factor is at most 2(n−1)/n for even n, attained by the star, and at most 2n/(n+1) for odd n.
  For odd n the star gives 2(n−1)/n. It was the best of all simple graphs with at most 8 edges for n = 5 and the best of 200,000 random graphs for n = 7. Not proved.
* Adding public models that the unit does not touch can raise B up to 2·maxCut. A public list of candidate models should be short.
* Gaussian noise: centring gives no gain, because d is orthogonal to 1.

Use: a design in which each patient or clinician compares one reference model with all others. There the scale falls by almost one half with no loss of information on differences. For ordinary votes on few pairs the result says that centring does not help.

## 6. Own numbers

* `enum1.py`: 1,383 graphs (all simple graphs with at most 8 edges for n ≤ 5; 300 random multigraphs with loops, parallel edges and untouched models, n ≤ 7), all changes in {−1,0,1}: largest median cost = B, 0 mismatches.
* `fit1.py`, true logistic fit: centred fit unchanged under a common noise shift (error 4e-15). Exact log density ratio of the centred fit at θ = R·s, l = 1: star n = 4: 3.144, 3.868, 3.986, 3.9986, 3.99986 for R = 1..10⁴ (limit 4; full vector 6). With four background comparisons: the same limit. Star n = 5: limit 5 (full 8). Random search over 20,000 points: never above 4, up to rounding.
* `rank1.py`, ranking from true fits, importance sampling, l = 1 (relative errors 0.5 to 1.7 %): n = 4: 2.94, 3.63, 3.77, 3.86, 3.91 (limit 4). n = 5: 3.55 to 4.94 (limit 5). n = 3: 2.13 to 2.99 (limit 3). Always below the limit, as Section 4 says.
* `order1.py`: 3,000 true fits on complete schedules: order of fit = order of noisy counts, 0 mismatches. A first version of this test failed because I passed win counts where the program expects signed label sums; corrected.
  Star n = 8, l = 8, R = 2, direct simulation with true fits: 0.1632 and 0.3281 against the formula 0.1629 and 0.3248.
* `telescope.py`: the background family of T2 below, 500 random multigraphs, exact integer identities: all pass.
* Scout's numbers reproduced: 5,127 / 345,323 / 449 (his script) and 0.98887 (my formula). The scout did not fit the logistic model; `fit1.py` and `rank1.py` close this gap.

## 7. Prior art

* KNOWN: translation of the fit by the noise mean (Lemma 1 of the source); median as the least L1 shift; privacy of projected noise by post-processing (2108.11527, Corollary 17: same ε, full L1 sensitivity, no exactness).
* Close: 2410.17468 treats sensitivity spaces without full rank and projected noise (Propositions 32 and 34). No quotient norm or exact cost for projected Laplace noise seen. 1904.12773 releases gaps of noisy maxima; an upper bound only.
* The quotient norm statement for a linear image of Laplace noise is elementary. I expect that it exists somewhere; I did not find it.
* The formula with balanced cuts and the ranking supremum: NOT FOUND in searches on Bradley-Terry, bisection, max cut, centred scores, projected Laplace, annotator privacy, leaderboards, Zenodo, GitHub, pith.science. Absence in search is not a proof.
* The library docstring and the round 13 leaderboard review already state that centring can reduce the cost, with the star on four models as example.

Status PARTLY KNOWN is right. Collision risk medium: the source names the user level as future work and has Lemma 1.

## 8. Lean ranking

1. **T1, centred scores.** Recommended, as an extension of `ComparisonGraphLaplace.lean`. My guess is 200 to 350 lines, less than the scout's 500 to 900, because the proof below has no matched pairs and no tail integral.
2. **T3, corollaries** (star, no gain with enough untouched models, complete graph). Short; they carry the practical message.
3. **T2, ranking.** Optional. Only with the words "supremum over multigraph backgrounds".

### T1

Definitions. `V`, `ι` finite, `V` with decidable equality, `a b : ι → V`, `I : Finset ι`.
`sgn S T v = 1` on S, `−1` on T, `0` elsewhere. `balancedCut a b I` = sup over pairs (S,T) of disjoint finite sets with S.card = T.card of Σ_{e∈I} |sgn (a e) − sgn (b e)|, as a natural number.
This equals the scout's B: a convex function on {|s_v| ≤ 1, Σs = 0} is largest at an extreme point, and those have ⌊n/2⌋ signs of each kind. The equality is not needed for T1.
`centre x v = x v − (Σ x)/card V`. `centredLaw l y = (ridgeLaw a b hγ l y).map centre`.

Statement. Hypotheses: `0 < γ`, `0 < l`, `ε : ℝ`. No condition on endpoints, on the size of I or on the background:
`DP (LabelAdj I) (Curve.pureDP ε) (centredLaw …) ↔ (balancedCut a b I : ℝ) / l ≤ ε`.

Proof.
1. *Transfer.* v = W − S(y) (library sign). By `ridge_min_unique`, g(centre v) is fixed by `centre` and centre(g v) = g(centre v). For the second fact expand the objective for v + t1 at η − (t/γ)1 (library sign): it is the objective for v at η plus a constant. So `centredLaw` is the image under g of the law of centre v. g is injective (`minimiser_injective`) and measurable (`measurable_ridge_min`). Use `exists_recover` and `indist_map_iff_of_recover`, as in `ridgeLaw_dp_iff`.
2. *Median.* For d : V → ℝ there are c and disjoint S, T of equal size with Σ_v|d v − c| = Σ_S d − Σ_T d. Sort d along an equivalence with `Fin n` (`Tuple.sort`, or the private `refine_order`), take T the lowest ⌊n/2⌋, S the highest ⌊n/2⌋, c the value at position ⌊n/2⌋.
3. *Upper bound.* d and d − c1 have the same centred image. `profile_zero_iff` (or `laplace_shift_indist` per coordinate) gives cost Σ|d v − c|/l; `DP.postprocess` with `centre`. By `shift_sum`, Σ_S d − Σ_T d = Σ_e c_e(sgn(a e) − sgn(b e)) ≤ balancedCut, as |c_e| ≤ 1.
4. *Lower bound.* Take an optimal (S,T), s = sgn. y e = true iff s(b e) ≤ s(a e), z = the complement of y on I (`realize_signs`). Then s·(S(y) − S(z)) = B. s·centre x = s·x, because Σs = 0. With F(t) = lapVec l {w | t ≤ s·w}, DP on the half spaces gives F(t) ≤ e^ε F(t + B).
5. Induction: F(0) ≤ e^{mε}F(mB).
6. For 0 < λ < 1/l: F(mB) ≤ e^{−λmB}Π_v∫e^{λ s_v x}dLap (Markov). Each factor is finite: the density is at most e^{−(1/l − λ)|x|}/(2l). Product: `lapVec_eq_pi` and `integral_fintype_prod_eq_prod`.
7. F(0) ≥ 1/2 by the symmetry w ↦ −w (or F(0) > 0 from an orthant).
8. If ε < λB, step 5 fails for large m. So λB ≤ ε for all λ < 1/l. Let λ → 1/l.

Minimum deliverable: steps 2 to 8 for the law of `centre (W − S(y))`. Then step 1 for the fit.
Private in the file and needed: `shift_sum`, `scores_diff`, `realize_signs`, `refine_order`. Work in the same file or make them public. I found no moment generating function for the Laplace law in the parts of the library that I searched.

### T3

* `balancedCut ≤ 2·maxCut`: |s_a − s_b| is the sum of the crossings of the cuts S and Tᶜ.
* Equality if some largest cut (S, Sᶜ) becomes balanced after moving vertices that no comparison of I touches; for odd card V one such vertex gets sign 0.
* Star on all of V (one comparison of the centre with each other model): value card V. Upper bound: if the centre has sign +1, the sum is 2|T| + (number of zeros other than the centre) = card V, because |S| = |T|. For centre sign 0 the sum is |S| + |T| ≤ card V.
* Complete graph: 2⌊n²/4⌋, from `maxCut_allPairs` and a balanced witness.

### T2

Statement. Fix V, γ > 0, l > 0, a finite multigraph (I, a, b) with a e ≠ b e. For real ε: [for all finite public backgrounds with fixed labels, the map to the order relation (i,j) ↦ (θ_j < θ_i) is ε-pure DP when only I changes] ↔ balancedCut/l ≤ ε.

Proof. (⇐) T1 and `DP.postprocess`. (⇒)
1. On a schedule with exactly R comparisons for each pair, θ_i > θ_j iff the noisy win count of i is above that of j. If θ_i > θ_j then Σ_k R·σ(θ_i − θ_k) + γθ_i is strictly larger than the same sum for j; these sums are the noisy counts. Equal scores give equal counts.
2. Background number m: 2m + 1 copies of I with the labels against s, and an even, equally split number of further comparisons, up to an even R ≥ (2m + 2)·(largest multiplicity). Up to a constant vector the win counts are −m·d if the unit votes for s and −(m + 1)·d if it votes against s.
3. Match S with T. Let A_m = {Z_i − Z_j > m(d_i − d_j) for all matched pairs}, p_m = P(A_m). DP of background m gives p_m ≤ e^ε p_{m+1}. The unfavourable law of background m equals the favourable law of background m + 1.
4. Sum over the pairs: A_m ⊆ {s·Z ≥ mB}. So p_m ≤ K_λ e^{−λmB}. p_0 > 0. End as in T1, steps 5 to 8. ∎

This again needs no tail formula. The text must say: repeated pairs are needed, and for one fixed schedule the ranking cost is strictly smaller.

## 9. Not read, not checked

Supplement of 2611.13485 (proof of Proposition 1); the last part of 2507.09388, 2410.17468 and 1904.12773; PDFs, OpenReview, Google Scholar, ePrint, Project Euclid. The proof of Proposition 3.1 was not seen.
Approximate DP after centring, adaptive schedules, private assignments and the exact ranking cost of one given schedule are open here. No Lean code was compiled; line counts are guesses.
