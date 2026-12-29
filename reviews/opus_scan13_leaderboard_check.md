# Referee check of round 13: patient-level privacy of Bradley-Terry leaderboard scores with Laplace perturbation (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that chose the targets and coordinates this work. The candidates under review came from a search by a different model (gpt-6.3-astra); the Lean proofs were written later by that model. The work belongs to round 14; the file name keeps the prefix of round 13. The scouting notes and brief files that the review names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. A short list of the claims is `reviews/claims_scan14.md`; the claim names of the review differ from the theorem names of the final document `docs/高斯胜者的精确曲线、排行榜、检索过滤器、接连的批与图训练的裁剪.md`. Claims that are not in the final document were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan13_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. Where the review reads the code of a public program, that is the reviewer's reading of the source pages (the program was not run); this repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

Own folder: `scratch/night13/opus_s13_leaderboard/`. The printed statements and my derivation were written (`printed_and_derivation.md`) before the scout's note was opened. The scout's scripts were not opened.

## 0. Verdict

| Claim | Correct? | Prior art | Collision risk |
|---|---|---|---|
| L1. The release has the same privacy curves as the Laplace vector shifted by the label change; factor 1 | yes, re-derived and tested | KNOWN technique; the Gaussian version is already in this library | - |
| L2. Exact profile = max over total orders of the profile at the shift d_π | yes, two proofs, exhaustive tests | PARTLY KNOWN: direct corollary of log-concavity and the classical vertices of the graphical zonotope; this statement NOT FOUND | medium |
| L3. Pure parameter 2·MaxCut(G)/λ | yes, short proof, tested | PARTLY KNOWN (elementary); NOT FOUND in this form | medium |
| L4. The best order can change with ε | yes, reproduced; smallest example has 4 models | NOT FOUND | low |
| L5. The paper is contradicted | no, and the scout does not claim it. The result extends the paper | - | - |

Overall: correct. It is a small exact answer. Importance: medium (the scout says high).

## 1. The source, as printed

arXiv 2611.13485v1 (only v1 is listed), HTML read around Section 2, (3.1), Proposition 1, (4.1) and the discussion.

* Data: for each unordered pair i<j at most one comparison. Z_ij is 0, 1 or "none".
* Mechanism (3.1): θ~ = argmin over all of R^n of L_n(θ) + (γ/2)|θ|² + wᵀθ. L_n is the summed logistic loss. The w_i are independent Laplace(0, λ), λ is the scale. γ > 0. The full vector θ~ is the private release. The centred vector is post-processing.
* Adjacency (Definition 2): exactly one coordinate Z_ij differs. This includes addition, removal and change of the outcome. The unit is one comparison.
* Proposition 1: if λ > 8/ε and γ > 1/ε, then θ~ is (ε,0)-edge DP. The intervals, the rank sets and the top-K decisions are too.
* The proof is in a supplement. The HTML does not contain it. Not read.
* User-level privacy, with repeated evaluations of one pair, is named as future work.

Differences of the scout's setting: (a) the comparisons and their owners are public and fixed, only labels change; (b) one unit owns many comparisons; (c) repeated pairs are allowed.
Point (a) is weaker than the paper's adjacency. Points (b) and (c) are extensions. No printed statement is contradicted.

For one label and a fixed graph, the exact pure cost is 2/λ. The printed λ = 8/ε then gives a cost of ε/4. This is not a complete comparison, because the printed adjacency also protects presence. See Section 5.

## 2. The reduction (L1)

For a comparison of i and j with label y (1 if i wins) the loss is log(1 + e^{θ_i−θ_j}) − y(θ_i − θ_j).
So L_n(θ) = Φ(θ) − s_Dᵀθ. Φ does not depend on the labels, and s_D = Σ y·(e_i − e_j).
The first-order condition is H(θ~) = s_D − w with H = ∇Φ + γ·id. H is continuous and strongly monotone, so it is a homeomorphism of R^n. Hence θ~ and s_D − w determine each other by continuous maps. The noise is symmetric. So all privacy curves of θ~ are those of p against p(· − v), with

v = s_D − s_D' = Σ over the changed comparisons of (e_winner − e_loser), winner in D.

The factor is 1. (With the symmetric label ±1/2 the same v results.) For a pair (D, D') that disagrees on F ⊆ G, v is an orientation of F only. A full reversal gives an orientation of G. So the set of shifts is {Σ_e c_e(e_i − e_j), c_e ∈ {−1,0,1}}. The scout's "order and its reverse" is a pair of data sets: D follows π, D' follows the reverse.

Test: 50 random pairs with a numerical solver, 4 models, a repeated pair. θ~(D', w + s_D' − s_D) = θ~(D, w) up to 8e-8.

## 3. Why total orders are enough (L2)

**Proof A (mine, layer cake).** δ = 1 − ∫ min(p(x), e^ε p(x−v)) dx for ε ≥ 0. Fix a line in the direction e_i − e_j. On this line p is even and unimodal in x_i − x_j, because |a|+|b| = max(|a+b|, |a−b|). The second function is also even and unimodal, about the centre v_i − v_j. For each level the two superlevel sets are intervals with these centres. Their overlap does not increase if |v_i − v_j| increases and v_i + v_j is fixed. So δ does not decrease.
Now take a maximiser v with the largest |v|₂. If a comparison is unused, or points to the coordinate that is smaller or equal without it, change it. Then δ does not decrease and |v|₂² strictly increases. This is a contradiction. So every comparison points to the strictly larger coordinate, and the orientation follows a total order.

**Proof B (scout, reflection).** I checked each step: the map R has volume factor 1, it exchanges the two shifted densities, the two inequalities hold on x_i − x_j ≤ r (they need r ≥ 0, which is true), and the moves have t = 1 or 2. Correct. The scout's stronger sentence is also correct: for each label change there is one order that is at least as bad at all ε at the same time.

**Proof C (shortest, classical parts).** min(p(x), e^ε p(x−v)) is log-concave in (x, v). By Prékopa its integral is log-concave in v. So δ is quasi-convex in v, and its maximum over the zonotope Σ[−1,1](e_i−e_j) is at a vertex. The vertices are the acyclic orientations (classical). This shows that the depth is low. It works for each log-concave noise law. It gives an order for each fixed ε, not one order for all ε.

**Repeated pairs and weights.** Treat each copy as its own edge. All copies of a pair follow the order. For public weights u_e > 0 in the loss, use c_e ∈ {−u_e, 0, u_e}; the moves have t = u_e or 2u_e. The proof does not change. The cut becomes the weighted cut.
**Other noise.** Proof A needs only a permutation-invariant density with convex superlevel sets. Gaussian noise is included; there only |v|₂ matters.

**Exhaustive test (own program).** Every pattern c_e ∈ {−m..m} against every order. The loss law is convolved with rounding down and up, so each value has a bracket.
* 31 graph classes without isolated vertices, 2 to 5 models, at most 8 comparisons, λ ∈ {2, 8}, five values of ε: 0 violations. The best order changed with ε in 11 of 62 cases.
* 264 multigraphs with 2 to 4 models, at most 4 pairs, multiplicities 1 to 3: 0 violations.
* In every case the largest L1 norm was exactly 2·MaxCut, both over all patterns and over orders.
* Second method: Monte Carlo with 4 million draws at four shifts. All agree with the brackets within 2.5 standard errors.
The violation test compares bracket midpoints with tolerance 1e-9. It is a numerical test, not a certificate.

**Smallest example found for L4.** Four models, all pairs but one ("K4 minus an edge"), λ = 8. At ε = 0 the best sorted |shift| is (3,2,2,1) with δ ≈ 0.20576. At ε = 0.3125 it is (3,3,0,0) with δ ≈ 0.10859. At ε = 0.625 it is (3,2,2,1) again. The first shift has L1 norm 8 = 2·MaxCut (pure cost 1). The second has L1 norm 6 (pure cost 0.75), and it is still worse at ε = 0.3125. This is smaller than the scout's six-model example.

**The scout's numbers.** All reproduced: δ(1) in [0.136395, 0.136414] for four models, all pairs, λ = 4 (scout 0.136405). Six models without (0,3), (0,5), (2,4), λ = 10: (5,4,4,2,1,0) with 0.29605 at ε = 0, and (4,4,4,3,2,1) with 0.14131 at ε = 1/2. The search over all 3^12 patterns gives the same winners. Pure cost 2 against 3 for the sum of six single costs: correct.

## 4. The pure parameter (L3)

sup log p(x)/p(x−v) = |v|₁/λ. It is attained on the orthant where each x_i has the sign opposite to v_i, a set of positive mass. For signs s_i: Σ s_i v_i = Σ_e c_e(s_i − s_j) ≤ 2·cut(s). Choose s = sign(v): |v|₁ ≤ 2·MaxCut. Equality: direct every edge of a maximum cut to the same side; any direction inside the sides.

Consequences.
* The gain against the sum of single costs, 2k/λ for k comparisons, is k/MaxCut(G). This is between 1 and 2. It is exactly 1 if G has no odd cycle (a star: one model against all others; one pair repeated). There is a gain only with odd cycles.
* All pairs of n models: 2·floor(n²/4)/λ. MaxCut is NP-hard in general, but a unit's graph is small.
* Judges who give a complete ranking do not make the answer smaller. This is a useful fact: the worst case is a coherent opinion.

## 5. Presence of comparisons: a more useful upper bound (new in this report)

The paper's unit includes presence. For a unit-level version let the unit replace its list G by any list G' (labels and pairs), and let L_G be the graph Laplacian. Then for each t

|log f_D(t)/f_D'(t)| ≤ 2·MaxCut(G ∪ G')/λ + max{log det(I + L_G/(4γ)), log det(I + L_G'/(4γ))}.

Proof: the density of θ~ is p(∇R(t))·det ∇²R(t). The two gradients differ by Σ c_e(e_i − e_j) with |c_e| ≤ 1, so the L1 norm is at most 2·MaxCut(G ∪ G'). The Hessians are M + A and M + A' with M ⪰ γI, A ⪯ L_G/4 and A' ⪯ L_G'/4. So det(M+A)/det(M+A') ≤ det(M+A)/det M ≤ det(I + L_G/(4γ)). The other direction is the same.
Test: 20000 random instances, no violation (largest excess 4e-15, rounding).

For one comparison and the paper's adjacency (one pair) this gives 2/λ + log(1 + 1/(2γ)). So λ ≥ 4/ε with γ ≥ 1/ε is enough for edge DP; the printed λ > 8/ε is valid and not the least. This is an upper bound, not an exact value. It is also an answer to the pure-privacy part of the paper's "future work". I did not find it printed, but the proof is the standard one of objective perturbation.

## 6. Prior art

* **2507.09388v1** (Cai, Chakraborty, Wang), HTML, Sections 3.1 to 3.3, B.1. It already has the same estimator at the level of one individual with L comparisons: Proposition 3.1 with λ ≥ 8Lκ₁/ε, γ ≥ 8Lκ₂/ε. No graph-dependent constant and no exact value.
* **Its Algorithm 3** adds Laplace(L/ε) to win counts and claims (ε,0). One user who flips L labels on one pair moves two counts by L each. The L1 change is 2L, so the noisy counts cost 2ε. The top-1 output also exceeds ε: L = 1, ε = 1, two models, a gap of 4 from the other users gives a log ratio of 1.664. So the inequality as printed fails for these parameters. This is KNOWN: the public machine review at pith.science reports it, with a Lean check. Do not claim it. It shows that the unit-level constant is easy to get wrong, which helps the motivation.
* **pith.science/paper/2611.13485**: comments on known p, on the constants of the simulation and on sample conditions. Nothing about this claim.
* **This library**, `DPLean/PostTraining/ObjectivePerturbationLabels.lean`: the exact Gaussian version for general features, any owner set, with recovery, ridge minimiser, uniqueness and measurability. The reduction L1 is therefore already done for Gaussian noise. New: Laplace noise and the graph structure.
* **2608.31138**: notes for generalized Gaussian noise that the allocation of a shift over coordinates changes the profile. No graph and no ordering result found (keyword search only).
* **Graphical zonotope**: vertices = acyclic orientations is classical (search result: 2111.12422; 1405.4880 treats the vertices of largest Euclidean norm). I read only the search extracts.
* Searches for max-cut, Bradley-Terry, win counts, user level, Lean, Zenodo and GitHub gave no earlier statement. Absence in search is not a proof.

Status: L2 and L3 PARTLY KNOWN, this statement NOT FOUND. Collision risk medium: the source names the user level as future work, and each part is a short exercise for its authors.

## 7. Importance and depth

Depth: a small exact answer. Proof C is five lines.
Use of the pure parameter: yes. A practitioner can compute 2·MaxCut(G)/λ per patient, clinician and hospital from a public schedule. The saving against k-fold group privacy is at most a factor 2.
Use of the full profile: small. I set λ = 2·MaxCut, so the pure cost is 1, and computed the ε that is enough at a given δ:

| all pairs of n models | k | MaxCut | sum of single costs | ε at δ = 1e-5 | ε at δ = 1e-3 |
|---|---|---|---|---|---|
| 3 | 3 | 2 | 1.50 | 1.0000 | 0.996 |
| 4 | 6 | 4 | 1.50 | 0.9998 | 0.984 |
| 6 | 15 | 9 | 1.67 | 0.9994 | 0.940 |
| 10 | 45 | 25 | 1.80 | 0.990 | 0.809 |
| 15 | 105 | 56 | 1.88 | 0.929 | 0.674 |

At δ = 1e-5 the profile saves less than 1 % up to 10 models. So the main statement for users is the pure one. The order that changes with ε is a curiosity.

**Limits that a text must state.**
1. Only labels change. Assignments are public. If a patient's presence is private, use Section 5.
2. The equality needs the release of the full θ~, including its mean. If only the centred scores are released, the exact cost can be smaller. Example: a star with 3 comparisons and 4 models in total. The full release costs 6/λ. A numerical search on the centred release gave at most 4/λ. For the triangle the two agree (4/λ).
3. Ranks alone have only the upper bound.
4. γ has no effect on the label-only cost.
5. The scores are for a fixed schedule. Adaptive schedules (the next pair depends on earlier labels) are not covered.

## 8. Lean target

Ranking: (1) T1, pure parameter; (2) T2, the order reduction; (3) Section 5 (needs determinants; not recommended now). The numerical switch of L4 is not recommended.

**Definitions.** `V` a finite type with decidable equality. Comparisons: finite `ι`, `a b : ι → V` with `a e ≠ b e`. Labels `y : ι → Bool`. `I : Finset ι` is the unit. `x e = Pi.single (a e) 1 − Pi.single (b e) 1`. `λ > 0`, `γ > 0`.
`lapVec λ : Measure (V → ℝ) := volume.withDensity (fun z => ofReal (∏ v, exp (−|z v|/λ)/(2λ)))`.
`shift c = Σ e ∈ I, c e • x e`. `cut S = #{e ∈ I | (a e ∈ S) ≠ (b e ∈ S)}`; `maxCut = sup over S : Finset V`.

**T1 (minimum deliverable).** For 0 ≤ ε: the statistic `W − S(y)` with `W ~ lapVec λ` is ε-pure DP for `LabelAdj I` if and only if `2·maxCut/λ ≤ ε`. With `γ > 0`, the same for the ridge minimiser of the logistic objective.
Proof.
1. Upper bound: |z v| ≤ |z v − d v| + |d v| in each coordinate, so the density ratio is at most exp(‖d‖₁/λ). Integrate over S after translation.
2. ‖d‖₁ = Σ s_v d_v with s = sign d. This is Σ_e c_e(s_{a e} − s_{b e}). Each term is at most 2 if e crosses S = {v | 0 ≤ d_v}, else 0. So ‖d‖₁ ≤ 2·cut S.
3. Attainment: take S with cut S = maxCut. Let y e = true iff a e ∈ S for e ∈ I, and let y' be its complement on I. Edges that cross get c_e = ±1 toward S. Σ_v s_v d_v = 2·cut S for s = ±1 on S and its complement, so ‖d‖₁ ≥ 2·cut S.
4. On A = {z | z v · d v ≤ 0 for all v} we have |z v − d v| = |z v| + |d v|, so p(z) = exp(‖d‖₁/λ)·p(z − d) on A. A contains an orthant, so A has positive finite mass. Pure ε-DP on A gives ‖d‖₁/λ ≤ ε.
5. Release: the gradient condition recovers W − S(y).

**T2.** For 0 ≤ ε and δ: the statistic (and the ridge minimiser) is (ε, δ)-DP for `LabelAdj I` if and only if for every injective `r : V → ℕ` the value ∫⁻ ofReal(p z − e^ε p(z − d_r)) is at most δ. Here d_r = Σ_{e∈I} ±x e with + iff r (b e) < r (a e).
Proof.
1. Hockey-stick as this integral: `hockeyStick_densities`.
2. Exchange lemma. Let d i ≥ d j, t ≥ 0, i ≠ j, d' = d + t(e_i − e_j), r₀ = d i − d j + t. R x exchanges x i and x j and then adds r₀ at i and −r₀ at j. R preserves volume. With F, F' the integrands for d, d': p(Rx − d) = p(x − d') and p(Rx − d') = p(x − d). Pointwise F(x) + F(Rx) ≤ F'(x) + F'(Rx): the signs of p(x) − p(Rx) and p(x−d) − p(x−d') agree (both are ≥ 0 if x i − x j ≤ r₀, both ≤ 0 otherwise), and [u−w]₊ + [u'−w']₊ ≤ [u−w']₊ + [u'−w]₊ if u ≥ u' and w ≥ w'. Integrate both sides and divide by 2. This form does not split the integral.
3. Choose, in the finite set of c ∈ {−1,0,1}^I with a value at least the start value, one with the largest Σ (d v)². If c e = 0 use t = 1 toward the larger end; if c e points to an end that is smaller or equal, reverse it with t = 2. Σ (d v)² grows by 2t(d i − d j) + 2t² > 0. Contradiction. So c e = ±1 toward the strictly larger coordinate.
4. Take an injective r that refines the order of the values d v. Then d = d_r.
5. Conversely each d_r is the shift of a label pair: y follows r on I, y' is the complement on I.

**Library.** `ObjectivePerturbationLabels.lean`: `labelSum`, `LabelAdj`, `objective_eq`, `minimiser_injective`, `existsUnique_ridge_min`, `measurable_ridge_min`, `indist_map_iff_of_recover`, `exists_recover`. `Nested/TwoMixture.lean`: `hockeyStick_densities`. `OneDirection/RandomShift.lean`: `hockeyStick`, `hockeyStick_le_iff`. `Core/Noise.lean`: `laplaceMeasure`, `laplace_shift_indist`. `Core/PureTight.lean`: `laplace_shift_iff` (one dimension). `Core/Indist.lean`: `indist_pureDP_iff`, `indist_approx_iff`.
Mathlib: `volume_measurePreserving_piCongrLeft`, `measurePreserving_add_right`, `lintegral_add_right_eq_self`.
**Not present:** a grep finds no Laplace distribution in this copy of Mathlib, and no product Laplace law or finite-dimensional L1-shift statement in the part of `DPLean/` that I may open. The two `pi_withDensity` lemmas of the library are private and have a probability base measure. If the law must be `Measure.pi (fun _ => laplaceMeasure λ)`, a lemma that it equals the density form is needed first.
**Main trouble:** the objective file uses an inner product space (`EuclideanSpace ℝ V`), while the product law is on `V → ℝ`. Transfer by the measurable equivalence, or state T1 and T2 for the statistic first.
Rough size, not measured: T1 200 to 350 lines, T2 a further 300 to 500.

## 9. Not read, not checked

The supplement of 2611.13485 (so the proof of Proposition 1); the journal version of 2507.09388; the PDF of any paper; OpenReview, Google Scholar, ePrint, Project Euclid; the Lean files behind the pith review; the combinatorics papers beyond search extracts. No complete list of citing works. The centred-release numbers are a finite search, not a proof. No Lean code was written or built.
