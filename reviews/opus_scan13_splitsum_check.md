# Referee check of round 13: sampling patients or sampling notes before a capped projection on a patient-clinician graph (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that chose the targets and coordinates this work. The candidates under review came from a search by a different model (gpt-6.3-astra); the Lean proofs were written later by that model. The work belongs to round 14; the file name keeps the prefix of round 13. The scouting notes and brief files that the review names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. A short list of the claims is `reviews/claims_scan14.md`; the claim names of the review differ from the theorem names of the final document `docs/高斯胜者的精确曲线、排行榜、检索过滤器、接连的批与图训练的裁剪.md`. Claims that are not in the final document were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan13_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. Where the review reads the code of a public program, that is the reviewer's reading of the source pages (the program was not run); this repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

Scout's note: `scratch/night13/units3/note.md`, Section 1. My folder: `scratch/night13/opus_s13_splitsum/` (`expectation.txt`, `graph.py`, `num1.py` to `num4.py`).
Order of work: I read the printed statements and wrote my expectation first, then I opened the note. I read web pages through a page tool that gives a paraphrase, so exact wording and line numbers of the papers are second hand.

## 0. Verdict

| Claim | Correct? | Prior art | Collision |
|---|---|---|---|
| Change of each coordinate at most C min(m, D), with displacement | Yes (own proof, 300 000 random graphs, library) | KNOWN for D (source, Theorem 6); min(m, D) FOLLOWS EASILY | high |
| Exact curve = T-fold scalar pair, remove direction is the maximum | Yes, every T | PARTLY KNOWN; here it is an instance of `multigroup_one_direction` | medium |
| P no larger at every ε ≥ 0 iff r ≥ q, every T | Yes | NOT FOUND | medium |
| r < q: P strictly larger for all large ε (every T); one positive crossing for T = 1 | Yes | NOT FOUND | medium |
| Numbers of the note | All one-step numbers reproduced | | |
| "Importance high" | **No: low to medium** | | |

Depth: a small exact answer. Two corrections to the note, both not about correctness:
1. The "main risk" (from the scalar pair to the graph) is mostly already in the library. `DPLean/OneDirection/ProfileSGD.lean` has the adaptive T-step result for an arbitrary aggregation map with a sensitivity profile s(m). Take s(m) = a·min(m, D). The scout did not cite this file.
2. The practical conclusion is weak. Equal q is not equal utility, and in long runs the crossing is at a δ that nobody uses (Section 5).

## 1. The source (arXiv 2611.38585v1, only version)

Printed:
- Section I-C: node adjacency; add or remove one node with all incident edges and their examples.
- Algorithm 2 (Project): counters 0; edges in decreasing weight; keep {u, v} iff max(t(u), t(v)) < D; then increase both counters.
- Algorithm 3 (SplitAndSum): Project on the positive edges and, with fresh counters, on the absolute values of the negative edges; output the difference of the sums.
- Theorem 4: weights in [−1, 1]; a D-Lipschitz extension of the edge sum from graphs of maximum degree D; time O(|V| + |E| log|E|). Theorem 6 (Appendix A): each part changes by an amount in [0, D], so the difference changes by at most D.
- Algorithm 1: public tight frame U (d × d', U Uᵀ = I, d' > d); clip each coordinate to ±C∞; σ = C∞ D √(T d')/μ; SplitAndSum plus N(0, σ²) for each coordinate; decode with U; gradient step. No division by a batch size.
- Theorem 5: full batch, μ-GDP for a node. The l2 sensitivity used is C∞ D √d'. Frame and hyperparameters are independent of the data.
- Section IV: no such guarantee for stochastic gradients; the projection proof does not account for subsampling.

| Element | Whose |
|---|---|
| Projection, both-side capacity D, signed split, coordinate clipping, decoding, divisor one | paper |
| Node removal | paper; the scout protects only the patient side |
| Bipartite graph | scout (a special case; the paper has general simple graphs) |
| Fixed public ties | scout (the paper states no tie rule) |
| Both samplers, hidden coins, ceiling K, exact curve | scout |
| Radius a = C max‖Us‖ in place of C∞√d' | scout; a ≤ C√n, so it is never worse |

Nothing printed is contradicted. The paper releases the iterates; these are functions of the noisy sums and the public start, so the upper bound applies.
"Exact" is for the release of the decoded sums over all contribution functions. For real gradients and a given Kashin conversion it is an upper bound.

## 2. Upper bound

**Change per coordinate.** Take one sign and m₊ sampled notes of the deleted patient.
- If m₊ ≤ D, the patient is never full. Insert the notes one at a time. Notes of the patient that are rejected are rejected by the clinician only. An inserted note of weight w is rejected (change 0) or takes one place of its clinician. Then one path starts at the clinician: a displaced note w₁ ≤ w leaves, its other patient has a place, a note w₂ ≤ w₁ enters, and so on. The change is w − w₁ + w₂ − … ∈ [0, w]. At the deleted patient the path has no effect, because this patient has no binding capacity.
- If m₊ > D, Theorem 6 gives [0, DC].
- Two signs: the change is x − y with x, y ∈ [0, C min(m, D)]. So its absolute value is at most C min(m, D), not 2C min(m, D).

The condition matters: deletion of ONE NOTE can change the sum in both directions (range [−1, 1] in my test with unit weights), because two paths start.
Library: `NoteTable.signedSum_patient` has an arbitrary capacity function r(p). Put r(p) = min(m, D) for the deleted patient; no decision changes. Put all notes in one hospital with capacity at least the number of notes; then `Nested` holds. The hypotheses match (two scans with fresh capacities, public ties).
Test: 300 000 random signed bipartite graphs with ties: 0 violations; the bound is reached for each min(m, D) ∈ {1, 2, 3}, D ≤ 3.

**Reduction.** The decoded change is UΔ with Δ in the cube of half-width C·J. A convex function on a cube is largest at a vertex, so ‖UΔ‖ ≤ a·J. Decoded noise is N(0, σ²I) because U Uᵀ = I. Fix the coins of the other patients: the pair is (random shift, noise). For each event one half line, which does not depend on the shift, gives the scalar bound (`dominates_shiftedIso_remove`, `_add`). Average over the other coins (joint convexity). Adaptive composition holds for each direction. Fewer than K notes: add idle trials. Correct.

## 3. Attainment and direction

One patient, K distinct clinicians, contribution Cs at a best sign vector s: the clinicians never bind, and min(m, D) notes are kept. The sum moves by a·min(m, D) along Us/‖Us‖. Without the patient the output is noise. The projection on this direction gives the scalar pair in both directions and for each T. So the maximum is attained by one finite graph, for all ε together.

Direction. "Remove ≥ add for ε ≥ 0" at one step does not formally compose, so this step needs a proof for T > 1. The library has it: `hockeyStick_shiftMix` holds for every joint law of the shift vector (used by `remove_dominates_add_finite_mixture` and `profile_remove_dominates_add`). So the remove curve is the two-sided value for every T. Numbers, T = 2, K = 3, D = 2, q = 1/4, ε = 1: remove 0.18891, add 0.04041. At ε = 0 they agree.

## 4. The criterion

Better form (mine): let P use its own rate p ∈ (0, 1). **P is no larger at every ε ≥ 0 iff p ≤ r.** Thus r = Pr[Bin(K, q) ≥ D] is the largest patient rate that is never worse than note sampling at rate q. The scout's claim is p = q.

*p ≤ r.* D·1{X ≥ D} ≤ min(D, X) for each outcome, so E dominates the scalar step with rate r and shift aD, and this step dominates rate p. Then compose.

*p > r, any T.* Let M = aD√T and L = a√(TD² − 2D + 1); 0 < L < M for D ≥ 2.
- E: the shift vector has norm M with probability r^T and otherwise norm at most L. So the curve is at most that of the weights (0, 1 − r^T, r^T) on (0, L, M).
- P: project on the diagonal and put every shift other than M to 0. The curve is at least that of the weights (1 − p^T, 0, p^T).
- The differences have the signs +, −, +. `mixGauss_unique_crossing` gives a level after which P is strictly larger. This also gives "only if".

*T = 1, p = q, r < q.* The differences are (1−q) − (1−q)^K > 0 at 0, negative at 1..D−1, q − r > 0 at D. So there is one crossing. It is positive: at ε = 0, `hospital_tv_lt` with K := D, u := 1, h := q gives P < Bin(D, q), and Bin(D, q) ≤ min(D, X) by coupling. The note is correct here.

For D = K the library's theorem is the case r = q^K < q: there is always a crossing. New here: with a cap below K the crossing can disappear.

### Numbers (own programs)

| Item | Note | Mine |
|---|---|---|
| r for K = 3, K = 4 | 5/32, 67/256 | the same (exact) |
| Crossing, K = 3 | 1.6172443335, 0.05102565033 | 1.6172443335, 0.0510256503 |
| ε = 8, E and P | 2.30454e-6, 9.10257e-6 | 2.304543e-6, 9.102573e-6 |
| K = 4: P − E on [0, 12] | negative | negative at all 1201 grid points |
| T = 2, ε = 20, E upper bound | 1.44239e-13 | 5.098e-14 for the three-point law (the note uses a looser split; both are valid); true value 1.209e-14 |
| T = 2, ε = 20, P lower bound | 2.91188e-13 | 2.91188e-13; true value 2.913e-13 |

T = 2 by integration (D = 2, q = 1/4, a = σ = 1):

| ε | E, K = 3 | P | E, K = 4 |
|---|---|---|---|
| 0 | 0.37590 | 0.27317 | 0.46601 |
| 2 | 0.085339 | 0.077520 | 0.157696 |
| 3 | 0.035045 | 0.036782 | 0.079369 |
| 8 | 1.1472e-4 | 2.9693e-4 | 6.9648e-4 |

For K = 3, T = 2 the sign changes near ε = 2.65795 (δ = 0.04801).

r/q (P wins everywhere iff the value is at least 1):

| K, D | q=1e-4 | 1e-3 | 0.01 | 0.05 | 0.1 | 0.2 |
|---|---|---|---|---|---|---|
| 20, 2 | 0.019 | 0.19 | 1.69 | 5.3 | 6.1 | 4.7 |
| 20, 4 | 5e-9 | 5e-6 | 0.0043 | 0.32 | 1.33 | 2.9 |
| 50, 4 | 2e-7 | 2e-4 | 0.16 | 4.8 | 7.5 | 5.0 |
| 50, 8 | 5e-20 | 5e-13 | 4e-6 | 0.064 | 1.22 | 4.1 |
| 100, 8 | 2e-17 | 2e-10 | 8e-4 | 2.6 | 7.9 | 5.0 |
| 200, 2 | 1.96 | 17.5 | 59 | 20 | 10 | 5 |
| 200, 8 | 5e-15 | 5e-8 | 0.10 | 15.7 | 10 | 5 |
| 200, 32 | 1e-87 | 1e-56 | 2e-26 | 1e-7 | 0.054 | 4.7 |

Smallest K with r ≥ q:

| D | 1e-4 | 1e-3 | 0.01 | 0.05 | 0.1 | 0.2 |
|---|---|---|---|---|---|---|
| 2 | 143 | 46 | 16 | 8 | 6 | 5 |
| 4 | 2320 | 430 | 84 | 29 | 19 | 12 |
| 8 | 13873 | 1974 | 293 | 82 | 48 | 29 |
| 16 | 51671 | 6410 | 822 | 204 | 114 | 65 |
| 32 | 150873 | 17324 | 2038 | 470 | 254 | 138 |

For small Kq, r ≈ (Kq)^D/D!. So for D = 2 the condition is K ≳ √(2/q); for D ≥ 4 and q ≤ 0.01 the criterion fails for most values K ≤ 200 (it holds for D = 4, q = 0.01 from K = 84).

## 5. Importance: is equal q the right comparison?

**(a) A failed criterion often has no practical effect.** Noise multiplier z = σ/(aD) for δ = 1e-6, by FFT convolution (floating point; checked against the closed Gaussian form at one point):

| K, D, q, T, ε | r/q | z of E | z of P, same q | z of P, same mean of kept notes |
|---|---|---|---|---|
| 50, 4, 0.01, 1000, 8 | 0.16 | 2.603 | 0.617 | 2.711 |
| 20, 4, 0.01, 1000, 8 | 0.004 | 1.064 | 0.617 | 1.272 |
| 100, 8, 0.001, 5000, 8 | 2e-10 | 0.588 | 0.449 | 0.876 |
| 200, 32, 0.1, 200, 8 | 0.054 | 5.774 | 1.212 | 5.833 |
| 20, 4, 0.01, 100, 8 | 0.004 | **0.418** | 0.498 | 0.743 |
| 20, 4, 0.01, 1, 1 | 0.004 | **0.562** | 0.776 | 1.155 |

In the first four rows r < q, but P needs LESS noise. At the noise that P needs there, E is still worse at ε = 12 (50/4: 0.90 against 3e-10; 100/8: 1e-7 against 1e-9). The crossing is at a δ of about 1e-12 or less, near the error of my program. So "small q, therefore E wins at large ε" is true but not useful for long runs. With few steps (last two rows) it is useful. For K = 20, D = 4, q = 0.01, T = 100, at the noise z = 0.498, the crossing is near ε = 4, δ = 5e-4.

**(b) Equal q is not equal utility.** Equal q gives the same number of gradient evaluations. But P computes up to K gradients of a patient and keeps D. The expected number of kept notes is Dq for P and E[min(D, X)] ≥ Dq for E. Example 50, 4, 0.01: 0.04 against 0.50. After calibration, the ratio (kept notes)/(noise) of E is 1.2 to 9.6 times that of P in all cases that I computed. So P "wins" on privacy because it uses less data. A practitioner must calibrate the noise and compare the utility.

**(c) At equal expected kept notes the criterion always fails.** The matched rate is q' = E[min(D, X)]/D = r + (1/D)·Σ_{0<j<D} j Pr[X = j] > r. By the better form, P is then ALWAYS strictly worse at large ε. For T = 1 the signs are again +, −, +, and there is one crossing. The last column of the table shows that P needs more noise in every computed case. This reverses the message of the note. It does not include the variance between patients, and it assumes that the clinicians do not bind.

Conclusion: importance LOW to MEDIUM. The useful sentences are "r is the largest free patient rate" and (c). I would not state that the criterion "decides which sampler to use".

## 6. Prior art

- 2401.10294v2: Theorem 3.1 has the T-fold binomial mixture as dominating pair; Lemma 2.9 allows any random norm that is stochastically dominated. With min(D, X) this gives the upper bound at once. No cap on the sampled count.
- 2407.07737v1: Conjecture 1 and Lemma 1 (integer Rényi orders) compare the samplers at the same rate; caps are applied before note sampling. It has a comparison of noise variance at equal compute. No condition of the type r ≥ q.
- 2611.33672v1, Theorem 5.3: project ONCE, then sample the retained edges with group size D̂. This is a real alternative: the count is Bin(D, q) and not min(D, Bin(K, q)), so no K is necessary. The note does not compare with it.
- 2611.37840v1, Theorems 4.3 and 4.4: binomial counts with a degree bound as an assumption on the graph; no cap after sampling found in the parts that I read.
- 2506.08347v3: degree cap before sampling; clipping depends on how often a node occurs in the batch. It is the nearest work on per-batch control. 2503.03622: cap as preprocessing.
- pith.science has a machine review of the source (1 December 2026). It names the missing stochastic version. It has no amplification result.
- No citing work and no AI-written work with this criterion found (web search, Zenodo and GitHub terms).

Status: exact curve PARTLY KNOWN / FOLLOWS EASILY from Lemma 2.9 and the source; criterion NOT FOUND. Collision risk MEDIUM: the source names the gap, and all parts are public.

Not read: last parts of 2611.37840 (from character 195 000), 2506.08347 (from 100 000), the middle of 2611.33672's proofs; Google Scholar, OpenReview; the scout's scripts beyond the first lines of `split.py`.

## 7. Lean target

### Statement (scalar comparison)
Integers 2 ≤ D ≤ K, T ≥ 1; reals 0 < q < 1, 0 < p < 1, a > 0; σ : ℝ≥0, σ ≠ 0. Let
`capE m = a * min m D`, `capP m = a * D * min m 1`, `r = ∑ j ∈ Icc D K, C(K,j) q^j (1-q)^(K-j)`,
`δE T ε = profileCurve K (fun _ => q) (fun _ => capE) (fun _ => σ) T ε`,
`δP T ε = profileCurve 1 (fun _ => p) (fun _ => capP) (fun _ => σ) T ε`.
1. `(∀ ε ≥ 0, δP T ε ≤ δE T ε) ↔ p ≤ r`.
2. If r < p: `∃ ε₀, ∀ ε > ε₀, δE T ε < δP T ε`.
3. T = 1, p = q, r < q: ∃ εs > 0, equality at εs, `δP < δE` on [0, εs), `δE < δP` on (εs, ∞).
4. Matched mean: if p·D = ∑ j, min(j, D)·Pr[X = j], then r < p. So (2) applies for every T.

### Proof
(1 ⇐) For a half line S = [c, ∞) let g(v) = N(v, σ²)(S); g is nondecreasing. With X ~ Bin(K, q): E g(a min(D, X)) ≥ (1−r) g(0) + r g(aD) ≥ (1−p) g(0) + p g(aD), since g(aD) ≥ g(0) and p ≤ r. In the remove direction the optimal event of P against noise is a half line (the ratio increases), so one step is ordered at every real ε. In the library: `dominates_shiftedIso_remove` on ρ = law of (mask, thinning coin), with shift aD·1{X ≥ D, coin} ≤ a·min(D, X). Then `dominates_adaptiveRun` with constant kernels.
(2) Section 4, second item. Map the product to `EuclideanSpace ℝ (Fin T)`. E: `dominates_shiftedIso_remove` with w = M if all steps have X ≥ D, and w = L otherwise. The norm bound: if one J_t ≤ D − 1, then ∑ J_t² ≤ (T−1)D² + (D−1)² = TD² − 2D + 1. P: `isoGaussian_map_inner` with the unit diagonal gives the shift a(∑ J_t)/√T ≥ M·1{all J_t = D}; use `dominates_shiftedIso_remove` in dimension one. Then `mixGauss_unique_crossing` on `Fin 3` with v = (0, L/σ, M/σ), x = L/(2σ), y = (L+M)/(2σ).
(1 ⇒) If r < p, (2) contradicts the inequality at a large ε.
(3) Signs in Section 4; `mixGauss_unique_crossing` on `Fin (D+1)`; positivity from `hospital_tv_lt` with K := D, u := 1, h := q and the coupling of the first D trials.
(4) D·r < D·r + ∑_{0<j<D} j·Pr[X = j], and Pr[X = 1] > 0 with 1 < D.

### Library lemmas
`ProfileSGD`: `profileStep`, `profileCurve`, `profile_remove_dominates_add`, `multigroup_one_direction`, `multigroup_reached`. `GroupStep`: `dominates_shiftedIso_remove`. `Dominate`: `dominates_adaptiveRun`. `TwoLevelHospital`: `mixGauss_unique_crossing`, `hospital_tv_lt`, `hockeyStick_mixGauss_eq_hospitalCall`. `SampledStep`: `isoGaussian_map_inner`. `AveragedNotes`: `cps_pi_eq_iso` (private: product Gaussian to isotropic; open it or copy it). `NestedCaps`: `signedSum_patient`, `accepted_eq_iff`.

### Connection to the graph (cheaper than the note says)
- E: units U = notes, A = the notes of the patient (card A ≤ K), F t h S = decoded vector of the `signedSum` values on S, profile s(m) = a·min(m, D). `multigroup_one_direction` then gives the T-step adaptive bound in both directions.
- P: units U = patients, A = {patient}, K := 1, F t h S = the same map on all notes of the patients in S, profile s(m) = a·D·min(m, 1).
- To prove: (i) the capacity min(m, D) changes no decision, then `signedSum_patient`; (ii) the vertex bound on the cube; (iii) measurability of F in the history: the order of the scan depends on the weights, so split into finitely many orders. (iii) is the tedious part. Keep it as the hypothesis `hF`, or use weights that do not depend on the history, in the first version.
- Attainment: on the star, F = `alignedAgg` with e = Us/‖Us‖; use `multigroup_reached`.
My estimate: (i), (ii) and the application 200 to 350 lines; attainment 100 to 150; (iii) 150 or more. These are guesses from the size of similar files.

### Minimum deliverable
Statements 1, 2 and 4 for every T, plus the upper-bound connection (i), (ii) with `hF` as a hypothesis. Statement 3 and attainment on the star are second. I recommend the connection in the minimum: without it the file is only a comparison of two scalar mixtures, near `TwoLevelHospital`. Leave out the Kashin conversion.
The docstring must say: equal q is equal computation, not equal utility; at an equal mean of kept notes P is always worse at large ε; for long runs the crossing can be at a negligible δ.

### Ranking
1. Statements 1, 2, 4 with the connection: importance low to medium, collision medium, about one day.
2. Statement 3 (one crossing at T = 1): low importance, short.
3. Full frame algorithm with adaptive measurability: low value for the cost.
