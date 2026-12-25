# Referee check of round 11: data pipeline (Claude Opus 5.6, 24 December 2026)

> Note for this repository: this is the text of the review; in some reports a remark about local working files is shortened. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan11.md`; its claim names differ from the theorem names of the final document `docs/数据处理、误差反馈、模型合并与推测解码.md`. Claims that are not in the final document were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan11_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

Scripts (all my own, integer or closed-form where possible): `scratch/night11/opus_s11_data/` (`d1.py`, `d1_search.py`, `d1_thm17.py`, `d1_families.py`, `d2.py`, `d2b.py`, `d2c.py`, `d3.py`, `d3_replace.py`, `d3_table.py`, `d45.py`).
Limit of independence: the note was opened before the papers, so I saw the scout's proof sketches first. All proofs below were re-derived.

## 1. Verdict table

| Claim | Correctness | Prior art | Closest source | Collision |
|---|---|---|---|---|
| D1(a) rule of 2403.13041: exactly `K (M-1)` (tie rule depends on the cluster only), `K max(M-1,2)` (smallest good centre, `M >= 2`) | FULLY PROVED (Section 2.3) | NOT FOUND | 2403.13041 (Mar 2024) | low-medium |
| D1, Proposition 3 and footnote 5 fail as printed | FULLY PROVED, and **stronger than the note**: both fail on the LINE with clusters of 3 points | NOT FOUND | same | low-medium |
| D1, Theorem 17 (i), (ii), deduplication row | FALSE as printed; exact counterexample already for `d = 1`, `M = 3` | NOT FOUND | same | low-medium |
| D1(b) connected components: `K` | FULLY PROVED; `K+1` if the kept member is an arbitrary function of the component | FOLLOWS EASILY (star bound for node DP + packing) | 2304.05890 (Apr 2023), 2309.05610 (Sep 2023) | medium |
| D1(c) greedy: all `n` | FULLY PROVED | FOLLOWS EASILY (one-line example) | 2309.05610 | medium |
| D1(d) clipped sums | FULLY PROVED, one hypothesis missing (exact match) | PARTLY KNOWN (`2C` = stability 2 of group-by) | DPella 1909.07918 [search summary] | low |
| D1(e) cosine threshold | FULLY PROVED | PARTLY KNOWN (the lower-bound pattern is the attack of 2309.05610) | 2309.05610 | low |
| D2 packing, lower bounds, fixed rows, inside one patient | FULLY PROVED | PARTLY KNOWN (words) | 2512.03238 v2 (Jul 2026), Section 7.3 | medium |
| D2 "exact worst case `(2N+1)C`" for first-fit | **FALSE as an upper bound** (18 changes with `N = 8`) | - | - | - |
| D3 noisy max, fresh noise, add/remove | FULLY PROVED; the note misses the larger direction | NOT FOUND for this paper; mechanism error is a known type | 2603.00811v1 (Feb 2026) | medium |
| D3 other readings | one noise per target: fails too. Public size of the target set: fails too (pool: numeric). One score only, at least 100 targets: I found no failure | NOT FOUND | same | medium |
| D4 scaling, limit `2(1+sqrt(1-s^2))/(s^3 n)` | FULLY PROVED (first-order limit), numbers reproduced | NOT FOUND | 2403.13041 | low-medium |
| D5 deduplication and secrets | FULLY PROVED for the list reading | NOT FOUND | 2205.01863v2 (2022) | medium |

## 2. D1: near-duplicate removal

### 2.1 What the paper says (read: arXiv HTML v4, Sections 1 to 5, Appendix C.1, C.4, D; the same passages in v1, v2, v3)

- `B(x, eta; S)` is the closed ball in the data set. `x` in `S` is the centre of a good cluster iff `B(x, eta; S) = B(x, 3 eta; S)`.
- The rule "identifies and retains only the center of each good cluster" and removes the other points, larger clusters first.
- Records in NO good cluster are kept. This is not said in the definition. It follows from the example in Section 5.1 (points around a reference point stay unchanged before the reference point is added) and from Case I and Case II of the proof.
- `pi_S` is a function on POINTS. So exact copies cannot have a different status. A counterexample must use distinct points. The note uses equal records; my examples below use distinct points.
- Adjacency: replace one, `S1 = S + z1`, `S2 = S + z2`. `Delta_inf` counts the changes on the common part `S`. Conditional version: supremum over neighbouring pairs inside a collection `L`.
- Proposition 3 prints `Delta_inf = max_{S in L} max_{B good} 2|B|`; footnote 5 prints `max |B|` for add/remove. v1 to v4 have the same text (the footnote has number 4 in v1).
- The order "larger clusters first" has no effect: good clusters are equal or disjoint (Lemma 1). Recomputing after each removal does not change my examples: with the hub no cluster is good, without it only the centres stay.

**The gap in the proof.** The proof looks only at the points within `eta` of the new point. It is right that these points lie in at most one good cluster of `S`. It does not treat the clusters that have a centre at a distance in `(eta, 3 eta]` and no member within `eta` of the new point. There can be `K` of them.

### 2.2 Smallest counterexamples (checked by hand and with integers)

**Line, `eta = 10`.** `S = {-29, -20, -11, 11, 20, 29}`, `z = 0`.
- `B(20,10) = {11,20,29} = B(20,30)`, because `-11` is at distance 31. `11` is not a centre: `B(11,10) = {11,20}`. So there are exactly two good clusters, each has exactly ONE good centre, and there is no tie.
- With `0`: `0` is in `B(20,30)`, not in `B(20,10)`. No good cluster is left. All points are kept.
- Changes: 4. Footnote 5 prints 3.

**Replace one, line.** `T = S` and `S + 200`; `z1 = 0`, `z2 = 200`. Changes: 8. Proposition 3 prints 6.

**Plane.** Five pairs of distinct points around `0` (integer pentagon, `eta = 1000`): 5 changes; printed 2 (add/remove) and 4 (replace the hub by a far point).

Add/remove needs more than `M` changes, so with `k` clusters of size `M` it needs `k(M-1) > M`. The smallest data set has 7 records with the new one: `k=2, M=3` (line) or `k=3, M=2` (plane).

**The table of the note is too weak for `d = 1`.** It lists only one hub (18 against 20). With two hubs the replace-one value is `4(M-1) > 2M` for every `M >= 3`.

| Reading of the rule | Add/remove, `M=3`, line | Remark |
|---|---|---|
| one member per cluster, any tie rule | 4 > 3 | fails |
| keep all good centres | 4 > 3 | fails; the pairs example does not work here |
| delete also the records in no good cluster | 2 <= 3 | this data set does not fail, but isolated points do: `M = 1`, line, 2 > 1. This reading contradicts Section 5.1 |
| records are exact copies only | - | then all have one status; not the setting of the paper |

I found no reading under which Proposition 3 is right for all data. It is right if each new point has at most one good cluster with a centre within `3 eta`.

### 2.3 Complete proof of the exact value

Setting: normed space `E`, finite `S` in `E`, `z` not in `S`, `S' = S + z`, `eta > 0`. `K` bounds the size of each finite set in the closed unit ball with pairwise distances `> 1`. `rep` maps each finite set `B` to a member of `B`. A record is kept iff for each good cluster `B` that contains it, it is `rep B`. `M >= 1` bounds the size of all good clusters of `S` and `S'`. `D` = records of `S` with a different status.

**Lemma 1.** If `c, c'` are good in `S` and `|c-c'| <= 3 eta`, or if their clusters meet, the clusters are equal. *Proof.* If they meet, `|c-c'| <= 2 eta`. If `|c-c'| <= 3 eta` then `c'` is in `B(c,3eta) = B(c,eta)`, so `|c-c'| <= eta`. For `u` in `B(c',eta)`: `|u-c| <= 2 eta`, so `u` is in `B(c,3eta) = B(c,eta)`. Symmetric.

**Lemma 2.** `c` good in `S`: (i) `|z-c| > 3 eta`: `c` is good in `S'` with the same cluster. (ii) `|z-c| <= eta`: `c` is good in `S'` with cluster `B + z`. (iii) `eta < |z-c| <= 3 eta`: `c` is not good in `S'`.

**Lemma 3.** `c` in `S` good in `S'` implies `c` good in `S`. *Proof.* Remove `z` from both balls.

**Theorem A.** `|D| <= K (M-1)`.
*Case I: `z` is good in `S'`.* Let `y` in `S`, `|y-z| > eta`, so `|y-z| > 3 eta`. Let `c` in `S` be good (in `S` or `S'`, so in `S`) with `y` in its cluster. If `|c-z| <= 3 eta` then `|c-z| <= eta`, so `|y-z| <= 2 eta`, contradiction. So `|c-z| > 3 eta`, and by Lemma 2 (i) the cluster of `y` is the same: no change. So `D` is inside `B(z,eta;S') - z`, which has at most `M-1` members. `K >= 1`.
*Case II: `z` is not good.* By Lemma 3 each `y` in `D` is in a good cluster `B` of `S`. Every good centre `c` of `B` has `|c-z| <= 3 eta` (else no change, Lemma 2 (i)). Choose one centre for each such `B`. By Lemma 1 the centres have pairwise distances `> 3 eta`. So the points `(c-z)/(3 eta)` show that there are at most `K` clusters. Changes in one cluster:
- a centre with `|c-z| <= eta` exists: the new cluster `B + z` has size `|B|+1 <= M`, so at most `|B| <= M-1` changes;
- else all centres are at a distance in `(eta, 3 eta]`. No member of `B` is in a good cluster of `S'` (its centre would be in `S`, good in `S`, a centre of `B`, and good in `S'`: contradiction to Lemma 2 (iii)). So all members are kept, and `rep B` was kept before: `|B|-1 <= M-1` changes. QED

**Theorem A' (repair without a packing number).** `D` is inside `B(z, 4 eta; S)`: in both cases `|y-z| <= |y-c| + |c-z| <= eta + 3 eta`. So `Delta_inf <= 2 max_x |B(x, 4 eta; S)|` for replace one, with the maximum over the points of the two data sets. This repair is new in this report. It is simple, dimension-free, and the practitioner can compute it for a given corpus.

**Attained.** Let `K >= 2` and take an optimal configuration `t_1..t_K`.
- It can be moved to the sphere (I checked the argument of the note): let `a = |u| <= b = |v| <= 1`, `|u-v| > 1`. `a > 0`, because `u = 0` gives `|v| > 1`. `|v/b - u/a| >= (|v-u| - (1-a/b) b)/a > (1-b+a)/a >= 1`.
- Points `3 eta (1 - j r) t_i`, `j = 0..M-1`, `r` small, `z = 0`: every cluster is good before; no cluster and not `z` is good after. Changes: `K(M-1)`, for every tie rule.
- Explicit, no choice of `r`: `r = 1/(4M)` works for the cross-polytope `+-e_i` in Euclidean `R^d` (`2d(M-1)` changes) and for the vertices `{-1,1}^d` in the sup norm (`2^d (M-1)` changes). Reasons: inside an arm distances are `< 0.75 eta`; the norm is `>= 2.25 eta`; different arms are at `>= 0.75 sqrt2 * 3 eta > 3 eta`. (Checked by `d1_families.py` for `d <= 6`, `M = 2, 3`.)

**Other tie rule (smallest good centre).** Per cluster: no centre left: `|B|-1`; else at most 2 changes (old and new member), and 2 needs `|B| >= 2`. So `K max(M-1, 2)` for `M >= 2`. Attained for `M = 2`: line, `eta = 10`, pairs `(29,31)`, `(-29,-31)`, `29` and `-29` first in the order: 4 changes. For `M = 1` the value is 0 for both rules, so the second formula needs `M >= 2`. A rule that may depend on the whole data set has no bound: say this in the statement.

Tests: 930,180 cases on the line (all multisets with at most 5 points on 15 grid points, 2 tie rules, 2 positions of the id of `z`) and 104,234 random cases in the plane: no violation.

**Quantization.** With the mean as centroid, all members move: exactly `K M` for add/remove (`M >= 2`). It fails for `d = 1` too.

### 2.4 The final guarantee (Theorem 17)

Exact query: `f(D) = sum_i rho(D_i, pi(S2)_i)`, `rho(x,y) = min(1,|x-y|)`, `rho(x, empty) = 1`. It is 1-Lipschitz in `d_12` and has global sensitivity 1. Two hubs at distance `>= 1` in the unit ball. The shift is `2K(M-1) + 1`, and this is the largest possible value.

| | shift | Gauss, true / (`alpha eps^2`) | printed, `p = 2M` | Laplace, true / `eps` | printed |
|---|---|---|---|---|---|
| `d=1, M=2` | 5 | 12.5 | 17.85 | 5 | 5 |
| `d=1, M=3` | 9 | **40.5** | 38.85 | **9** | 7 |
| `d=1, M=4` | 13 | **84.5** | 68.25 | **13** | 9 |
| `d=2, M=2` | 11 | **60.5** | 17.85 | **11** | 5 |

For `d = 1` the Gaussian bound as printed fails for every `M >= 3` (`3.8 M^2 - 12 M + 3.45 > 0`), `alpha >= 11`. This corrects the note, which says that `d = 1` does not fail (true only for its count query). The one-hub numbers of the note (`50` against `38.85`; `10` against `7`) are right. Laplace values are for order infinity.
Quantization (not tested in the note) fails too: `d = 1`, `eta = 0.05`, `M = 21`: `12.5` against `5.68`; Laplace `5` against `3.1`.
Valid: Theorem 2 and Theorem 17 with the true `p = 2K(M-1)`, or `p` from Theorem A'. I read the proof sketch of Theorem 2 and found no error.

**Distance from practice.** The paper has no deduplication experiment. The configuration is a worst case. In dimension 384 to 768, `K` is exponential in `d`, so `K(M-1)` is larger than any corpus. The honest rule is: "there is no useful worst-case bound; the number of duplicates does not control the damage".

### 2.5 Parts (b) to (e)

(b) `z` joins the components that meet `B(z, eta)`. One neighbour from each gives points with pairwise distances `> eta`: at most `K`. Only their old kept members can change. Attained when `z` has the smallest id. If the kept member is an arbitrary function of the component, a new old record can become the kept one: `K+1`. For `m` records of one patient: at most `mK`, reached with `m` far hubs, if the patient's ids come first.
(c) Points `eta, ..., n eta`, `z = 0` first: odd positions kept before, even positions after. All `n` change (tested to `n = 50`).
(d) Right. Exact match has sensitivity `C` only if the gradient depends on the record content, and equal records have equal content INCLUDING label and metadata. If the loss also uses the id or another field, it is `2C`.
(e) Right. For unit `u_i` with `<u_i,z> = a_i >= tau`: `<w_i,w_j> < (tau - a_i a_j)/sqrt((1-a_i^2)(1-a_j^2))`. The derivative in `a_i` has the sign of `a_i tau - a_j < 0`, so the largest value is at `a_i = a_j = tau`: `tau/(1+tau)`. The value 1150 for `d = 576` is a correct but very weak lower bound; random codes give an exponential number.

### 2.6 Prior art

- 2309.05610v2 [read by search in the HTML, Sections 3.1 and 5]: a hub-and-spoke pattern on the unit sphere (similarity `alpha` to the target, `alpha^2` between the others). It says that after deduplication "these initially-neighboring datasets now differ in 256 examples". So the star effect for a similarity threshold is KNOWN. No formula, no packing number, nothing on the `3 eta` rule. **Cite it for (b), (c), (e).**
- 2403.13041, Section 5.1: a star around a reference point gives sensitivity `n`. This case agrees with Proposition 3 (the new cluster has `n+1` points). The authors know the star effect, not the hub at `(eta, 3 eta]`.
- 2304.05890 [abstract and search only]; 2312.01467 [definition read]: independent kissing number = largest induced star of a unit ball graph.
- Not found: a correction, a comment, a pith.science page, a newer version. The PMLR page shows no erratum notice. No list of citing papers was available: **not checked**.

## 3. D3: noisy-max curation scores

### 3.1 What the paper says (read: v1 HTML, Sections 3.1, 5, Appendix D.1)

Equation (31): `s(x) = max_t [cos(x,t) + eta_t]`, `eta_t ~ N(0, sigma^2)`; (32): `sigma = (2/eps) sqrt(2 log(1.25/delta))`. The text says for each pool sample to "add calibrated Gaussian noise to each similarity, and then take the maximum".
- **Noise.** The text describes fresh noise for each pair `(x,t)`. The index of (31) shows only `t`. Not settled by the paper; I treat both.
- **Adjacency.** Add or remove one target, in words.
- **Released.** The threat model gives the observer all scores (level 1), the selection mask (level 2) or the model (level 3). Tables 4 and 5 evaluate the attack on the scores. So the object is the vector of `m = 12.8` million scores. The paper does not say "per score" and does not mention composition over the pool.
- **Size of the target set.** Not said to be public. With add/remove it is not public by definition. The DP-mean variant uses `1/|T|` in the noise scale, so it needs a fixed public size.

### 3.2 Fresh noise, add/remove: complete proof

All targets have similarity `s_x` to pool record `x`. `P_n` = law of the score vector with `n` targets. `P_n(score_x <= s_x + sigma u) = Phi(u)^n`, independent over `x`. So `sigma` and `s_x` cancel. `E_x = -log Phi((score_x - s_x)/sigma)` is exponential with rate `n`, and the sum is sufficient: the exact pair is `Gamma(m, n)` against `Gamma(m, n+1)`. The claim of the note is right.

**One score: the note gives the smaller direction.** With 1 against 2 targets: `delta >= e^{-eps}/4` for EVERY `eps >= 0` and every `sigma` (direction "output of the smaller set"). The note has `(1 - e^eps/2)^2`, only for `eps < ln 2`: at `eps = 0.1` it is `0.2002`, but the true value is `0.2262`. At `eps = 10`: `1.135e-5 > 1e-5`. So with one target against two, the printed claim fails for all `eps` of the grid of the paper (0.1 to 10), for every noise scale, already for one pool record. General: `n` against `n+1`, `delta = (1/(n+1)) (n/((n+1) e^eps))^n` (that direction).

**Pool: a short explicit bound (new).** For all `m, n >= 1`, `eps >= 0`, `sigma > 0`:
`delta >= 1 - (1 + e^eps) e^2 (n+1)^2 / m`.
*Proof.* Let `p = n/(n+1)`, `Phi(u) = p`, `N` = number of `x` with `score_x <= s_x + sigma u`. `N` is `Bin(m, p^n)` or `Bin(m, p^{n+1})`. Let `c` be the middle of the means. The half gap is `h = m p^n/(2(n+1))`. The variances are `<= m/4`. By Chebyshev `P_n(N < c)` and `P_{n+1}(N >= c)` are `<= m/(4h^2) = (n+1)^2/(m p^{2n}) <= e^2 (n+1)^2/m`, because `p^{-n} = (1+1/n)^n <= e`. So `P_n(N >= c) - e^eps P_{n+1}(N >= c)` has the stated bound. QED
With `n = 100` (a size used in the paper) and `m = 12.8` million: `delta >= 0.978` at `eps = 1`, `0.95` at `eps = 2`, `0.67` at `eps = 4`, against the printed `1e-5`, for every `sigma`.

**Numbers.** Exact Gamma values at `m = 12.8` million, larger set 5000: `0.2444, 0.1269, 0.0416, 0.00143` for `eps = 0.1, 0.5, 1, 2`; at `eps = 5` it is `1.6e-12`, so there this pattern does not refute the claim. Size 1000: `0.88` at `eps = 1`, `0.55` at `eps = 5`. Second method: normal approximation agrees to 3 digits; a direct simulation of (31) with `m = 200`, `n = 10`, `sigma = 3.7` gives `0.435` against exact `0.432`. The pool-size table of the note is reproduced (`|T|` = larger size).

**All patterns?** No: the failure is not true for each similarity pattern. For a fixed pattern the profile depends on `sigma`. Numeric (`m = 2000`, `n = 100`, `eps = 1`): the worst of six patterns is "added target at +1, all others at -1" (`0.053`), then equal similarities (`0.0045`); "added at -1, others at +1" gives `2e-5`. I did not prove which pattern is the worst. What is true for all `m, n, sigma`: the worst case over patterns is at least the Gamma profile; it tends to it when `sigma -> infinity` (the patterns are bounded). So the Gamma profile is exactly the best value that any noise scale can reach.

### 3.3 The other readings

1. **One noise value for each target, shared by all `x`.** `|T| = 1`: `s(x) - s(x') = cos(x,t) - cos(x',t)` without noise. Replace one: `delta = 1`. Add one: the new target wins both records with probability `>= Phi(-2/(sigma sqrt 2)) >= 0.07` for all `eps <= 10`, and the difference then has a value of probability 0 before. Fails for every `eps`.
2. **Public `|T|`, replace one, fresh noise.** The note says only that the count effect disappears. The printed claim still fails. `|T| = 1`: exactly `2 sqrt(m)/sigma`-GDP; with (32), `delta > 1e-5` from `m = 2` on for `eps` in `[0.5, 5]`, from `m = 3` for `eps = 0.1`, and at `m = 1` for `eps = 10` (`2.3e-5`; the classical calibration is not valid there). Paper sizes, others at cosine 0, one target from -1 to +1 for all pool images: `eps = 1`: `0.013` at 5000 targets, `0.65` at 1000 (normal approximation of the privacy loss: ONLY NUMERIC).
3. **Only one score is released** (the claim holds "for each score"). For `|T| >= 100` and `eps` in the grid I found no failure (largest value `2.8e-7`, at `eps = 0.1`). For small sets it fails: 9 against 10 targets, `eps = 1`: `3.2e-5`. This is the only reading that agrees with the experiments' sizes. The paper does not state it, and its observer sees all scores.
4. **Selection mask only.** With equal similarities the mask leaks nothing. My result does not refute a claim about the mask.

**Valid:** the DP-mean variant for fixed public `|T|`, by post-processing, where the classical calibration is valid. The attacks of the paper are not touched. The parameters are those of the experiments; the similarity pattern (all targets alike) is a worst case.
**Prior art.** Release of the noisy maximum VALUE is a known wrong variant (Laplace) [note's sources, not read by me]. I found no comment on this paper, no erratum, no Gamma formula. OpenReview not read.

## 4. D2: packing

- Lower bounds: right for concatenate-and-cut, next-fit, first-fit (also best-fit): notes of lengths `L-1, 1, L-1, 1, ...` and one added token: no old row survives, `N+1` new rows.
- Upper bound `(2N+1)C`: right for concatenate-and-cut (one token) and next-fit. Proof for next-fit: keep the invariant "new state `<=` old state plus one row" (row number, fill), in lexicographic order.
- **First-fit: `(2N+1)C` is not an upper bound.** `L = 20`, notes `3,3,17,9,7,8,8,5,5,11,14,6,18,3,12,8,4,2,13`, one note of length 16 added at the front: `N = 8`, new `N' = 10`, no common row, 18 changes `> 17`. First-fit is not monotone. Also for an added note of 3 tokens (`L = 12`) `N' = N+2` occurs. For one token I found only `N+1`. **Write `(N+N')C`, or restrict the statement to concatenate and next-fit.**
- (b) `ceil((l-1)/L) + 1` rows: right. A row that the note fills completely changes only by `C` if an empty row has gradient 0.
- (c) `2C` for each shared row, `C` for a row that only this patient uses. (d) `C ceil(t/L)`. Example (`32C` against `3C`): right.
- Source: 2512.03238 (v2, 9 July 2026) says in words that concat-then-split can cut one example into two, handled by group privacy, and recommends to switch packing off. Group size 2 is right for zero-out, not for add/remove. It is advice, not a theorem.
- Rule for practice: pack inside one patient, or use a fixed public assignment and pay `2C` per row.

## 5. D4: standard scaling

Read: Proposition 6, Appendix C.4, Table 2, Theorem 17. Records in `[-1,1]`, one record replaced, `s` = smaller standard deviation.
**Proof of the limit.** Replace `a` by `b`, mean `mu >= 0`. First order: `n * change = |(b-a)/s + (x-mu)((b-mu)^2-(a-mu)^2)/(2 s^3)|`. The value decreases in `s` and is largest for `x = b = -1`. As a function of `u = a - mu` it is `(1+mu)/s + u/s + (1+mu)((1+mu)^2-u^2)/(2s^3)`, with maximum at `u = s^2/(1+mu)`. The maximum increases in `mu`, and `mu^2 <= 1-s^2`. At `mu = sqrt(1-s^2)`: `u = 1-mu`, so `a = 1`, and the value is `2(1+mu)/s^3`. QED (a least upper bound in the limit, reached by data at `-1` and `+1`; for finite `n` I only have the examples).
Printed value too small iff `1-s^2 > s^4`, that is `s < 0.78615`. Cause: the proof uses `2/n` for the sensitivity of the variance; it is about `4/n` for an interval of length 2.
Numbers reproduced: `n = 1000`, `s = 0.6`: `0.016547` against `0.012593`; `n = 100`: `0.4008` against `0.2874`; divisor `n-1`: same conclusion. Grid search over `mu, a, b, x` agrees with the formula at 8 values of `s`.
Table 2 entry (Gaussian): `s = 0.1`: `1.55e4` against `4201`; `s = 0.2`: `840` against `526`; `s = 0.3`: no failure. The note has `15,356` and `800` because it does not count the changed record. Both are right.

## 6. D5: deduplication and secrets

Read: Definitions 2 and 3, Section 3.2, Propositions 5 to 7, Theorem 8 and proofs. `Dedup` replaces the second and later copies of a SENTENCE by a mask. `S` is a list, and one secret may appear in it several times (up to `k` data points). `Unique(S)` is not defined in the text; the natural reading is the set of different secrets.
**Statement.** Assume that raw sentences do not contain the mask token. Then `Dedup(D)` and `Dedup(D')` differ in exactly as many data points as there are DIFFERENT sentences with a secret of `S`. *Proof.* A later copy is masked in both. The first copy of a sentence `s` with a secret is `s` in `Dedup(D)`; in `Dedup(D')` it is a string that contains the mask, so it is different. A sentence without a secret is a first copy in `D` iff it is one in `D'`. QED
So one secret in `k` different sentences gives group size `k`, not 1. Under the reading "a secret occurs only in identical sentences" Proposition 7 is right. `delta = 0.9967` at `eps = 1`, `k = 20` (calibration `(1, 8e-5)`, `mu = 0.3085`): reproduced. A remark, not a main theorem. Rule: removal of identical notes does not reduce the number of notes that name one patient.

## 7. Targets for Lean, in order

**T1. Refutation on the line (very short; `decide` or `norm_num`).** `ball S c r = S.filter (|x-c| <= r)` in `Finset Int`; `Good S c := c in S and ball S c 10 = ball S c 30`; `IsDedup S K := K subset S`, every point in no good cluster is in `K`, and each good cluster has exactly one point in `K`, a good centre. For `S = {-29,-20,-11,11,20,29}`, all `K, K'` with `IsDedup S K`, `IsDedup (insert 0 S) K'`: the set of `x` in `S` with a different status has 4 elements, and all good clusters of both sets have at most 3 elements. Same for `T` with `z1 = 0`, `z2 = 200`: 8 against `2*3`. True for every valid output, so no tie rule is necessary.

**T2. Exact theorem.** Theorem A and Theorem A' for a general normed space, with `K` as a hypothesis (`forall T : Finset E, (forall t in T, |t| <= 1) -> pairwise 1 < |s-t| -> T.card <= K`) and `rep : Finset E -> E`, `rep B in B`. Then `IsGreatest` for two concrete spaces: `Real` (`K = 2`, value `2(M-1)`) and `Fin d -> Real` with the sup norm (`K = 2^d`: two points in one closed orthant of the unit cube have distance `<= 1`). Euclidean space: the lower bound `2d(M-1)` with the points `+-3 eta (1 - j/(4M)) e_i`. Do not use the kissing number of the plane; `K_2 = 5` needs angles. Use `Finset E` (distinct points) and not ids: this is the setting of the paper and it is shorter. **This is the best statement:** general space for the upper bound, concrete spaces for equality.
Corollary for training: sum of clipped vectors, `(K(M-1)+1) C` (`Core/Sensitivity`, `Core/GaussianTight`).

**T3. Noisy max.** (i) `m = 1`: `P_1(E) - e^eps P_2(E) = e^{-eps}/4` for `E = {score <= s + sigma u}`, `Phi u = e^{-eps}/2`: with `p = e^{-eps}/2`, `p - e^eps p^2 = p/2`. (ii) the pool bound of 3.2; concrete: `m = 12,800,000`, 100 against 101 targets: not `(2, 0.9)`-DP for any `sigma > 0`. Steps: `Measure.pi_pi` for `Phi(u)^n`; surjectivity of `Phi` on `(0,1)` (`OneDirection/Probit.lean`: `Phi`, `probit`); binomial variance as in `Noise/BinomialPrintedBound.lean` (`bin_variance` is private there); Mathlib `meas_ge_le_variance_div_sq`; `Real.add_one_le_exp` for `(1+1/n)^n <= e`. No Gamma law is necessary.

**T4. Scaling, one example.** 100 records `-1`, 900 records `+1`, one `+1` becomes `-1`. Record `-1`: before `-3`; after `-1.798/sigma'`, `sigma'^2 = 0.363196`, `sigma' >= 0.6026`. Change `>= 3 - 1.798/0.6026 > 0.0162 > 0.0126 >=` printed. `norm_num`.

**T5. Packing.** Next-fit and concatenation lower bound; fixed rows `2C`; one patient `C ceil(t/L)`. Easy; useful as a table.

**Order:** T1 + T2, then T3, T4 as an add-on to T2, T5, D5 as a remark. Importance for clinical training: T2 (near-duplicate notes are common: copied text) and T5.

## 8. Not read, not checked

OpenReview pages; the PMLR and ICLR PDF versions; code of any paper; the lists of citing papers; the PINQ paper; 1805.10277, 2008.07485, 2111.07812, 2107.06499; the full text of 2304.05890 and 1909.07918. Of 2309.05610 and 2512.03238 I read selected passages. `K_3 = 12`, the random-order extension (note, Section 1.5), the tokenizer remark (Section 6) and the clean Theorem 17 (iii), (iv) were not checked. Nothing was tested in Lean.
