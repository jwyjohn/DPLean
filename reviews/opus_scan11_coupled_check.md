# Referee check of round 11: coupled losses (Claude Opus 5.6, 24 December 2026)

> Note for this repository: this is the text of the review; in some reports a remark about local working files is shortened. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan11.md`; its claim names differ from the theorem names of the final document `docs/数据处理、误差反馈、模型合并与推测解码.md`. Claims that are not in the final document were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan11_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

Scripts (all mine, none reused from the scout): `scratch/night11/opus_s11_coupled/`. No Lean file was built or changed.
Order of work: I opened the scout's note, with its proofs, before the papers. So my reading of the sources is not blind. The scripts and the proofs below are my own.

## 0. Verdict table

| Claim | Correctness | Prior art | Closest source, date | Collision risk |
|---|---|---|---|---|
| C1. Prop. 4.1 of 2506.08347 as printed fails; also the comment "sensitivity C" in Algorithm 1 | FULLY PROVED (explicit batches of 3 and 6 tuples) | NOT FOUND | 2506.08347v3, 3 Feb 2026 | low-medium |
| C1(A). Rule 1/max, removal of one entity: exact value 1 + K(r-1)/2, K ≥ 2 | FULLY PROVED, attained | NOT FOUND | same | low-medium |
| C1(A'). **New.** The paper's own relation (delete positives, replace one negative): exact value 2 + K(1+k_neg)/2; printed 2 | FULLY PROVED, attained | NOT FOUND | same | low-medium |
| C1(B). Constant rule 1/K has sensitivity 1 | FULLY PROVED, attained | KNOWN | contribution bounding | - |
| C1(C). w* has sensitivity 1; optimal at (a,1,...,1) | FULLY PROVED, attained | NOT FOUND | weights by degree: Sealfon-Ullman 1905.10477 (2019); wPINQ 1203.3453 | low-medium |
| C1(C). "w* is the best rule" for a full frequency vector | **FALSE.** The rule w° below is ≥ w* everywhere and larger at some vectors | - | - | - |
| C1(D). **New.** w° is the largest rule among all rules that are optimal for isolated records; the exact trade-off with a floor | FULLY PROVED, attained | NOT FOUND | same as (C) | low-medium |
| C2. Dp-CLIP Prop. 3.1 fails for each choice of the constants; a factor b is missing | FULLY PROVED | factor b: NOT FOUND; practical message: PARTLY KNOWN | 2604.26467v2, Section II-B2, 2026 | medium |
| C3. Exact sensitivity of Logit-DP, both relations | FULLY PROVED; least upper bound for smooth cosine similarity | NOT FOUND | 2310.03104v2, 20 Feb 2025 | low-medium |
| C3. Lemma 4.5 is too small for all n ≥ 2 | FULLY PROVED; under 0.1 % at n ≥ 1000 | NOT FOUND | same | low-medium |
| C4. Noise that follows the realised batch size leaks when d is of order B² | Numbers confirmed with exact chi-square tails; scale law ONLY NUMERIC | effect KNOWN | library `Sampling/RealizedDivisor.lean` | medium |

I could reproduce every number of the note that I tested. The list is in Section 6.

## 1. C1: what the paper says (read: v3 complete main text, Appendices A, C to F, start and end of B; key lines also in v1 and v2: same text)

- Frequency: freq(u) = |B_+(u)| + |B_-(u)| = number of tuples that contain u anywhere.
- Prop. 4.1: clip norm C/max freq. Claim: change ≤ (1 + |B_-(u*)|) C. No factor 2 here.
- Algorithm 1: clip norm C/(2 max freq). Its last comment says "sensitivity C". It needs |B_-(u)| ≤ 1, which Algorithm 2 gives (negatives without replacement).
- **Neighbouring batches (Section 4.1).** u* in the positive edge: the tuple is deleted. u* only in a negative edge: the tuple stays, and u* is replaced by an arbitrary node.
- So with |B_-| ≤ 1: up to K tuples are deleted and at most one tuple is changed. K bounds the POSITIVE degree. The frequency is at most K + 1.
- **The gap.** Eq. (2) splits the batch in B_0, B_+, B_-. It gives B_0 the change 0. This is correct for a constant clip norm. With adaptive clipping the clip norm of a tuple in B_0 changes, because its other nodes lose tuples.

**Readings under which the printed bound is right.**
1. The clip norms of B_0 are not computed again (the frequencies are public, or the graph is fixed and only the content changes). Then the printed bound holds.
2. No node of a deleted tuple is in another tuple.
The paper recomputes: Algorithm 1 reads the frequencies from the batch, and Definition 3.1 removes the node and its edges. So the plain reading is not one of these two.

**Smallest examples** (`small.py`; exact fractions; valid for the paper: positive edges different, each node negative at most once).
- Prop. 4.1, k_neg = 1. Tuples (positive edge | negative): (0,1 | 2), (3,4 | 1), (2,5 | 6). Remove node 0. |B_-(0)| = 0. Change 3/2 C. Printed: C.
- Algorithm 1, k_neg = 4 as in the experiments, all positive degrees 1: (0,1 | 2,3,4,5), (6,7 | 1,·,·,·), and (v, fresh | fresh) for v = 2, 3, 4, 5. Six tuples. Remove node 0. Change 3/2 C. Printed: C.
- K = 5, k_neg = 4: 31 tuples. Change 14.5 C for Prop. 4.1 (printed 2 C), so 7.25 C for Algorithm 1 (printed C). A mean batch in the paper has 50 tuples.

## 2. C1: exact sensitivities

**Model.** A batch is a finite family of records. Record e has a set of r ≥ 2 different entities. f_x = number of records with x, f_x ≤ K. Clip norm of e: w(frequencies of e) ≥ 0. After the change, frequencies are computed again.
For one gradient, clip norms a and b give a change ≤ |a - b|, with equality for long gradients. So the largest change is
D = Σ_{e∋u} w(e) + Σ_{e∌u} |w(e) - w'(e)|. It is attained with parallel gradients of suitable signs. It holds in each real normed space ≠ 0.
Notation: k = f_u, c_x = number of records with both u and x, H_m = 1 + ... + 1/m, H_0 = 0.

**(A) 1 + K(r-1)/2.** I checked the note's proof line by line. It is complete. (K ≥ 2 is needed only for "attained".)

**(A') The paper's relation.** Positive degree ≤ K, each node at most once a negative, r = 2 + k_neg. Rule 1/max. Then the supremum is **2 + K(1 + k_neg)/2** for each K ≥ 1. If u* is not a negative of a surviving tuple, it is 1 + K(1 + k_neg)/2 (K ≥ 2).

*Proof, upper bound.* Let k tuples be deleted and let j ∈ {0,1} count the changed tuple T → T' (u* replaced by v).
1. The k + j tuples with u* pay ≤ 1/(k+j) each. Sum ≤ 1.
2. Let e be a tuple without u*. M, M' are its old and new maximal frequency.
3. If M' < M: charge e to x ∈ e with f_x = M. New frequency ≥ f_x - c_x ≥ 1. The change is ≤ 1/(f_x - c_x) - 1/f_x. At most f_x - c_x tuples are charged to x. So x pays ≤ c_x/f_x ≤ c_x/(c_x+1) ≤ c_x/2. (c_x = 0 pays 0.)
4. Σ_x c_x ≤ k(1 + k_neg) ≤ K(1 + k_neg).
5. If M' > M: only v can gain, and only by 1. So M = f_v, M' = f_v + 1. At most f_v such tuples. They pay ≤ f_v(1/f_v - 1/(f_v+1)) = 1/(f_v+1) in total. In this case T' contains v, so w'(T') ≤ 1/(f_v+1). Both together ≤ 2/(f_v+1) ≤ 1.
6. If there is no gain, w'(T') ≤ 1. Add 1, 4 and 5 or 6. ∎
*Attained:* u* in K positive tuples with fresh nodes; each of the K(1+k_neg) other nodes in one more fresh tuple; u* once negative in one fresh tuple; v fresh.
*Test* (`mixed.py`): the tree gives exactly 3, 4, 7/2, 5, 29/2 for (K, k_neg) = (1,1), (2,1), (1,2), (2,2), (5,4). 150 000 random batches: the largest ratio to the formula is exactly 1.

**Exhaustive test of (A), (B), (C)** (`enum.c`, integer arithmetic, all multi-hypergraphs up to order of labels):

| r, K, records ≤ | batches | max of 1/max rule | formula (A) | 1/K | w* | w° |
|---|---|---|---|---|---|---|
| 2, 2, 8 | 1 656 969 | 2 | 2 | 1 | 1 | 1 |
| 2, 3, 7 | 1 332 682 | 5/2 | 5/2 | 1 | 1 | 1 |
| 2, 4, 7 | 2 247 135 | 8/3 | 3 (needs 8 records) | 1 | 1 | 1 |
| 3, 2, 6 | 1 664 105 | 3 | 3 | 1 | 1 | 1 |
| 3, 3, 5 | 359 681 | 5/2 | 4 (needs 9) | 1 | 1 | 1 |
| 4, 3, 4 | 142 270 | 2 | 5.5 (needs 12) | 1 | 1 | 1 |

**Consequence that the note understates.** After correct calibration the max rule gives a record of maximal frequency M the norm 1/(M(1 + K(r-1)/2)). For r ≥ 3 this is below 1/K for every record. For r = 2 only isolated records (M = 1) can gain, and only for K > 2. For the paper's relation it is 1/(M(2 + K(1+k_neg)/2)). This is never above the constant rule 1/(K+2), and it is strictly below for k_neg ≥ 2.

## 3. C1(C): the best rule. Correction and complete theorem

**The note's proofs of S(w*) ≤ 1 and of the bound at (a,1,...,1) are correct.** They hold for multi-hypergraphs and for rules that depend on the position (an entity must be allowed in each position).

**But w* is not the best rule for a full vector.** Example r = 2, K = 4, frequencies (3,3): w* = 0, w° = 1/12. Example r = 3, K = 3, (3,3,1): w* = 1/12, w° = 1/6.

**Definition of w°.** For n ≥ 1 put h(n) = H_{n-1}, pos(n) = 1 if n ≥ 2 and 0 if n = 1, τ(n) = h(n) - pos(n). Then h, pos, τ are ≥ 0 and nondecreasing, and h(1) = 0. For a = (a_1, ..., a_r), 1 ≤ a_i ≤ K:

    G(a)  = Σ_i pos(a_i) + max_i τ(a_i)
    w°(a) = (r - 1 + h(K) - G(a)) / (K (r-1))

In words: with t = number of entities of frequency ≥ 2 and M = max a_i, w° = [1 + (H_{K-1} - H_{M-1} - max(t-1,0))/(r-1)]/K. The rule uses only M and t.
For edges (r = 2): w°(a,1) = (1 + H_{K-1} - H_{a-1})/K; w°(a,b) = (H_{K-1} - H_{max(a,b)-1})/K if a, b ≥ 2.

**Theorem D.** K ≥ 1, r ≥ 2. S(w) is the sensitivity for removal of all records of one entity.
- (i) w° ≥ 0, w° ≥ w*, and S(w°) = 1.
- (ii) S(w) ≤ 1 implies w(a,1,...,1) ≤ w°(a,1,...,1) for 1 ≤ a ≤ K.
- (iii) S(w) ≤ 1 and w(1,...,1) = w°(1,...,1) imply w ≤ w° at EVERY vector. So w° is the largest rule among the rules that are optimal for isolated records.
- (iv) For K ≥ 2 the set {S ≤ 1} has no largest rule. The price of the gain: w°(K,2,...,2) = 0, and 1/K is allowed there.
- (v) Let 0 ≤ λ ≤ 1 and w_λ = λ w° + (1-λ)/K. Then S(w_λ) = 1 and w_λ ≥ (1-λ)/K. Each rule with S(w) ≤ 1 and w ≥ (1-λ)/K everywhere has w(a,1,...,1) ≤ w_λ(a,1,...,1).

**Proof of (i).** *Two facts.* (F1) For 0 ≤ c < f: (f-c)(h(f) - h(f-c)) = (f-c) Σ_{m=f-c}^{f-1} 1/m ≤ c. (F2) For 1 ≤ k ≤ K: k(h(K) - h(k)) ≤ K - k. This is F1 with f = K, c = K - k.
*Nonnegative:* if K ≥ 2, G ≤ r + τ(K) = r - 1 + h(K). If K = 1, G = 0.
*w° ≥ w*:* G(a) ≤ Σ pos + Σ τ = Σ h(a_i), and w° ≥ 0.
*Sensitivity:* remove u, k = f_u ≥ 1. For x ≠ u the new frequency is f_x - c_x. For e ∋ u let s(e) = Σ_{x∈e, x≠u} pos(f_x).
1. For e ∋ u: G(e) ≥ pos(k) + s(e) + τ(k) = h(k) + s(e).
2. For e ∌ u: all frequencies of e go down, so G'(e) ≤ G(e). Also max τ(f) - max τ(f') ≤ Σ_{x∈e} (τ(f_x) - τ(f'_x)). So 0 ≤ G(e) - G'(e) ≤ Σ_{x∈e} (h(f_x) - h(f_x - c_x)).
3. Entity x ≠ u is in exactly f_x - c_x records without u. So Σ_{e∌u} (G - G') ≤ Σ_{x≠u, f_x>c_x} (f_x - c_x)(h(f_x) - h(f_x - c_x)) ≤ Σ_{x≠u, f_x>c_x} c_x, by F1.
4. If c_x ≥ 1 and f_x > c_x then f_x ≥ 2. So the last sum is ≤ Σ_{x≠u} c_x pos(f_x) = Σ_{e∋u} s(e).
5. K(r-1) D ≤ Σ_{e∋u} (r - 1 + h(K) - h(k) - s(e)) + Σ_{e∋u} s(e) = k(r-1) + k(h(K) - h(k)) ≤ k(r-1) + K - k ≤ K(r-1).
The last step is (K-k)(r-2) ≥ 0. *Attained:* u in K records with fresh entities: D = K w°(K,1,...,1) = 1. ∎
(The proof needs only |e| ≤ r. So records with fewer entities are allowed.)

**The tree T(f; b).** u is in K records with K(r-1) other entities y. Each y has frequency f: it is in f - 1 more records. The other entities of these records are not neighbours of u and have given frequencies b_2, ..., b_r (made with extra fresh records, which do not change). Removal of u gives

    K·w(record of u) + K(r-1)(f-1)·|w(f-1, b) - w(f, b)| ≤ 1   if S(w) ≤ 1.   (T)

**Proof of (ii).** f = 1 gives K w(K,1,...,1) ≤ 1. (T) with b = (1,...,1) and w ≥ 0 gives w(f-1,1,..) - w(f,1,..) ≤ 1/(K(r-1)(f-1)). Add for f = a+1, ..., K. The sum is w°(a,1,...,1). ∎
**Proof of (iii).** Equality at (1,...,1) forces equality in all steps of (ii): w(f-1,1,..) - w(f,1,..) = 1/(K(r-1)(f-1)) for 2 ≤ f ≤ K.
*Step 1, a vector (K, a_2, ..., a_r) with s entries a_i ≥ 2 after the first.* Take u in K records of this type; entity number i of each record has a_i - 1 more records with fresh entities. Each entity with a_i ≥ 2 pays (a_i - 1)/(K(r-1)(a_i-1)) = 1/(K(r-1)). So K w(K,a_2,...,a_r) + s/(r-1) ≤ 1. This is w ≤ (1 - s/(r-1))/K = w°(K,a_2,...,a_r) (K ≥ 2).
*Step 2, a vector with maximum M ≥ 2 and t ≥ 1 entries ≥ 2.* Raise the maximal entry from M to K with (T): w(M,b) ≤ w(K,b) + (h(K) - h(M))/(K(r-1)) ≤ [1 - (t-1)/(r-1) + (h(K)-h(M))/(r-1)]/K = w°(M,b). ∎
**Proof of (iv).** A largest rule W has W(1,...,1) = w°(1,...,1) by (i), (ii). So W ≤ w° by (iii). But w°(K,2,...,2) = 0 < 1/K. ∎
**Proof of (v).** S is convex (triangle inequality), S(w°) = S(1/K) = 1, and K w_λ(K,1,...,1) = 1. Upper bound: in (T) the records of u have w ≥ (1-λ)/K. So w(f-1,1,..) - w(f,1,..) ≤ λ/(K(r-1)(f-1)). Add as in (ii). ∎

**Tests.** `lp_full.py`: linear program over all symmetric rules, (r,K) = (2,2..5), (3,2..4), (4,2..3), (6,2). With w(1,...,1) optimal, the LP maximum of each single entry equals w° to 1e-6: 0 mismatches at 95 vectors. Without this condition larger entries exist (for example (2,2), r = 2, K = 5: 0.3167 against 0.2167). `lp_mix.py`: (v) is exact to 1e-15 in 15 cases. `randtest.py`: 60 000 random batches, no violation.

**Other neighbouring relations for w°.**

| Relation | Sensitivity of w° | Rule 1/max |
|---|---|---|
| add or remove one entity (all its records) | 1, attained | 1 + K(r-1)/2, attained |
| add or remove one RECORD | (1 + H_{K-1}/(r-1))/K ≤ 1, attained | **(r+1)/2 > 1**, attained (K ≥ 2) |
| replace an entity by a fresh one | 2, attained | ≤ 2 + K(r-1) |
| replace an entity by one that is already in the batch | ≤ 1 + r(K-1)/(K(r-1)) < 3; **can exceed 2** (133/60 found) | not studied |
| paper's relation, positive cap K, computed with cap K+1 and r = 2+k_neg | 1 + (1 + H_K/(1+k_neg))/(K+1), attained in 5 trees | 2 + K(1+k_neg)/2, attained |

*One record, proof.* Remove e0. c_x = 1 for x ∈ e0. The others pay ≤ Σ_{x∈e0} pos(f_x) by F1. And G(e0) ≥ Σ pos(f_x). So K(r-1)D ≤ r - 1 + h(K). For the paper's relation: delete all tuples of u* (≤ 1), then add T' (one record).
So the max rule fails even for record-level privacy.

**Numbers for the paper's relation, K = 5, k_neg = 4, each rule divided by its sensitivity** (isolated record): constant 1/7 = 0.143; max rule 0.069; w° 0.195. The gain of the best rule is 1.37, not 1.42.

**Limits.** (1) If each role has its own entities (patient, clinician, hospital), an entity cannot change its position. (i) still holds with the common cap. For (ii) at a ≥ 2 and r ≥ 3, my relaxation argument shows that a role-dependent rule could be larger. I did not settle this. Different caps per role are open. (2) K must hold in both batches. The cap itself is a separate stability problem.

## 4. C1: which end-to-end claim depends on Prop. 4.1

- Theorem 4.2 has the hypothesis "change ≤ C for all pairs that differ in up to K positives and one negative". FREQ-CLIP does not satisfy it. So Theorem 4.2 is not refuted, but Corollary 4.1 (Algorithm 3 has the RDP of Eq. (3)) has no valid proof.
- I recomputed the table of the note with my own code (`e2e.py`): K = 5, σ = 1, ε = 1: rate 1: 0.4180 against 0.1269; 0.7: 0.1546 against 0.1263; 0.6: 0.1014 against 0.1245. Same values. So Corollary 4.1 as printed fails at high rates.
- **At the rate of the paper (1e-5) I also found no violation.** The largest contributions need several rare events in one step. This is not a proof that the printed ε is valid.

**Accounting at small rates.**
1. *Move the rare event to δ.* Couple the two batches as in Appendix B. Let p be the probability that the coupled change is larger than C. Replace the mean of the first law by its projection on the ball of radius C in this event. The law moves by at most p in total variation. The changed pair satisfies Eq. (3). So T steps are (ε, δ + T p)-DP, if (ε, δ) comes from Eq. (3). This uses the coupling proof of Theorem 4.2, which I read only in part.
2. Under Algorithm 1 the change is ≤ [1{k+j ≥ 1} + j + m/2] C/2, with m neighbour coincidences. So "bad" needs (j = 1, k ≥ 1, m ≥ 1) or m ≥ 3.
3. My union estimate at the default parameters (K = 5, k_neg = 4, rate 1e-5, m = 5e6, n = 1e6): p ≤ about 4.4e-12 per step. This adds 10 % of δ = 2e-7 after about 4500 steps.
4. For MAG-CHN I do not know the batch size (the HTML does not state it). With a batch of 256 (my assumption) p is about 1.4e-6 per step and δ = 3.5e-6. Then this simple argument is not enough.
5. *Do not repair the RDP proof by inserting the correct change.* At order 5 the rare terms give Ψ - 1 of about 7e10 against the printed 0.23 (`small.py`). At orders ≤ 4 they are negligible. This speaks about the proof method, not about the true divergence.
6. The clean repair: use w° (or w_λ) with the noise scaled by 1 + (1 + H_K/(1+k_neg))/(K+1), which is 1.243 for K = 5, k_neg = 4. Then the hypothesis of Theorem 4.2 is true.
7. The constant rule with an accountant that uses the law of the number of records of u* (Appendix C) is also valid. At small rates it can be better. I did not compare the utility.

**Prior art (C1).** Searched: arXiv API (12 queries), web search (6 queries), 2611.33672 (25 Nov 2026: node-stable projections; main parts and keyword search), 2511.20125, 2503.03622, 1905.10477, 1203.3453, 1208.4586 (keyword search in the HTML).
- KNOWN: a change of degrees by one node can change the treatment of other edges (2511.20125, 2611.33672). Weights of edges that depend on degrees, for node privacy (1905.10477: wt = max(0, 1 - βt) and the minimum over the two ends; smooth sensitivity). Weights 0.5/d for the edges of a vertex (wPINQ papers, search summary).
- NOT FOUND: the exact values, the harmonic rule, its optimality, or a public report of the gap. 2611.33672 calls the hypergraph case less studied.

## 5. C2, C3, C4

### C2. Dp-CLIP, 2306.08173v2 (1 March 2024). Read: Algorithm 1, Prop. 3.1 = C.3 with proof, Remark 3.2, training details, Theorem 5.4, Cor. C.16, C.17. v1 not read.

- The batch gradient is clipped ONCE to c. The noise σc N(0,I) is added to this one vector. There is no division by b. Batches have the fixed size b. The proof replaces one pair and finds the sensitivity 2c. This is correct.
- Then the proof cites known results. With sensitivity 2c they need σ of order (b/n)√(T log(1/δ))/ε. The printed σ has 1/n in place of b/n.
- Readings under which the printed σ is right: the noise is measured for a mean of b separately clipped terms; or b is bounded by a constant. Neither is Algorithm 1 with a free b < n/10.

**Statement.** For all C_ε, C_σ > 0 there is b such that for n = 11b, T = 1, δ = 1/100, ε = C_ε/121, σ = C_σ√(log 100)/(nε), two laws of the release are not (ε,δ)-close.
*Proof.* In units of c: a batch without record 1 has gradient 0 (all other pairs have the same constant embeddings). A batch with record 1 gives +1 for D and -1 for D' (the image embedding of record 1 turns with speed +v or -v, v large). P(record 1 in the batch) = 1/11. So P = (10/11) N(0,σ²) + (1/11) N(1,σ²) and Q has -1 in place of 1. Let A = {x > 1/2}. Chebyshev: P(A) ≥ (1/11)(1 - 4σ²), Q(A) ≤ 4σ². Here σ = 11 C_σ √(log 100)/(C_ε b) → 0 as b → ∞, with ε fixed. Choose b with 4σ²(1/11 + e^ε) < 1/11 - 1/100. Then P(A) > e^ε Q(A) + δ. Also ε = C_ε b² T/n² and b < n/10. ∎

- Own checks (`c234.py`): clipped gradient of the real CLIP loss (τ = 0.07; b = 2, 32, 256) is +1, -1, 0. True δ ≥ 0.0515, 0.0874, 0.0902 in the three cases of the note. With σ multiplied by b the values are 9.0e-5, 0, 0 (the first is still above 1e-5, because C_σ = 1 is too small there).
- The table "needed C_σ" of the note agrees with a second method (Gaussian limit): 49.1, 1010, 11028 for b = 32, 512, 5000. Divided by b: 1.5, 2.0, 2.2.
- What stays valid: the algorithm with correct noise. The reported ε come from an RDP accountant, not from Prop. 3.1. The factor 2 there is an open question (code not seen).
- Theorem 5.4 uses the same σ with b = νn. Its privacy part has the same missing factor. I did not test it with its linear loss.
- Prior art: 2604.26467v2 says that at a fixed noise a larger batch cannot raise the signal, and gives 2C. 2612.19012 (11 Dec 2026) gives 2C and says that the factor 2 cannot be lowered in general. Neither mentions the factor b of Prop. 3.1 (keyword search). I found no journal version.

### C3. Logit-DP, 2310.03104v2 (ICLR 2025). Read: Theorem 4.2, Cor. 4.3, 4.4, Lemmas 4.5, 4.6, Algorithm 1, proof of Lemma 4.5.

Logits in [-1/τ, 1/τ], E = e^{2/τ}, a = E/(E+n-1), β = 1/(1+(n-1)E), similarity gradients clipped to B, n ≥ 2.
- n against n-1 records: S = 2B[(1-β) + (n-1)a]. Same n, one record replaced: S = 2B[2(1-β) + (n-1)a].

*Proof.* Coefficients: p_ij - 1{i=j}, p = softmax of row i. *Row n* pays Σ_j |p_nj - 1{j=n}| = 2(1 - p_nn) ≤ 2(1-β). *Row i < n, removal:* the new row is p_ij/(1-p_in). Column n pays p_in; the others pay Σ_{j<n} (p_ij/(1-p_in) - p_ij) = p_in. Sum 2p_in ≤ 2a. *Row i < n, replacement:* let p, q be the two values in column n. Column n pays p + q, the others |p - q|. Sum 2 max(p,q) ≤ 2a. Row n pays twice. The bounds are reached at p_nn = β (logit -1/τ, others 1/τ) and p_in = a (logit 1/τ, others -1/τ). The rows are independent. ∎
- The extreme logits come from real unit vectors: x_i = v, x'_j = -v for i, j < n; x_n = -v, x'_n = v. (I checked n = 4.) At similarity ±1 the gradient of a smooth cosine is 0. So for cosine similarity the value is a least upper bound, not attained.
- **Why Lemma 4.5 is too small.** The proof puts the same p_n in G_1, G_2 and L. But G_1 belongs to row n. Exact minus printed = 2B(a - β) > 0 for n ≥ 2.
- **One-line repair (new).** Take G_1 = 2(1-β), G_2 = Σ_{i<n} = (n-1)a, L = a in the paper's Theorem 4.2. The bound is then the exact value.
- Read literally, with G_2 as printed in (4) (sum over all i ≤ n) and separate suprema, the constant is 2(1-β) + 1 + (n-2)a + (n-1)a: 17.66 at n = 1000 (printed 16.65, exact 16.67).
- Algorithm 1 draws batches of a fixed size. For fixed-size sampling the replacement value is the relevant one: 18.67 at n = 1000, 18.77 at n = 10 000. This is 12 % more than printed.
- Search over corner logits, n = 2, 3, 4, 5, τ = 1, 0.5: equal to both formulas to 4 decimals.
- Temperature: τ = 0.1 gives 2048 at n = 1024 and 20 000 at n = 10 000. So "independent of n" is a statement about τ near 1.
- Cor. 4.4: ε = √(log(1.25/δ))/σ. If σ is the standard deviation in units of the sensitivity, δ = 1e-5 at ε = 1 fails (true 3.74e-5). With the factor 2 under the root it is the usual formula.

### C4. Realised batch size

- N(0, s²B² I_d) against N(0, s²(B-1)² I_d), ε = 1: δ = 0.0361 (B = 2048, d = 1e6), 0.572 (d = 1e7), 0.419 (B = 256, d = 1e5). Scale 2B-1 gives the same to 0.002.
- Simple rule (numeric): the pair acts like a Gaussian mechanism with μ ≈ √(2d)/B.
- **Missing in the note:** these numbers are for a target record that IS in the batch. With Poisson rate q the discrepancy is at most q times this value.
- Rule: scale the noise by a public number (expected batch size or a public bound). Effect known. I advise no separate file.

## 6. Numbers of the note

- Reproduced: table 1.2; values 2, 5/2, 7/2, 27/2; 1.75 C (by formula); the three rows K = 5 of table 1.5; all numbers of 2.3; tables 3.3 (n = 16, 1000, 10 000; temperatures); 3.7e-5; the four values of Section 4.
- To correct: "Best rule" in (C) must be "best at (a,1,...,1)"; use w°. The factor 1.42 is for pure removal; 1.37 for the paper's relation.
- Not recomputed: rows K = 20 and 40 of table 1.5, `freq_vs_const.py`, table 3.4, Section 5.

## 7. Targets for Lean, ranked

| Rank | Target | Practitioner rule | Length | Collision |
|---|---|---|---|---|
| 1 | Theorem D with (A) and the 6-tuple certificate | yes: w_λ; do not use 1/max frequency | medium | low-medium |
| 2 | C3: exact constants of Logit-DP, both relations | yes: noise for fixed-size batches and small τ | short | low-medium |
| 3 | C2: Prop. 3.1 for every pair of constants | yes: noise ∝ b/n, not 1/n | short | medium |
| - | C4 | remark only | - | medium |

**Target 1, design.** Types: `ι` records, `V` entities, `own : ι → Finset V`, batch `S : Finset ι`. `f S x = #{e ∈ S | x ∈ own e}`. Real functions `h n = H_{n-1}` (h 0 = h 1 = 0), `pos n = if 2 ≤ n then 1 else 0`, `τ = h - pos`. `G S e = Σ x ∈ own e, pos (f S x) + sup over own e of τ (f S x)`.
- T1 (upper bound). Hypotheses: 2 ≤ r, 1 ≤ K, `(own e).card ≤ r`, `f S x ≤ K` for all x. Conclusion: for each u and S' = {e ∈ S | u ∉ own e}: ‖Σ_{e∈S} clip (C w°(S,e)) (g e) - Σ_{e∈S'} clip (C w°(S',e)) (g e)‖ ≤ C. Proof: Section 3, steps 1 to 5, and the lemma ‖clip a x - clip b x‖ ≤ |a - b| (a, b ≥ 0; both sides are multiples of x, and min(·,‖x‖) is 1-Lipschitz).
- T2 (optimality, edges only: r = 2). w : ℕ → ℕ → ℝ, symmetric, ≥ 0. Only one family is needed: the rooted tree with degrees K, f, b, 1 (vertices: root, Fin K, Fin K × Fin (f-1), Fin K × Fin (f-1) × Fin (b-1)). It gives K w(K,f) + K(f-1)|w(f-1,b) - w(f,b)| ≤ 1. From this inequality (ii), (iii), (v) are finite sums. State T2 with this inequality as a lemma.
- T3 (certificate). The 6 tuples of Section 1, clip norm 1/(2 max freq), gradients in ℝ: +1 for the tuple of node 0, -1 for the others. Sum before: 1/4 - 5/4 = -1. Sum after: -5/2. Change 3/2 > 1. `decide` or `norm_num`.
- T4. The max rule: value 1 + K(r-1)/2 (Section 2). Optional: (A').
- Library: `clip`, `norm_clip_le`, `clip_of_norm_le` in `DPLean/Core/Sensitivity.lean`. Mathlib: `harmonic`, `harmonic_succ`, `Finset.sum_comm'`. The clip lemma with two thresholds is new. I compiled nothing.

**Target 2.** Statement as in C3 for finite sums: `p i j = exp(z i j)/Σ_k exp(z i k)`, |z| ≤ 1/τ, vectors ‖g i j‖ ≤ B. Upper bound: triangle inequality. Lower bound: parallel vectors of norm B and the corner logits. Add the corollary "exact - printed = 2B(a - β) > 0".

**Target 3.** State it for a batch gradient oracle with values in ℝ, as in the proof of C2. The library has the pattern "for every pair of constants". Chebyshev is enough.

**Wording for C1.** "The inequality as printed fails for these batches, when the frequencies are computed again. We found no violation of the final guarantee at the sampling rate of the experiments."

## 8. Not read

OpenReview, proceedings versions, all code repositories, v1 of 2306.08173, the middle of Appendix B of 2506.08347, wPINQ and 1905.10477 beyond keyword search. Semantic Scholar refused the citation lists (rate limit). pith.science answered without content (status 202). So I could not check citing papers completely.
