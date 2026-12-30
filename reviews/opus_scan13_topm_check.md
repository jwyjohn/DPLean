# Referee check of round 13: the exact patient cost of a noisy top-m selection on a shared validation batch (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that chose the targets and coordinates this work. The candidates under review came from a search by a different model (gpt-6.3-astra); the Lean proofs were written later by that model. The work belongs to round 15; the title and the file name keep the numbering of round 13. The scouting notes and brief files that the review names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. A short list of the claims is `reviews/claims_scan15.md`; the claim names of the review differ from the theorem names of the final text (section 3.17 of `README.md`). Claims that are not in the final text were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan13_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. Where the review reads the code of a public program, that is the reviewer's reading of the source pages (the program was not run); this repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

## 0. Verdict

| Claim | Correct? | Hypotheses needed | Prior art | Depth | Recommendation |
|---|---|---|---|---|---|
| One round: least pure ε = log E[R(J)] | Yes, exact | iid noise, continuous positive density, log F and log(1−F) concave; m, K, N, k, b, z public; real or binary utilities in [0,1]; rows sampled uniformly without replacement, independent of the data | m = 1, no sampling: KNOWN. Hypergeometric group mixture: KNOWN (other mechanism). Combination for a top-m set: NOT FOUND | small exact answer | Lean file is possible, LOW priority |
| T rounds, fresh batches: T·log E[R(J)] | Yes, exact, adaptive candidates allowed | same; batches independent between rounds | basic composition | easy | with the above |
| T rounds, one hidden batch: log E[R(J)^T] | Yes, exact, adaptive candidates allowed | same; the batch is never shown | FOLLOWS EASILY (compose first, then sample) | easy | with the above |
| Reuse costs strictly more | Yes, iff T ≥ 2 and J is not constant (0 < k < N and 0 < b < N) | R strictly increasing | known effect (strict Jensen) | remark | with the above |
| "The result sharpens arXiv 2610.06236" | No. The variant is an INVENTION of the scout (the scout says that the loop is changed) | | | | do not write it as a correction or a sharpening |

The claim needs no correction. State the log-concavity hypothesis: with Cauchy noise the formula FAILS (Section 3).

## 1. The source, read before the scout's note

arXiv 2610.06236v1, "DP-ES", HTML page. I read it through a page tool that answers questions on the text, not line by line.
- Batch: Algorithm 1 draws `B` INSIDE the loop over the candidates. So each candidate has its own batch. The words "same batch", "shared" and "reuse" are absent.
- Noise: Gaussian, standard deviation z·C_clip/b, on each score. Experiments: z = 10, b = 10, n = 200, at most TK = 18 scores. The optional Gumbel noise is post-processing.
- Release: all K noisy scores per round are counted as released. Selection is post-processing. No "sets only" variant is described.
- Privacy unit: one record. Group privacy is only mentioned as a scaling of ε. No patient or user analysis.
- Guarantee: (ε, δ) by Rényi accounting, ε ≤ 0.71 at δ = 1e-5. No pure DP.
- "Theorem 3" is cited, but no theorem with this number is stated. Appendix D.3 is prose.

I found NO paper that uses the variant "one hidden batch for all candidates, only the set of the top m is released". DP-OPT (arXiv 2312.03724v2) scores all candidates on one validation set,
but it uses the exponential mechanism, releases one prompt, and describes no subsampling. So the result does not test or sharpen anything in print.

## 2. Derivation (written in `expectation.txt` before the note was opened)

Let v ∈ [0,b]^K be the summed utilities in the batch, and P_S(v) = Pr[min_S (v_i + zZ_i) > max_{S^c} (v_i + zZ_i)].

**(i) Finite.** v is bounded and the noise has a positive density, so P_S is bounded below by H(−b/z) > 0. The pure parameter is finite for Gaussian noise. It tends to infinity when the range is unbounded.

**(ii) j patient rows in the batch.** P_S increases in v_i for i ∈ S and decreases for i ∉ S. So the worst patient rows are 1_S in one table and 1_{S^c} in the other.
Let w ∈ [0, b−j]^K be the sum of the shared rows. The claim is

  P_S(w + j1_S) / P_S(w + j1_{S^c}) ≤ P_S(j1_S + (b−j)1_{S^c}) / P_S(b1_{S^c}) = H((2j−b)/z) / H(−b/z) = R(j).

Log-concavity of P_S in v alone is not enough, because one coordinate moves at a time. For log-concave densities the needed property is log-supermodularity:
the density ∏p(x_i − v_i) is MTP2 in (x,v), the event {x_i > x_l, i ∈ S, l ∉ S} is a sublattice, so P_S(p)P_S(q) ≤ P_S(p∧q)P_S(p∨q) (Karlin and Rinott; Ahlswede and Daykin).
Two uses, with P_S(v + s1) = P_S(v), and with (a, c) for the parts on S and S^c:
1. p = (w_S + j, w_c), q = (j, w_c + 2j): P(w_S+j, w_c)·P(0, w_c+j) ≤ P(j, w_c)·P(w_S, w_c+j).
2. p = (2j, w_c + j), q = (0, b): P(j, w_c)·P(0, b) ≤ P(0, w_c+j)·P(j, b−j).
Their product gives the claim. The step q in 2 uses w_c + j ≤ b.

- The denominator is the same for each j: with patient rows and shared rows all 1_{S^c}, the sum is b·1_{S^c} for every batch.
- R(0) = 1. R is strictly increasing because the noise has a positive density.
- The set S is any fixed set. By symmetry of iid noise all S give the same value. Both directions of adjacency are covered, because the relation is symmetric.

**(iii) The mixture.** P_B ≤ R(j_B)·Q_B for each batch does NOT give E[R(J)] at once, because Q_B can depend on the batch. The missing step: put the patient rows of the second table at 1_{S^c}
(this lowers Q and raises the ratio). Then a swap of a shared row for a patient row lowers Q_B. So E[Q_B | J = j] is nonincreasing in j. R is nondecreasing. Chebyshev's inequality gives
E[R(J)Q_B] ≤ E[R(J)]·E[Q_B]. So E[R(J)] is an upper bound. It is attained: shared rows 1_{S^c}, patient rows 1_S against 1_{S^c}. The tables are the same for all j, and Q_B is constant. EXACT.

**(iv) Composition.** Fix a transcript. The candidates of each round are functions of its prefix.
- Fresh: the likelihood ratio is a product of T factors, each ≤ E[R(J)]. The same tables and the same set in all rounds attain each factor at once.
- Reused: for a fixed batch P_B ≤ R(j)^T·Q_B with Q_B = ∏_t Q_{B,t}. The swap lowers each factor, so the argument of (iii) holds with R^T. The same example attains it.
- Mixed schedules (blocks of lengths t_i, one batch in each block): Σ_i log E[R(J)^{t_i}].

**(v) Adjacency.** Take "with the patient" (N rows) against "without the patient" (N − k ≥ b rows), with fixed b. The direction with/without has the SAME value E[R(J)]:
fill the places of the patient rows with random unused shared rows, then use (ii) and (iii). The other direction is not larger. Enumeration (6,2,3,3,1,1): 4.284359112 and 0.873222306, formula 4.284359112.

**(vi) Other noise.** Laplace and Gumbel are log-concave, so the same proof holds. For Gumbel, H(d) = ∏_{h=1}^m h/(h + (K−m)e^{−d}), a closed form.

**A general fact behind (iii).** Let any mechanism have pure group ratios R(j) (j replaced rows, R nondecreasing). Sampling b rows without replacement then gives log E[R(J)] for a group of k rows.
Proof: for i ≤ j a batch with j patient rows can be swapped to one with i patient rows, still at distance j. So E[P|j] ≤ R(j)·min_{i≤j} E[Q|i], and Chebyshev finishes.
So the sampling part is not special to top-m. Only R(j) and the attainment are.

## 3. Numbers (own programs: `ref_check.py`, `extra.py`, `compare.py`)

| Check | Result |
|---|---|
| Example (200,5,10,6,2,10,3), Gaussian | fresh 0.532484, reused 0.892155 (grid and adaptive quadrature agree). Scout's 0.53248 and 0.89216 reproduced |
| Same, Laplace / Gumbel (standard, same z) | 0.354084 / 0.520336 and 0.306235 / 0.428739 |
| R(0..5), Gaussian | 1, 1.73767, 2.90205, 4.6625, 7.21345, 10.7584 |
| All binary tables, N=6, k=2, b=3, K=3, m=1, T=2 rounds with a repeated table | Gaussian z=0.5: 28.580268606 and 30.038044529; z=2: 2.884520569 and 3.192023967. Enumeration = formula. Gumbel the same. Laplace agrees with quadrature to about 1e-5 (coarse grid at a kink) |
| Same with m=2; and N=5, k=2, b=3, K=4, m=2 | enumeration = formula |
| Random real shared vectors, 400 per noise | Gaussian, Laplace, Gumbel: no excess over R(j) |
| Cauchy noise, z=0.5, two fresh rounds | enumeration 3.149959 > formula 2.992523. The formula fails without log-concavity |
| m = 1 | R(j) equals the printed single-winner ratio of arXiv 2402.06137 with c = b/z and Δ = j/z |

The enumeration fixes one set S; the other sets follow by symmetry. It uses one table for both rounds. Adaptive tables are covered by the proof, not by the enumeration.

How much does the exact formula give? "Simple" is the classical bound for one row, then group privacy: k·log(1 + (b/N)(R(1)^t − 1)).

| (N,k,b,K,m,z,T) | fresh exact / simple | reused exact / simple |
|---|---|---|
| (200,5,10,6,2,10,3) | 0.5325 / 0.5433 | 0.8922 / 0.9628 |
| (200,20,10,6,2,10,3) | 1.9865 / 2.1732 | 2.8855 / 3.8511 |
| (200,5,10,6,2,4,3) | 3.923 / 4.594 | 10.22 / 16.69 |

In the scout's own example the gain is 2 % (fresh) and 7 % (reused). For the worst pair of tables of this example, ε at δ = 1e-5 is 0.302 (fresh) and 0.402 (reused).
This is one pair only, so it is a lower bound on the (ε, δ) cost, not a guarantee.

## 4. Prior art (own search)

**KNOWN**
- Pure DP of the Gaussian single winner with bounded queries: arXiv 2402.06137 (Theorem 12 in the HTML version that I opened; Theorem 8 in v2 according to other files here). It is R(j) for m = 1. It treats no set, no sampling, no group. arXiv 2608.26324v1, Lemma E.1 and equation (26), uses it for one winner.
- log(1 + q(e^ε − 1)) for sampling without replacement: arXiv 1807.01647, Theorem 9, with a matching example.
- The hypergeometric mixture for a group and fixed-size batches: arXiv 2401.10294, Theorem 3.3, for DP-SGD with Gaussian noise, tight. The scout's note does not name this paper. The binomial version is in arXiv 2407.07737 and 2403.04867.
- Unordered top-k with Laplace noise 2k/ε is pure DP: arXiv 2105.08233, Theorem 2.1, not claimed tight, unbounded scores.

**FOLLOWS EASILY**: the general sampling fact at the end of Section 2; both composition formulas; the strict gap.

**NOT FOUND**: R(j) for a top-m set with bounded scores; the exact value of the combination; a paper that studies reuse of one hidden batch in private prompt search.

**Overlap with this library**: `GaussianWinnerAllScores.lean` (exact profile of the winner, whole panel, patient with k rows, no sampling), `GaussianWinnerSup.lean`, `FixedNoisyReference.lean`,
`Literature/GroupSampling.lean` (binomial group mixture, cites 2401.10294), `Nested/FixedBatch.lean` (swap identity for one unit). `groupWin` is "the winner lies in a group"; it is not the top-m event.

Not read: PDF-only pages, among them "Differentially Private Simple Genetic Algorithms" (PoPETs 2023) and a user-level sampling paper (SIGMOD 2024, article 34);
arXiv 2612.11466 (HTML gives 404); arXiv 2403.04867, Appendix K.3 (outside the text that the tool returned), so I did not confirm the note's citation of Proposition K.4. OpenReview, Google Scholar and eprint were not searched. Collision risk: low to medium.

## 5. Importance

A person who tunes prompts on patient notes learns that a hidden batch should be redrawn in each round, and gets the exact price of not doing so, but only for a protocol that no paper we found uses.
Pure ε is not the usual currency: practitioners use (ε, δ), and here the pure value is clearly larger than ε at δ = 1e-5 for the worst pair; the pure value is useful only as a guarantee without δ and with exact composition.
The gap between fresh and reused batches is a known effect (sampling helps less when it is done once before composition), so the new part is the constant, and the simple bound is already within 2 % of it in the main example.

Depth: a small exact answer. It is not a result that people would cite for itself.

## 6. The scout's note, Section 1 (opened after Sections 1 to 3 were done)

I agree with the statement, the proof, and the numbers.
- The note's proof of (ii) uses one-dimensional CDF ratios (a cut-off argument), not MTP2. I checked each step. It is correct, and it is better for Lean. It needs only log F and log(1−F) concave.
- The note says itself that it "changes the loop" of the paper and that it gives "a separate guarantee". This is fair.
- The hypotheses "continuous, strictly increasing CDF, log F and log(1−F) concave" are the right ones. The block formula is right.
- Differences: (1) the note rates the importance "High"; I rate it low to medium. (2) It does not name arXiv 2401.10294. (3) It does not compare with the simple bound (2 % in its example).
  (4) It does not say that the sampling step holds for every mechanism. (5) It does not treat add/remove; the value is the same. (6) It gives no example that log-concavity is needed; Cauchy noise is one.
- I did not rerun `panel.py`, and I did not check its 262,144-pair count or Section 2 of the note.

## 7. Lean plan and ranking

**Rank 1 (short, reusable): group amplification for fixed-size batches, pure form.**
Let U be finite, |U| = N, A ⊆ U with |A| = k, b ≤ N. Let P, Q : Finset U → ℝ be nonnegative and R : ℕ → ℝ be nonnegative and monotone. Hypotheses: P(B) ≤ R(|B∩A|)·Q(B) for |B| = b, and
Q((B \ {u}) ∪ {a}) ≤ Q(B) for u ∈ B \ A, a ∈ A \ B. Conclusion:
Σ_{|B|=b} P(B) ≤ (Σ_j C(k,j)C(N−k,b−j)/C(N,b)·R(j))·Σ_{|B|=b} Q(B).
Proof: (1) let S_j be the batches with |B∩A| = j and q_j the mean of Q on S_j. Count the pairs (B, u, a) in two ways: each B ∈ S_j has (b−j)(k−j) swaps, and each B' ∈ S_{j+1} comes from
(j+1)(N−k−b+j+1) pairs. So q_{j+1} ≤ q_j. (2) |S_j| = C(k,j)C(N−k,b−j). (3) Σ_j p_j R(j) q_j ≤ (Σ p_j R(j))(Σ p_j q_j), because Σ_{i,j} p_i p_j (R(i)−R(j))(q_i−q_j) ≤ 0.
Use R^t for a reused batch. Helpful: `Finset.powersetCard`, the swap in `DPLean/Nested/FixedBatch.lean`, and Mathlib's `Algebra/Order/Chebyshev.lean` for the pattern (the weighted form is done by hand).

**Rank 2: the top-m file (Gaussian; the CDF hypotheses may stay general).**
Definitions: `setProb z v S` = Gaussian product measure of {x | ∀ i ∈ S, ∀ l ∉ S, v l + z x l < v i + z x i}; `H K m d` = the same probability with shift d on m coordinates; `R j = H((2j−b)/z)/H(−b/z)`.
Statement: for 1 ≤ m < K, 1 ≤ k ≤ N, 1 ≤ b ≤ N, z > 0, T ≥ 1, the set of all log likelihood ratios of transcripts (tables in [0,1], adaptive on the released sets, the k rows of A replaced)
has the greatest element T·log Σ_j p_j R(j) for fresh batches and log Σ_j p_j R(j)^T for one reused batch. If T ≥ 2, 0 < k < N and 0 < b < N, the second is strictly larger.
Proof:
1. Monotonicity of `setProb` by inclusion of events. Common shifts do not change it.
2. Let G(t) = ∏_{i∈S}(1 − F(t − a_i)), B(t) = ∏_{l∉S}F(t − c_l), B_h(t) = B(t+h). Then setProb = ∫G dB, and with the lead raised by h it is ∫G dB_h.
3. Ratio facts: ρ = B_h/B is nonincreasing (log F concave). If scores in S are raised, r = G'/G is nondecreasing (log(1−F) concave).
4. Key lemma. Let c = ∫G dB_h / ∫G dB. Then ∫G' dB_h ≤ c∫G' dB. Proof: for each t, ∫_{(t,∞)}G dB_h ≤ c∫_{(t,∞)}G dB.
   If ρ(t) ≥ c, then B_h ≥ cB on (−∞,t], so ∫_{(−∞,t]}G dB_h = E[B_h(min(t,V))] ≥ c·E[B(min(t,V))], where V has the survival function G; the total masses are equal, so the tail inequality follows.
   If ρ(t) < c, then for v > t: B_h(v) − B_h(t) ≤ ρ(t)(B(v) − B(t)) ≤ c(B(v) − B(t)); integrate against the nonincreasing G. Then integrate the level sets of r.
5. Reflection x ↦ −x gives the same for lower scores outside S. So the ratio is largest at shared rows 1_{S^c}. This gives R(j).
6. Rank 1 with R and R^T. Product over rounds. Witness: the tables of Section 2 (iii). Strictness: strict convexity of x^T and R(j) < R(j+1).
Library: `Phi`, `drawBox`, `cdfRatio_anti` in `Selection/FixedNoisyReference.lean` (both private: move or copy them), `DPLean.integral_le_of_tail_le` in `OneDirection/StrictCrossing.lean` (for step 4),
`Selection/GaussianVote.lean` (`winProb_pos`). The main risk is step 4 with weighted measures.

**Minimum deliverable.** Rank 1, plus the one-round and the reused theorem for a FIXED table and Gaussian noise. Step 4 is needed also for a fixed table, because the shared scores can be unequal.
A cheaper first test is m = 1 with Gumbel noise: the winner law is a softmax, so R(j) and its bound are elementary and need no integral. It is not a top-m result.

Ranking: Rank 1 first (it serves other files). Rank 2 only if there is free capacity. The docstring must say: "no published protocol that we found has this form", cite 2402.06137, 2401.10294 and 1807.01647,
and give the comparison with the simple bound.
