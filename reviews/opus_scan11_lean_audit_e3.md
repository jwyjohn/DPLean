# Independent audit of the Lean files, round 11, part e3 (Claude Opus 5.6, 25 December 2026)

> Note for this repository: this is the text of the review; in some reports a remark about local working files is shortened. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

Scripts and Lean copies (all mine): `scratch/night11/audit_e3/`. No other file was changed.
Order of work: I read the referee report before the paper. So my reading of the paper is not blind. The scripts are my own.

## 0. Table

| File | Verdict | Problems |
|---|---|---|
| `DPLean/MultiAttribution/FrequencyClipping.lean` | **PASS WITH TEXT FIXES** | no serious problem; 4 moderate (T1 to T4), 8 minor (T5 to T12); all are about the text |

The Lean statements are correct in meaning. None is vacuous. The two negative statements are true for the printed text of version 3.

| No. | Lines | Severity | Problem |
|---|---|---|---|
| T1 | 58, 109-110 | moderate | The bound `C` of the harmonic rule fails for the relation of the paper (a replaced negative node). The text says only that the exact value is "not computed". |
| T2 | 53, 1611 | moderate | "`27/4` for `r = 6`, `K = 5`" looks like the sensitivity of Algorithm 1 for the parameters of the paper. It is not: a valid batch of the paper gives `29/4`. |
| T3 | 28-29 | moderate | "At the sampling rate of the experiments": the HTML does not state the rate of the training runs. Also, the text omits that the printed RDP bound fails at rate 1. |
| T4 | 1058 | moderate | "The best rule with a floor" is false as a sentence. The theorem is only about `(a, 1, ..., 1)`. |
| T5 | 1090, 1481-1482 | minor | "Optimality at every vector" and "the best value" are not qualified. |
| T6 | 17 | minor | `k = 4` is the default of the numerical Section 5.1. Section 5.2 states only `K = 5`. |
| T7 | 116 | minor | wPINQ is cited for node privacy. The passage that I read is about one edge. wPINQ also has the weight `1 / max degree`. |
| T8 | 116-119 | minor | Missing related sources (Section 6). |
| T9 | 58-59 | minor | The header does not say that the harmonic rule is `0` for some records. |
| T10 | 37, 98 | minor | `K` has two meanings: cap of the total frequency, and cap of the positive degree. |
| T11 | 14, 23-25 | minor | The text does not name the step of the printed proof that is missing. |
| T12 | 27, 1369 | minor | `fixedNorms_change_le` is weaker than what the printed proof uses. |

## 1. Exact replacement text

**T1.** Lines 109-110, replace the bullet by:
> * The file computes the exact value for the removal of all records of one entity, and for the removal of one record. The bounds `C` for
>   `harmonicRule` and `mixRule` are for removal only. They do not hold for the relation of the paper: there a tuple with a replaced negative
>   node stays in the batch, and both its old and its new gradient count. For `K = 5` and `k = 4`, the harmonic rule with the cap
>   `K + 1 = 6` changes the sum by `1.243 C` in one valid batch (numerical, not in Lean). So the noise must be larger for that relation.

Line 58, after "for all batches and all vectors" add: ", for the removal of all records of one entity".

**T2.** Line 53, third cell:
> half of this value; `27/4` for `r = 6`, `K = 5` (removal only, `K` bounds the total frequency)

Line 1611:
> /-- The value of `halfMaxRule_isGreatest` for six entities in each record and `K = 5`. This is not the sensitivity of Algorithm 1 for
> `K = 5` and `k = 4`: in the paper `K` bounds only the positive degree, and a replaced negative node adds to the change. -/

Optional sentence for the limits: "For `K = 5` and `k = 4`, a valid batch with 31 tuples changes the output of Algorithm 1 by `29/4 C` (numerical, not in Lean)."

**T3.** Lines 28-29, replace "This file says nothing ... (numerical, not in Lean)." by:
> This file proves nothing about the final `(ε, δ)` guarantee of the paper. Numerical, not in Lean: at the default rate `10^-5` of its
> Section 5.1 we found no violation. At the rate `1`, with `K = 5` and arbitrary gradients, the change can be `7/4 C`, and then the
> printed bound (Corollary 4.1) is too small.

**T4.** Line 1058:
> /-- **The largest value at `(a, 1, ..., 1)` with a floor.** Each unit rule that is at least `(1 - t) / K` everywhere is at most
> `mixRule t` at the frequencies `(a, 1, ..., 1)`. At other frequencies such a rule can be larger. -/

**T5.** Line 1090: "**Optimality among the rules that give isolated records the largest weight.**" Line 1481-1482: "A unit rule with the largest possible value at `(1, 1)`".
Line 62-63, add at the end: "So the comparison at every vector is only with rules that give isolated records the largest possible weight."
Line 66: "`not_exists_largest_unitRule`: for `K ≥ 2` no unit rule is the largest at all frequencies." Line 118: "its optimality" → "its optimality for isolated records".

**T6.** Line 17: "The paper uses `K = 5` in its experiments, and `K = 5`, `k = 4` as the default in its Section 5.1."

**T7, T8.** Lines 116-117, replace by:
> * KNOWN: weights that depend on the degrees, for node privacy (arXiv 1905.10477) and for the privacy of one edge (wPINQ, arXiv 1203.3453;
>   it uses the weight `1 / max degree` for triangles). Degree-dependent weights that are computed again for the neighbour data set, for
>   another problem: arXiv 2502.08878. Records with several users, also with a public incidence structure: arXiv 2503.03622. The constant
>   rule `1 / K` is usual contribution bounding. The paper names more general functions of the frequency as future work (Appendix F).

**T9.** Line 59, add: "It is `0` for some records, for example at the frequencies `(K, 2, ..., 2)`. `mixRule` avoids this."

**T10.** Line 37: "`K` is the largest permitted frequency, for all positions of an entity together." Line 98, add: "So the frequency of a node is at most `K + 1`."
Reason: if a frequency is larger than the cap, the harmonic rule can be negative. `harmonicRule 2 1 {2, 2} < 0` (checked in Lean). So a user of the paper's sampler must use the cap `K + 1`.

**T11.** Line 25, add: "The printed proof (Appendix A, equation (4)) has no term for the tuples without `u`."

**T12.** Optional. Line 1369, add: "The printed proof permits each norm up to `C` for the replaced tuples. This also gives the printed bound (not in Lean)."

## 2. Compile and axioms

- `lake env lean` with the two options: no output, exit 0.
- `#print axioms` for all 116 theorems: 113 use `propext`, `Classical.choice`, `Quot.sound`; three use a part of these.
- No `sorry`, `axiom`, `native_decide`, `admit`. `decide +kernel` is used for the batches. It adds no axiom.

## 3. Comparison with the paper (questions a and b)

Read: arXiv 2506.08347v3 (HTML), Sections 3, 4, 5, Appendix A, start of B, D, E, F. v1 and v2 have the same proposition and the same algorithm. The abstract page shows v3 as the last version. The paper is also in the NeurIPS 2025 proceedings (I did not compare that text).

| Item | Paper | Lean | Agrees |
|---|---|---|---|
| Neighbour (Section 4.1) | `u*` in the positive edge: the tuple is removed. `u*` only in negative edges: the tuple stays, `u*` is replaced by arbitrary nodes | `NodeNeighbour` | yes. `v e ≠ u`, and one new node per tuple. This is enough, because the nodes of a tuple are different |
| Tuple | one positive edge, `k_neg` negative edges `(w, v)`, `w` a random end of the positive edge (Algorithm 2) | two nodes and `k` negative nodes | yes, the node sets are the same |
| Frequency | number of tuples with the node = \|B_+\| + \|B_-\| | `freq` with `nodes` | yes |
| Norm, Prop. 4.1 | `C / sup (\|B_+(u)\| + \|B_-(u)\|)` | `freqClip` | yes |
| Norm, Algorithm 1 | `g / max{1, 2 max-freq ‖g‖ / C}` | `algorithmOne` | yes |
| Bound, Prop. 4.1 | `(1 + \|B_-(u*)\|) C` | `PropositionFourOne` | yes |
| Comment in Algorithm 1 | "Clipped mini-batch gradient with sensitivity C" | `AlgorithmOneSensitivity` | yes; it needs `\|B_-(u)\| ≤ 1`, which is `neg_degree` |
| Constraints | degree cap `K`; negatives without replacement in the whole batch | `ValidBatch` | yes. `card_nodes` is stronger than the paper. This makes the negative statements stronger |

**Does the file name the correct failing statement?** Yes: Proposition 4.1 and the last comment of Algorithm 1, with frequencies computed for each batch. Algorithm 3 calls FREQ-CLIP on the current batch. So this is the plain reading.

**Where the printed proof stops.** Equations (2) and (4) have terms for `B_+`, `B_-` and `B'_-` only. The tuples of `B_0` cancel for a constant norm. With the adaptive norm they do not cancel.

**Readings under which the print is right.**
1. The norms are computed once, from `B`. Then the bound holds (Lean: `fixedNorms_change_le`). My script finds it also if each replaced tuple has the norm `C`.
2. The incidence structure is public and only the contents change. Then the norms are the same in both batches.
3. No neighbour of `u*` in a deleted tuple is in another tuple.

Two other readings do not help. "The node is removed only together with its tuples": `u` is never a negative node in both examples, so nothing is replaced, and the bound still fails. "The limits of the sampler": see the next lines.

**The six tuples are a legal output of the sampler.**
- Six different positive edges, each positive degree 1. So each cap `K ≥ 1` is satisfied.
- 24 negative nodes, all different, from 31 nodes. Algorithm 2 needs `b k ≤ |V|`. More isolated nodes change nothing.
- Poisson sampling gives each finite set of edges with positive probability.
- `B'` has five tuples and does not contain the node 0. It is a legal output for the graph without the node 0.
- Inside a batch of 50 tuples (the mean size for the defaults), with fresh nodes for the other 44 tuples, the change is again `3/2 C`.
- This is a statement about possible batches. At the rate `10^-5` such a batch is rare.

I recomputed with a literal copy of Algorithm 1 in exact fractions: six tuples `3/2 C` (Algorithm 1) and `3 C` (Prop. 4.1); three tuples `3/2 C`.

## 4. `maxRule` and the exact value (question c)

- `maxRule` is the rule of Prop. 4.1. `halfMaxRule` is the rule of Algorithm 1.
- `1 + K (r - 1) / 2` belongs to "all records of one entity are removed", with `K` as cap of the total frequency. The general section says this. The limits also name the other relation. But the row with `r = 6`, `K = 5` has no warning (T2).
- Values for the relation of the paper (exact, `test_paper.py`):

| K, k | valid batch | Prop. 4.1 | Algorithm 1 | formula of the file, `r = k + 2`, same `K` |
|---|---|---|---|---|
| 5, 4 | 30 tuples, no replaced node | 27/2 | 27/4 | 27/2 and 27/4 |
| 5, 4 | 31 tuples, one replaced node | **29/2** | **29/4** | 27/2 and 27/4 |
| 2, 1 | 7 tuples, one replaced node | 4 | 2 | 3 and 3/2 |
| 1, 1 | 4 tuples, one replaced node | 3 | 3/2 | the exact value for `K = 1` is 1 and 1/2 |

The largest values that I found never exceed the referee's formula `2 + K (1 + k) / 2`.

## 5. Optimality and tests (questions d and e)

- `IsUnitRule.le_harmonicRule` compares only rules with the same value at `(1, ..., 1)`. The header says this. The titles in lines 1058, 1090 and 1482 do not (T4, T5).
- Why T4 is false as a sentence: for `0 < t ≤ 1` the constant rule `1 / K` is a unit rule above the floor. At `(K, 2, ..., 2)` it is `1 / K`, and `mixRule t` is `(1 - t) / K`.
- `not_exists_largest_unitRule` says: no unit rule is at least as large as each other unit rule at each possible multiset. This is the correct meaning.
- The hypotheses can be satisfied: `harmonicRule_isUnitRule`, `mixRule_isUnitRule`. The hypothesis `h1` is satisfied by the harmonic rule itself. No hypothesis is equivalent to the conclusion.

**Tests of the harmonic rule** (exact fractions, long gradients in ℝ with the most harmful sign, real clipping, all entities `u`):
- `test_rules.py`: 18 pairs, `r = 2, 3, 4` and `K = 1, ..., 6`. About 32 000 random batches, also with fewer than `r` entities. The change is never above 1. It is exactly 1 in 15 of 18 pairs.
- `mixRule` with random `λ`: never above 1. `maxRule`: never above its formula. Removal of one record: never above the two formulas, and the harmonic value is attained.
- `test_trees.py`: extremal trees with depth 3. The value 1 is attained for each pair `(r, K)`. The formula of `maxRule` is attained for each `K ≥ 2`. Hill climbing over about 17 000 steps finds nothing above 1.

**Replaced records are not covered.** Relation of the paper, harmonic rule with the cap `K + 1`:
- `K = 5`, `k = 4`: `2237/1800 = 1.243`. `K = 1`, `k = 1`: `7/4`. One tuple with a replaced negative node, cap 1: `2` (also checked in Lean, `Inst.lean`).
- Random search attains the referee's value `1 + (1 + H_K / (1 + k)) / (K + 1)` in five small cases and never exceeds it.
- The text does not say that the bound fails here (T1).

**T3, the calculation.** Rate 1, `K = 5`, many isolated nodes, so that negative nodes almost never meet other tuples. Node 0 has five edges, and each neighbour has one more edge. Algorithm 1 changes by `(5 · 1/5 + 5 · 1/2) / 2 = 7/4`. Eq. (3) at rate 1 is a Gaussian with shift 1. The true shift is `7/4`, so the RDP is about 3.06 times the printed one. For `σ = 1`, `ε = 1` the exact tail is `0.418` against `0.127`.

## 6. Search for an earlier source (question f)

Read or searched (HTML pages, search summaries where marked):
- 2503.03622 (v1): records with several users as a hypergraph. A fixed clip norm and a hard cap per user. No weights by degree. It has a relation with a fixed hypergraph (Definition 2.1). This is reading 2 of Section 3.
- NeurIPS 2026 poster "Optimal Algorithms for Fixed-Graph Multi-Attribution Privacy" (search summary only): public incidence, contribution bounding.
- 1203.3453 (wPINQ): the weight `1 / max{d_a, d_b, d_c}` for triangles. The claim is a constant change for one *edge*. So the form `1 / max degree` is older than the paper.
- 1905.10477: `max(0, 1 - β t_v)` and the minimum over the two ends. No harmonic numbers, no optimality of the weights.
- 2502.08878: weights that depend on degrees and are computed again when a user is removed, with ℓ2 sensitivity 1. Another problem (partition selection). No harmonic numbers.
- The paper itself, Appendix F: a general strategy "based some functions of node occurrence" is future work. This is the question that the harmonic rule answers in part.

**NOT FOUND:** the harmonic rule, its optimality, the exact values, a public report or an erratum for the gap. The collision risk stays low to medium.

## 7. Not checked

- The code of the paper (I saw only the file list and the README summary), OpenReview, the text of the proceedings, the middle of Appendix B.
- The exact value for the relation of the paper: my scripts give lower bounds and random tests, no proof.
- The claim "no violation at the rate 10^-5". I did not repeat the calculation of the referee.
- The list of citing papers. PDF pages were not opened.
- I read the statements and definitions completely, but not each proof step (Lean checks them).

## 8. Summary

Verdict: PASS WITH TEXT FIXES. The file compiles, and the axioms are the standard ones. `NodeNeighbour`, `ValidBatch`, `freqClip`, `algorithmOne` and the two printed bounds agree with arXiv 2506.08347v3. The printed bounds fail when the frequencies are computed again for the neighbour batch. They hold when the norms are computed once. The six tuples are a legal output of the sampler of the paper, also with `K = 5` and `k = 4`. My exact scripts confirm `3/2 C` and `3 C`. The harmonic rule never exceeds `C` for removal in about 32 000 random batches.

No serious problem. Moderate problems, all in the text:
1. T1: the bound `C` of the harmonic rule fails when a negative node is replaced (`1.243 C` for `K = 5`, `k = 4`, cap 6). The text must say this.
2. T2: the value `27/4` for `r = 6`, `K = 5` is not the sensitivity of Algorithm 1 in the paper. A valid batch gives `29/4`.
3. T3: "the sampling rate of the experiments" is not stated in the paper. The text also omits that the printed RDP bound fails at rate 1.
4. T4: "The best rule with a floor" is false at `(K, 2, ..., 2)`. The theorem is about `(a, 1, ..., 1)`.

No earlier source of the harmonic rule was found. The weight `1 / max degree` is older (wPINQ, for one edge).
