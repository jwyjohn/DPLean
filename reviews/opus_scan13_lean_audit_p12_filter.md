# Independent audit of a Lean file, round 13, part p12_filter (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The work belongs to round 14; the title and the file name keep the numbering of round 13. The files in `scratch/` (including the reviewer's own check files), the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict | Problems |
| --- | --- | --- |
| `DPLean/Prediction/IndividualFilterRetrieval.lean` | **PASS WITH TEXT FIXES** | 1 moderate (T1), 4 minor (T2 to T5). No problem in a definition or a theorem. |

The file compiles alone with exit code 0 and no output. No `sorry`, `axiom`, `native_decide`, `admit`. The 12 theorems tested use only `propext`, `Classical.choice`, `Quot.sound`.

## Text problems

**T1 (moderate), lines 9 to 12. The noise level is missing from the list of parameters.** The cap log(7/3) fits only p = 3/4. With the cap 7/3 and σ = 2, every pair of two-step runs with one vote has moment at most m² = 1.771 < 7/3, so the claim for T = 2 does not fail there. At σ = 1.5, m² = 2.578 > 7/3.
- Old: `(k = M = 1, two classes, T = 2, α = 2, ε_max = log(7/3)) and the reading that line 5 uses the current active set and line 8 the updated one. Theorem 1 is not affected.`
- New: `(k = M = 1, two classes, T = 2, α = 2, ε_max = log(7/3), δ_max = 0, Gaussian noise of scale σ = 1/(√2 · probit (3/4)) on each count, the four records below) and the reading that line 5 uses the current active set and line 8 the updated one. Theorem 1 is not affected.`

**T2 (minor), line 54. The statement of `one_vote_greatest` does not name the lists, and its set has no adjacency.**
- Old: ``including a fair bit for an absent vote. `one_vote_greatest` proves attainment by these lists.``
- New: ``including a fair bit for an absent vote. `one_vote_greatest`: `m^T` is the greatest moment over all pairs of adaptive vote rules, with no adjacency condition. By `single_use_filter` the lists above, which differ in one row, attain it.``

**T3 (minor), lines 59 to 61. Position of the passage in Ind-KNN.** In the HTML page the passage comes after the box of Algorithm 3.
- Old: `Ind-KNN (arXiv 2306.07381v1, before Algorithm 3) explains the problem`
- New: `Ind-KNN (arXiv 2306.07381v1, Section 3, text on Algorithm 3) explains the problem`

**T4 (minor), line 61. Private-RAG has two methods.** Only MuRAG has a fixed threshold. MuRAG-Ada releases a private threshold for each query.
- Old: `Private-RAG (arXiv 2511.07637v1) charges by a fixed relevance threshold.`
- New: `In Private-RAG (arXiv 2511.07637v1) the method MuRAG charges by a fixed relevance threshold. arXiv 2612.17559 names the condition that is missing here: the active set must be deletion-stable.`

**T5 (minor), lines 14 and 48. Two short clarifications.**
- Old: `Theorem 1 halts the whole computation.` New: `Theorem 1 is about a filter that halts the whole computation.`
- Old: ``* `single_use_filter` concerns a separate rule. Only the nearest row pays and it retires`` New: ``* `single_use_filter` concerns a separate rule, not Algorithm 1. Lean has the queue, not a charge. Only the nearest row pays and it retires``

## 1. The model against the printed Algorithm 1 (the main risk)

I read the HTML source of version 1 (the only version), not only a summary.

| Printed line | Lean |
| --- | --- |
| 1, input X, (ε_max, δ_max) | `D : DemoRows`; budget `Real.log (flipMoment p)`; δ = 0 |
| 2, S = X | `ledger … 0 = ⟨univ, 0⟩` |
| 3 and 9, loop over t | recursion of `ledger`; `run … 2` |
| 4 and 6, for all x_i in S | `if i ∈ s.active` in `billQuery` |
| 5, sup over Sub(S, x_i) of D_α(A_t(S) ‖ A_t(S′)) | `retrievalLoss p q D s.active i`: old S, current input first, sup over all four records. For α = 2 the factor 1/(α−1) is 1 |
| 7, keep x_i if its sum is at most ε_max | `s.active.filter (total i ≤ log m)`, after the new charge |
| 8, a_t = A_t(a, S) | `answerKernel … t` uses `(ledger … (t+1)).active`: the updated S |
| 10, return (a_1, …, a_T) | `pairTranscript`; the active sets are not returned |

The order is the printed order. Three small differences have no effect:
- Line 7 does not write "x_i in S". A removed row has a total above the cap and charges are not negative, so it cannot return.
- Printed datasets are sets; Lean uses indexed rows with ties to the least index. I ran a set model with all 24 tie orders: the same charges, active sets and votes for this pair.
- Line 5 has one direction, Definition 3 has both. The file proves both directions for the transcript. For votes the two directions have the same moment.

The wording is fair. It says "fails as printed for these parameters and the reading", it protects Theorem 1, and it names the valid reading. The source says that the result for Algorithm 1 "trivially follows" from Theorem 1; the proof of Theorem 1 uses that the charge depends only on past outputs. Both agree with the docstring. In my enumeration of the valid reading (all backgrounds of three rows) every record pays log m at each query, as the docstring says.

If line 8 used the old set, this pair would have moment 7/3 at T = 2 and no failure (49/9 at T = 3 with queries e₁, e₂, e₂). So the named reading is necessary in the text, and it is there.

## 2. `retained_budget`

For 1/2 < p < 1, any three rows, any query sequence, any t: each row active after t updates has total charge at most log m. This follows directly from the test in line 7. It is not vacuous for the pair:

| p = 3/4, moments of the charges | query 1 | query 2 | total | active at the end |
| --- | --- | --- | --- | --- |
| left (a, b, z) | 7/3, 1, 1 | 1, 7/3, 1 | 7/3, 7/3, 1 | all three |
| right (a′, b, z) | 7/3, 7/3, 7/3 | 1, 7/3, 1 | 7/3, 49/9, 7/3 | rows 0 and 2 |

`#eval` of the vote changes gives the same table. Lean examples at p = 3/4 give the budget bound for all three left rows and for right rows 0 and 2, and show that row 1 is not active on the right. The theorem does not bound the total of a removed row (here 49/9 in moments), and the docstring does not say that it does.

## 3. `two_query_filter`

For 1/2 < p < 1: the inputs differ at exactly one index; the order-2 moment of the two transcript laws is m² in each direction; and exp(log m) < m².

`pairTranscript p D` is **not** a separate product law. It is `run (answerKernel p D queryPair) 2`, and `answerKernel` reads the active set of `ledger`. A Lean example unfolds it to the product of the two bits with the active sets of `ledger` after one and two updates. `ledger_two` and `pairAnswers` compute these sets and votes. `pairTranscript_law` proves total mass 1 and full support, so no division by zero is hidden. The kernel ignores the history by definition; this is correct, because the queries are fixed and the charges do not use the outputs.

Not in Lean: the general RDP definition, and the sentence "the claim fails" as a formal negation. The docstring marks this as a reading of the source.

## 4. The separate rule

- `single_use_filter`: for 1/2 < p < 1, any T, labels with ℓ(t+1) = not ℓ(t) for t < T, the runs on ranks 0..T and 1..T+1 have moment m^T both ways. The hypothesis can be satisfied (Lean example with T = 5). My queue program agrees for T = 0 to 7. T = 0 gives 1.
- `adaptive_vote_bound`: for any two adaptive rules with values true, false or absent, the moment is at most m^T. All 27 × 27 pairs at T = 2 for p = 51/100, 3/4, 99/100: the maximum is exactly m². 1500 random pairs at T = 4: none above m⁴.
- `one_vote_greatest`: m^T is the greatest element of `oneVoteMoments`. The set contains all pairs of rules, without data and without adjacency. It is natural for an upper bound. It is also the exact value for neighbouring inputs of the single-use rule, because the attaining pair differs in one row. See T2.
- Extra check of the printed algorithm on all neighbouring triples: maximum 49/9 at T = 2 (138 of 2304 ordered cases above 7/3) and 343/27 at T = 3 (1102 of 4608).

## 5. Gaussian link

Correct. The mechanism adds independent N(0, σ²) noise to the counts (0,1) or (1,0) and releases the index of a largest noisy count. The voted class wins if 1 + σ(Z₁ − Z₀) > 0, and Z₁ − Z₀ has variance 2, so p = Phi(1/(√2σ)). A measurable selector exists (Lean example). The scale is σ = 1.04836; simulation with 400000 draws gives 0.7502. This is the noise form of the source, Appendix C.1.

## 6. Numbers

m = (9/16)/(1/4) + (1/16)/(3/4) = 9/4 + 1/12 = 7/3. Laws (9,3,3,1)/16 and (1,3,3,9)/16: 81/16 + 3/16 + 3/16 + 1/144 = 49/9.

## 7. Against the brief and the referee report

Targets 1, 2 and 3 are complete. More than the brief: `one_vote_greatest`, `retained_budget` for all inputs and query sequences. Less: the practical remark (public threshold) is only indirect; it was optional. The docstring follows the required wording of the brief; T1 is a gap in that wording. My numbers agree with the referee report for readings R1, R3, R4 and R5.

## 8. Prior art

Mechanism of the failure: **KNOWN** (2008.11193v4, text after the proof of Theorem 4.5; confirmed on the page). Condition "deletion-stable": 2612.17559. This example and the numbers 49/9 against 7/3: **NOT FOUND** in two web searches. The m^T statement: **FOLLOWS EASILY** from composition. Depth: a remark with an exact example.

## Not checked

Referee reading R2 (retrieval from all of X). Universes larger than four records. The general filter theorem. Citation lists, OpenReview, PDFs. The survey 2610.21245 was seen only in search results.
