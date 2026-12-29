# Referee check of round 13: an individual privacy filter for nearest-neighbour in-context inference (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that chose the targets and coordinates this work. The candidates under review came from a search by a different model (gpt-6.3-astra); the Lean proofs were written later by that model. The work belongs to round 14; the file name keeps the prefix of round 13. The scouting notes and brief files that the review names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. A short list of the claims is `reviews/claims_scan14.md`; the claim names of the review differ from the theorem names of the final document `docs/高斯胜者的精确曲线、排行榜、检索过滤器、接连的批与图训练的裁剪.md`. Claims that are not in the final document were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan13_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. Where the review reads the code of a public program, that is the reviewer's reading of the source pages (the program was not run); this repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

Order of work: source page first, printed statements written to `scratch/night13/opus_s13_filter/printed.md`, then the scout's note (Section 1). Own programs: `rebuild.py`, `late_and_delta.py`, `used_once_votes.py` in the same folder. The scout's scripts were not opened or run.

## Verdict

| Claim | Correct? | Prior art | Collision risk |
| --- | --- | --- | --- |
| The two-query example, 49/9 against 7/3 | Correct. It is an instance of Algorithm 1 as printed. What fails is the unnumbered sentence after Theorem 1, not Theorem 1 | Mechanism KNOWN; these numbers NOT FOUND | high for the idea, low for the numbers |
| Largest divergence T·log(7/3), every k ≥ 1, T ≥ 2 | Correct. The upper bound is ordinary composition | FOLLOWS EASILY | medium |
| "An earlier paper already warned" (2306.07381v1) | Correct but incomplete. 2008.11193v4, which the source cites, explains this failure right after its Theorem 4.5 | KNOWN | - |
| My addition: the reading "each record is used once" fails in the same way | Proved below | FOLLOWS EASILY; NOT FOUND as a statement | medium |

Depth: a remark with a clean exact example. It is not a deep result.

## 1. What 2511.04332v1 prints (only version; listed as a NeurIPS 2025 Lock-LLM workshop paper)

- **Adjacency** (App. B.2): substitute one element. Definition 3 (RDP) takes both directions. The unit is one record. Section 3.2 assumes that each record belongs to one user.
- **Retrieval** (2.1, 2.2): the k most similar elements, split into M disjoint batches. The split rule is not given. "Stable" means that the retrieved sets differ in at most two elements.
- **Section 2.3**: Sub(S, x_i) is the set of datasets S with x_i replaced by any element of the universe. The elements used at step t depend on the query and on the elements that still have budget.
- **Algorithm 1**: S = X. At step t:
  - line 5, for each x_i in S: ε_t^(i) = sup over S′ in Sub(S, x_i) of D_α^{δ_i}(A_t(a^(t−1), S) ‖ A_t(a^(t−1), S′)). Here S is the **actual current active set**. One direction only.
  - line 7: keep x_i if Σ_{j≤t} ε_j^(i) ≤ ε_max (same for δ).
  - line 8: a_t = A_t(a_{1:t−1}, S) with the **updated** S.
  - Output: all a_t. The active set is not an output.
- **Theorem 1** (= Theorem 9, App. E): a filter that **halts the whole computation**. The proof uses that ε_n depends only on the past outputs and "not directly on the dataset".
- **Unnumbered sentence after Theorem 1**: it "trivially follows" that Algorithm 1 is δ_max-approximate (α, ε_max)-RDP. No separate proof is given.
- **C.1**: Gaussian noise on each count; the argmax is released. **3.1**: the parameters are set so that "each sample is used only once".

So the target is a claim that the paper states for its Algorithm 1. It is not a numbered theorem, and it is not the scout's extrapolation. Theorem 1 is not contradicted. The step from Theorem 1 to Algorithm 1 is missing one hypothesis: in line 5 the charge depends on the private set S, not only on the past outputs.

## 2. Readings

Example: X = {a,b,z}, Y = {a′,b,z}; k = 1, M = 1, α = 2, δ = 0, ε_max = log(7/3). Exact fractions.

| Reading | Laws of the two votes (probability of class 1), X against Y | Moment | Cap 7/3 |
| --- | --- | --- | --- |
| R1. Lines 5, 7, 8 as printed; retrieve from the updated S | (3/4, 3/4) against (1/4, 1/4) | 49/9 both ways | **fails** |
| R2. As R1, but retrieve from all of X; an exhausted record gives no vote | (3/4, 3/4) against (1/4, 1/2) | 35/12 and 28/9 | **fails** |
| R3. As R1, but the answer uses S before the update | (3/4, 3/4) against (1/4, 3/4) | 7/3 | holds for this pair at T = 2; **fails** at T = 3 with queries e₁, e₂, e₂ (49/9) |
| R4. Only the retrieved records pay; each record is used once (Section 3.1) | needs another example, Section 4 | (7/3)^T | **fails** |
| R5. The supremum also runs over all backgrounds S | here every record pays at every query | 7/3 | valid; here the rule equals the global filter of Theorem 1 |

R1 is the printed text, so a fair reader must accept it. R5 is the reading under which the sentence is safe here, but it removes the saving: with unrestricted backgrounds a record can always be among the k nearest, so every record pays for each query.

**Hypotheses at the parameters.** Substitution of one record: yes. FLAT (exact) search: yes. Retrieved sets differ in at most two elements: yes. α = 2 ≥ 1 and δ = 0: allowed. k = 1 and M = 1: no lower limit is printed. Independent noise on both counts: as in C.1. The language model is a black box; here it copies the label of the demonstration. True class wins with probability Φ(1/(√2σ)) = 3/4.

**Charges, rebuilt by enumeration.** X: a pays at query 1, b pays at query 2, nobody is removed. Y: a′, b and z all pay at query 1, because each of them could be replaced by a; b pays again at query 2 and is removed; z answers with 0. Laws (1,3,3,9)/16 and (9,3,3,1)/16. All numbers of the note agree.

**Two facts that are not in the note.**
1. The universe of four records is not needed. If ties are broken by position (a or a′ first, then b, then z), the example holds when the universe is all unit vectors with both labels. On X at query 1 no replacement of b or z can beat a, which has similarity 1 and the first position. On Y at query 2 the first record can be replaced by a copy of e₂ and pays again; this changes nothing. The program confirms this with 22 records.
2. The noise level is not special. For every σ > 0 put p = Φ(1/(√2σ)), m = p²/(1−p) + (1−p)²/p > 1 and ε_max = log m. The same run gives m² against the cap m. The same argument works for each order α > 1.

## 3. The general claim T·log(7/3)

**Upper bound: correct, and elementary.** At each common history each side releases a bit with success probability in {1/4, 3/4} (or 1/2 if no record is left). The order-2 moment of one step is at most 7/3. Multiply over the T steps. The filter is not used, so this is plain adaptive composition. The condition "enough active records" in the note is not needed: the pairs with 1/2 have moments 5/4 and 4/3, and they are also post-processings of the pair (3/4, 1/4).

**Construction: correct.** Checked by my program for k = 1, 2, 3 and T = 2, 3, 4, with a charge per row and with a charge per patient: exactly (7/3)^T each time. 4000 random small runs (2 to 4 records, 1 to 3 queries): none above (7/3)^T; 442 above the cap 7/3.

**Profile.** The displayed formula is the profile of T independent bits with 3/4 against 1/4. It is correct.

**Scope.** Only k = 1 concerns the printed statement. Charging a patient bundle is an extension by the scout. "Exact worst case" means: over this class of one-vote mechanisms at this σ.

## 4. The reading "each record is used once" (my addition; closest to the experiments)

Rule: a record pays c if and only if it is retrieved, and the cap is c. Take one ranked list z₁, z₂, …, z_T for a repeated query, with labels 0,1,0,1,…. X has one more record a with label 1 in front. Y has a′ far away instead. X uses a, z₁, z₂, …; Y uses z₁, z₂, z₃, …. The two votes differ at every step, so the moment is m^T. Replacing one record shifts the whole queue.

Ten neighbours, two classes, histogram of the neighbours' labels, σ = 10 (the noise scale that Section 3.1 names for ε = 0.5). The two sides differ by one swap at every query. Numerical, not in Lean:

| | value |
| --- | --- |
| One use, Gaussian with sensitivity √2: δ(0.5) | 9.2·10⁻⁶ |
| Real pair of runs, T = 2, order-2 divergence | 0.0251 and 0.0255 (one charge α/σ² = 0.02) |
| Real pair of runs, T = 10, δ(0.5) | 0.0165 and 0.0153 |
| Real pair of runs, T = 200, δ(0.5) | 0.4656 and 0.4667 |

The δ values were computed twice (floating point, and a 60-digit recursion). The construction uses chosen queries and chosen labels. It says nothing about the accuracy results of the paper or about leakage on its real data. The paper uses 4 and 6 classes, and 4 demonstrations for each prompt; this was not simulated.

## 5. Prior art

- **2008.11193v4** (Feldman and Zrnic). Definition 2.5 takes all datasets that contain the record; Definition 2.6 ("per-instance") fixes the dataset. Algorithm 3 uses the supremum over all pairs. After the proof of Theorem 4.5 the authors explain why Definition 2.6 "does not suffice": the active sets on the two inputs can differ, so a dropped record can still leak. **This is the same failure, in words, without an example.** Line 5 of 2511.04332v1 is the substitution version of Definition 2.6. The scout's note does not report this paragraph.
- **2306.07381v1** (Ind-KNN), before Algorithm 3: exact top k is "not consistent with individual privacy loss". Repair: a public similarity threshold.
- **2511.07637** (Private-RAG): a fixed threshold decides who pays; top k comes afterwards.
- **2610.21245** (survey of accounting in RAG): a record pays when it passes the threshold, also if top k drops it. No counterexample found.
- **2612.17559** (10 December 2026): "deletion-stable" active sets; same reason, no numerical example found.
- **2602.06756**: counterexample for f-DP filters. A different effect.
- No erratum, comment or counterexample for 2511.04332 was found. No earlier exact two-query example was found.

Status: the phenomenon is **KNOWN**. The application to this printed sentence, the exact pair 49/9 against 7/3, and the growth T·c are **FOLLOWS EASILY / NOT FOUND**.

**Not read:** pith.science page of the source (404), the Semantic Scholar citation list (429), the last part of 2612.17559, 2602.06756, 2610.21245 (read through a summarising page tool only), OpenReview, Google Scholar, all PDFs. The list of citing papers is therefore incomplete.

## 6. Importance

- A small exact answer to a question whose qualitative answer is known. "Importance: high" in the note is too strong. I say **medium for practice, low for theory**.
- For patient data the message is useful: "a record stops being used" does not mean "the patient stops leaking". One record can decide which records of other patients are used up. The loss can grow linearly with the number of queries, as if there were no filter.
- A valid repair is known: let a public rule on the record alone (a similarity threshold) decide who pays, and charge everyone who passes. At patient level the charge must cover all records of the patient that pass.

Recommended wording: "For version 1 of arXiv 2511.04332, the (α, ε_max)-RDP claim for Algorithm 1 in the sentence after Theorem 1 fails as printed for these parameters (k = M = 1, two classes, T = 2, α = 2, ε_max = log(7/3)) and the reading that line 5 uses the current active set and line 8 the updated one. Theorem 1 (the filter that halts) is not affected. The filter of Feldman and Zrnic, with the supremum over all datasets, is not affected; they already explain why the per-dataset version is not enough."

## 7. Lean targets, ranked

**Target 1 (recommended if a slot is free; about 200 to 350 lines).** Two queries, every σ > 0.

Definitions.
- `Rec := Fin 4` (a, a′, b, z); `label : Rec → Bool` = 1, 0, 1, 0.
- `score : Fin 2 → Rec → ℕ`: query 1: a 3, z 2, b 1, a′ 0. Query 2: b 3, z 2, a 1, a′ 1. This is the order of the cosine similarities 1, 1/√2, 0, −1 and 1, 1/√2, 0, 0.
- A dataset is `D : Fin 3 → Rec`; an active set is `S : Finset (Fin 3)`.
- `vote q D S : Bool`: the label of the record in S with the largest score, ties to the smallest index. Give a default for S = ∅; it is never used.
- `p σ := Phi (1 / (√2 * σ))`; `prob σ v := if v then p σ else 1 - p σ`.
- `loss σ q D S i := sup over r : Rec of log (renyiMoment 2 (bern (prob σ (vote q D S))) (bern (prob σ (vote q (update D i r) S))))`.
- `active` and `spent`: the recursion of lines 5 and 7. `law σ D : Bool × Bool → ℝ`: the product of the two bits. The active sets here do not depend on the outputs, because the charges do not; state the kernel with the history as an argument and prove this.

Statement. For every σ > 0 let m = p²/(1−p) + (1−p)²/p and ε_max = log m. For D = (a,b,z) and D′ = (a′,b,z), which differ at one index:
1. every retained record has total charge at most ε_max on both inputs;
2. the order-2 moment of `law σ D` against `law σ D′` is m², and also in the other direction;
3. m² > exp ε_max.
Corollary: σ = 1/(√2·probit(3/4)) gives m = 7/3 and m² = 49/9.

Proof.
1. p > 1/2, since 1/(√2σ) > 0 and Phi is strictly increasing with Phi 0 = 1/2. Also p < 1.
2. m − 1 = (2p−1)²/(p(1−p)) > 0. The moment of bern p against bern (1−p) is m, and the same with the roles exchanged. Equal votes give moment 1. So `loss` is log m if some r changes the vote, and 0 if not.
3. Finite check (`decide`) of "some r changes the vote". D, query 1: only index 0. D, query 2: only index 1. Totals (c, c, 0) with c = log m, all ≤ c. Nobody is removed. Votes 1, 1.
4. D′, query 1: all three indices (replace by a). Totals (c, c, c), all kept, vote 0. Query 2: only index 1. Total 2c > c since c > 0. Index 1 is removed. Among a′ and z the best is z, vote 0.
5. The laws are products, so the moment is m·m. Since m > 1, m² > m = exp ε_max. ∎

Minimum deliverable: items 1 to 3 with p as a real parameter in (1/2, 1), and the corollary p = 3/4 with 49/9. The link to Gaussian noise is a second step.

**Target 2 (cheap addition to the same file; about 100 lines).** Reading R4. For every T, labels ℓ_t with ℓ_{t+1} = ¬ℓ_t, X-votes ℓ_0,…,ℓ_{T−1} and Y-votes ℓ_1,…,ℓ_T, each record retrieved at most once on each side: the moment is m^T. Proof: by induction the active list at step t is the tail of the ranked list, so X uses record t and Y uses record t+1; the votes differ at each step; multiply. Upper bound for all runs: `renyiMoment_run_le` with B = m. Together: the largest value over runs with one vote per step is exactly m^T.

**Target 3 (optional; most useful in practice).** The repair: if "x pays at step t" depends only on x and the past outputs, and the records that do not pay do not change the output law, then the filtered run is (α, B)-RDP for removal of one record. This is Theorem 4.5 of 2008.11193v4 (KNOWN); a formal proof would still help patient-level use. For substitution a separate argument is needed, because x and x′ can be removed at different times.

Library: `renyiMoment`, `run`, `renyiMoment_run_le`, `bern`, `renyiMoment_two_bern` (`DPLean/Prediction/FusionBound.lean`; the lemma `isLaw_bern` there is private); `winProb_two_zero`, `winProb_two_one`, `argmax_law_eq_winProb` (`DPLean/Selection/GaussianWinnerSup.lean`); `winProb` (`GaussianVote.lean`); `probit`, `Phi_probit` (`DPLean/OneDirection/Probit.lean`).

Main risk: a definition of Algorithm 1 that does not follow the order "charge on the old S, update, answer with the new S". The docstring must cite 2008.11193v4 (after Theorem 4.5) and 2306.07381v1 as the sources of the idea.
