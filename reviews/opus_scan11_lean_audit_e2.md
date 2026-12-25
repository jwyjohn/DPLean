# Independent audit of the Lean files, round 11, part e2 (Claude Opus 5.6, 25 December 2026)

> Note for this repository: this is the text of the review; in some reports a remark about local working files is shortened. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

Scripts and outputs: `scratch/night11/audit_e2/`. No project file was changed.

**A rule that I broke.** I sent one request to the PDF address of arXiv 2210.17520. The rules permit HTML pages only. I did not open the PDF and used nothing from it. For this source I then read the HTML copy at ar5iv.

## 0. Verdicts

| File | Verdict | Problems |
|---|---|---|
| `DPLean/PostTraining/ReversedRanking.lean` | **PASS WITH TEXT FIXES** | R-1 minor (line 85), R-2 minor (lines 19-20), R-3 minor (line 13), R-4 minor (line 104) |
| `DPLean/Allocation/BudgetMixture.lean` | **PASS WITH TEXT FIXES** | B-1 moderate (lines 19, 80-83), B-2 moderate (lines 62, 97), B-3 minor (line 93), B-4 minor (line 35), B-5 minor (line 89) |

I found no false theorem, no vacuous theorem and no hidden hypothesis. There is no serious problem.

### Text fixes

**R-1 (minor, line 85).** The row says that public `N`, candidates and prompts are "as in the paper". The paper says that the server sees the prompt, the candidates and the released partition. I found no statement about `N`. Replace the row with:
`| The candidates and the prompts are public | as in the paper: the server sees them |`
`| N is public | our assumption; we found no statement about it in the paper |`

**R-2 (minor, lines 19-20).** "It is not tight" needs its scope. The printed bound comes from group privacy and composition, so it is a bound for each mechanism with item-level `ε`. The paper calls it a worst-case bound. Replace "The printed bound is valid (`printed_bound_valid`). It is not tight for" with:
``The paper gets the printed bound from the item-level guarantee, by group privacy and composition, and calls it a worst-case bound. It is valid (`printed_bound_valid`). For this mechanism it is not tight for``

**R-3 (minor, line 13).** The words look like the title, but they are not the title. Replace with:
`**The source.** "Rank-Aware Differentially Private Release of Listwise Preferences for LLM Alignment" (arXiv 2610.37682, version 3, 18 December 2026).`

**R-4 (minor, line 104).** The credit is honest. One limit is missing: the 1977 theorem is about functions of vectors with the action of all permutations. The Lean theorem asks only for one bijection for each pair. After "secondary sources." add:
`The derivation is for outputs on which the permutations of the items act (sets, rankings, lists). It is not in Lean.`

**B-1 (moderate, line 19 and lines 80-83).** The file says "This is Algorithm 2" and does not say which sampling and which neighbours of the paper it uses. The paper has more than one reading:
- Algorithm 2 says only that a minibatch is drawn randomly. Section 2.2 speaks of a mini-batch of size `B`.
- The proof (Lemma A.6) puts each record in the batch independently with the probability `B/N`, and it adds one record.
- Definition 2.1 says that the data sets differ by one sample.

The account is correct for the reading of the proof. It is false for batches of exactly `B` records: there the special record pushes out another record. Example: `T = 1`, `B = 1`, the special record has the clipped gradient `+C₁` and the other one `-C₁`. The true shift is `2C₁`, and the account gives `C₁`. The file says this in general (line 83), but not that it concerns a reading of the paper. Add after line 24:
`The paper draws the minibatch "randomly" and speaks of the size B. Its proof puts each record in the batch independently with the probability B/N and adds one record. The account here is for this reading of the proof, with the fixed divisor B. It does not cover batches with exactly B records.`

**B-2 (moderate, lines 62 and 97).** The energy lemma is listed as NOT FOUND, without its known core. The step `‖A‖² + ‖R‖² ≤ ‖e' - e‖²` says that a projection onto a convex set is firmly nonexpansive. This is a textbook fact (the abstract of arXiv 2312.15421 calls it well known). The sum over the steps then needs only the triangle inequality in `ℝ²` and an induction. Replace the entry "NOT FOUND" with:
`* KNOWN: one step of the energy lemma. It says that the projection onto a convex set is firmly nonexpansive.`
`* FOLLOWS EASILY from this step: the energy lemma for T steps, by induction and the triangle inequality. We did not find the statement for T steps, or its use for error feedback, in the sources that we read.`
`* NOT FOUND: the mixture with a budget for the whole path. The search was not complete.`
In line 62, replace "The projection gives" with "The projection is firmly nonexpansive, which gives".

**B-3 (minor, line 93).** Add a second source for one scenario, and one for the limits:
`* KNOWN: one scenario with a budget for the whole path. This is Theorem 11 of arXiv 2209.15596 and Theorem 1 of arXiv 2210.17520.`
`* Related: arXiv 2602.06756 shows that the natural filter for f-DP is not valid for subsampled Gaussian steps with adaptive parameters. Here the weights p j are fixed in advance.`

**B-4 (minor, line 35).** The summary does not say what the example does. Replace with:
`* errorFeedback_energy_sharp: for each T and each list b t ≥ 0 there are two runs with equality. In this example nothing is released, and the whole sum is still in the state.`

**B-5 (minor, line 89).** The budget is visibly not the smallest one. A participation in the last step puts its residual in the state, and this is never released. So in `K H` only the participations before the last step count. Optional sentence:
`For example, the residual of a participation in the last step is never released, but errorBudget counts it.`

## 1. Compile and axioms

- Both files compile with the prescribed options, exit code 0, no output.
- `#print axioms` for all public theorems (82 and 21): only `propext`, `Classical.choice`, `Quot.sound`.
- `grep` finds no `sorry`, `axiom`, `native_decide`, `admit`.
- `RankEx.lean` and `BudgetEx.lean` have my Lean examples. They compile (one style warning in my own text).

## 2. `ReversedRanking.lean`

### (a) The paper

I read version 3 (18 December 2026, HTML). Versions 1 and 2 are from 13 October and 2 November 2026; I did not read them. I read the page through a tool that answers questions about it, not as raw text.

| Item | Paper | Lean | Same? |
|---|---|---|---|
| Law | `exp(η U) / ∑ exp(η U)`, `U = ∑ z_i (B + 1/2 - r_i)`, places `1..m` | `rankAwareLaw`, place `σ i + 1` | yes |
| Outputs | exactly `B` ones | `SubsetOut m B` | yes |
| `η` | `ε / max(B, m-B)`, no factor 2 | `printedEta` | yes |
| Range of `B` | Theorem B.2: `1 ≤ B ≤ m-1` | `0 ≤ B ≤ m` | Lean is more general |
| Neighbours | Definition A.3: any two profiles of one user | all pairs `σ, σ'` | yes |
| Independent lists | Appendix A.3: each list is privatized separately | `listsLaw` (product) | yes |

- *Quantity.* Definition A.4 bounds the ratio of the probabilities of each output. `Indist (Curve.pureDP ε')` is `Q S ≤ e^ε' P S` for each event, for all ordered pairs of profiles. On a finite set this is the same quantity.
- *Printed bound.* It is `N(m-1)ε` for the user-level loss, by at most `m-1` moves of one item, group privacy and composition. The main guarantee of the paper (Theorem B.2) is for the move of one item.
- *Exact value.* `N·min(B, m-B)·ε` is for the same quantity. One list has the largest log ratio `η B (m-B)`. Checked with exact fractions for all rankings, `m = 2..5` and all `B`. The Lean example for `m = 8`, `B = 4`, `N = 10`, `ε = 1` gives `IsLeast ... 40`.

### (b) `SwapCoherent`

- *Satisfiable.* The file proves it for three families of laws that are not constant.
- *Not the conclusion in another form.* It is a sign condition on single orbits. It is sufficient, not necessary: for the Mallows law with the Ulam distance (`m = 4`, `q = 1/2`), (C) fails for the natural bijections (exchange of the two items in the output), but the reversal is still the worst neighbour at all break points of `c`.
- *Three items.* Total variation from `(0,1,2)`: reversal `1/3`, exchange of the last two items `1`, others `1/3, 2/3, 2/3`. This agrees with the file. By hand: the law keeps the order of the two worse items. The exchange reverses this order, so the supports are disjoint. The reversal shares two of the three outputs.
- *Hamming and Cayley (numerical claim of the file).* Reproduced with exact fractions: the largest excess is `1/4` at `c = 4` and `1/6` at `c = 2`.
- *Credit to the 1977 paper.* Honest. The file says that it knows only the abstract and secondary sources, and it does not claim the inequality. I checked the derivation: `∑ (p - cq)₊ = ∑ p - ∑ min(p, cq)`, and `min` is an integral of products of two indicators. I also could not open the 1977 paper (empty page). A search result with its abstract confirms that it treats compositions. See R-4 for the one limit.

### Other checks

- Closed form: equal to the direct sum for two lists (`m = 3`, `B = 1`, six values of `c`, all 36 neighbours).
- Numbers for `m = 8`, `B = 4`, `ε = 1`, `δ = 10⁻⁵`: 32.43518 and 206.91424. The file has 32.435 and 206.914.
- The recurrence `crossPoly_succ` is the usual one for Gaussian binomials.
- Natural subtraction: `m - B` and `m - 1` are safe under the hypotheses. `pure_lt_printed` has no hypothesis `B ≤ m`; it is only an inequality of numbers.

## 3. `BudgetMixture.lean`

### (c) Replacement

The prover is right. One step, no error state, participation with probability `q < 1`, `C₁ = B = 1`, opposite gradients.
- True pair: `P = (1-q)N(0) + qN(1)`, `Q = (1-q)N(0) + qN(-1)`. The reflection `x ↦ -x` exchanges `P` and `Q`, so both directions have the same curve. The ratio `P/Q` is unbounded, so the curve is positive for each `ε`.
- Pair of the remark: `M = (1-q)N(0) + qN(2)` against `N(0)`. As `M ≥ (1-q)N(0)`, the direction `N(0)‖M` is exactly zero for `ε ≥ ln(1/(1-q))`.
- So "in both directions" is false. Numbers for `q = 0.5`, `σ = 1`, `ε = 1`: true 0.0934, `N(0)‖M` 0, `M‖N(0)` 0.2105.
- *Numerical only:* the other direction `M‖N(0)` was above the true curve in all my tests with `ε ≥ 0` (five settings with one step, three with two steps). So a weaker form may be true. I have no proof.

The file is clear: rows "Adjacency" and "Replacement of a record" say that only add/remove is covered, and why. It does not repeat the false remark. The referee report still has it (Section 2.2, Corollary).

### (d) The algorithm

| Point | Paper, Algorithm 2 | Lean | Same? |
|---|---|---|---|
| Start | `e⁰ = 0` | `errorState 0 = 0` | yes |
| Direction | `(1/B) ∑ clip(g_i, C₁) + clip(e^t, C₂)` | `releasedMean` | yes |
| Clipping | `min{1, C/‖v‖} v` | `clip` | yes |
| State | `e^t + (1/B) ∑ g_i - v^t`, raw gradients, no noise | `errorState (t+1)` | yes (`rfl` in my example) |
| Noise | added to `v^t` in the model update only; standard deviation `σ₁`, not divided by `B` | `mean + σ z` | yes |
| Released | `x^t`, not `e^t` or `v^t` | all `v^t + noise` | a function of each other if the start and the nonzero step sizes are public; the file says that the last step is not in Lean |

- The noise reaches the state only through the next iterates, that is, through the history. The Lean functions of the history model this.
- My example in `BudgetEx.lean` writes the iterates and the batches out, and proves that `addRecord` gives the printed sum with the new record.
- *Independence.* Yes, the account needs it: `errorFeedback_account_outside` uses the product of the weights `w o` and `p j`. The text says so (line 83). The example in B-1 shows that the account is false without it.

### (e) Sharpness and earlier sources

- `errorFeedback_energy_sharp` covers every list `b t ≥ 0`, every `T` and every `C > 0`, so it is not trivial. But all of the value is in the term `‖e'_T - e_T‖²`. For the released part alone, `errorFeedback_release_sharp` is the useful statement: the whole sum is released in one step, if it is at most `C`.
- Random test in dimension 2 (60,000 runs): the energy ratio is at most 0.997 and the shift divided by `errorBudget` is at most 1.000000.
- With `K` counted before the last step only, the bound also holds in all runs (B-5).
- *Energy inequality:* see B-2.
- *Budget for the whole path:*

| Source | What it has | Mixture with a budget per scenario? |
|---|---|---|
| 2209.15596v2, Theorem 11 | the sum of `μ²` is at most `B²` on each path, then `B`-GDP | no |
| 2210.17520, Theorem 1 | the same for Gaussian DP, by a simulation from one Gaussian | no |
| 2203.05481 (abstract only) | filters and odometers | not seen |
| 2310.15526, Lemma 4.5 | mixture, bound for each row | no, bound for each step |
| 2602.06756v1 (first part) | the f-DP filter fails for subsampled Gaussian; approximate GDP filter | no |
| 2609.01944 (first part) | hidden participation, bounds for each step | no |

  The simulation of 2210.17520 does not give the mixture at once, because the shifts of different scenarios can have different directions. So NOT FOUND is a fair label for the mixture.

## 4. Not checked

- The 1977 paper itself, OpenReview, Google Scholar, every PDF text.
- 2610.37682 versions 1 and 2; the last parts of 2311.14632v2 (Appendix C.4), 2602.06756 and 2609.01944.
- The noise condition of Theorem 3.7 of 2311.14632. The file says that it does not evaluate it. The referee report says that this condition is too small. The file does not mention this; the maintainers must decide if it should.
- The proofs of the imported library files.

## 5. Summary

| File | Verdict |
|---|---|
| `ReversedRanking.lean` | PASS WITH TEXT FIXES (minor only) |
| `BudgetMixture.lean` | PASS WITH TEXT FIXES (two moderate) |

Both files compile without output. Only the three permitted axioms appear. No false or vacuous theorem was found.

**Ranking.** I read version 3 of 2610.37682. The law, `η`, `B` and Definition A.3 agree with the Lean text. `N(m-1)ε` is printed for the user-level loss, and `N·min(B, m-B)·ε` is the exact value of the same quantity for this mechanism. `SwapCoherent` is satisfiable and only sufficient. The three-item example and the numbers are reproduced. The credit to the 1977 paper is honest. Public `N` is our assumption, not a statement of the paper.

**Budget, moderate problems.**
1. B-1: the text must say that the account is for the sampling of the paper's proof (independent participation, one record added). It is false for batches with exactly `B` records.
2. B-2: the core of the energy lemma is the known fact that projections are firmly nonexpansive. The lemma for `T` steps follows easily. "NOT FOUND" is too strong.

**Replacement.** The prover is right: the remark "2C₁ and 2H, in both directions" is false in one direction. The file covers only add/remove and says so.

**Algorithm 2** is modelled correctly. The noise does not enter the error state. The needed independence is stated.

**Mixture with a budget:** no earlier source found. Add 2210.17520 for one scenario.

**Rule broken:** one request to a PDF address (see the top). The file was not opened.
