# Referee check of round 13: the sensitivity of a whole sequence of greedy token-budget batches (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that chose the targets and coordinates this work. The candidates under review came from a search by a different model (gpt-6.3-astra); the Lean proofs were written later by that model. The work belongs to round 14; the file name keeps the prefix of round 13. The scouting notes and brief files that the review names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. A short list of the claims is `reviews/claims_scan14.md`; the claim names of the review differ from the theorem names of the final document `docs/高斯胜者的精确曲线、排行榜、检索过滤器、接连的批与图训练的裁剪.md`. Claims that are not in the final document were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan13_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. Where the review reads the code of a public program, that is the reviewer's reading of the source pages (the program was not run); this repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

Order of work: rules, the library file and T5, my own derivation, my own programs. I opened the scout's note only after that. I did not open or run `loader.py`.

## 1. Verdict table

| Claim | Correct? | Prior art | Collision risk |
|---|---|---|---|
| Batch `i` gains at most `d_{i−1}` records (the inserted record counted) and loses at most `d_i`, rules (a), (b), (c) | Correct. Own proof (section 2), own search | NOT FOUND | Low |
| One pair attains all counts, so the sensitivity is exactly `C·sqrt(Σ(d_{i−1}+d_i)²)` | Correct. Own construction, 3744 cases | NOT FOUND | Low |
| At most `Σ d_i` old records leave their batch | Correct | FOLLOWS EASILY from the first claim | Low |
| Example `W=6, L=3, T=6`: 23 records; 4, 8, 10, 10, 10, 5; √405, √525, √633 | Correct | – | – |
| An insertion adds 0, 1 or 2 batches; 2 is possible iff `2(W−L+1) ≤ W` | Correct. Read "increases by one otherwise" as "the maximum is one": the change can be 0 | FOLLOWS EASILY | Low |
| A visible change of the count needs `δ ≥ 1` | Correct for a pair whose counts differ | KNOWN type of fact | – |
| Scout: importance "high" | Not accepted. I say medium to low (section 7) | – | – |

**Better statement (found in this check).** Rule (c) needs no promise. Release exactly `T` slots for every list: pad short lists with noisy empty sums, cut long lists after slot `T`. The upper bound of (c) holds for all adjacent lists, and the same pair attains it. This is a real mechanism with an unconditional guarantee. Rules (a) and (b) restrict the pairs, so alone they are guarantees with a promise.

## 2. My derivation

**State.** After `i` batches let `X` be the unread part of the shorter list and `Y` the unread part of the longer list. There are two states.

- *Before*: `X = p ++ q`, `Y = p ++ z :: q`. All batches up to now are equal.
- *Lag*: `Y = u ++ X` for a list `u`. The list `u` can contain `z`. Either `u` is empty or the total length of `u` without its first record is at most `i(L−1)`.

All lengths are at least 1, so `|u| ≤ 1 + i(L−1)` in the lag state.

**One step.** Let `O` be the next batch of `X` and `N` the next batch of `Y`.

- *From lag.* `N` is a prefix of `u ++ O`, because both rules stop at the first overflow and `Y` has more to read. Write `u ++ O = N ++ u'`. Then `Y' = u' ++ X'`. If `u' = h :: t`, then `len(N) + h > W ≥ len(O)`. So `len(t) < len(u)`, thus `len(t) ≤ len(u) − 1 ≤ (L − 1) + i(L−1)`. (If `u` is empty, `u'` is empty.)
- *From before.* If `O` ends inside `p`, then `N = O` and the state stays "before". (If `O = p` and `z` does not fit, the new state is lag with `u' = [z]`.) Else `O = p ++ t₀` and `p ++ z :: t₀ = N ++ u'`. The same count gives tail length at most `len(z) − 1 ≤ L − 1`.

**Change of one batch.** Write `S` for the sum of vectors. From `u ++ O = N ++ u'` we get `S(N) − S(O) = S(u) − S(u')`. In the step that leaves "before", put `z` in place of `u`. So the change is a sum of `|u| + |u'|` vectors. This answers the question about counting: a moved record appears once in the batch that it leaves and once in the batch that it enters. The inserted record is the term `d_0 = 1`.

**The cap `W`.** `|N|, |O| ≤ W`. From `|u| + |O| = |N| + |u'|`: the change is at most `min(W,|u|) + min(W,|u'|)` in each of the four cases, by the trivial bound `|N| + |O|`. This matters. `|u|` can be larger than `W`, because the new list can be more than one batch behind. This happens when `z` does not fit in its batch and then fills most of the next batch.

**Insertion in batch `j > 1`.** The first `j−1` changes are 0. Later changes are at most `d_{i−j} + d_{i−j+1} ≤ d_{i−1} + d_i`, because `d` increases before the last index. In rules (a) and (b), the last slot has `u_T = []`, and its change is at most `d_{T−1}`.

**Rule (a), cap `W−1`.** If `|u_i| ≥ W` for some `i < T`, or if `u_i` contains the whole batch `O_i`, then the new list has read at most the old records that the old list read in `i−1` batches. A greedy loader that starts earlier never finishes earlier. So the new list needs at least one more batch. This contradicts equal counts. The inserted record inside a later batch gives `1 + g` with `2g + 1 ≤ W`, so the cap holds there also.

**Attainment, one formula for all rules.** Let `D_i = min(B, 1 + i(L−1))`, `f_i = D_{i+1} − D_i + 1`. Then `1 ≤ f_i ≤ L`.

- Inserted first record: length `D_1`.
- Old batch `i`: `W − D_{i+1}` records of length 1, then one record of length `f_i`, then `D_i − 1` records of length 1. Its total is `W`.
- The lag `u_i` is the last `D_i` records of old batch `i`. Its total length is `D_{i+1}`.
- New batch `i`: `u_{i−1}` and the first `W − D_{i+1}` records. The next record gives total `W + 1`, so it stops exactly there.
- Use `i = 1..T` for (c), `i = 1..T−1` for (a) and (b). For (a) add one last record of length 1.
- Vectors: `(−1)^i·v` in old batch `i`, `+v` for the insertion, `‖v‖ = C`. Then `S(N_i) − S(O_i) = ±(d_{i−1} + d_i)·v`. All triangle inequalities are tight.

I compared this with the scout's note afterwards. Its witness is the same. Its upper bound is a different, correct proof by cut positions: the prefix weight is at most `iW + L`, and the read part weighs at least `(i−1)(W−L+1) + W − h + 1`. My state proof is easier for Lean.

## 3. My programs (`scratch/night13/opus_s13_batches/`)

| Program | What | Result |
|---|---|---|
| `brute.py` | All lists with up to `T·W` records, all insertions. 21 triples `(W,L,T)`, `W ≤ 5`, 63 cases. Tightness by a two-colouring of the batches | 0 disagreements; 0 violations per batch |
| `dp.py` | State search over lists of any length. `2 ≤ W ≤ 6`, all `L ≤ W`, `T ≤ 6` (not `W=6, L>3, T>4`). 342 cases: maximum of `Σ count²` and of moved records | 0 disagreements after a repair |
| `construct.py` | The witness, `W ≤ 14`, all `L`, `T ≤ 12`, three rules | 3744 cases, 0 bad |
| `count.py` | Change of the number of batches, `W ≤ 7`, lists up to 5–8 records | agrees with the condition everywhere |
| `allpairs.py` | Fixed `T` slots, padded and cut, all lists; also minimum length above 1 | formula (c) in all 9 cases; see below |
| `extra.py` | The invariant of section 2 | 6,274,363 steps, 0 bad |

**Report of the repair.** The first run of `dp.py` showed 60 disagreements, all at `L = 1`. The cause was my program: one skip condition did not test that the record is the inserted one. The search values were too small. `brute.py` agreed with the formula at `L = 1` from the start. After the repair there is no disagreement. I repaired one boundary condition at the same time.

`dp.py` maximises counts, which are upper bounds of the norms. The witness and `brute.py` show that the counts are attained.

| Max of squared sensitivity / C² | (a) | (b) | (c) |
|---|---|---|---|
| `W=2, L=2, T=3` | 9 | 29 | 41 |
| `W=3, L=2, T=3` | 29 | 43 | 70 |
| `W=3, L=3, T=3` | 29 | 61 | 88 |
| `W=4, L=2, T=3` | 43 | 43 | 83 |
| `W=4, L=3, T=2` | 25 | 25 | 65 |
| `W=4, L=4, T=2` | 25 | 41 | 89 |
| `W=6, L=3, T=6` | 405 (23 moved) | 525 (26 moved) | 633 (32 moved) |

All are equal to the formula. The other cases are in the output of the programs.

**Minimum length `ℓ`.** The same proof gives `d_i = min(⌊W/ℓ⌋, 1 + ⌊i(L−1)/ℓ⌋)`. For `i = 1` this is `⌈L/ℓ⌉ = K`, the number of T5. It is an upper bound. It is **not exact** in general. For 2 slots, `(W,ℓ,L) = (4,2,2)` gives 13 but the maximum is 8; `(6,2,3)` gives 34 but the maximum is 26. In 9 of my 13 test cases it is attained.

## 4. Number of batches

- An insertion never reduces the number: `Y` always has at least as much to read.
- Cut the old batch that contains the insertion point at this point. The pieces "left", "z", "right" are at most three legal batches. So the increase is at most 2.
- Increase 2 needs that `z` fits with neither side. So left and right are each at least `W − L + 1`, and `2(W−L+1) ≤ W`. For the converse use one batch of `2(W−L+1)` records of length 1 and insert length `L` in the middle. The count goes from 1 to 3.
- A full batch of ones shows that 1 is always possible.
- If the counts differ and the observer sees the count, one event has probability 1 and 0. So `1 ≤ e^ε·0 + δ`. For pairs with equal counts nothing follows.

## 5. The realistic reading

- **The cost rule is different in a real loader.** The source of fairseq (`batch_by_size_vec`) is sequential, greedy and without skipping. But its cost is *longest length × number of records*, not the sum. The theorem does **not** cover it, and the formula is **not a safe bound** there. My search: `W=6, L=3`, one batch: a change of 6 records, the formula gives 4. `W=4, L=2`, two batches: at least 52 against 34. The sum rule is the natural rule for loaders without padding.
- **Shuffling.** The same library shuffles the finished batches with a public seed in each epoch; it does not shuffle the records inside the batches. A public permutation of slots does not change the L2 norm if the number of batches is equal. If the number differs, the permutation differs also. Secret shuffling of the records before packing is outside the theorem.
- **Several epochs** in the same order: with fixed vectors, multiply by the square root of the number of epochs (hand argument).
- **Noise on the sum, divisor one.** The Opacus optimizer adds noise with standard deviation `noise_multiplier × max_grad_norm` to the clipped sum. With the "mean" setting it then divides by an expected batch size. A public divisor is postprocessing. Division by the actual number of records or tokens is not covered.
- **But a DP library does not use this loader.** Opacus uses Poisson sampling. The theorem is a warning about a home-made loader. It does not test a published guarantee or a named program.
- **Adaptive gradients.** The upper bound holds step by step if each gradient depends only on its record, the step and earlier noisy outputs. The counts depend only on the lists. This is GDP composition (hand argument).
- **The size of the number.** `W = 4096`, `L = 1024`, lengths at least 64, 1000 steps: the bound is about 4042·C. One prefix charged per step (T5, not valid here) gives 538·C. One clip per step gives 32·C. The trivial bound "two full batches change at each step" gives 4048·C. The noise that covers this is much larger than the signal of a batch. So the advice is "do not use this loader for add/remove privacy", not "calibrate to this number".
- **Important hypotheses:** deterministic public order; no sampling and no amplification; sum of integer lengths; minimum length 1 for exactness; one record per patient; a fixed public number of slots; the count is not visible.
- **Safe alternative.** Assign each record to a slot independently of the others, then cut each slot at the budget. One record then changes one slot, and T5 gives `(1 + K)·C`.

## 6. Prior art

- **arXiv 2508.15089v1**, section 3.1 (read through the page tool): truncated Poisson sampling, a uniformly random subset of size `B`, add/remove at a fixed data size. The sensitivity doubles when truncation occurs. No lengths, no sequence effect.
- **arXiv 2610.42139v1** (read through the page tool): a removed record lets another one take its place, so two gradients change. The proposal is to hide the counts with dummies. No token budgets, no greedy sequence.
- **arXiv 2405.13343v1** (last part of the page not read): average sensitivity of knapsack. One deletion can let many small items enter a greedy prefix. No sequence of bins.
- **arXiv 2512.03238v2**, section 7.3, "Packing": the page tool cut the text at the start of this subsection. I know only a search summary: packing can change the privacy unit, creates dependence between records, and should be off unless the accounting is adjusted. This is the nearest qualitative warning.
- **arXiv 2403.17673v2** (read): deterministic and shuffled batches need `n = b·T`; therefore the paper uses zero-out adjacency and not add/remove. It avoids the shift and does not compute it. The final document should cite it.
- **Works that cite 2508.15089**: 2610.42139 and 2609.01944 (abstract only; other subject). My list is from a web search and is not complete.
- **Next-fit bin packing.** The loader is exactly the next-fit rule. I found no displacement bound for an insertion. The survey literature is large and I did not read it. A remark there about the number of bins is possible.
- **Last four weeks, Zenodo, GitHub, pith.science**: web searches only, nothing found.

Status: exact formula NOT FOUND; the first step (`d_1 = L`) and the count of batches FOLLOW EASILY; displacement as a qualitative effect is KNOWN. Collision risk: low.

## 7. Importance and depth

A small exact answer. It closes the open question that T5 names. The proof is one page.

- For: T5 has a visible gap ("successive batches are not included"). The theorem closes it, and it shows that the cost per step grows from `1 + K` to about `2W/ℓ`.
- Against: after about `W/(L−1)` steps the answer is the trivial bound "two full batches". For large `T` the ratio to the trivial bound `2W·√T·C` tends to 1. Only the first steps are not trivial.
- I would write: "one new record can change almost everything in almost every batch, and this is exact". I would not write "a direct training rule".

## 8. Lean target

Only one target. Extend `TokenBudgetLoader.lean` (or a new file that imports it).

**Definitions** (`TokenRow 1 L E`).

- `rest W xs := xs.drop (tokenPrefix W xs).length`
- `slotSums C W T xs : PiLp 2 (fun _ : Fin T => E) := WithLp.toLp 2 fun i => rowSum C (tokenPrefix W ((rest W)^[i] xs))`. Empty slots give 0, so padding and cutting are automatic.
- `disp W L i := min W (1 + i * (L - 1))`; `disp W L 0 = 1` for `W ≥ 1`.

**Statement.** For `1 ≤ L ≤ W`, `T : ℕ`, `C ≥ 0`, `E` a nontrivial real normed space:

`IsGreatest (loaderDistances (TokenAdj 1 L) (slotSums C W T)) (C * √(∑ i : Fin T, (disp W L i + disp W L (i+1) : ℝ)^2))`.

There is no hypothesis on the number of batches. Corollary for finite dimensional inner product spaces with `C, σ > 0`: the release is `μ`-GDP iff `√(…)/σ ≤ μ`, by `gaussian_mechanism_gdp_iff`.

**Proof in steps.**

1. *Cut.* `tokenPrefix W xs ++ rest W xs = xs`; the total size of a prefix is at most `W`; if `rest W xs = h :: t`, then total size + `h.size > W`. Induction on `xs`.
2. *Monotone.* If `Y = u ++ X`, `O = tokenPrefix W X`, `N = tokenPrefix W Y`, then there is `u'` with `u ++ O = N ++ u'` and `rest W Y = u' ++ rest W X`. Induction on `u` with a general budget: `tokenPrefix w X` is a prefix of `tokenPrefix W X` for `w ≤ W` (as in `prefix_gap`).
3. *Weight.* If `u ≠ []` and `u' = h :: t`, then `size t + 1 ≤ size u`. From step 1 with `omega`. If `u = []` then `u' = []`.
4. *Invariant.* `Lag i u := u = [] ∨ ∃ h t, u = h :: t ∧ size t ≤ i * (L - 1)`. Steps 2 and 3 give `Lag i u → Lag (i+1) u'`. Also `Lag i u → u.length ≤ 1 + i*(L-1)`.
5. *One slot.* `rowSum N − rowSum O = rowSum u − rowSum u'` by `rowSum_append`. With `rowSum_bound`, `|N| ≤ W`, `|O| ≤ W` and `|u| + |O| = |N| + |u'|`, the norm is at most `(min W |u| + min W |u'|)·C`. Four cases, `omega`.
6. *Lag sum.* For every `T`, `i` and `Lag i u`: `dist² (slotSums T (u ++ X)) (slotSums T X) ≤ C² ∑_{k<T} (disp (i+k) + disp (i+k+1))²`. Induction on `T`; split slot 0 with `Fin.sum_univ_succ` as in `full_batch_dist`.
7. *Before the insertion.* For `p ++ q` and `p ++ z :: q`: the same bound with `i = 0`. Induction on `T`. If the old batch ends inside `p`, slot 0 is equal and the rest has `T − 1` slots; add one nonnegative term and use that `disp` is monotone. If not, the slot has change `z − u'` with `Lag 1 u'`; then use step 6. `token_displacement` gives the split of slot 0. The step needs also the remainder, so prove the split again together with `rest`.
8. *Attainment.* The witness of section 2 with `B = W`. Define the list for slots `i, i+1, …` by recursion on `T`. Lemma: if `u` has `disp i` records (one record if `i = 0`), total size `disp (i+1)` and all gradients `w` with `‖w‖ = C`, then there is a list `X` with `dist² (slotSums T (u ++ X)) (slotSums T X)` equal to the sum in step 6. The step uses the block `1^(W−D_{i+2}) ++ [f_{i+1}] ++ 1^(D_{i+1}−1)` with gradient `−w`, and the induction hypothesis for its last `D_{i+1}` records. Facts: total `W`; `D_{i+1} + W − D_{i+2} + f_{i+1} = W + 1`; `1 ≤ f ≤ L`.

**Minimum deliverable (about one day).** Steps 1–7: the upper bound for every pair and every `T`. Add step 8 only for `L = W`: all `disp i = W` for `i ≥ 1`, all records have length 1 except the insertion, and the value is `C·√((1+W)² + (T−1)·4W²)` for `T ≥ 1`. Then the general step 8, the GDP corollary, and the example `√633` by `decide` or `norm_num`.

**Optional.** The upper bound for general `ℓ` with `d_i = min(⌊W/ℓ⌋, 1 + ⌊i(L−1)/ℓ⌋)`: the same proof, divide by `ℓ` in step 4. Say that it is not exact. The count theorem (0, 1 or 2) is a short separate lemma. I would leave out rules (a) and (b): they need a promise about the number of batches, and (a) needs the extra argument for `W − 1`.

**Library lemmas.** `tokenPrefix`, `rowSum`, `TokenAdj`, `loaderDistances`, `token_displacement`, `norm_clip_le`, `clip_of_norm_le`, `gaussian_mechanism_gdp_iso`, `gaussian_mechanism_gdp_lower`, `gaussian_mechanism_gdp_iff`. Private in the file, so copy them or work in the same file: `prefix_cost`, `prefix_gap`, `rowSum_append`, `rowSum_cons`, `rowSum_bound`. `full_batch_dist`, `batches_bound_sq` and `batch_example` are the pattern for steps 6 and 8.

**Text to change in the document if this is proved.** Section 2.3 says that the exact maximum for successive batches is open, and it reports a later batch for `(1, 3, 6)` that changes at least 9 records. The answer for that case is 4, 8, 11, 12, 12, … under rule (c), and 10 at most under rule (a).

## 9. Not read or not checked

- 2512.03238v2 section 7.3 after its first lines; the last part of 2405.13343v1; 2609.01944 beyond the abstract.
- The next-fit literature; Google Scholar, OpenReview; no complete citation list.
- Loaders of other training frameworks. I read two source files of fairseq and one of Opacus through the page tool, and ran none.
- The padded cost has only a small search with short lists. I have no formula for it.
- No Lean file was written or compiled.
