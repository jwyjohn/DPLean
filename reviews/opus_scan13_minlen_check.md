# Referee check of round 13: successive token batches with a minimum record length (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that chose the targets and coordinates this work. The candidates under review came from a search by a different model (gpt-6.3-astra); the Lean proofs were written later by that model. The work belongs to round 15; the title and the file name keep the numbering of round 13. The scouting notes and brief files that the review names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. A short list of the claims is `reviews/claims_scan15.md`; the claim names of the review differ from the theorem names of the final text (section 3.17 of `README.md`). Claims that are not in the final text were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan13_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. Where the review reads the code of a public program, that is the reviewer's reading of the source pages (the program was not run); this repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

## 1. Verdict

| Claim | Verdict |
| --- | --- |
| The two-branch recursion is the exact, attained L2 sensitivity for all integers `1 ≤ ℓ ≤ L ≤ W`, `T ≥ 1` | **Correct.** Proof checked line by line; my own search agrees. |
| Example `W = 4096`, lengths 256 to 273, 16 slots: 38.6% less noise | **Number correct** (sums 2441 and 6479). The comparison is with the library's existing bound for `[ℓ,L]` (`slot_min_sens`), **not** with the `ℓ = 1` formula. **Not typical.** |
| "NOT FOUND" | I found no earlier source either. The effect itself (displacement) is known. |
| It changes the practical advice | **No** for realistic ranges. One narrow case (equal floors, Section 5) is benign, and it has a one-line reason. |

Overall: a correct small completion of an existing file, not a new message.

**The brief needs one correction.** The library already treats a minimum length: `slot_min_sens` gives the upper bound with
`dispMin i = min(⌊W/ℓ⌋, 1 + ⌊i(L−1)/ℓ⌋)`, and its docstring says that attainment can fail. The scout's addition is the exact value.

**Order of work.** I wrote my derivation (`00_own_derivation.md`) and ran my searches before I opened the scout's note and script. I had already seen `slot_min_sens` in the library file.
My first formula lacked the second branch. My own exhaustive search showed this at `(6,2,3)`, `T = 2` (26 against 25). I added it before I read the note.

## 2. Exact statement

Integers `1 ≤ ℓ ≤ L ≤ W`, `T ≥ 1`, `C ≥ 0`, a nonzero real normed space. Rows have a length in `[ℓ,L]` and a fixed vector, clipped to norm at most `C`. The order is public.
Adjacency: insert or remove one row at any place. Each batch is the longest prefix of the rest with length sum at most `W`.
Release: the `T` sums ("slots" = the first `T` batches), divisor one, zero for empty slots. A partial last batch is released. The number of batches is hidden.

`U(x) = max(x, ℓ⌈x/L⌉)` for `x ≥ 0`, else 0 (least sum of rows that is at least `x`). `R(x) = min(x, L⌊x/ℓ⌋)` (greatest sum of rows at most `x`).
State `(s,d)` = greatest mass and count of the block that the longer list still has to read. One step:

    p = U(W−s−L+1),  a = W−p,  d' = min(⌊a/ℓ⌋, 1+⌊(s−1)/ℓ⌋),  s' = min(a, L d'),  emit d+d'

- Branch A: start `(L,1)`, `T` steps.
- Branch B, if `W ≥ 2L−1`: `q = U(W−L+1)`, `f = W−q`, `e = ⌊f/ℓ⌋`; emit `e`, start `(L+R(f), 1+e)`, `T−1` steps. (The inserted row does not fit in its batch.)

Sensitivity `= C√A`, `A` = the larger sum of squared emissions. It depends only on `W, ℓ, L, T, C`. Add and remove give the same value.
With isotropic Gaussian noise of standard deviation `σ` (finite-dimensional inner product space, `C > 0`) the least GDP parameter is `C√A/σ`.

**Does it depend on more?** Yes, if the loader differs:
- *Padded cost* (longest length times row count): the formula is **unsafe**. `(W,ℓ,L,T) = (6,2,4,1)`: 16 against 9; `(8,2,3,2)`: 52 against 34.
- *Last nonempty batch dropped*: **unsafe**. `(8,2,4,1)`: 16 against 9.
- *Rows truncated to `L`*: no change, if the length after truncation is what is counted.
- *Rows padded one by one to multiples of `g`*: apply the formula to `ℓ/g, L/g, ⌊W/g⌋`. For 64 to 512 in steps of 64 this is `ℓ = 1`, already exact in the library.
- Random order, adaptive vectors, visible batch count, division by the actual count: outside the statement.

## 3. Check of the proof

All steps hold. The points where I looked for a gap:

1. *Upper bound, one step.* The shared rows have mass `b ≥ W−s−L+1` and `b` is a sum of rows, so `b ≥ p`. The next block has mass at most `W−b`; its tail has mass at most `s−1`. So count at most `d'`, mass at most `s'`. Both are nondecreasing in `s`, so the greatest state dominates.
2. *The block fits.* `s' ≤ W`, and in branch B `L+R(f) ≤ 2L−1 ≤ W`.
3. *`W < 2L−1`.* The refused row can leave a block of mass above `W`. Then the change is at most (block count) + `⌊W/ℓ⌋`, later `2⌊W/ℓ⌋`. Branch A dominates term by term, since `e+1 ≤ min(⌊W/ℓ⌋, ⌈L/ℓ⌉)`.
4. *Attainment.* `U(x) < x+ℓ` gives `p ≤ W−s`. The head of the next block overflows the longer list in both cases (`h = L`, or `s' = a`). The old batch leaves less than `ℓ` free, so its cut is forced. For `d'−1 = ⌊(s−1)/ℓ⌋` this uses `L−d'(L−ℓ) ≤ ℓ`.
5. *Signs.* In the attaining list each row moves by at most one slot, so alternating vectors `±v` reach all slot bounds together.

**Relation to the library bound.** For `ℓ < L` the bound `dispMin` is what the recursion gives if every filler mass `p` were a sum of rows. The whole difference comes from budgets where `W−s−L+1` falls into a gap `(kL, (k+1)ℓ)`. For `L ≥ 2ℓ−1` the only gap is `(0,ℓ)`, so the difference is small.

## 4. My computations (folder `scratch/night13/opus_s13_minlen/`)

- `ex1.py`: all lists, all insertions, all signs for 14 tiny settings; and an exact state search. They agree in all 14.
- `ex2.py`, `ex3.py`: state search against my formula: 90 settings (`T = 6`; the run stopped at its time limit) and 1,183 settings (`W ≤ 23`, `T = 7`, `L ≤ ℓ+6`, few row patterns). No difference. The count maximum is always reached with moves of at most one slot. The library bound was strict in 7 and 203 of them.
- `ex4.py`: my formula against the scout's function: 37,820 settings (`W ≤ 60`, `T = 8`), no difference. The library bound is strict in 2,861 (7.6%); among the 18,445 with `L ≥ 2ℓ` in 309 (1.7%).
- The scout's script reproduces its counts (1,071 settings, 1,133,797 insertions, 22,100 witnesses).

## 5. Practical meaning

Exact value divided by `C`; "gain" is against `slot_min_sens`.

| `W` | lengths | `T = 16` | gain | `T = 100` | gain | `T = 1000` | gain | `⌊W/ℓ⌋`, `⌊W/L⌋` |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 4096 | 64–512 | 417.3 | 0.14% | 1245.1 | 0.02% | 4036.8 | 0.00% | 64, 8 |
| 4096 | 128–512 | 208.4 | 0.28% | 622.5 | 0.03% | 2018.4 | 0.00% | 32, 8 |
| 4096 | 256–512 | 103.9 | 0.56% | 311.1 | 0.06% | 1009.2 | 0.01% | 16, 8 |
| 4096 | 225–256 (bucket) | 86.3 | 0.91% | 341.0 | 0.06% | 1132.6 | 0.01% | 18, 16 |
| 4096 | 449–512 (bucket) | 59.7 | 0 | 175.4 | 0 | 567.8 | 0 | 9, 8 |
| 4096 | 256–273 (scout) | 49.4 | **38.6%** | 290.0 | 4.6% | 1002.9 | 0.4% | 16, 15 |
| 4096 | 480–512 | **8.0** | 85.4% | **20.0** | 87.2% | **63.2** | 87.5% | 8, 8 |
| 16384 | 64–512 | 590.9 | 0.00% | 4540.8 | 0.00% | 16017.1 | 0.00% | 256, 32 |
| 16384 | 256–512 | 147.7 | 0.00% | 1135.0 | 0.02% | 4004.2 | 0.00% | 64, 32 |
| 16384 | 480–512 | 81.3 | 0.00% | 604.7 | 0.04% | 2127.7 | 0.00% | 34, 32 |

- **The favourable example is not typical.** For lengths 256–273 and `T = 16`, the mean gain over the budgets 3800 to 4399 is 3.4%, the least is 0. On 1,504 settings with `ℓ, L` multiples of 64, `W ∈ {2048, 4096, 8192, 16384}`, `T = 100`: median 0, 90th percentile 0.03%. For `L ≥ 2ℓ` the greatest gain there is 0.12%.
- **Against the `ℓ = 1` formula** the value is far smaller (64–512, `W = 4096`, `T = 100`: 1245 against 79,697). The library's `slot_min_sens` already gives this improvement.
- **The advice stays.** For 64–512 tokens and `W = 4096` a batch has at most 64 rows, and the change per slot grows to 128 rows. If each row goes to one slot independently of the other rows (and none is cut), the sensitivity over all slots is `C`, not 1245 `C`.

**A simple dichotomy that the note does not state.**
- If `⌊W/ℓ⌋ = ⌊W/L⌋ = m`, any `m` rows fit and `m+1` rows never fit. The loader takes exactly `m` rows, and the sensitivity is `2C√T`.
- Otherwise the block count reaches `⌊W/ℓ⌋`, so the change per slot tends to `2⌊W/ℓ⌋C`. This half is numerical (all 40,974 such settings with `W ≤ 70`), not proved.

This is the only case where a minimum length helps for long runs. It is fragile: at `W = 4096`, `L = 512`, `ℓ = 456` gives 20.0 at `T = 100`, and `ℓ = 455` gives 175.4. The simple rule is then "take a fixed number `m` of rows". It is still a factor `2√T` above independent assignment.

## 6. Prior art

Seven searches (token budget batching under DP, length bucketing, next fit under insertion, recourse, loader bugs, Zenodo and pith.science): no formula of this kind.

- arXiv 2508.15089v1, Section 3.1: truncated Poisson batch, limit in number of examples, one row can replace another. No token budget, no propagation over batches.
- arXiv 2610.42139v1 (first part read, through the page tool): the same displacement, avoided with dummy records. No token budget seen.
- arXiv 2512.03238v2, Section 7.3: only the first lines of the "Packing" paragraph were served. No formula seen; the paragraph is **not fully read**.
- Library: `slot_min_sens` (upper bound), `slot_isGreatest` (exact for `ℓ = 1`), `sorted_isGreatest` (`√(4n+1)` for a fixed number of rows). The earlier referee report on successive batches already lists `(4,2,2)` and `(6,2,3)` as not attained.

Status: NOT FOUND, for an extension of the project's own model. Collision risk low, mostly because few people would ask the question.

## 7. Lean ranking

**Rank 1 (recommended, short): equal floors.** About 80 to 150 lines (estimate).

*Statement.* `E` a nontrivial real normed space, `0 ≤ C`, naturals `ℓ ≤ L`, `1 ≤ m`, `m*L ≤ W`, `W < (m+1)*ℓ`, any `T`:
`IsGreatest (loaderDistances (TokenAdj (E := E) ℓ L) (slotSums C W T)) (C * Real.sqrt (4 * T))`.

*Hypotheses.* `m*L ≤ W`: `m` rows always fit. `W < (m+1)*ℓ`: `m+1` rows never fit (it also gives `ℓ > 0`). `1 ≤ m`: a batch is not empty. `Nontrivial E`: only for attainment.

*Proof.*
1. `tokenPrefix W xs = xs.take m`: the first `min(m, |xs|)` rows have mass at most `mL ≤ W`; one more row gives mass at least `(m+1)ℓ > W`. Use `cut_at`. So `rest W xs = xs.drop m`.
2. Upper bound by induction on `T` for the pair `p ++ z :: q`, `p ++ q`. If `|p| ≥ m`, the first slots agree; drop `m` rows. If `|p| < m`, the new slot is the old slot plus `z` minus the old slot's last row `y` (if the old slot is full). The change is at most `2C`. The rests are `y :: q'` and `q'`, or both empty. So each slot gives at most `4C²`.
3. Attainment: `‖v‖ = C`, `z` has vector `v`, and `q` has `mT` rows of length `ℓ`. In slot `k = 0, 1, …` the last row has vector `(−1)^(k+1) v`, all others 0. Slot `k` changes by `(−1)^k v − (−1)^(k+1) v`, of norm `2C`. The sum of squares is `4TC²`.

**Rank 2 (optional): the full two-branch theorem.** The scout estimates 650 to 1,000 lines; I think that is realistic. The gain for users is small.

*Statement.* Define `up`, `down`, `step`, `emitSq` as in Section 2. For `1 ≤ ℓ ≤ L ≤ W`, `1 ≤ T`, `0 ≤ C`, `Nontrivial E`:
`IsGreatest (loaderDistances (TokenAdj (E := E) ℓ L) (slotSums C W T)) (C * Real.sqrt (max (branchA W ℓ L T) (if 2*L ≤ W+1 then branchB W ℓ L T else 0)))`.

*Proof in steps.*
1. `m` rows have total mass `x` for some choice of lengths iff `mℓ ≤ x ≤ mL`. Hence every row sum that is at least `x` is at least `U(x)`, and every row sum at most `x` is at most `R(x)`.
2. `step` is monotone in `s`.
3. One step for a block at the front: Section 3, item 1.
4. Skip the slots before the insertion. Split: the row is accepted (state `(L,1)`) or refused (state `(L+R(f), 1+e)`).
5. `W < 2L−1`: Section 3, item 3.
6. Construction: Section 3, items 4 and 5, by induction on `T` as in `slots_attain_sq`.

**Minimum deliverable.** Rank 1, plus one docstring sentence: the exact value for general `ℓ` is a two-branch recursion (checked by hand and numerically), and for `L ≥ 2ℓ` it is close to `slot_min_sens`. A cheap addition is one concrete strict case: for `(W,ℓ,L,T) = (4,2,2,2)`, Rank 1 with `m = 2` gives `A = 8` against 13.

**Library lemmas.** Private, so work in the same file: `cut_at`, `cut_split`, `cut_overflow`, `rest_insert`, `next_tail`, `slot_dist_step`, `sum_join`, `sum_head`, `tight_slot`, `slots_attain_sq`. Public: `gaussian_mechanism_gdp_iff`, for the GDP corollary. `sorted_isGreatest` shows the same alternating example for fixed-size blocks.

I would do Rank 1 only, inside the existing file. The full theorem is only a remark for practice.

## 8. Not read or not checked

- The pages of arXiv 2610.42139v1 and 2512.03238v2 were read only in part. No PDF, OpenReview, eprint or Google Scholar.
- The theorem for unequal floors (limit `2⌊W/ℓ⌋`) is numerical.
- Padded cost and dropped batches: tiny cases only, no exact formula.
- No Lean code was written or compiled. Line counts are estimates.
- The other sections of the scout's note were not reviewed.
