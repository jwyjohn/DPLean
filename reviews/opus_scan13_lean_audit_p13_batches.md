# Independent audit of a Lean file, round 13, part p13_batches (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The work belongs to round 14; the title and the file name keep the numbering of round 13. The files in `scratch/` (including the reviewer's own check files), the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict | Problems |
| --- | --- | --- |
| `DPLean/DataPipeline/SuccessiveTokenBatches.lean` | **PASS WITH TEXT FIXES** | 1 moderate (T1), 4 minor (T2 to T5). No problem in a definition or a theorem. |

The file compiles alone with exit code 0 and no output. No `sorry`, `axiom`, `native_decide`, `admit`. The nine public theorems use only `propext`, `Classical.choice`, `Quot.sound`.

## Text problems

**T1 (moderate), section "Scope". The practical conclusion is weaker than the brief asks.** The text says "a poor choice". It does not say that the number is not a calibration target.
- Old:
```
The dependence of later cuts on earlier records makes this custom loader
a poor choice for add/remove privacy. Assigning each record to a slot
independently of the other records avoids that propagation.
```
- New:
```
The dependence of later cuts on earlier records makes this custom loader
a poor choice for add/remove privacy. The practical conclusion is to avoid
this loader, not to calibrate noise to this number. Assigning each record to
a slot independently of the other records avoids that propagation.
```

**T2 (minor), section "Statements". The hypothesis `C ≥ 0` is not repeated for the two exact statements.**
- Old: ``In a nontrivial space with `1 ≤ L ≤ W`, `slot_isGreatest` proves that this``
- New: ``In a nontrivial space with `C ≥ 0` and `1 ≤ L ≤ W`, `slot_isGreatest` proves that this``
- Old: ``is the exact sensitivity for every `T`. For `L = W ≥ 1` and `T ≥ 1`,``
- New: ``is the exact sensitivity for every `T`. In the same spaces, for `C ≥ 0`, `L = W ≥ 1` and `T ≥ 1`,``

**T3 (minor), table row "Records". `slot_min_sens` uses lengths in `[ℓ,L]`.**
- Old: ``Each row has an integer length in `[1,L]` and a fixed vector clipped at radius `C`.``
- New: ``Each row has an integer length in `[1,L]` (in `[ℓ,L]` for `slot_min_sens`) and a fixed vector clipped at radius `C`.``

**T4 (minor), section "Proof". The index `i` is a count of cuts in one sentence and a slot index in the other.**
- Old:
```
insertion of length `L`. Each original batch fills the budget. Its last
`d (i+1)` rows cost `d (i+2)` tokens. Opposite vectors in consecutive
```
- New:
```
insertion of length `L`. Each original batch fills the budget. In slot `i`,
counting from zero, its last `d (i+1)` rows cost `d (i+2)` tokens. Opposite vectors in consecutive
```

**T5 (minor), section "Scope". `TokenBudgetLoader` does not ask a question. It says that its bound does not apply to later batches.**
- Old:
```
This is a small exact answer to the successive batch question in
`TokenBudgetLoader`. For fixed `1 < L ≤ W` and `C > 0`, the ratio to
```
- New:
```
This is a small exact answer for successive batches, a case that the bounds
in `TokenBudgetLoader` do not cover. For fixed `1 < L ≤ W` and `C > 0`, the ratio to
```

## Replacement text for `TokenBudgetLoader.lean` (section "Limits and prior work")

The sentence does not use the word "open". It says that the bound does not apply.
- Old:
```
the later batches: they can lose and gain records at both ends, and the number
of batches can change. The cost of a batch is the sum of the lengths. A cost
```
- New:
```
the later batches: they can lose and gain records at both ends, and the number
of batches can change. `DPLean.DataPipeline.SuccessiveTokenBatches` bounds the
change of the vector of the first `T` batch sums, for a fixed public `T`. The
bound is exact for lengths in `[1, L]` with `1 ≤ L ≤ W` in a nontrivial space.
The cost of a batch is the sum of the lengths. A cost
```

## Meaning of the definitions

- `slotSums C W T xs`: coordinate `i < T` is the sum of the clipped vectors of greedy batch `i`. A batch is the longest prefix of the unread list with total length at most `W`. An exhausted list gives zero sums. Rows after slot `T` are not used. The norm is the Euclidean product norm.
- `TokenAdj 1 L`: one row is inserted at any position, or one is removed. Its length is in `[1, L]`. Both directions are there. The order of the other rows is kept.
- `disp W L i = min W (1 + i (L - 1))`. The natural subtraction is harmless for `1 ≤ L`. For `L = 0` the value is `min W 1`, but there is no row of length in `[1, 0]`, so there are no adjacent lists and `slot_sens` is vacuous.
- `L > W` in `slot_sens`: not vacuous. A row longer than `W` stops the loader, and all later slots are empty. The bound is true. In all 60 cases that I tested with `L > W` it was also attained. The file does not claim this.

## Theorems

| Theorem | Plain statement | Vacuous? |
| --- | --- | --- |
| `slot_sens` | Real normed space, `C ≥ 0`, all natural `W, L, T`: adjacent lists have distance at most `C √A`, `A = Σ_{i<T} (d_i + d_{i+1})²` | Only for `L = 0`. For `T = 0` both sides are 0 |
| `slot_isGreatest` | Nontrivial space, `C ≥ 0`, `1 ≤ L ≤ W`, all `T`: `C √A` is a maximum | No. Example with `W = 6, L = 3, T = 6` in `ℝ` |
| `full_slot_isGreatest` | `L = W ≥ 1`, `T ≥ 1`: `C √((1+W)² + 4(T-1)W²)` | No. Example with `W = T = 2`: 5 |
| `slot_sum_633` | `A = 633` for `(6, 3, 6)` | No |
| `slot_gdp_iff` | Finite dimensional nontrivial inner product space, `C, σ > 0`, `1 ≤ L ≤ W`, and `T > 0` or `μ ≥ 0`: `μ`-GDP iff `√A / σ ≤ μ` | No. The last hypothesis is needed: a Lean example refutes the equivalence at `T = 0`, `μ = -1` |
| `empty_slots_gdp` | `T = 0`: the event inequalities hold for every real `μ` | Trivial by design |
| `slot_min_sens` | Lengths in `[ℓ, L]`, `ℓ > 0`: upper bound with `min ⌊W/ℓ⌋ (1 + ⌊i(L-1)/ℓ⌋)` | Only if `ℓ > L`. The docstring says that attainment can fail |
| `batchCount_insert` | `L ≤ W`: an insertion adds 0, 1 or 2 batches | Only for `L = 0` |
| `batchCount_two_iff` | Nonempty type, `1 ≤ L ≤ W`: 2 is possible iff `2(W-L+1) ≤ W` | No. Examples: true for `(W, L) = (6, 4)`, false for `(6, 3)` |

## Own programs (in the scratch folder)

1. `brute.cpp`: all lists up to a total length near `T W`, every insertion, 388 completed rows in the sum rule and two in the padded rule; 75,574,886 pairs in all. It takes the largest squared norm of the counts of moved rows. For the smaller cases it also tries all signs of the moved rows.
   - `1 ≤ L ≤ W ≤ 6`, `T ≤ 6`, `W T ≤ 14`: 85 parameter sets, 85 equal to the formula.
   - `L > W` or `W = 0`: 60 sets, 60 equal.
   - Minimum length 2 or 3: 243 sets, 207 equal, 36 strictly below the bound, none above. `(W, ℓ, L, T) = (4, 2, 2, 2)`: maximum 8, bound 13. `(6, 2, 3, 2)`: 26 against 34.
   - Number of batches: the change was always 0, 1 or 2. In every set with `T ≥ 1`, 2 occurred exactly when `2(W-L+1) ≤ W`. The four sets that differ have `T = 0`, where my lists are too short to hold the witness.
   - Padded cost: `(6, 3, 1)` gives 6 changes against 4; `(4, 2, 2)` gives 52 against 34 (squares). So "unsafe" is correct.
2. `witness.py`: the attaining list for `W ≤ 25`, all `L ≤ W`, five values of `T`: 1625 cases, 0 different from the formula. Slot changes for `(6, 3, 6)`: 4, 8, 11, 12, 12, 12; sum of squares 633. Ratio to `2 W √T C` for `(6, 3)`: 0.916 at `T = 10`, 0.992 at `T = 100`, 0.99992 at `T = 10^4`.
3. `t.lean`: the Lean examples named above and the axiom check. No error.

## The docstring

The other sentences agree with the theorems or are under "not in Lean". The limits of the brief are there: padded cost, secret shuffling, division by actual counts, a visible batch count, large `T`, no named program, no published guarantee. Only the calibration sentence is missing (T1). The proof sketch agrees with the Lean proof.

## The brief

All targets are proved, the optional ones also. The file proves more than the brief: `slot_sens` has no condition on `L` and `W`, and the count theorems hold for any type of vectors. Rules that need a promise about the number of batches are left out, as asked.

## Prior art

- arXiv 2508.15089v1, Section 3.1 (read): truncation makes the change a difference of two gradients. Agrees.
- arXiv 2610.42139v1, introduction (read in part): a full batch can shift by two gradients. Agrees. No token budgets.
- arXiv 2405.13343v1, Section 3.1 (read in part): greedy prefix, unbounded average sensitivity. No sequence of bins. Agrees.
- arXiv 2403.17673v2, Section 2.2 (read): zero-out adjacency, because the fixed batches need `n = b T`. Agrees.
- arXiv 2512.03238v2, Section 7.3: the headings "Packing" and "Components that create inter-example dependencies" exist. The page tool cut the text, so I checked the headings only.
- *On the monotonicity of certain bin packing algorithms* (technical report, 1984): a search extract says that next fit is monotonic. This supports the sentence in the docstring. I did not read the report, because it is a PDF. A related article is *Anomalous behavior in bin packing algorithms* (Discrete Applied Mathematics 21, 1988).
- Searches for next-fit displacement, token budgets with differential privacy, and Lean, Zenodo or GitHub versions gave no earlier formula.

Status: displacement KNOWN; monotone bin count KNOWN; the bound of two extra batches FOLLOWS EASILY; exact formula NOT FOUND. Depth: a small exact answer. The docstring says the same.

## Not checked

The 1984 report and the 1988 article in full; the text of Section 7.3 of arXiv 2512.03238v2; the unread ends of 2610.42139v1 and 2405.13343v1; the proof of `gaussian_mechanism_gdp_iff` in the core library; adaptive vectors. I read Sections 1 to 8 of the referee report in part directly and in part as quoted in the brief.
