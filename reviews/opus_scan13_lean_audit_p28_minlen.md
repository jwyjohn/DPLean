# Independent audit of a Lean file, round 13, part p28_minlen (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The work belongs to round 15; the title and the file name keep the numbering of round 13. The files in `scratch/` (including the reviewer's own check files), the brief, the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict | Problems |
|---|---|---|
| `DPLean/DataPipeline/EqualFloorBatches.lean` | **PASS WITH TEXT FIXES** | No statement problem. Three moderate and three minor text problems (T1 to T6). |

| Problem | Severity | Place |
|---|---|---|
| T1. "Equal floors" is not defined. "Nearly equal row lengths" is wrong for `m = 1`: there `L/ℓ` can be almost 2 (`W,ℓ,L = 5,3,5`). For `m = 1` the library bound already has the same value; the text does not say so. The "practical advice" is not stated. | minor | Scope |
| T2. "Close to the bound" has no number. The gap reaches 10.3% in noise for `L ≥ 2ℓ` (`(8,2,4)`, `T = 2`: 37 against 45). | moderate | Scope |
| T3. The printed strict example has `ℓ = L`. It is only a change of units of the known unit-length theorem, and the text does not say this. | moderate | Statements |
| T4. Three papers have no arXiv number. The microaggregation paper treats replacement and a sum of centroid changes, which is a different quantity. | moderate | Prior work |
| T5. Here the noise has standard deviation `σ`; in the library's `slot_gdp_iff` it is `σ C`. A reader can confuse them. | minor | Statements |
| T6. "The general bound is strict" can be read as "the bound is attained strictly". | minor | `equalFloor_strict` |

Depth: a small completion of an existing file. The effect is KNOWN. The exact statement is NOT FOUND. It FOLLOWS EASILY.

## 1. Compile and axioms

The file compiles alone with no output. No `sorry`, `axiom`, `admit`, `native_decide`.
`equalFloor_cut`: `propext`, `Quot.sound`. `equalFloor_isGreatest`, `equalFloor_gdp_iff`, `equalFloor_strict`: `propext`, `Classical.choice`, `Quot.sound`.
There is no compiled object file of the module, so the test file contains a copy of the source text.
SHA-256 of the audited file: `2c3c75cd…2791efc`.

## 2. Question 1: `equalFloor_cut`

*Statement.* If `mL ≤ W < (m+1)ℓ`, then for every list the batch is the list of the first `min(m, length)` rows, and the rest is what follows.

*Reason.* Any `m` rows cost at most `mL ≤ W`. Any `m+1` rows cost at least `(m+1)ℓ > W`. This covers short lists and the empty list.

- `ℓ = 0`: the condition is `W < 0`, which is impossible. So the hypotheses give `ℓ ≥ 1` (checked in Lean). `TokenRow 0 L E` would allow rows of length zero, but the theorem never speaks about it.
- `m = 0`: the condition is `W < ℓ`. No row fits. The batch is empty and the rest is the whole list (checked in Lean). True, not vacuous.
- `ℓ > L`: `TokenRow ℓ L E` is empty, so only the empty list exists (checked in Lean). The theorem is true but trivial. The hypotheses can hold there.
- `ℓ ≤ L` with `m ≥ 1` is the useful case. It is not vacuous.

## 3. Question 2: `equalFloor_isGreatest`

*Statement.* Let `E ≠ 0` be a real normed space, `C ≥ 0`, `1 ≤ m`, `ℓ ≤ L`, `mL ≤ W < (m+1)ℓ`, and `T` any natural number. Take all pairs of finite lists where one list is the other with one row inserted. The largest Euclidean distance of the two vectors of `T` clipped batch sums is `C√(4T) = 2C√T`, and a pair attains it.

- `T = 0`: the set of distances is exactly `{0}` and is nonempty (checked in Lean for lengths 3 and 4). The value `C√0 = 0` is right.
- `1 ≤ ℓ` is not needed as a hypothesis. `W < (m+1)ℓ` implies it.
- `1 ≤ m` is needed for `T ≥ 1`, `C > 0`. For `m = 0` all sums are zero and the value is 0.
- `ℓ ≤ L` is needed. Without it there is no adjacent pair and the set is empty.
- *First inclusion.* Give each row length one and use budget `m`. The map acts row by row and keeps the vector. It sends `p ++ z :: q` and `p ++ q` to lists of the same form, so adjacency is kept. Both loaders take `take m` and leave `drop m`, so all slot sums agree.
- *Second inclusion.* Give each unit row length `ℓ`. This is allowed because `ℓ ≤ L`. The same argument holds with budget `W`.
- Both are one private lemma with the two parameter sets exchanged. The conditions for the unit loader are `m·1 ≤ m < (m+1)·1`. In `slot_isGreatest` with `L = 1` each displacement is `min(m,1) = 1`, so the sum is `T·2² = 4T`.

## 4. Question 3: `equalFloor_gdp_iff`

*Statement.* As above, with `E` finite dimensional with an inner product and Borel sets, `C > 0`, `σ > 0`, and `T > 0` or `μ ≥ 0`. The noisy vector is μ-GDP iff `2C√T/σ ≤ μ`.

- `equalFloorRelease` is `ShiftNoise.mech` of `isoGaussian (E^T) σ`. This is the law of `slotSums + σZ` with `Z` standard Gaussian on the Euclidean product. Each slot has independent noise `N(0, σ² I)`. It is the same object as in the library theorem `gaussian_mechanism_gdp_iff`.
- The side condition is needed. For `T = 0` the output space is one point, so the release satisfies the event inequalities for every real `μ`. For `μ = −1` the right side is `0 ≤ −1`, which is false. I proved this counterexample in Lean.
- `Curve.gdp μ` for `μ < 0` is defined (`Φ(Φ⁻¹(p) + μ)`, capped). It is not the power bound of a test; the library says that this reading needs `μ ≥ 0`. For `T > 0` both sides are false when `μ < 0`, so the equivalence is right.

## 5. Question 4: `equalFloor_strict`

*Own computation.* `dispMin 4 2 2 i = min(2, 1 + ⌊i/2⌋)` is `1, 1, 2` for `i = 0, 1, 2`. The sum is `2² + 3² = 13`. This is the expression in `slot_min_sens`, so "`C √13`" is exact.

*Is it more than a change of units?* No. With `ℓ = L = 2`, division by two gives unit rows and budget 2. Then `slot_isGreatest` gives `4 + 4 = 8` (checked in Lean: the sum with `disp 2 1` is 8).

*Examples with other parameters.*

| `(W,ℓ,L,T)` | exact squared value (search) | `slot_min_sens` | note |
|---|---|---|---|
| `(8,3,4,2)` | 8 | 25 | `ℓ < L`, real example |
| `(8,3,4,1)` | 4 | 9 | `ℓ < L` |
| `(15,4,5,1)` | 4 | 9 | `ℓ < L`, `m = 3` |
| `(9,4,4,2)` | 8 | 13 | `ℓ = L` |

I recommend `(8,3,4,2)`. The value 8 is an instance of the theorem and 25 is arithmetic; both were checked in Lean.

## 6. Question 5: own search

Dimension one, `C = 1`, all lists up to the given length, all insertions. Vectors `−1, 0, 1`, or `−1, 1` for rows marked `±`. A convexity argument shows that signs suffice.

| `(W,ℓ,L,T)` | conditions hold | list length up to | maximum | `4T` | `slot_min_sens` |
|---|---|---|---|---|---|
| (4,2,2,2) | yes | 4 | 8 | 8 | 13 |
| (8,3,4,1) | yes | 4 | 4 | 4 | 9 |
| (8,3,4,2) ± | yes | 7 | 8 | 8 | 25 |
| (3,2,3,3) | yes | 4 | 12 | 12 | 12 |
| (9,4,4,2) | yes | 4 | 8 | 8 | 13 |
| (15,4,5,1) | yes | 4 | 4 | 4 | 9 |
| (5,3,5,3) | yes | 3 | 12 | 12 | 12 |
| (2,1,1,2) | yes | 5 | 8 | 8 | 8 |
| (7,4,6,2) | yes | 3 | 8 | 8 | 8 |
| (4,2,2,0) | yes | 2 | 0 | 0 | 0 |
| (6,2,3,1) | no | 4 | 9 | 4 | 9 |
| (6,2,3,2) ± | no | 7 | 26 | 8 | 34 |
| (9,3,4,2) ± | no | 7 | 26 | 8 | 34 |
| (5,2,3,2) ± | no | 6 | 25 | 8 | 25 |
| (7,3,4,2) ± | no | 6 | 25 | 8 | 25 |
| (8,2,4,2) ± | no | 7 | 37 | 8 | 45 |
| (1,2,2,2) | no (`W < ℓ`, `m = 0`) | 3 | 0 | 8 | 0 |
| (2,2,3,2) | no (`W < L`) | 3 | 8 | 8 | 8 |
| (3,3,4,2) | no (`W < L`) | 3 | 8 | 8 | 8 |

In all cases where the conditions hold, the program also confirmed that each batch is `take m`.

*Are the hypotheses sharp?*
- **For `1 ≤ ℓ ≤ L ≤ W`: yes.** Let `m = ⌊W/L⌋ ≥ 1` and `(m+1)ℓ ≤ W`. Then `W < (m+1)L`. Choose `m+1` rows with total length `W`, the shortest (`< L`) last. Insert a row of length `L` at the front. At least two old rows leave the batch, so slot one can change by `3C`. This proves by hand that the value is above `2C√T` for `T = 1` and `T = 2` (`9 > 8`).
  For larger `T` it is numerical. I wrote the referee's recursion again from its formulas. On 189,100 settings (`W ≤ 60`, `T ∈ {1,2,3,5,8}`) the value is `4T` exactly when the floors are equal. The recursion agrees with my exhaustive search in all six settings marked `±`.
- **For `W < L`: no.** If `ℓ ≤ W < 2ℓ` and `W < L`, the condition `mL ≤ W` fails for `m = 1`, but the value is still `4T`. Each batch has at most one row, so each slot changes by at most `2C`; rows of length `ℓ` attain it. This is outside the text's claims and is not a problem of the file.

*Closeness for `L ≥ 2ℓ`.* Largest excess of the bound over the recursion, in noise, for `W ≤ 120`:

| `T` | 1 | 2 | 4 | 8 | 16 | 100 |
|---|---|---|---|---|---|---|
| largest excess | 0 | 10.3% | 8.2% | 2.5% | 1.1% | 0.15% |

For `W ≤ 80` and all `T ≤ 20` the largest excess is also 10.3%, at `T = 2`.

## 7. Question 6: docstring and prior work

- Table of modelling choices: agrees with the definitions.
- Statements: each sentence is a theorem. T3 and T5 add missing information.
- Proof paragraph: correct. At `T = 0` the proof uses the upper bound of the Gaussian mechanism only.
- Scope: "It is not in Lean" is right. See T1 and T2.
- Status words agree with the referee's report. The brief asks for "a small completion"; the text has it.

Papers (HTML pages only):

| Paper | What it treats | Agrees with the text |
|---|---|---|
| arXiv 2508.15089v1, Section 3.1 (proof of Theorem 3.1) | A full truncated Poisson batch: the extra record pushes out another one, and the sensitivity doubles | yes |
| arXiv 2610.42139v1, Sections 1 and 1.3 | Fixed or truncated batch: the sum can change by two gradients. No token budget seen | yes |
| arXiv 1512.02897 (v2 is current), Lemma 1 in Section 3.1 | One value is REPLACED. Boundary values pass through consecutive groups. The SUM of centroid changes is at most `Δ/k` | yes, but a different neighbour relation and quantity (T4) |

Three searches of my own (token budget batching, insertion in a fixed order, sequence packing) gave no source with this statement.
arXiv 2512.03238v2, Section 7.3, was again served only up to the first lines of its packing paragraph.

*Comparison with the brief.* All three targets are present. The Gaussian corollary uses noise `σ`, as the brief says. The proof uses a transfer to unit rows instead of the referee's induction; this is shorter and correct.

*Outside this file (for the owner).* The docstring of `SuccessiveTokenBatches.lean` calls the example `(4,2,2,2)` "numerical", and that of `slot_min_sens` says that failure of attainment is "not in Lean". `equalFloor_strict` now proves this case. The two sentences can point to this file.

## 8. Text fixes

Each old text occurs exactly once. A copy with all six replacements compiles with no output.

### T1 (minor): Scope, first paragraph (lines 43 to 46)

Old text:
```text
This is a small completion of `SuccessiveTokenBatches.lean`. Equal floors
give a narrow case of nearly equal row lengths. The practical advice is
unchanged. A single insertion can still affect every released slot.
```
New text:
```text
This is a small completion of `SuccessiveTokenBatches.lean`. The conditions
say that `W / L` and `W / ℓ` have the same floor `m ≥ 1` (equal floors). They force
`L / ℓ < (m + 1) / m`. So the case is narrow for large `m`, and for `m = 1`
the lengths can differ by a factor of almost two. For `m = 1` the bound of
`slot_min_sens` already has the same value `C √(4 T)`. For
`1 ≤ ℓ ≤ L ≤ W` and `T ≥ 1` with different floors the exact value was larger
than `C √(4 T)` in all numerical tests (`W ≤ 60`, `T ≤ 8`).
The practical advice is unchanged: assign each record to a slot
independently of the other records.
A single insertion can still affect every released slot.
```

### T2 (moderate): Scope, last sentence (lines 50 to 51)

Old text:
```text
It is not in Lean. For `L ≥ 2ℓ` the result is close to the bound from
`slot_min_sens` in numerical tests.
```
New text:
```text
It is not in Lean. For `L ≥ 2ℓ`, `W ≤ 80` and `T ≤ 20` the bound from
`slot_min_sens` was at most 10.3% above the value of this recursion
(numerical). The largest gap occurs at `T = 2`, for example at
`W = 8, ℓ = 2, L = 4`, with squared coefficients 37 and 45.
```

### T3 (moderate): Statements, strict example (lines 30 to 32)

Old text:
```text
and `T = 2`, `equalFloor_strict` gives the attained value `C √8` and proves
it is strictly below the `slot_min_sens` bound `C √13`.
```
New text:
```text
and `T = 2`, `equalFloor_strict` gives the attained value `C √8` and proves
it is strictly below the `slot_min_sens` bound `C √13`. Here all rows have the
same length, so a change of units and `slot_isGreatest` also give `C √8`.
An example with different lengths is `W = 8, ℓ = 3, L = 4, T = 2`. There
`equalFloor_isGreatest` gives `C √8`, and the `slot_min_sens` bound is `C √25`
(the number 25 is arithmetic, not a theorem of this file).
```

### T4 (moderate): Prior work (lines 55 to 60)

Old text:
```text
The displacement effect is KNOWN. *Tighter Privacy Analysis for Truncated
Poisson Sampling* and *Counting on Dummies* explain how truncation can
replace one gradient with another. *Utility-Preserving Differentially
Private Data Releases Via Individual Ranking Microaggregation* tracks
boundary shifts across sorted groups. The library's `sorted_isGreatest`
includes a final remainder. The exact equal floors statement was NOT FOUND
```
New text:
```text
The displacement effect is KNOWN. *Tighter Privacy Analysis for Truncated
Poisson Sampling* (arXiv 2508.15089v1, Section 3.1) and *Counting on Dummies*
(arXiv 2610.42139v1, Section 1) explain how truncation of one batch can
replace one gradient with another. *Utility-Preserving Differentially
Private Data Releases Via Individual Ranking Microaggregation*
(arXiv 1512.02897, Lemma 1) replaces one value in a sorted list and follows
the shift of one boundary value through consecutive groups. It bounds the sum
of the changes of the group means, not a vector of clipped sums. The library's
`sorted_isGreatest` gives `C √(4 n + 1)` for `n` full blocks of a fixed number
of rows and a final remainder. The exact equal floors statement was NOT FOUND
```

### T5 (minor): Statements, Gaussian paragraph (lines 27 to 28)

Old text:
```text
with `T > 0` or `μ ≥ 0`, `equalFloor_gdp_iff` gives μ-GDP if and only if
`C √(4 T) / σ ≤ μ`.
```
New text:
```text
with `T > 0` or `μ ≥ 0`, `equalFloor_gdp_iff` gives μ-GDP if and only if
`C √(4 T) / σ ≤ μ`. Here `σ` is the standard deviation itself. In
`SuccessiveBatches.slot_gdp_iff` the standard deviation is `σ C`.
```

### T6 (minor): docstring of `equalFloor_strict` (line 174)

Old text:
```text
/-- For two slots of two rows each and positive radius, the general bound is strict. -/
```
New text:
```text
/-- For two slots of two rows each and positive radius, the exact sensitivity is
strictly below the bound of `slot_min_sens`. All rows have length two here. -/
```

## 9. Not checked

- The recursion for unequal floors was tested, not proved. The strict excess over `4T` for unequal floors and `T ≥ 3` is numerical.
- The last part of arXiv 2610.42139v1, the last part of arXiv 1512.02897, and the rest of Section 7.3 of arXiv 2512.03238v2 were not read. No PDF.
- The Gaussian threshold was checked through the library theorem and its definitions, not by simulation.
- The referee's and the scout's own scripts were not run again.
