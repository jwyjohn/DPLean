# Independent audit of the Lean files, round 12, part a1 (Claude Opus 5.6, 25 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper or reads the code of a public program, the comparison is the reviewer's reading; a person should compare it with the source before any outside use. This repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

## 1. Verdict

| File | Verdict | Serious | Moderate | Minor |
|---|---|---|---|---|
| `DPLean/Noise/LowPrecisionSum.lean` | **PASS WITH TEXT FIXES** | 0 | 1 | 4 |

No statement problem was found. All text problems are in the file docstring.

| No. | Lines | Severity | Problem |
|---|---|---|---|
| T1 | 99-100 | moderate | The text says that the example does not occur for one-by-one addition in bf16. This is true, but the reader can conclude that one-by-one addition is safe. It is not: 193 legal records give a jump of 33 C, and the one-cast bound is 2.2926 C there. The factor of the file must not be used for such a sum. |
| T2 | 47 | minor | The bullet does not name the neighbour relation. The theorem uses the removal of one record only. |
| T3 | 111 | minor | The documentation page also gives low cost as a reason, not only stability. |
| T4 | 99-100 | minor | "The sum stops at 256" is not a theorem of the file. Only the one step 257 -> 256 is in Lean. (The text for T1 repairs this.) |
| T5 | 107-108 | minor | The earlier source also treats one rounding of an exact sum (its Section 1.6 and 5.4), in the scalar case. The file does not say this. |

### Replacement texts

**T1 and T4**, in place of the bullet in lines 99-100:

> * The bounds are for one cast of the exact sum. They do not hold if the numbers are added one by one in bf16. *Numerical, not in Lean:* with
>   the rule "ties to even", take 129 or 128 records equal to 1 and then 64 records equal to `-5 / 16`. The two bf16 sums are 129 and 96. The
>   distance is 33, but the bound for one cast with `n = 193` is 2.293. So do not use the corrected noise multiplier for such a sum. The example
>   of 4113 records does not occur there: with gradients equal to 1 the sum stops at 256 (`isRnd_eight_257` is the step from 257 to 256).
>   The file does not model accumulation over micro-batches.

**T2**, line 47, in place of "a cap `n ≥ 4113`, one step)": "a cap `n ≥ 4113`, one step, removal of one record)".

**T3**, line 111: "The reasons that it gives are stability and the low cost. It does not name the sensitivity."

**T5**, lines 107-108, in place of "for scalars. That paper also names DP-SGD.": "for scalars; it treats one rounding of the sum and also repeated rounding. That paper also names DP-SGD."

## 2. Compilation

- I compiled a copy of the file with `#print axioms` for the public theorems. No error and no warning came from the text of the file. Each of the 37 results uses only `propext`, `Classical.choice`, `Quot.sound`. My list had seven wrong names for definitions (an error of my script, not of the file).
- No `sorry`, `axiom`, `native_decide` or `admit`.
- A Lean `example` in my folder uses `exists_rounding 8` and `castThenNoise_not_gdp` with `n = 4113`: a rounding function exists for which the cast mechanism is not `31/σ`-GDP and the mechanism on the exact sum is `1/σ`-GDP. It compiles. So the hypotheses are satisfiable.

## 3. Definitions

- `IsRnd`: compared with a direct search over all `m 2^f`, `|m| < 2^p`, for p = 1 to 5, 2000 numbers of both signs and zero, 232 ties. The two sets of values were always equal, and both sides of a tie are allowed.
- At 0 the only value is 0. For negative numbers the relation is symmetric: -4113 gives -4128; -4112 gives -4128 and -4096.
- `ClippedData`: a multiset of at most `n` vectors with norm at most `C`. `RemoveOne D D'`: `D` is `D'` and one more record. So `n` limits the larger data set (the number after the addition), and the smaller one has at most `n - 1`. This agrees with the bounds.
- `castThenNoise` is the law of the rounded sum plus `N(0, σ² I)`. The upper bounds use both directions (removal or addition).

## 4. Bounds

Exact rationals. Search: numbers at and near ties, each tie choice, then random changes of `g`.

| Test | Violations |
|---|---|
| relative error, p = 1, 2, 3, 4, 5, 8, 11 | 0 |
| `rnd_sub_sq_le`, same p | 0 |
| `rnd_sub_sq_le_min`, p = 3, 4, 5, 8, 11 | 0 |
| the same with p = 1 and 2 (not claimed) | 85 and 48, so the condition on p is needed |
| linear, root and root-min bound in dimension 1, 2, 5; p = 1, 2, 3, 5, 8 | 0 |
| linear bound with `n - 1` in the place of `n` (not claimed) | many, so the role of `n` is right |

- The linear bound is reached in dimension 1 (ratio 1). The largest squared ratio for the root bound in dimensions 1, 2, 5 was 0.994.
- The paper argument of line 101-103: I derived it again. Take coordinates of `S` at the first midpoint `(2^(p-1) + 1/2) u`; `1/u²` of them get `g = u` and jump by two steps, the others jump by one step. The squared jump tends to `3 + k² (n-1)²`, and `1/u²` coordinates are available if `k (n-1) ≥ 1`. For p = 8 this gives 32.0468 (n = 4113) and 2.6458 (n = 258).
- The proof sketch: I checked each named inequality by hand, with its conditions. No missing condition.

## 5. Numbers

- 4113 records: sum 4112.5, value 4128. 4112 records: 4111.50012, value 4096. 258: 257.5, value 258. 257: 256.50194, value 256. 4112 and 257 are ties. All agree.
- All 15 values of the numerical table agree. The root factor is the smaller one from n = 130 (p = 8) and n = 1026 (p = 11), and for all larger n up to 20000.
- The data set of `castThenNoise_not_gdp` is legal: each record is `1 - 1/8226`, which is at most 1, and there are 4113 (at most `n`) records.

## 6. One-by-one addition (T1)

8 bits, ties to even, C = 1. Data: 129 or 128 ones, then m records `-5/16`. At 129 each step is rounded back to 129. From 128 the sum goes down, because the grid below 128 is finer.

| m | n | two sums | jump | one-cast bound |
|---|---|---|---|---|
| 64 | 193 | 129, 96 | 33 | 2.2926 |
| 128 | 257 | 129, 64 | 65 | 2.6458 |
| 400 | 529 | 129, -9.0625 | 138.0625 | 4.4663 |

This does not contradict a theorem, because the theorems are for one cast. The order of the records is fixed here.

## 7. Sources

- arXiv 2207.10635v2 (10 November 2022): sums of scalars; DP-SGD is named. I read it through an HTML copy and a page reader, and only the first part of the page. The section numbers in T5 come from that reading.
- JAX Privacy, page "Mixed Precision Training": at least float32 for the accumulation of clipped gradients and for the noise. Reasons: stability and low cost. Sensitivity and privacy are not named.
- Line 9 ("Some training programs keep the sum in ..."): agrees with the public Opacus source, where the sum has the type of the parameter. The file names no program there and says that no program has an error. This is good.
- One web search found no earlier source for the square-root form. The line "NOT FOUND ... not complete" is right.

## 8. Not checked

- I did not run a library or a GPU kernel. I did not check fp32 accumulation, Poisson sampling or composition.
- I did not read the second part of arXiv 2207.10635.
- The searches are random and not a proof; the proof is in Lean.
