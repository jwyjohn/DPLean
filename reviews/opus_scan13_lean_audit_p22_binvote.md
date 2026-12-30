# Independent audit of a Lean file, round 13, part p22_binvote (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The work belongs to round 15; the title and the file name keep the numbering of round 13. The files in `scratch/` (including the reviewer's own check files), the brief, the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

## 1. Verdict

| File | Verdict | Problems |
|---|---|---|
| `DPLean/Selection/BinaryTeacherVote.lean` (601 lines) | **PASS WITH TEXT FIXES** | no serious, no moderate, five minor text problems |

No theorem is false in meaning, vacuous or weaker than its name. All numbers in the module docstring are correct. The required wording about the source is present.

| # | Lines | Severity | Problem |
|---|---|---|---|
| T1 | 78 to 81 | minor | "the saving appears only over several queries" is too strong for integer counts. The file's own `label_profile_nat_iff` gives a strict saving for one query when the grid condition fails. |
| T2 | 87 to 92 | minor | The Gaussian profile and its threshold test are KNOWN (arXiv 1805.06530, Theorems 5 and 8). The docstring does not name this source. The *Noisy SIGNSGD* paper has no venue. |
| T3 | 37 to 39 | minor | The source names no adjacency relation for its votes. The reading "one changed vote" is ours. The text should say so. |
| T4 | 47 to 49 | minor | A tie of integer counts needs an even `k`. The theorem treats only the printed charge at the tied count. The text says neither. |
| T5 | 68 | minor | The text does not say that `α/σ²` is the source's own fallback charge. |

## 2. Compilation and axioms

- The single-file check exits with code 0 and prints nothing.
- The ten public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
- A search for `sorry`, `axiom`, `native_decide`, `admit`, "new", "novel" and "first" finds nothing.
- `Test.lean` in my scratch folder is a copy of the file plus examples. After I corrected two of my own examples it has no error.

## 3. Definitions

**`teacherEvent σ c n A`.** It is `Φ((n − c)/σ)` if `true ∈ A`, plus `1 − Φ((n − c)/σ)` if `false ∈ A`. The label `true` means `n + σZ > c`, with a strict inequality. The source also prints a strict inequality with `c = k/2`. The law is proved, not assumed: `teacherEvent_eq` equates the formula with the standard Gaussian measure of `{z | label(z) ∈ A}` for `σ > 0`, each real `c`, `n` and each set `A`. The boundary has probability zero, so strict or weak makes no difference. A simulation (`k = 5`, `σ = 1.3`, 200000 draws, four counts) agrees within 0.0013.

**`teacherBracket`, `teacherCharge`.** They agree term by term with equation (2) (Section 4 below). When `σ > 0`, `0 < q` and `q·e^{2/σ²} < 1`, the bases of the powers are positive. So there is no junk value in the two uses.

**`integerVoteGains k s σ ε`.** All ordered pairs `0 ≤ i, j ≤ k` with `|i − j| ≤ s`, all four events. The subtraction is in the reals. It is not a natural subtraction.

**`bitMoment α μ t`** (library). `Φ(t+μ)^α Φ(t)^{1−α} + (1−Φ(t+μ))^α (1−Φ(t))^{1−α}`. This is the moment of order `α` from the bit at `t+μ` to the bit at `t`.

## 4. The source (arXiv 2605.26802v1, HTML, read through a summarising page tool)

| Item | What the source prints | In the file |
|---|---|---|
| Release | Algorithm 1, line 15: `Y_j = 1[n_j + N(0,σ²) > k/2]`, one draw for each query | same |
| Equation (2) | `1/(α−1) · log[(1−q)((1−q)/(1−q e^{2/σ²}))^{α−1} + q e^{2(α−1)/σ²}]` | same |
| `q` | `½ erfc(gap/(2σ))`, `gap = |n − k/2|`. This equals `Φ(−gap/(σ√2))` | same |
| Condition | `q e^{2/σ²} < 1`; otherwise the charge is `α/σ²` | same condition; the fallback is mentioned but not attributed (T5) |
| Returned | generator and `ε̂`; the loop stops when `ε̂ ≥ ε_target` | outside the proofs, said so |
| Adjacency | "adjacent datasets", no relation is given for the votes; shards are disjoint | the reading is ours (T3) |
| `k`, `σ` | no value | said so |
| Reference for (2) | the 2018 paper on scalable teacher ensembles (arXiv 1802.08908) | cause explained correctly |

**Is the reading fair?** Yes. One noisy count, the strict threshold and `q` are explicit in the source. Shards are disjoint, so one patient reaches one teacher, and one changed vote is the smallest nontrivial change. The source gives a validity condition for (2), and the example meets it.

**Cause.** arXiv 1610.05755, Theorem 3, assumes a `(2γ,0)`-DP mechanism and `q < (e^{2γ}−1)/(e^{4γ}−1)`. Its conclusion has the form of (2). In the example the second condition also holds (0.0169 < 0.1192). So only the pure-DP hypothesis fails: the log-ratio of label zero is 3.752, and `2/σ² = 2`. arXiv 1802.08908, Theorem 6, is a different expression, with two Rényi orders. The docstring is right on all these points.

## 5. The main theorems

**`label_profile`, `label_gain_le`.** Let `σ > 0`, `s > 0`, `ε ≥ 0`, `c` real. Over all real `n, m` with `|n − m| ≤ s` and all four events, the greatest value of `P_n(A) − e^ε P_m(A)` is `Φ(μ/2 − ε/μ) − e^ε Φ(−μ/2 − ε/μ)`, `μ = s/σ`. It is a maximum, so the set is not empty. The hypotheses can hold. Example in Lean: `s = 2`, `σ = 3`, `c = 4`, `ε = 1`.

**`label_gain_eq`.** For `m = c − s/2 − εσ²/s` and `n = m + s`, label one attains this value. Example in Lean: `c = 4`, `s = σ = ε = 1`, `m = 2.5`.

**`label_profile_nat_iff`.** Let `k, s` be natural, `s > 0`, `σ > 0`, `ε ≥ 0`, `c = k/2`. The Gaussian profile is the maximum over integer counts iff `k/2 − s/2 − εσ²/s` is a natural number `m` with `m + s ≤ k`. My enumeration: `k = 1..12`, `s = 1..5`, `σ² ∈ {1/4, 1, 2, 9/4, 9}`, seven values of `ε`: 2100 cases, 269 on the grid, **0 mismatches** with 80 digits and a relative test. An earlier run with an absolute tolerance showed 12 false mismatches, because the profile itself was below the tolerance. The case `s > k` is included. Lean examples: `k = 8, s = 2, σ = 1, ε = 2` attains (`m = 2`); `k = 8, s = 1, σ = 1, ε = 0` does not (`m = 3.5`).

**`label_moment_le`.** Let `σ > 0`, `α > 1`, `|n − m| ≤ s`, `c` real. The moment of order `α` from the bit at `n` to the bit at `m` is at most `sup_t bitMoment α (s/σ) t`. **The supremum is not a junk zero.** Lines 278 to 281 prove `BddAbove` with the bound `exp(α(α−1)μ²/2)` from `bitMoment_le_gaussian`. For `s = 0` both sides are 1. For `s < 0` the hypothesis cannot hold, which is harmless. Test: 200000 random cases for the step to the endpoints and for the Gaussian bound, no violation.

**`label_pure_iff`.** Let `k ≥ 1`, `σ > 0`, `ε` real. The label is `(ε,0)`-DP over integer counts in `[0,k]` at distance at most one iff `ε ≥ log(Φ((1−k/2)/σ)/Φ(−(k/2)/σ))`. So this is the least pure parameter. Enumeration: `k = 1..12` (odd and even), six values of `σ`, both labels, all ordered pairs: 72 cases, 0 mismatches. The least parameter for `k = 8`, `σ = 1` is 3.752375.

**`eight_teacher_witness`.** For `q = Φ(−3/√2)` (count 7) and `q = Φ(−2√2)` (count 8): `0 < q`; `q e² < 1`; the printed bracket is below `p¹⁰ t⁻⁹ + (1−p)¹⁰ (1−t)⁻⁹` with `p = Φ(−3)`, `t = Φ(−4)`; the printed charge plus `log(10⁵)/9` is below 3; `p − e³ t > 10⁻⁵`. Label **zero** has the probabilities `p` (count 7) and `t` (count 8), by `eight_teacher_law`. The direction is from 7 to 8. This is the direction that a charge computed at count 7 must bound. A Lean example in my folder derives from the theorem that `teacherCharge 10 1 q₇` is below the Rényi divergence of order 10 written with `teacherEvent` at 7 and 8. So the theorem compares the printed charge with the actual divergence.

**`tie_bound_fails`.** Let `α > 2π`. For all sufficiently large `σ`: `½ e^{2/σ²} < 1`, and the printed charge at `q = ½` is below `log(bitMoment α σ⁻¹ (−σ⁻¹))/(α−1)`. This `bitMoment` is the moment from the bit `Φ(0) = ½` to the bit `Φ(−1/σ)`. So it is the actual moment from a tie to one vote below the tie. The statement gives no cutoff for `σ`, and the docstring says so.

## 6. Numbers (50 digits; the values of Φ were checked with a second method, an integral)

| Quantity | My value |
|---|---|
| `Φ(−3)`, `Φ(−4)` | 0.00134989803, 0.0000316712418 |
| `q` at 7 and 8 votes | 0.0169474268, 0.00233886749 |
| `q e²` at 7 and 8 votes | 0.125225, 0.017282 |
| printed bracket at 7 and 8 votes | 1112770.33, 153571.11 |
| printed charge, order 10 | **1.54692925**, **1.32687989** |
| actual moment from 7 to 8 | 6.26648·10¹¹ |
| actual divergence 7 to 8, and 8 to 7 | **3.01818346**, 0.00131562 |
| charge + `log(10⁵)/9` | 2.826143, 2.606094 |
| `δ` at `ε = 3` | **0.000713764134** |
| `ε` at `δ = 10⁻⁵` | 3.744940 |

At `σ = 1` and count 7 the printed charge is already too small at order 3.

**Tied vote**, both sides multiplied by `σ²`:

| `α` | `σ` | printed | actual |
|---|---|---|---|
| 6 | 40 | 2.00125 | 1.90732 |
| 6 | 10⁵ | 2.00000 | 1.90986 |
| 6.3 | 1000 | 2.00000 | 2.00535 |
| 7 | 5 | 2.08792 | 1.99757 |
| 7 | 10 | 2.02042 | 2.16096 |
| 7 | 1000 | 2.00000 | 2.22816 |

The limits are 2 and `α/π`. So the change is at `α = 2π`. For `α = 7` the failure holds at each integer `σ` from 7 to 199.

**Budgets** (`σ = 40`, 1000 queries, `δ = 10⁻⁵`, integer orders 2 to 511): 3.2310 (bit), 4.1063 (`α/(2σ²)`), 6.0032 (`α/σ²`), 6.8607 (bit, `s = 2`). All agree with the docstring.

## 7. The module docstring, sentence by sentence

| Lines | Content | Result |
|---|---|---|
| 9 to 17 | setting, law | agrees with `teacherEvent_eq` |
| 21 to 23 | moment bound, `s = 0` | agrees with `label_moment_le` |
| 25 to 30 | greatest gain, attaining pair, integer criterion | agrees; both directions are proved |
| 32 to 33 | least pure parameter | agrees with `label_pure_iff` |
| 37 to 39 | source and reading | correct; adjacency missing (T3) |
| 41 to 46 | the example | agrees; the required phrase is present |
| 47 to 49 | the tie | agrees; two limits missing (T4) |
| 53 to 59 | proof sketch | correct; the limits `α − 1` and `α(α−1)/(2π)` are right |
| 63 to 66 | cause | correct |
| 68 to 74 | what stays valid, scope | correct; attribution missing (T5) |
| 76 to 81 | known danger, practical rule | correct, except T1 |
| 83 to 85 | numbers | correct, marked "Numerical, not in Lean" |
| 87 to 92 | search, status, depth | correct; one source missing (T2) |

The text names no software product. It does not use "first" or "new" as a claim. It never says that the paper is wrong.

**T1 in numbers.** `k = 8`, `s = 1`, `σ = 1`, `ε = 1`: the Gaussian profile is about 0.127. The greatest gain over integer counts is about 0.097. So one query already has a saving for integer counts off the grid. Over real counts the sentence is right.

## 8. The brief

All four targets are done. The file proves more than the brief: the integer criterion is an "iff", and the Gaussian law of the label is proved. The brief's sentence "the saving appears only over several queries" is the origin of T1. The referee's corrected form of (2), with the pure parameter `L` in place of `2/σ²`, is not in the file. The brief did not ask for it.

## 9. Prior art and depth

| Statement | Status | Source |
|---|---|---|
| profile over real counts | KNOWN in substance | arXiv 1805.06530, Theorem 8 (formula); Theorem 5 gives the best event, which is a threshold for Gaussian noise |
| moment bound for one bit | PARTLY KNOWN, mostly in the library | Jin and Dai, ICML 2025 (I read only the abstract) |
| integer criterion, least pure parameter | FOLLOWS EASILY; not found as statements | related: arXiv 2402.06137v2, Theorem 8 |
| failure of (2), example and tie | NOT FOUND; FOLLOWS EASILY | the missing hypothesis is printed in arXiv 1610.05755, Theorem 3 |
| danger of releasing a data-dependent charge | KNOWN | arXiv 1610.05755, 1802.08908, 2406.13985 |

My searches found no erratum and no comment on 2605.26802.

**Depth:** a remark with a clean exact example. It is not a result that people in the field would cite for its mathematics. The integer criterion and the least pure parameter are small exact answers. Importance: low to medium.

## 10. Exact replacements

### T1

Old text:
```text
the threshold saves nothing against the full Gaussian profile. In this comparison
the saving appears only over several queries.
```
New text:
```text
the threshold saves nothing against the full Gaussian profile. For integer counts
one query has a strict saving at `ε` when the condition of `label_profile_nat_iff`
fails. Over real counts the saving at a fixed `ε` appears only over several queries.
```

### T2

Old text:
```text
The positive result is mostly in the library already. Related work includes
*Noisy SIGNSGD Is More Differentially Private Than You (Might) Think* for sign
compression and arXiv 2402.06137v2, Theorem 8, for bounded noisy selection.
```
New text:
```text
The positive result is mostly in the library already. The Gaussian profile and its
threshold test are KNOWN from arXiv 1805.06530, Theorems 5 and 8. Related work includes
*Noisy SIGNSGD Is More Differentially Private Than You (Might) Think* (ICML 2025) for
sign compression and arXiv 2402.06137v2, Theorem 8, for bounded noisy selection.
```

### T3

Old text:
```text
and Algorithm 1. For one changed vote we read one noisy count and the printed
`q = Φ(-|n-k/2|/(σ√2))`. The expression is used when `q exp(2/σ²) < 1`.
```
New text:
```text
and Algorithm 1. The source states no adjacency relation for the votes. We read one
changed vote, one noisy count and the printed `q = Φ(-|n-k/2|/(σ√2))`. The expression
is used when `q exp(2/σ²) < 1`.
```

### T4

Old text:
```text
charge is below the divergence from the fair bit to the bit of probability `Φ(-1/σ)`.
```
New text:
```text
charge is below the divergence from the fair bit to the bit of probability `Φ(-1/σ)`.
A tie of integer counts needs an even `k`. The printed charge at the lower count is
not treated.
```

### T5

Old text:
```text
The alternative charge `α/σ²` remains valid for one changed vote. Even `α/(2σ²)`
suffices. Adaptive composition (3)
```
New text:
```text
The source's fallback charge `α/σ²` remains valid for one changed vote. Even
`α/(2σ²)` suffices. Adaptive composition (3)
```

## 11. Not checked

- The page tool summarises HTML. I did not see the raw source of the pages.
- The implementation of the source, PDFs, OpenReview, and the theorem of Jin and Dai.
- arXiv 2403.05598v2 (HTML not available). Its abstract does not mention sign compression.
- The numbers of the referee for many queries (its Section 2.3), and its corrected form of (2).
- The proofs of the imported library theorems. I read their statements only.
- The full project build.
