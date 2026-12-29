# Independent audit of a Lean file, round 13, part p18_stabwhite (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The work belongs to round 14; the title and the file name keep the numbering of round 13. The files in `scratch/` (including the reviewer's own check files), the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict |
|---|---|
| `DPLean/PostTraining/WhiteningPatientUnit.lean`, the part "With a positive stabiliser" | **PASS WITH TEXT FIXES** |

The theorems are correct in meaning and not vacuous. No serious problem. Two moderate and four minor text problems, all in the docstrings.

| No. | Line | Severity | Problem |
|---|---|---|---|
| 1 | 113-114 | moderate | An old sentence says that a stabiliser can make the change much smaller "for such rewards". It does not say that the worst rewards then move. The main message of the addition is missing |
| 2 | 106-118 | moderate | The practical rule of T8 is not in the Lean docstring (it was not there before the addition either) |
| 3 | 129 | minor | "Sharpness ... remains open here". The file's own numbers say that the bound is not sharp for `c > 0`. Only the exact maximum is open |
| 4 | 130 | minor | The list of forms not covered omits the sample deviation plus `c`, and private divisors other than the count |
| 5 | 17 | minor | The table row "Construction" names only the public divisor |
| 6 | 1680, `stabSensitivity` | minor | The name and docstring do not say that it is an upper bound |

## 1. The diff

- 634 lines added, 2 removed. Both removed lines are docstring text. No statement and no proof of an existing declaration changed.
- The new declarations are in one new section at the end of the file.

Changed docstring sentence (old, then new):

| Old | New | Check |
|---|---|---|
| "This file does not prove that, give a sharp real bound for positive stabilisers, or cover correlated score constraints, private divisors, repeated updates or sampling." | "This attainment claim concerns `c = 0` and remains open in Lean." | true |
| | "For positive stabilisers the file gives an upper bound for both divisors and witnesses for even positive sizes." | true: `changeR_le_stabBound`, `exists_stab_witness`, `exists_stab_lower` |
| | "Sharpness for general real rewards with positive stabilisers remains open here." | imprecise, problem 3 |
| | "The results do not cover `1/√(sample variance + c)`, correlated score constraints, repeated updates or sampling." | true, but incomplete, problem 4 |

## 2. Compile and axioms

- The single-file check ran once. No output, exit code 0. No `sorry`, `axiom`, `native_decide` or `admit`.
- `#print axioms` for the nine new theorems and for `patient_gdp_iff`: only `propext`, `Classical.choice`, `Quot.sound`.

## 3. Definitions in plain mathematics

`M` is the retained block (`m` rows), `R` the deleted block (`r` rows), `n = m + r`. `D` is the full deviation, `d` the retained one.

| Name | Meaning |
|---|---|
| `white c x i` | `(x_i - mean)/(sd + c)`. `sd` is the population deviation (divide by the number of rows). `c` is added to the deviation, not under the root. If `sd + c = 0`, the value is 0 |
| `diffR ρ c x i` | `ρ w_i - w'_i` on retained rows, `ρ w_i` on deleted rows. `w` uses the full batch, `w'` the retained batch |
| `changeR ρ c x` | the sum of `abs(diffR)` over all `n` rows |
| `whiteUpdate C b c x g` | `(1/b) Σ white c x i · clip C (g i)`: each score is clipped to norm `C` before weighting |
| `Transfers E C b₁ b₂ c x B` | two statements. (i) For **all** scores `g` the norm of (full update with divisor `b₁` minus retained update with divisor `b₂`) is at most `B`. (ii) For every `e` with norm exactly `C` some `g` with entries `±e` gives **equality**. The norm is that of `E`. If `E` has no vector of norm `C` (zero space, `C > 0`), (ii) is empty and only the bound remains |
| `signBound m r` | max over sums `s,t` of `m,r` signs of `√(m²-s²) + √(n(r+s²/m)-(s+t)²)` |
| `stabBound m r c ρ` | max over the same sums of `(1-√κ)² √(m²-s²) + ρ/(1+2c) · √(n(r+s²/m)-(s+t)²)`, with `κ = 2ρc/(1+2c)` |
| `symmetricBatch h x` | both block means are 1/2, retained rewards have distance `h` from 1/2, deleted ones have distance 1/2 |
| `stabSensitivity actual G m r C c` | actual counts: `(C/m) stabBound m r c (m/(m+r))`. Public: `(C/G) stabBound m r c 1` |
| `stabPatientUpdate actual C c a` | whitened, clipped sum over the rollouts of batch `a`, divided by its own rollout count or by `G` |
| `allowedPair P S U` | `S,U` nonempty and disjoint, and `P #S #U` |
| `whiteAdj P` | one batch is the other plus the prompts `U` of one patient, `(S,U)` allowed, retained rewards and scores equal, rewards of the larger batch in `[0,1]`; symmetric |

I proved in Lean that `stabPatientUpdate false C 0 a = patientUpdate C a`. So the new update is the T8 update at `c = 0`.

## 4. Theorems

| Theorem | Statement with hypotheses | Vacuous? |
|---|---|---|
| `transfer_divisors` | `C ≥ 0`, all real `b₁,b₂,c`, all real rewards, any real normed space: `Transfers` with `B = C Σ abs(w_i/b₁ - w'_i/b₂)` | No. With a divisor 0 that update is 0, and the same term is 0 in `B`. Harmless; it has no practical meaning |
| `transfer_public` | `C ≥ 0`, `G > 0`: `B = (C/G) changeR 1 c x` | No |
| `transfer_counts` | `C ≥ 0`, `M` nonempty: divisors `n` and `m`, `B = (C/m) changeR (m/n) c x`. `R` may be empty. Both divisors are positive | No |
| `changeR_one` | `changeR 1 c x = change c x`, all real `c` | No |
| `stabBound_zero` | `stabBound m r 0 1 = signBound m r`, all natural `m,r` | No |
| `changeR_le_stabBound` | `M,R` nonempty, rewards in `[0,1]`, `c ≥ 0`, `ρ = 1` or `ρ = m/n`: `changeR ρ c x ≤ stabBound m r c ρ` | No. The docstring says "upper bound", not "exact" |
| `exists_stab_witness` | `m,r` even and positive, `c > 0`, same `ρ`, `0 < h ≤ 1/2`: a symmetric batch in `[0,1]` has change exactly `mh(1/(h+c) - ρ/(D+c)) + ρr/(2(D+c))`, `D = √((mh²+r/4)/n)` | No |
| `exists_stab_lower` | same sizes, `c`, `ρ`; `D₀ = √(r/n)/2`, `h = √(c(D₀+c)/ρ) - c`; if `0 < h ≤ 1/2`: change at least `m(1-√(ρc/(D₀+c)))² + ρr/(2(D+c))` | No |
| `stab_patient_gdp` | `C,c ≥ 0`, `σ > 0`, `G ≥ 1`, finite dimension, and `hΔ`: `μ`-GDP of one full batch update with noise `N(0,σ²I)` added after the division | No |

Remarks.

- The two conditions on `h` in `exists_stab_lower` are weak. `0 < h` always holds, because `D₀ > 0` and `ρ ≤ 1`. For `ρ = 1`, `h ≤ 1/2` always holds, because `D₀ ≤ 1/2`. For `ρ = m/n` it can fail when `r` is much larger than `m` (example: `m = 2`, `r = 100`, `c = 0.1`).
- `hΔ` asks for `stabSensitivity actual G (#S·G) (#U·G) C c ≤ μσ` for every allowed pair. The reward bound is already inside the proof: `stab_removal` uses `changeR_le_stabBound`. The user must only check a finite maximum of explicit numbers for each allowed size pair. The file has no lemma that bounds this maximum by a simpler expression, and no monotonicity in the sizes.
- If the sizes in `P` are unbounded, no `μ` works. The docstring already says that the noise needs a finite family.
- It is a sufficient condition only. The docstring says "gives", not "iff". This is correct.

Lean `example`s that compile (all without error):

| Test | Instance |
|---|---|
| zero divisors | `transfer_divisors` with `b₁ = b₂ = c = 0` gives distance `≤ 0` |
| upper bound | rewards `(1/2, 1/2, 0.501, 0.501 ; 0, 1)`, `c = 10⁻⁴`, `ρ = 1` and `ρ = 4/6` |
| lower bound | `m = 64`, `r = 8`, `c = 10⁻⁴`, `ρ = 1`: both conditions on `h` proved, and a batch with change at least 60 exists |
| GDP | `G = 4`, 124 retained and 4 deleted prompts, `C = 1`, `c = 10⁻⁴`, both divisors, `μ = stabSensitivity/σ` |
| adjacency | an allowed pair with these sizes exists |

## 5. Numbers (own C program)

**Upper bound.** 400,000 arrays of four types, `m ≤ 12`, `r ≤ 8` or `(64, 8)`, ten values of `c` from 0 to 3, half of them for each `ρ`.

- The double-precision run flagged 31 arrays, by up to 30 per cent. All 31 have `c = 0` and an exactly constant retained block. Rounding gave a retained deviation of about `10⁻¹⁶` in place of 0.
- I computed these 31 arrays again with exact rational means and variances and 80-digit roots. None violates the bound; the largest ratio is 0.840. So there is **no counterexample**.
- The proof sketch "the squares sum to at most `r(D/(D+c))²`" held in all 77,425 public-divisor arrays with `D < d`, up to `7·10⁻¹⁶`.
- 384 cases with `m ≤ 6`, `r ≤ 4`, `c` from `10⁻⁶` to 3, both `ρ`: hill climbing over all rewards never passed the two-level maximum (up to `8·10⁻¹⁴`) and never passed `stabBound`. This supports the two-level reduction. It does not prove it.

**The numbers of the docstring.** Values in units of `C`, public with `G = 4`. The maxima are numerical (search over all two-level batches).

| (n, r) | c | public max | public bound | count max | count bound | bound/max |
|---|---|---|---|---|---|---|
| (512, 16) | 1e-8 | 148.197 | 148.221 | 1.1885 | 1.1887 | 1.0002 |
| (512, 16) | 1e-4 | 142.444 | 144.824 | 1.1428 | 1.1618 | 1.017 |
| (512, 16) | 1e-2 | 95.949 | 116.102 | 0.7726 | 0.9333 | 1.21 |
| (512, 1) | 1e-4 | 121.656 | 129.941 | 0.9523 | 1.0171 | 1.068 |
| (512, 1) | 1e-2 | 47.039 | 100.180 | 0.3686 | 0.7843 | 2.13 |
| (64, 4) | 1e-4 | 18.776 | 18.956 | 1.2328 | 1.2444 | 1.010 |

- "At most 7 per cent" for `c ≤ 10⁻⁴` and "about 2.1 times" for `(512, 1)`, `c = 10⁻²`: **correct**, and marked numerical.
- 142.444 and 1.1428 are not in the Lean text. They are the numerical maxima for `(512, 16)`, `c = 10⁻⁴`.

**The two messages.** Sizes `n ∈ {64, 72, 256, 512}`, `r ∈ {1, 4, 8, 16}`, both divisors.

| c | loss of the maximum against `c = 0` |
|---|---|
| 1e-8 | 0.015 to 0.091 per cent |
| 1e-4 | 1.5 to 8.9 per cent |
| 1e-2 | 16 to 65 per cent |

- So a stabiliser from `10⁻⁸` to `10⁻⁴` does not change the conclusion of T8.
- With the actual count and `c ≤ 10⁻⁴`, the maximum change of the averaged update was at least `0.95 C` in all these cases. So this divisor is no remedy.

**Gap between the lower and the upper bound**, `m = 64`, `r = 8`, `changeR` units:

| c | public lower | public two-level max | public upper | upper/lower | count upper/lower |
|---|---|---|---|---|---|
| 1e-8 | 87.969 | 90.484 | 90.489 | 1.029 | 1.022 |
| 1e-6 | 87.687 | 90.291 | 90.336 | 1.030 | 1.023 |
| 1e-4 | 84.884 | 88.359 | 88.812 | 1.046 | 1.039 |
| 1e-3 | 78.299 | 83.734 | 85.197 | 1.088 | 1.078 |
| 1e-2 | 59.468 | 69.760 | 74.450 | 1.252 | 1.232 |
| 1e-1 | 24.055 | 37.517 | 48.141 | 2.001 | 1.916 |

The formula of `exists_stab_witness` agrees with the definition in all 16 cases. For small `c` most of the gap comes from the even, balanced witness and not from the upper bound.

## 6. Exact text fixes for the Lean file

**1 (moderate), lines 113-114.** Old:

> constant on the retained block. A positive stabiliser can make the change much smaller for
> such rewards.

New:

> constant on the retained block. For fixed rewards of this kind a positive stabiliser can make
> the change much smaller, but the worst rewards then change too. Numerical only: for
> `n ∈ {64, 256, 512}` and `r ∈ {1, 4, 16}` the maximum was at most 0.1 per cent below its value at
> `c = 0` for `c = 10⁻⁸`, and 1.5 to 8.9 per cent below it for `c = 10⁻⁴`, for both divisors.
> Division by the actual count is therefore no remedy: for `(n,r) = (512,16)` and `c = 10⁻⁴`
> the numerical maximum was `142.444 C` with public `G = 4` and `1.1428 C` with the actual counts.

**2 (moderate), after line 118 (end of the paragraph "For comparison ...").** Add:

> Practical rule: compute the reward statistics inside one prompt group or inside the patient's
> own rollouts, or use public statistics. Then deleting a patient does not change the
> coefficients of the other rollouts.

**3 (minor), line 129.** Old: "Sharpness for general real rewards with positive stabilisers remains open here."
New: "For positive stabilisers the exact maximum is not in Lean, and the numerical comparisons above indicate that the upper bound is not sharp."

**4 (minor), line 130.** Old: "The results do not cover `1/√(sample variance + c)`, correlated score constraints,"
New: "The results do not cover the sample deviation (divisor `n - 1`), a stabiliser under the root, private divisors other than the rollout count, correlated score constraints,"

**5 (minor), line 17.** Old: "sum and divide by public `G`". New: "sum and divide by public `G` (or by the current rollout count, only in the part on a positive stabiliser)".

**6 (minor), docstring of `stabSensitivity`.** Old: "Sensitivity budget for one allowed pair of rollout counts."
New: "Upper bound for the change of the update for one allowed pair of rollout counts."

All other new sentences agree with the theorems. No software product is named. "First" and "new" are not used as claims.

## 7. Comparison with the brief

| Target | Result |
|---|---|
| (A) transfer, two corollaries | complete. More general: all real divisors, not only positive ones |
| (B) upper bound, equality with `signBound` at `c = 0`, `ρ = 1` | complete |
| (C) both parts | complete |
| (D) release | complete, for both divisors |
| Two-level reduction | not formalised, as the brief asks; marked "Not in Lean" |
| Practical remark on `10⁻⁸` to `10⁻⁴` and the count (allowed, not required) | not written, see fix 1 |

## 8. Prior art

| Source | What I read | Relation |
|---|---|---|
| arXiv 2610.07212v1, Section III-D, Theorem 1, Algorithm 1 (whole HTML page, through a page tool) | statistics inside one prompt group, `c = 10⁻⁴`, divisor `G - 1`, public divisor `qn`. It warns about whitening across prompts and gives no number. A person with several prompts has only group privacy | The docstring sentence is right: the theorem is unaffected |
| arXiv 2403.13041v4, Proposition 6 and Appendix C.4 (HTML) | bound `2/(σ_min³ n) + 2/(n σ_min)` for one common scaled point; mean change `2/n`; no stabiliser constant | The docstring sentence is right. The page does not name the neighbour relation for scaling; `2/n` fits a replacement |
| arXiv 2303.04676, Section 2.7 (HTML) | batch normalisation makes clipped gradients depend on each other, so the usual bound `2C` fails; no number, no stabiliser, no group removal | A further source for the KNOWN part |

| Statement | Status |
|---|---|
| Shared batch statistics break the per-record bound | KNOWN |
| The transfer to an L1 norm | FOLLOWS EASILY |
| The closed-form bound with `c`, and the witness | NOT FOUND in my searches |

Depth: a small closed-form upper bound with a useful practical message.

Optional addition at line 87, after "is known": "(for batch normalisation see arXiv 2303.04676, Section 2.7)".

## 9. Replacements for the round-13 document (section 3.3 and the lists)

**a. Section 3.3, "怎样读'最坏情形'", last sentence.**
Old: 对这样的奖励，正的 `c` 可以让改变小很多。
New: 对这样的固定的奖励，正的 `c` 可以让改变小很多。但是最坏的奖励也跟着变，所以很小的 `c` 几乎不降低最坏情形的值（看结论五）。

**b. Section 3.3, a new paragraph after 结论四.**
New: **结论五：有稳定常数时的上界。** 设 `m ≥ 1`、`r ≥ 1`、`c ≥ 0`，奖励在 `[0, 1]` 里。除数可以是公开的 `G`（写 `ρ = 1`，`b = G`），也可以是每一批实际的回答数（写 `ρ = m/n`，`b = m`）。更新最多改变 `(C/b)·H`（`transfer_public`、`transfer_counts`、`changeR_le_stabBound`）。这里 `H = max_{s,t} ( (1 − √(2ρc/(1 + 2c)))²·√(m² − s²) + (ρ/(1 + 2c))·√(n(r + s²/m) − (s + t)²) )`，Lean 的名字是 `stabBound`。`c = 0`、`ρ = 1` 时，`H` 就是 `B(m, r)`（`stabBound_zero`）。`c > 0` 时，它只是上界，不是准确的值。`G ≥ 1`、`C ≥ 0`、`σ > 0` 时，如果对每对允许的大小都有 `(C/b)·H ≤ μσ`，一次加噪声的发布是 `μ`-GDP（`stab_patient_gdp`）。`m` 和 `r` 是正的偶数并且 `c > 0` 时，文件也给出明确的例子和下界（`exists_stab_witness`、`exists_stab_lower`）。**数值（不在 Lean 里）：** `n = 512`、`r = 16`、`c = 10⁻⁴` 时，最大的改变大约是 `142.444 C`（公开的 `G = 4`）和 `1.1428 C`（除以实际的回答数）；上界是 `144.824 C` 和 `1.1618 C`。在算过的大小里，`c = 10⁻⁸` 最多让最大值减少 0.1%，`c = 10⁻⁴` 让它减少 1.5% 到 8.9%。所以很小的稳定常数不改变 T8 的结论，除以实际的回答数也不能解决这个问题。

**c. Section 3.3, "给实践的规则", last two sentences.**
Old: 如果程序必须用整批的统计量，就加一个稳定常数，并且按病人级的界选择噪声。对正的 `c`，结论一的上界仍然有效，但是它可能太大。
New: 如果程序必须用整批的统计量，就按结论五的病人级的上界选择噪声。`10⁻⁸` 到 `10⁻⁴` 的稳定常数几乎不降低需要的噪声（数值）。`c` 较大时，结论五的上界可能太大：`n = 512`、`r = 1`、`c = 10⁻²` 时，它大约是数值的最大值的 2.1 倍。

**d. Section 3.3, "限制", second item.**
Old: - 除数只能是公开的 `G`。有的程序除以私有的批的大小；定理不讲这样的程序。
New: - 结论三和结论四的除数是公开的 `G`。结论五也讲除以实际的回答数的程序，但是只给出上界。别的私有的除数不在定理里。

**e. Section 3.3, "限制", fourth item.**
Old: - 文件没有给出实数的奖励和 `c > 0` 时的准确的界。它也不讲得分向量互相有关系的情形。
New: - 实数的奖励和 `c > 0` 时，文件给出上界（结论五），没有给出准确的值。稳定常数加在总体标准差上。样本标准差（除以 `n − 1`）和把 `c` 放在根号里的形式不在定理里。文件也不讲得分向量互相有关系的情形。

**f. The list of open points, T8.**
Old: - **T8**：实数的奖励和 `c > 0` 时的准确的界。除数是私有的批的大小时的值。抽样和多次更新。
New: - **T8**：实数的奖励和 `c > 0` 时的准确的值（现在有两种除数的上界 `changeR_le_stabBound`；"每一组最多两个不同的奖励就足够"只有手算的证明）。样本标准差和根号里的稳定常数。除了实际的回答数以外的私有的除数。抽样和多次更新。

**g. The summary table, T8, last column.**
Old: 除数是公开的 `G`，只有一次更新）
New: 精确的公式的除数是公开的 `G`；有稳定常数时，对公开的 `G` 和实际的回答数有上界；只有一次更新）

**h. The limits list ("T7 讲一次查询 ...").**
Old: T8 讲一次更新，除数是公开的批的大小。
New: T8 讲一次更新，除数是公开的 `G`；结论五的上界也讲除以实际的回答数。

**i. The file table, T8.** Change the line count 1143 to 1775 (or to the count after the text fixes), and add after `patient_gdp_iff`: 、`transfer_divisors`、`transfer_public`、`transfer_counts`、`stabBound_zero`、`changeR_le_stabBound`、`exists_stab_witness`、`exists_stab_lower`、`stab_patient_gdp`

**j. The sentence that names the T8 review reports.** Add this report and `reviews/opus_scan13_stabwhite_check.md`.

## 10. Not checked

- The hand proof of the two-level reduction. I tested it only numerically.
- The numerical maxima are not certified. They are values from below.
- The forms with a sample deviation, or with `c` under the root: no computation.
- The library theorem `gaussian_mechanism_gdp` and the older parts of the file, except where the new part uses their definitions.
- The numbers of older T8 text (`44.5421`, `7.75 C`, the monotonicity scan).
- Printed versions of the cited papers; I read HTML pages only, through a page tool that summarises.
