# Independent audit of the Lean files, round 12, part a12 (Claude Opus 5.6, 25 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper or reads the code of a public program, the comparison is the reviewer's reading; a person should compare it with the source before any outside use. This repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict | Problems |
|---|---|---|
| `DPLean/Selection/GaussianAboveThreshold.lean` | **PASS WITH TEXT FIXES** | 0 serious, 2 moderate, 4 minor. No statement problem. |

## Problems and replacement text

**M1 (moderate), lines 101-102, section "Earlier work", first item (Zhu and Wang).** The text says "we did not read its appendix". This implies that the main paper was read. The referee report says that the paper is PDF only and that neither the paper nor the appendix was read. The bound that was read is a restatement in arXiv 2402.06137, Theorem 6. That bound uses a moment of the stopping time, not directly the number of checks. Replace the item by:

> * KNOWN: a Rényi bound with a moment of the stopping time; this time is at most the number of checks (Zhu and Wang, NeurIPS 2020, as restated in arXiv 2402.06137, Theorem 6). We read only this restatement. We did not read the NeurIPS paper or its appendix, so the appendix can contain a remark on the statements of this file. `prob_le_mixed` FOLLOWS EASILY from the known method. We did not find it in this form.

**M2 (moderate), lines 86-87, section "A printed theorem", item "Mixed directions".** The paper assumes finite input domains (Section 1), and its experiments use all pairs of queries in `{0,1}^N`; its worked example has threshold 0. The failing pair of the file has other values. The docstring does not say this. After "`P(A) - e^ε P'(A) ≈ 1.09 δ`." add:

>   The failing pairs have real query values, some of them below the threshold by several units for large `N`. The experiments of the paper use queries in `{0,1}`. The theorem does not treat that case, and a small numerical search with two blocks found no failure there.

**m1 (minor), lines 89-90, same section, last item.** The paper has other runs: a leaky variant with `ε = 8`, and a table with other `ε`, `δ` for a variant with `ε_prv = ε`. The value `ε_prv = 1.24` of the runs comes from Theorem 1; only the algorithm does not use it. Replace the item by:

> * At the parameters of the SVT-Gauss runs of that paper (`ε₀ = 0.5`, `δ = 0.01`, `N ≤ 25`, budget `1.24`) the printed inequality is true, also for mixed directions: there the bound of `prob_le_mixed` is approximately `0.0009` for `N = 25` (numerical). The budget `1.24` comes from the printed theorem, but the verification algorithm does not use the theorem.

**m2 (minor), lines 73-74, same section, first paragraph.** Say that there is no proof in the paper, and that the proceedings version was not read. After the printed inequality add:

> The paper gives no proof; it says that the theorem follows from the results of Zhu and Wang. We read only version v1 on arXiv, not the proceedings version.

**m3 (minor), lines 103-104, section "Earlier work", second item.** The two theorems are about the threshold monitor problem. The step to this mechanism is not in that paper, and the constant depends on the scales. Replace the item by:

> * FOLLOWS from a general lower bound: for fixed scales `sT`, `sq` there is a constant `δ₀ > 0` such that no guarantee `(ε, δ₀)` with `ε ≤ 1/2` holds for all `T`. The source is arXiv 2403.00028v2, Theorems 7 (`ε = 0.1`) and 13 (`ε = 1/2`), on the threshold monitor problem. The step to this mechanism is ours and is not in Lean.

**m4 (minor, optional), line 272, `prob_le_same`.** The hypothesis `0 ≤ ε` is not necessary. For "queries move down" the cost of "never" is `gdpProfile ε 0`, and `gdpProfile_mono` gives `gdpProfile ε 0 ≤ deltaGauss ε (1/sT)` for each real `ε`. I proved the version for each real `ε` in my copy. The present statement is correct, only weaker. The docstring agrees with the statement.

## Details

**Compile and axioms.** One Lean run on a copy with `#print axioms`: no error and no warning. All 12 public theorems use only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `axiom`, `native_decide`, `admit`.

**Definitions.** `noise` is a product law with one threshold coordinate and one fresh coordinate for each check. `noisePi` uses `gaussianReal 0 (s ^ 2)`, and the second argument is the variance, so `sT` and `sq` are standard deviations. `stop` is the least `t` with `z ≤ v t + y_t`; `none` is "never". `S` can contain `none`. This is the standard mechanism with one stop. Zero scales are excluded by hypotheses. `prob` is at most 1, so `toReal` has no junk value.

**`prob_le_mixed`, `prob_le_same`.** Test: quadrature on 1201 points; Nelder–Mead over `v` and the shifts, 12 starts; `T = 1, 2, 3`; four pairs of scales; `ε = 0, 0.5, 1.5, 3`; mixed, up, down. The largest value found divided by the bound is 0.31 (one direction) and 0.26 (mixed). The optimiser gives lower bounds of the true worst case; at small values it sometimes found nothing. "Not tight for small `T`" agrees. Both orientations are in the hypothesis of `prob_le_same`, and both give valid bounds.

**`approx_*_scales`.** `1/4 + 1/16 = 5/16` in units of `ε₀²` gives `5/32` and `√5/2`. `1/4 + 1/4 = 1/2` gives `1/4` and `√2`. Correct. The hypothesis `δ ≤ 1/(T+1)` agrees with the printed range.

**`same_scales_fail_mixed`.** The pair obeys `|v t - v' t| ≤ 1`, which is the printed relation. The budget is the smallest permitted `ε_prv` at `δ = 1/(N+1)`, the largest permitted `δ`. The strict inequality is the negation of the printed `(ε_prv, δ)` inequality for one set. I derived in Lean the negation of the printed statement (all `N`, all `δ`, all `ε_prv`, all pairs, all sets) for each `ε₀ > 0`. The docstring says that no value of `N₀` is given.

Numerical check (grid search, then 30-digit adaptive quadrature), ratio `(P(A) - e^ε P'(A))/δ`:

| `ε₀` | `N` | budget | blocks | `m₁`, `m₂` | ratio |
|---|---|---|---|---|---|
| 8 | 800 | 33.127 | 400, 400 | -0.7757, -1.0398 | 1.0918 |
| 8 | 800 | 33.127 | 320, 480 (pair of the referee) | -0.7353, -1.0672 | 1.0892 |
| 8 | 1000 | 33.510 | 400, 600 | -0.7740, -1.0919 | 1.3805 |

So "≈ 1.09 δ" is correct.

**Experiments of the paper.** Budget at `ε₀ = 0.5`, `δ = 0.01`: 1.2387. Bound of `prob_le_mixed`: 0.00093 for `N = 25`, 0.0037 for `N = 99`. Both are below 0.01. Correct.

**Queries in `{0,1}`.** Two blocks, one up and one down, for `(ε₀, N)` = (8, 800), (8, 3162), (8, 10⁵), (4, 2·10⁴), (4, 10⁶). Largest ratio: 1.2e-5 for threshold 0, and 8.7e-4 for thresholds from -3 to 8. No failure in this family. This is not a proof.

**`exists_collapse`, `one_le_of_forall_checks`.** The query values are arbitrary reals in the statement, and the docstring says "not bounded below" in three places. Numerical values for blocks of `10⁴`: 0.836 and 0.164. The text has 0.84 and 0.16. Correct. The proof sketch agrees with the proof.

**Papers (HTML).**
- 2509.08804v1 (only version). Section 2: the second parameter of `N(μ, σ)` is the standard deviation. Algorithm 1: `N(T, 2/ε)`, `N(q[i], 4/ε)`, test `≥`, output bits. Adjacency: `|q₁[i] - q₂[i]| ≤ 1` for each `i`. Theorem 1: `ε > 0`, `0 < δ ≤ 1/(1+N)`, constants `5/32` and `√5/2`. All agree with the docstring. The docstring does not say that the paper is wrong. It gives the valid reading (one direction), the theorem for large `N`, and marks `N = 800` as numerical.
- 2402.06137v2, Theorem 7: non-negative queries, `ρ ≥ 0`, `σ_Z ≥ √3 σ_X`, a Rényi bound without `T` (it depends on the threshold `ρ`). Correct in the docstring.
- 2403.00028v2, Theorem 7: no `(0.1, δ)`-DP algorithm, `δ ≤ 1/(100k)`, `k ≤ ½ log T`, success 0.99. Theorem 13: `(1/2, 1/(100k))`, `k ≤ ½ log T - 5`. The theorem numbers are correct.

**Search.** Two web searches: no earlier source of the collapse or of a comment on the printed theorem. A public NeurIPS review asks if an infinite number of checks with a finite Rényi bound is possible; it gives no answer.

## Not checked
- The NeurIPS 2020 paper and its appendix, and the proceedings version of 2509.08804 (PDF).
- A rigorous worst case for `T = 1, 2, 3`; the search is numerical.
- Queries in `{0,1}` in general.
