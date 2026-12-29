# Independent audit of a Lean file, round 13, part p16_repair (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The work belongs to round 14; the title and the file name keep the numbering of round 13. The files in `scratch/` (including the reviewer's own check files), the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict | Problems |
|---|---|---|
| `DPLean/Prediction/SpeculativeDecoding.lean` (addition) | **PASS WITH TEXT FIXES** | No statement problem. Three minor text problems in the file (T1 to T3). Four stale places in one document (D1 to D4). |

## 1. Compile, axioms, difference

- The file compiles alone with no output (exit code 0, 53 s). No `sorry`, `admit`, `axiom` or `native_decide`.
- `repairDraftCost`, `repairDraftView_le_sharp`, `isLeast_repairDraftCost`, `repairDraftCost_le` use only `propext`, `Classical.choice`, `Quot.sound`.
- Difference with the committed version: 185 lines added, 7 removed. All 7 removed lines are in the module docstring. After the end of the module docstring no line is removed or changed. So no existing statement or proof changed.
- New private lemmas: `repair_normaliser_le`, `exp_repairDraftCost`, `repairDraft_four`, `repairDraft_limit`.

### The changed docstring sentences

| Place | New text says | Comparison |
|---|---|---|
| "A repair" | pure DP of view B, one step, every finite vocabulary, with the formula, for `ε₀ ≥ 0`, `0 ≤ β < 1` | is `repairDraftView_le_sharp` |
| "A repair" | least parameter for at least four tokens, common public draft | is `isLeast_repairDraftCost` |
| "A repair" | at most the old parameter | is `repairDraftCost_le` (`≤`, and the text says "at most") |
| "Numbers" | `0.1909`; about `0.3306` against `0.3727`; marked numerical | correct, see section 3 |
| "Numbers" | for two or three tokens the least parameter is smaller (numerical) | correct for the numbers of this paragraph; false as a general sentence, see T2 |
| "Limits" | normaliser factor `1 + β t / (1 - β)` | correct, is the private lemma `repair_normaliser_le` |
| "Limits" | four tokens, limit of a small mass | correct, is the proof |
| "Limits" | no triple attains the full ratio for `ε₀ > 0`, `0 < β < 1` (hand argument) | correct, checked by hand below |
| "Limits" | the least parameter was NOT FOUND in outside sources | agrees with my search |

The old text also said that the old parameter is **not** the smallest for `ε₀ > 0`, `0 < β < 1`. The new text dropped this sentence. See T1.

## 2. The theorems in plain mathematics

`Ω` is a finite type. `E = e^ε₀`, `t = tanh(ε₀/2) = (E-1)/(E+1)`. A law is nonnegative with sum 1; zeros are permitted. `RatioAdj ε₀ p p'`: for each `x`, `p x ≤ E p' x` and `p' x ≤ E p x`.
View B has the mass `β min(p,q)(x)` for an accepted `x`, and `(q - β min(p,q))(x) (p - β min(p,q))(y) / (1 - β ∑ min(p,q))` for a rejected draft `x` with output `y` (also `x = y`).

1. `repairDraftView_le_sharp`. Let `ε₀ ≥ 0`, `0 ≤ β < 1`, let `p, p', q` be laws, `RatioAdj ε₀ p p'`. For every outcome `z` of view B, `P(z) ≤ F P'(z)` with `F = (E-β)²/(E(1-β)²) · (1 + βt/(1-β))`. The same `q` is on both sides.
2. `isLeast_repairDraftCost`. Let `Ω` have at least four elements, `ε₀ ≥ 0`, `0 ≤ β < 1`. Then `log F` is the least element of the set of all real `κ` with `P(z) ≤ e^κ P'(z)` for all such `p, p', q` and all `z`.
3. `repairDraftCost_le`. For `ε₀ ≥ 0`, `0 ≤ β < 1`: `log F ≤ log((E-β)³/(E²(1-β)³))`.

**The set is the right one.** It quantifies over all laws with zeros, all neighbours, one common `q` and all outcomes. The relation is symmetric, so one direction is sufficient. On a finite outcome space the pointwise bound is the same as pure DP for all events.

**"Least" is correct.** The set of admissible `κ` is an intersection of closed conditions, so its infimum is a member. The infimum is `log F`, although no triple has the ratio `F` for `ε₀ > 0` and `0 < β < 1`. Reason for the second part: an accepted run has ratio at most `E < F`. For a rejected run, equality needs `N' / N = 1 + βt/(1-β)`. Since `N' ≤ N + βt` and `N ≥ 1 - β`, this needs `N = 1 - β`, so `p = q`. Then the draft factor is at most `1`, and `1 < (E-β)/(E(1-β))`. The docstrings say "least parameter" and "limit", as they must.

**Boundary cases.**
- `ε₀ = 0`: `log F = 0` (checked in Lean). Then `p = p'` and the ratio 1 is attained.
- `β = 0`: `log F = ε₀` (checked in Lean). There is no accepted run, and view B is an independent draft and output. The ratio `E` is attained, already with two tokens.
- Fewer than four elements: only the upper bound is claimed, in the theorems and in the module docstring.

**Vacuity.** No hypothesis is the conclusion. No division by zero: `1 - β > 0`, `E > 0`, and both normalisers are at least `1 - β`. The argument of the logarithm is positive. Lean tests that compile:
- `isLeast_repairDraftCost` at `Fin 4`, `β = 1/2`, `ε₀ = 1`;
- `repairDraftCost (1/2) (log 2) = log 6`, and for each `κ < log 6` there are four-token laws and an outcome that violate the bound with `κ`;
- `repairDraftView_le_sharp` with factor 6 at `p = (1/3, 2/3, 0, 0)`, `p' = (2/3, 1/3, 0, 0)`, `q = (0, 0, 0, 1)` (zeros, and disjoint supports of `p` and `q`);
- `repairDraftCost_le` at `β = 1/2`, `ε₀ = 1`.

## 3. Numerical tests (own program, from the definitions, with `x / 0 = 0`)

- **Upper bound, exact fractions.** 20 000 random triples on 2 to 6 symbols, with zeros, `E` from 1 to 8, `β` from 0 to 0.99: no violation. The inequality was strict in each case with `E > 1` and `β > 0`. Each view had total mass 1.
- **Lower-bound family, exact fractions.** The ratio at (draft 1, output 2) is exactly `(E-β)²/(E(1-β)²) · (1-β+βt(1-h))/(1-β+βth)`, and it is the largest ratio over all outcomes. For `E = 2`, `β = 1/2` (`F = 6`): 4.5, 5.965116, 5.9999965, 5.9999999965 at `h = 1/2, 10⁻², 10⁻⁶, 10⁻⁹`. The same behaviour for `(E, β) = (8, 3/10)` (`F = 20.1667`) and `(3/2, 4/5)` (`F = 14.7`).
- **`ε₀ = 0.1`, `β = 0.5`.** New `0.3305561783`, old `0.3727084868` (also with 40 digits), view A `0.1909028289`.
- **`repairDraftCost_le`.** 601 000 floating-point grid points (`0 ≤ ε₀ ≤ 6`, `0 ≤ β < 1`): the difference is at least `-4.5·10⁻¹⁶` (rounding). 3 860 exact points: no violation. The new parameter increases with `β` on the grid, as the last item of "Limits" says. The largest relative gain on the grid is 15.7 per cent.
- **Optimiser (hill climbing with restarts).** No value above `log F`:

| `E` | `β` | 2 symbols | 3 symbols | best for 4 to 6 symbols | `log F` |
|---|---|---|---|---|---|
| `e^0.1` | 0.5 | 0.233036 | 0.276298 | 0.282223 | 0.330556 |
| 2 | 0.5 | 1.225520 | 1.471695 | 1.648584 | 1.791759 |
| `e` | 0.9 | 4.000597 | 4.972909 | 5.595838 | 6.441708 |
| 8 | 0.3 | 2.555362 | 2.797012 | 2.974031 | 3.004031 |

  The search is weak near the supremum, because the supremum is at the boundary. It does not find the lower-bound family by itself. The values for 2 and 3 symbols are lower bounds of the largest value. They support "smaller for two or three tokens".
- **An error of mine.** The first version of the optimiser reported a value above `log F` for `E = 8`. The cause was my normalisation of `p'`: a search interval was too short, so `p'` did not have the sum 1. After the repair, with a check of the sum, there is no violation. The table above is from the repaired program.

## 4. Text problems in the Lean file (all minor)

**T1. A pointer without a target.** The docstring of `repairDraftView_le` (unchanged) says that its factor is not the smallest one and refers to "Limits". "Limits" no longer says this. It is true for `ε₀ > 0`, `0 < β < 1`, for each vocabulary: `t < (E-1)/E` makes the new factor strictly smaller. Lean has only `≤`.
- Old: ``most `(e^ε₀ - β)³ / (e^(2 ε₀) (1 - β)³)` times its probability for `p'`. This factor is sufficient. It is not the smallest one in general; see "Limits" at the top of the file. -/`` (two line breaks removed)
- New: ``most `(e^ε₀ - β)³ / (e^(2 ε₀) (1 - β)³)` times its probability for `p'`. This factor is sufficient. `repairDraftView_le_sharp` has a factor that is at most this one (`repairDraftCost_le`), and strictly smaller for `ε₀ > 0` and `0 < β < 1` (hand argument, not in Lean). -/``

**T2. The range of a numerical sentence.** For `β = 0` two tokens attain `ε₀`, so the sentence is not true for all parameters.
- Old: `For two or three tokens the least parameter is smaller (numerical).`
- New: `For two or three tokens and these values of ε₀ and β the least parameter is smaller (numerical).`

**T3. The depth of the result is missing, and the search statement is in "Limits".** The rules ask for status words and depth in the prior-art part.
- Old (in "Limits"): `The least pure parameter for this repair with a visible rejected draft was NOT FOUND in the external sources searched on` / `29 December 2026 (not in Lean).` Delete these two lines.
- Old (last item of "Earlier work"): `* The curve of view B for neighbouring laws, and the privacy bounds of the repair: we did not find them in the sources that we examined` / `(29 December 2026).`
- New: `* The curve of view B for neighbouring laws, and the privacy bounds of the repair, with the least parameter of view B: NOT FOUND in the sources that we examined (29 December 2026). The upper bound for view B of the repair FOLLOWS EASILY from the three factors in "Limits". The least parameter is a small exact answer.`

## 5. Comparison with the brief and the referee report

- Targets 1, 2 and 3 are complete, with the statements of the brief. The proof is the proof of the brief. The four-token laws are the same.
- The text changes that the brief lists are made. The brief's sentence on the depth is missing (T3).
- The referee's numbers agree with mine for both parameters, for the family and for two symbols. For three symbols the report has `0.2812` and `1.5014` in the first two rows; my weaker search has `0.2763` and `1.4717`. Both are below `log F`.
- The report says that the gain is at most one sixth in the limit of small `ε₀`. My grid maximum, 15.7 per cent, agrees with this.

## 6. Prior art

| Source | What I read | Status |
|---|---|---|
| arXiv 2211.17192 (abstract page of v2; HTML page) | Algorithm 1, Appendix A.5 | the algorithm is KNOWN; no constant factor on the acceptance; no privacy |
| arXiv 2610.38126v1 (HTML) | Propositions 3.1, 3.2 and the rest through a page tool | the observer of view B, but against a public reference. No neighbouring data sets, no damped rule, no pure parameter. The file describes it correctly. |
| arXiv 2411.01076, 2505.15252, 2603.16219 | search results only | side channels, cryptography, private drafts; no such bound seen |
| arXiv 2610.08678 (abstract and first part of the HTML page) | verification rule | a mixture of two acceptance rules, for jailbreak safety; no privacy bound in the part read |
| arXiv 2108.00965 | search result only | the run time of a rejection sampler; not a visible rejected draft |

Four web searches. The least parameter of view B of the repair: **NOT FOUND**. The upper bound: **FOLLOWS EASILY**. Depth: a small exact answer. No source must be added.

## 7. Replacements for the document of rounds 11

The search for `0.3727` and `0.3306` in `docs/` and `README.md` finds only one line, in `docs/数据处理、误差反馈、模型合并与推测解码.md` (line 565). The formula is in line 561. Lines 657 and 674 are also stale. The documents of rounds 12 and 13 and the README do not state this parameter; they need no change for it.

**D1, line 561.**
- Old: `` `ε₀ > 0`、`0 < β < 1` 时，它不是最小的。更小的参数 `log[(e^(ε₀) − β)²/(e^(ε₀)·(1 − β)²)·(1 + β·tanh(ε₀/2)/(1 − β))]` 也足够；词表至少有四个词时，这个参数最小（手写的论证，不在 Lean 里）。 ``
- New: `` 参数 `log[(e^(ε₀) − β)²/(e^(ε₀)·(1 − β)²)·(1 + β·tanh(ε₀/2)/(1 − β))]` 也足够，对每个有限的词表都成立（`repairDraftView_le_sharp`）。它不大于前一个参数（`repairDraftCost_le`）；`ε₀ > 0`、`0 < β < 1` 时，它严格更小（手写的论证，不在 Lean 里）。词表至少有四个词时，它是最小的有效的参数（`isLeast_repairDraftCost`）。`ε₀ > 0`、`0 < β < 1` 时，没有一组分布恰好达到它，例子只能接近它（手写的论证，不在 Lean 里）。 ``

**D2, line 565.**
- Old: `` `ε₀ = 0.1`、`β = 0.5` 时，修复的参数大约是 0.1909（A）和不超过大约 0.3727（B）；上面的更小的参数大约是 0.3306（B）（数值）。 ``
- New: `` `ε₀ = 0.1`、`β = 0.5` 时，修复的最小的参数大约是 0.1909（A，词表至少有两个词）和 0.3306（B，词表至少有四个词）。`repairDraftView_le` 的参数大约是 0.3727（B）。只有两个或者三个词时，B 的最小的参数更小。（这些数和最后一句都是数值结果。） ``

**D3, line 657.**
- Old: `下面两点有手写的论证，不在 Lean 里：词表至少有四个词时修复的最小的参数（见第 4.3 节）；全部概率都是正的并且`
- New: `` （词表至少有四个词时，这个参数已经解决：`isLeast_repairDraftCost`，见第 4.3 节。）下面一点有手写的论证，不在 Lean 里：全部概率都是正的并且 ``

The rest of line 657 stays. The sentence before it says that the least parameter for fewer than four tokens is open; this is still correct. For a better order, the bracket can go directly after that sentence.

**D4, line 674.**
- Old: `` | 2351 | `` and `` `repairDraftView_le`、`dampedDraftView_not_pure` ``
- New: `` | 2530 | `` and `` `repairDraftView_le`、`repairDraftView_le_sharp`、`isLeast_repairDraftCost`、`repairDraftCost_le`、`dampedDraftView_not_pure` ``

If T1 to T3 change the number of lines, use the final number.

## 8. Not checked

- The rest of the file (it was not changed), and other files that import it. The compiled library copy of this module is older than the source; a rebuild is needed before other files can use the new theorems.
- A closed form or a proof for two or three tokens.
- Papers that are marked "search results only", and the last part of arXiv 2610.08678.
- Blocks of drafts, several steps, rounding.
