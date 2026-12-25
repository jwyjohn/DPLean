# Independent audit of the Lean files, round 12, part a6 (Claude Opus 5.6, 25 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper or reads the code of a public program, the comparison is the reviewer's reading; a person should compare it with the source before any outside use. This repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

File: `DPLean/Selection/HiddenCandidates.lean`.

## 1. Verdict

| File | Verdict | Problems |
|---|---|---|
| `DPLean/Selection/HiddenCandidates.lean` | **PASS WITH TEXT FIXES** | serious: 0; moderate: 2 (M1, M2); minor: 4 (m1 to m4) |

All statements are correct in meaning, and no hypothesis is vacuous. All problems are in the docstring at the top of the file.

| No. | Line | Severity | Problem |
|---|---|---|---|
| M1 | 76-79 | moderate | The softmax rule of Theorem D is a published mechanism with a published privacy bound. The text names neither. |
| M2 | 10, 21, 64-65 | moderate | The text says "No noise is added", but Theorem D is about a noisy selection. It also does not say that Theorem D ignores a smaller sensitivity. |
| m1 | 19 | minor | `dp_selectLaw` has one fixed law of `ω`. The noise law of `softRule` depends on the scores, so softmax selection uses `indist_selectLaw`. |
| m2 | 67-68 | minor | The numbers are values for the whole class, and the second sentence has no `δ`. |
| m3 | 76-77 | minor | The cited abstract is informal. The paper has no theorem about plain best-of-n that I could find. |
| m4 | 79 | minor | "A judge without noise (Theorems B and C)": Theorems B and C include randomised judges. |

## 2. Exact replacement text

**M1, m3, m4.** Replace lines 76-79 (from "A private best-of-n method" to "or Theorem D.") by:

```
* KNOWN: softmax selection among `n` independent candidates (Soft Best-of-n, arXiv 2505.03156, Definition 2). With Gumbel noise of
  scale `σ` on the rewards it is Algorithm 1 of arXiv 2608.26324. Theorem 3.1 there gives pure `2Δ/σ`-DP for a reward with
  sensitivity `Δ`. The proof fixes the candidates, so it does not use that they are hidden. The abstract of that paper says that
  plain best-of-n gives no privacy protection; we found no theorem about this case there.
* FOLLOWS EASILY: Theorem A.
* NOT FOUND: we did not find the exact curve for the class of all judges (Theorems B and C), or the exact value for softmax
  selection with hidden candidates (Theorem D).
```

**M2, first part.** Replace in line 10 "No noise is added to the selection. The" by:

```
Theorems A to C need no noise in the selection, and they also hold for a randomised judge. Theorem D is about softmax selection,
which is the same as Gumbel noise on the scores. The
```

**M2, second part.** Add after line 65:

```
* In Theorem D the two score functions are arbitrary inside `[0, a]`. If one record changes each score by at most `d < a`, the bound
  stays valid, but it is not exact in general, and the known pure bound `2d` can be much better.
```

**m1.** Replace line 19 by:

```
| neighbouring data | two arbitrary rules; so the bound holds for each relation on data sets (`dp_selectLaw`; if the law of `ω` also changes, `indist_selectLaw`) |
```

**m2.** Replace lines 67-68 by:

```
* Numerical (not in Lean), for the whole class at `δ = 10^(-5)`: one text costs `ε = 11.51` for `n = 2` and `ε = 37.83` for `n = 4`.
  For `n = 2` and a base law without atoms, 20 texts with new independent candidates cost about `ε = 51` at the same `δ`.
```

## 3. Compile and axioms

A copy of the file with `#print axioms` for 21 main theorems compiles. There are no warnings and no errors. Each theorem uses only `propext`, `Classical.choice`, `Quot.sound`.
There is no `sorry`, `admit`, `axiom` or `native_decide`. One extra `example` instantiates `isLeast_two` at `ε = 0` and shows that `δ = 1/4` is not valid for `n = 2`. It compiles.

## 4. Definitions

- `selectLaw`: the image of `π^n × ν` under `(x, ω) ↦ x (J (x, ω))`. This is the law of the selected text. The rule sees all candidates and `ω`, and `ω` is independent of them. The index is hidden, because the image contains only the text.
  Each random choice of an index that depends on the candidates has this form (take `ω` uniform on `[0,1]`). So the independence of `ω` is no restriction.
- `ValidFor`: all probability spaces for the extra randomness (in `Type`, separate for the two rules) and all pairs of measurable rules, for one `π`. Both orders of the two rules are included, because the pair is arbitrary.
- `ValidForAll`: also all measurable spaces (in `Type`) and all probability measures `π`. It is the right notion of "valid for every judge". Theorem B has no universe restriction.
- `Indist P Q` bounds the second law by the first. The file uses the order correctly.
- `hiddenDelta`: `n - 1` is a natural subtraction. The value for `n = 1` is not meaningful, but all theorems that need the formula have `n ≥ 2`. The text says so.
- `softLaw`, `softAvg`: the denominators are positive for `n ≥ 1` (`den_pos`). `n = 0` is excluded where it matters. An empty set of texts is excluded by `∑ p = 1`.
- `isLeast_softLaw` uses real `δ`. The empty event gives the value 0, so the least `δ` is never negative.

## 5. Tests with my own program

Script: `scratch/night12/audit_a6/t.py`.

| Statement | Test | Result |
|---|---|---|
| Theorem A, `one_le_tradeoff` | laws of all deterministic rules: 2 texts with `n = 2, 3`; 3 texts with `n = 2` | largest violation `1.1e-16`; least value of the sum is 1 (attained) |
| `validFor_iff`, `isLeast_validFor_finite` | the same cases, and 3 texts with `n = 3` (maximum for each candidate tuple); `ε = -1, 0, 1, 3` | brute force equals the formula to 12 digits; never above `δ_n(ε)` |
| `isLeast_hiddenDelta` | grid of 200,001 masses, `n = 2, 3, 4, 8`, `ε = -2, 0, 1, 5` | largest difference `7e-10` |
| `isLeast_two`, total variation | direct calculation | equal |
| `indist_withIndex_iff` | by hand: the event "index `i`" has the probabilities 1 and 0 | correct |
| `softLaw_sub_le`, `softLaw_sub_eq`, `isLeast_softLaw` | full sum over the candidates; score grid with 5 values in `[0, a]` and 200 random scores; 2 or 3 texts, `n = 2, 3`, 4 values of `ε` | maximum equals the formula, difference at most `4e-16` |
| `ε = 11.51`, `37.83` at `δ = 1e-5` | bisection on the formula | 11.513, 37.835 |
| about 51 for 20 texts, `n = 2` | convolution of the loss, rounded down and up | 51.29, 51.33 |

Deterministic rules are enough: a randomised rule is a mixture of them, and the divergence is jointly convex.

## 6. Sentences with "exact", "least", "attained"

- Theorem C: both directions are in `isLeast_hiddenDelta`. The text says two times that the base law depends on `ε`. Correct.
- One base law: both directions are in `validFor_iff`; the maximum is in `isLeast_validFor_finite`.
- Trade-off: the bound and the equality are both in the file.
- Total variation: `abs_selectLaw_sub_le` and `exists_twoTexts_totalVariation`.
- Theorem D: both directions are in `isLeast_softLaw`. The neighbour relation is "the scores change arbitrarily inside `[0, a]`". The summary says this only through "scores `r, r'` with values in `[0, a]`". See M2.
- "No pure DP" is a statement about the class. For one finite base law a large `ε` can be valid with `δ = 0` (masses 0.3 and 0.7, `n = 2`, `ε = 3`). The text says "for the class". Correct.

**Example for M2.** `n = 2`, `s = 1/2`, `a = 4`, each score changes by at most `d = 0.1`. The known bound gives pure `0.2`-DP. The bound of Theorem D at `ε = 0.2` is at least `0.7410 - 1.2214 · 0.2590 = 0.425`.

## 7. Papers

- **2302.04658** (HTML of v3). A selection rule is any random index in `[n]` that depends in any way on the samples. Lemma 29: the density of the selected sample is at most `n`. Its proof shows the event form `n μ(A)`. The file describes this correctly.
- **2608.26324** (v1). The sentence of the file about the abstract is correct. But Algorithm 1 is exactly the softmax rule of Theorem D: independent candidates from a public model, Gumbel noise of scale `σ`, only the selected text is returned.
  Theorem 3.1 gives `ε`-DP for `σ = 2Δ/ε`. The proof fixes the candidates and uses post-processing. The paper says itself that the method is algorithmically the same as Soft Best-of-n (Remark 3.5). The referee report names Theorem 3.1 in its table, but the file does not.
- **2505.03156** (HTML). Definition 2 is the softmax rule. A text search of the page finds no privacy content. The referee report lists this paper as not opened.
- The text calls the result "a simple exact answer" and not more. Correct.
- My web searches for the formula, for the trade-off curve and for softmax selection with hidden candidates found no earlier source. Search engines read formulas badly, so this is weak evidence.

## 8. Not checked

- Textbooks on Lehmann alternatives; code repositories; papers that are only PDF files.
- 2608.26324 and 2302.04658: I read the relevant parts and searched the full text by keywords. I did not read all pages.
- The approximation error of the convolution for 20 texts is only bracketed by rounding, not proved.
