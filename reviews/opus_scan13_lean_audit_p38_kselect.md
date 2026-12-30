# Independent audit of a Lean file, round 13, part p38_kselect (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The work belongs to round 15; the title and the file name keep the numbering of round 13. The files in `scratch/` (including the reviewer's own check files), the brief, the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

File: `DPLean/Prediction/SubsetSelectionOrderTwo.lean` (707 lines). Not edited.

## Verdict: PASS WITH TEXT FIXES

No theorem statement and no proof must change. All problems are in the module docstring.

| No. | Place | Severity | Problem | Fix |
|---|---|---|---|---|
| 1 | "Numerical comparison", last sentence | moderate | "At `k = 2` the bound of this file is sharp only in the limit" is false. At `m = 3` the bound is equal to the exact value for every `t` (I proved this as a Lean `example`). At `m = 2` both are zero. | Replacement 5 |
| 2 | Results, `pair_comparison` | moderate | The text calls `2 * log (pairFactor m (cosh t))` the exact value for each `m ≠ 3`. The earlier file proves it exact for even `m ≥ 4` and (value zero) for `m = 2`. For odd `m ≥ 5` it is only an upper bound, strict for `t > 0` by its `pairSum_eq_iff`. | Replacement 1 |
| 3 | "Source and scope", "Numerical comparison" | moderate | "Every experiment of the paper uses `k = 2`" and "the paper does not run them" are not exact. Appendix G gives times per token at `k = 4, 8, 16`, and a judge preference between `k = 2` and `k = 4`. All printed totals of ε are for `k = 2`, order two. | Replacements 3, 4 |
| 4 | "Numerical comparison" | minor | A reader cannot reproduce the table. Order, length, block size, δ and the conversion are missing. | Replacement 4 |
| 5 | Proof sketch | minor | The factor `k + 1` is missing: the sum over the first chosen position is `(k + 1)` times the sum of degree `k + 1`. The step that removes two positions is missing. "Differ in at most `min k (m - k)` positions" is unclear: the symmetric difference can have twice that size. | Replacement 2 |
| 6 | "Prior work" | minor | "Follow easily from these" is not right for the pointwise constant, which comes from a separate counting argument. The one-step constant is also the classical inequality of Cassels. The known bounded-range bound already gives a part of the gain, and the text does not say so. | Replacement 6 |

No serious problem.

## 1. Compilation, axioms, origin

- The file compiles once with no output, exit code 0 (8 s).
- `#print axioms` for all 11 public theorems (`E_eq`, `E_orderTwo`, `E_orderTwo_min`, `subset_positive`, `subset_moment`, `subset_privacy_k`, `subset_privacy`, `subset_pure`, `pure_approach`, `subset_pure_isLUB`, `pair_comparison`): only `propext`, `Classical.choice`, `Quot.sound`.
- No `sorry`, `native_decide`, `admit`, or added axiom.
- 13 public declarations (2 definitions, 11 theorems); 27 private ones.
- `diff` of the code after the docstring against the proof file: one block of 91 lines is missing, the last section "Counting positions in one class" (and what follows it). There is no other code difference. The kept part compiles alone, so it uses no removed declaration.
- Names: a test file that imports a compiled copy of this file together with `PairSelectionOrderTwo`, and opens both namespaces and `ReversedRanking`, resolves `E`, `pairSum`, `pairFactor`, `subsetLaw` with no ambiguity. `E` is a short name, but it is inside `DPLean.SubsetSelection`.

## 2. Definitions

- `E s k v = ∑_{z ⊆ s, |z| = k} ∏_{i ∈ z} v_i` (`E_eq`, no hypothesis). It is 1 for `k = 0` and 0 for `k > |s|`.
- `SubsetOut m k`: the subsets of `{0, …, m-1}` with exactly `k` elements.
- `subsetWeight w σ z = ∏_{i ∈ z} w(σ i)`. `subsetLaw w k σ z` is this number divided by its sum over all `z`. The third argument is a permutation (a ranking in the earlier file). `1` is the identity. So `subsetLaw w k 1` is the law "probability proportional to the product of the weights".
- `IsLaw p`: all values are at least 0 and the sum is 1. `finRenyiMoment α p q = ∑ p^α q^(1-α)`. `finRenyiDiv α p q = log(moment)/(α-1)`. At order two it is `log ∑ p²/q`. All laws here are positive, so there is no junk value.
- I proved in Lean that `E univ 2 v = pairSum v` for `m = 4`. The two files use the same object.

## 3. `E_orderTwo`, `E_orderTwo_min`

Statement: `s` finite, `k ≤ |s|`, `w_i > 0`, `l > 0`, `R ≥ 1`, `l ≤ r_i ≤ R l` (for all `i` of the index type, not only in `s`; this costs nothing, because values outside `s` can be chosen). Then `E_k(w r²) E_k(w) ≤ C^n E_k(w r)²` with `C = (1+R)²/(4R)`, and `n = k` or `n = min(k, |s|-k)`. The subtraction is safe because `k ≤ |s|`. For `k = 0` or `s` empty both sides are 1. For `R = 1` there is equality. For `k = |s|` the second form has exponent 0, and it is an equality.

My tests (exact enumeration of subsets):
- 39,600 random cases, `m = 1..8`, all `k = 0..m`, `log R ∈ {0, 0.01, 0.3, 1, 2, 5}`. They include endpoint factors, two-class weights and very unequal weights. The largest `log(left/right)` is `2·10⁻¹⁴` for both exponents: rounding, no violation.
- Optimiser (12 starts for each `m = 2..7`, `0 < k < m`, `t ∈ {0.1, 1, 3}`): no excess.

Largest value found divided by the bound, exponent `min(k, m-k)`:

| m, k | t = 1 | t = 3 |
|---|---|---|
| any m ≤ 7, k = 1 or m-1 | 1.0000 | 1.0000 |
| 4, 2 | 0.6926 | 0.8136 |
| 5, 2 | 0.7547 | 0.8551 |
| 6, 2 | 0.8183 | 0.8954 |
| 6, 3 | 0.6195 | 0.7364 |
| 7, 3 | 0.6744 | 0.7833 |

So the bound is attained for `k = 1` and `k = m-1`. It is not attained for `1 < k < m-1` in this search. The file does not claim attainment at order two. For fixed `k` the ratio goes to 1 as `m` grows (`k = 2`, `m = 2000`, `t = 1`: 0.99956). So no smaller power of `C` than `k` holds for all `m`. The plain exponent `k` is weak for `k > m/2`; at `k = m` the true value is zero.

## 4. `subset_positive`, `subset_moment`

- `subset_positive`: for `k ≤ m` and positive weights the law is normalized and positive at each output. Correct.
- `subset_moment`: for positive `w` and any real `r`, `∑ P²/Q = E_k(w r²) E_k(w) / E_k(w r)²`. It needs neither `k ≤ m` nor positive `r`. If `E_k(w r) = 0`, Lean reads both sides as 0. If `r` has signs, `P` is not a law, but the identity holds. For `k > m` there is no output and both sides are 0. The text puts this theorem under `k ≤ m`; that says less, not more. The direct moment and the formula differ by at most `7·10⁻¹⁴` in my cases.

## 5. `subset_privacy_k`, `subset_privacy`

For `k ≤ m`, `w_i > 0`, `l > 0`, `t ≥ 0`, `l ≤ r_i ≤ e^t l`: with `P` the law of `w r` and `Q` the law of `w`, both `D₂(P‖Q)` and `D₂(Q‖P)` are at most `2 k log cosh(t/2)`, and at most `2 min(k, m-k) log cosh(t/2)`. The cast is of the natural number `min k (m-k)`, and it is safe. For `k = 0` and `k = m` the bound is zero, which is right: there is one output.

Both directions were computed from the enumerated laws in the 39,600 cases. The largest excess is `3·10⁻¹⁴`, which is rounding.

Non-vacuity in Lean (compiles): `subset_privacy` at `m = 4`, `k = 2`, `w = (1,2,3,4)`, `r = (1,2,2,1)`, `l = 1`, `t = log 2`.

## 6. `subset_pure`

For each output `z` and `C = R^min(k, m-k)`: (a) `P(z) ≤ C Q(z)`; (b) `Q(z) ≤ C P(z)`; (c) for `R > 1`, `0 < k < m` both are strict; (d) for `k = m`, `P(z) = Q(z)`. `k ≤ m` is not a hypothesis; it follows from the existence of `z`.

- (a), (b): largest excess `2·10⁻¹⁴` in the 39,600 cases.
- (c): 4,000 cases in exact fractions, `m = 2..7`, very unequal weights, also with all factors equal: no violation. If all factors are equal then `P = Q < C Q`, so the claim is trivially right. (In floating point, 4 cases with extreme weights came within `10⁻¹²` of equality; the exact test settles this.)
- (d): correct, there is one output.

## 7. `pureRatios`, `pure_approach`, `subset_pure_isLUB`

- `pureRatios z l R` is the set of all `P(z)/Q(z)` at one fixed output, over all positive weights and all factors in `[l, R l]`.
- `pure_approach`: for `l > 0`, `R ≥ 1` a sequence in this set tends to `R^min(k, m-k)`. Its weights are `1/(n+1)` on `min(k, m-k)` positions of `z` and 1 elsewhere. Its factors are `R l` there and `l` elsewhere.
- `subset_pure_isLUB`: this number is the least upper bound of the set, and also of the set of inverses, for each fixed `z`, `l`, `R`.
- Edge cases. For `k = 0`, `k = m`, `m = 0` or `R = 1` the constant is 1 and each ratio is 1, so the statement is trivially true. For `k > m` there is no `z`. I instantiated `(m, k) = (0,0), (5,5), (5,0), (5,3)` in Lean; the last one gives `7²` for `R = 7`.

Numbers for `R = 3`, small weight `10⁻¹, 10⁻³, 10⁻⁶`:

| m, k | target | ratios |
|---|---|---|
| 6, 2 | 9 | 7.219, 8.976, 8.99998 |
| 6, 3 | 27 | 11.85, 26.52, 26.9995 |
| 6, 5 | 3 | 1.800, 2.970, 2.99997 |
| 7, 4 | 27 | 10.17, 26.37, 26.9994 |

## 8. `pair_comparison`

For `m ≥ 2`, `t ≥ 0`: the value of the pair file is at most `2 min(2, m-2) log cosh(t/2)`. The direction is right.

- `m = 2`: both sides are 0. `m = 3`: both sides are equal, `log((1 + cosh t)/2) = 2 log cosh(t/2)`.
- `m ≥ 4`: the proof uses `pairFactor m ≤ pairFactor (2m)`. The number `2m` is even and at least 4, so the pair value at `2m` is the divergence of a real pair of laws. The bound of this file at `2m` has the same factor 2. This is sound, also for odd `m`.
- Numerical, `m = 2..50`, `t ∈ {0, 0.01, 0.1, 0.5, 1, 2, 5, 20}`: the smallest difference is `-4·10⁻¹⁶` (rounding). At `t = 1`: 0.3328 against 0.4805 for `m = 4`; 0.4717 against 0.4805 for `m = 50`.

## 9. The module docstring

- First paragraph: correct. "All weights" means all positive weights and all factors in the interval.
- Modelling table: correct.
- `E`, `E_orderTwo`, `E_orderTwo_min`, `subset_positive`, `subset_privacy_k`, `subset_privacy`, `subset_pure`, `pure_approach`, `subset_pure_isLUB`: agree with Lean. `subset_moment`: Lean proves more (section 4).
- "Not attained for `0 < k < m`, `R > 1`": follows from `subset_pure`, part (c).
- `pair_comparison`: problem 2.

Proof sketch against the file:

| Sketch | File | Result |
|---|---|---|
| Log-concavity | `E_inner`, by induction on the set | agrees |
| Monotone quotient, factor range | `E_change`, `E_ratio`, `E_ratio_bound`, with `l` and `R l` in place of the minimum and maximum | agrees |
| Sum over the first position | `sum_pick`: `∑ w_i E_k(without i) = (k+1) E_{k+1}` | factor missing |
| Range of the quotients | `pick_range`, `pick_cross`: remove the two positions `i`, `j` | step missing. My test: 4,000 cases, largest range divided by `R` is 1.0000 |
| One-step constant, induction | `one_pick`, `E_orderTwo` | agrees |
| Complement, reverse direction | `E_complement`, `E_orderTwo_min`, `privacy_of_E` | agrees |
| Pointwise bound | `subset_factor_le`, `pure_dir` | wording unclear |

The source (arXiv 2612.33609v1, HTML page; one version, 20 December 2026). I read it through a page tool that restates the text.

- Equation (16): one joint draw from all `k`-subsets of the eligible positions, with scores averaged over the set. This gives product weights. Confirmed.
- Lemma 3, equation (27): `min(ηΔ, αη²Δ²/8)`, fixed history and drafts, normalization 1, both directions. Confirmed.
- `t = ηΔ/k`: the factor of one position is `exp(η(s_i - a_i)/(2k))` with `|s_i - a_i| ≤ Δ`. So the log factors have range at most `ηΔ/k`. Confirmed.
- Section VIII says "Tighter accounting remains open"; it gives no precise problem. Confirmed.
- Order two in all numbers: confirmed. "Every experiment uses `k = 2`": not exact (problem 3). Appendix G reports 125, 59, 25 and 12.6 ms per token for `k = 2, 4, 8, 16`.
- The pure bound `ηΔ` becomes `ηΔ min(1, (m-k)/k)`, smaller only for `m < 2k`: correct, because `t min(k, m-k) = ηΔ min(1, (m-k)/k)`.
- Adjacency is a document against its own public redaction. The docstring did not say this; Replacement 3 adds it.

The table. "Total ε of the paper's accounting" means: order 2, length 896, blocks of 64, so 14 blocks; in each block `m = 64, 64-k, …, k` eligible positions. A step costs `2mβ` plus the selection term; the step with `m = k` has no selection term. Then `ε = ρ + log(1/2) - log(2δ)` with `δ = 10⁻⁶`, which adds 12.429. Here `Δ = 0.070887` and `ηΔ = 2.1266`. My own program:

| k | printed | this file | exact | known bounded-range bound |
|---|---|---|---|---|
| 2 | 798.80 | 542.70 | 531.14 | 727.19 |
| 4 | 402.18 | 223.42 | 216.14 | 367.53 |
| 8 | 203.87 | 106.88 | 103.81 | 187.70 |

The exact column was computed in two ways: the closed form for even `m`, and a search over two-class weights. They agree. All entries of the docstring are right. The numbers do not follow from the docstring alone (problem 4). The value for `m = 2000`, `t = 1` is 0.480244 against 0.480458: right. The sentence around it is wrong (problem 1).

Theorem 26 of arXiv 2510.25746: a bound at every order `α > 1` for a mechanism of bounded range, with a tightness statement. At `α = 2` it gives `log((1+R)²/(4R)) = 2 log cosh(t/2)`. I derived this; the page does not print the case `α = 2`. The docstring is right.

## 10. Comparison with the brief

- Target 1: complete, also for `k = 0`. Target 2: complete, with positivity (`subset_positive`).
- Target 3: complete.
- Target 4: complete, and stronger than asked: a limit statement and a least upper bound at each fixed output, for each direction separately, for each `l`.
- Target 5: complete as an inequality. The equality at `m = 3` is not stated as a theorem.
- Target 6 (all orders): not done, and the file does not claim it.
- Docstring requirements: met, except for the points in the table of problems. The brief itself has the sentence "every experiment of the source uses `k = 2`", so problem 3 comes from there.
- I read the brief, which contains most of the referee report, directly after the Lean file and in the same step. My numerical programs are independent of it.

## 11. Prior art

| Item | Status | Depth |
|---|---|---|
| (i) order-two bound for general `k` | FOLLOWS EASILY from the one-step constant with a chain over the picks; the statement itself: NOT FOUND. `k = 1` is KNOWN (inequality of Cassels, weighted form of Pólya-Szegő; also Theorem 26 of 2510.25746). `k = 2`: PARTLY KNOWN, the earlier file of the library is sharper there | a small useful bound |
| (ii) exponent `min(k, m-k)` | FOLLOWS EASILY (complement); NOT FOUND | a remark |
| (iii) pointwise constant and sharpness | FOLLOWS EASILY (counting); NOT FOUND | a remark |

I do not expect that people in the field would cite this file on its own. It is a clean step in an accounting.

Searches of 30 December 2026: private masked or diffusion decoding; exponential mechanism over `k`-subsets with product weights; conditional Poisson sampling; bounded range and top-`k`; inequalities of the Kantorovich and Cassels type for elementary symmetric sums. Nearest hits, seen as search results only: arXiv 2201.13376 (selection of `k`-subsets with another loss), 1905.04273 (bounded range, top-`k`), 2203.16100 (Rényi accounting for top-`k`), 1803.10141 (ratios of symmetric polynomials), math/0306352 (extensions of the Cassels inequality), 2507.04531 (token-level private inference). In the result summaries none has the statement of this file.

## 12. Wording rules

No "first" or "new" as a claim about results ("first chosen position" is harmless). No product name, web site name or local path. The text says that the paper's bound stays valid. No sentence says that the paper is wrong. After the replacements the statements about the paper are exact.

## Replacements

### Replacement 1

Old text:

```text
  and `t ≥ 0` the exact value of that file (`log ((1 + cosh t) / 2)` for `m = 3`,
  `2 * log (pairFactor m (cosh t))` otherwise) is at most the bound of this file.
```

New text:

```text
  and `t ≥ 0` the value of that file (`log ((1 + cosh t) / 2)` for `m = 3`,
  `2 * log (pairFactor m (cosh t))` otherwise) is at most the bound of this file.
  The value is the exact worst case for even `m` and for `m = 3`. For odd `m ≥ 5` it is
  an upper bound.
```

### Replacement 2

Old text:

```text
a factor in `[min r, max r]` when `w` is replaced by `w * r`. Write the sum of degree
`k + 1` as a sum over the first chosen position `i` of `w i` times the sum of degree
`k` on the other positions. The quotients of these terms for `w * r` and for `w` then
lie in an interval of ratio at most `R`. For numbers `p i / q i` in such an interval,
```

New text:

```text
a factor in `[l, R * l]` when `w` is replaced by `w * r`. The sum over `i` of `w i` times
the sum of degree `k` on the other positions is `k + 1` times the sum of degree `k + 1`.
Compare the terms of two positions `i` and `j` after both are removed from the set: the
quotients of the terms for `w * r` and for `w` lie in an interval of ratio at most `R`.
For positive `p i`, `q i` with all quotients `p i / q i` in such an interval,
```

### Replacement 2b

Old text:

```text
For the pointwise bound, two sets of size `k` differ in at most `min k (m - k)` positions.
```

New text:

```text
For the pointwise bound, let `z` and `y` be two sets of size `k`. At most `min k (m - k)`
positions of `z` are outside `y`, and the same number of positions of `y` is outside `z`.
So the products of the factors on `z` and on `y` differ by a factor of at most `R ^ min k (m - k)`.
```

### Replacement 3

Old text:

```text
Every experiment of the paper uses `k = 2` and order two. There
`PairSelectionOrderTwo.lean` already gives the exact worst case. So this file changes
no number of the paper beyond that earlier result. The pointwise constant improves the
```

New text:

```text
The paper compares a document with its own public redaction. All its printed totals of ε
use `k = 2` and order two. There `PairSelectionOrderTwo.lean` already gives the exact
worst case for even `m`. So this file changes no printed total beyond that earlier
result. The paper also reports running times for `k = 4, 8, 16`, without totals of ε for
these sizes. The pointwise constant improves the
```

### Replacement 4

Old text:

```text
(a formula that was checked numerically and is not in Lean). The rows `k = 4` and
`k = 8` are hypothetical settings; the paper does not run them.
```

New text:

```text
(a formula that was checked numerically and is not in Lean). The setting is order two,
896 tokens in 14 blocks of 64, and `δ = 10⁻⁶`. In a block `m` takes the values
`64, 64 - k, …, k`. A step costs `2 * m * β` plus the selection term, which is zero for
`m = k`. The conversion adds `log (1 / 2) - log (2 * δ) = 12.43`. With
`Δ = sqrt ((exp (2 * β) - 1) / (exp (2 * β) + 3)) = 0.0709` this gives `η * Δ = 2.127`.
The paper prints no total of ε for `k = 4` and `k = 8`; these two rows apply its
accounting to those sizes.
```

### Replacement 5

Old text:

```text
At `k = 2` the bound of this file is sharp only in the limit of many positions
(`m = 2000`, `t = 1`: 0.48024 against 0.48046).
```

New text:

```text
At `k = 2` the bound of this file is equal to the exact worst case for `m = 2` (zero) and
`m = 3`. For `m ≥ 4` and `t > 0` it is larger, and the difference tends to zero for many
positions (`m = 2000`, `t = 1`: exact value 0.48024, bound 0.48046).
```

### Replacement 6

Old text:

```text
bound in Theorem 26 of arXiv:2510.25746. The bound for general `k` and the pointwise
constant follow easily from these. We did not find them in the search of
30 December 2026. The importance of this file is small to medium.
```

New text:

```text
bound in Theorem 26 of arXiv:2510.25746. It is also the constant in the classical
inequality of Cassels, which is the case `k = 1` here. That theorem, applied to the whole
set with range `η Δ`, already gives the bound `2 * log (cosh (η Δ / 2))` for the
selection term. In the table above the totals would be 727.2, 367.5 and 187.7.
The bound for general `k` follows easily from the one-step constant by induction, and the
pointwise constant follows from a short counting argument. We did not find these two
statements in the search of 30 December 2026. The importance of this file is small to medium.
```

I applied all seven replacements with a script to a copy (each old text occurs exactly once). The copy compiles with no output, and its code is unchanged.

## Not checked

- The general-order formula of the referee (target 6), and a proof of the exact order-two value for `k > 2`. The column "exact worst case" stays numerical.
- The raw HTML of the two papers: my page tool gives a restatement, in two parts for the long paper.
- The related papers that appear as search results only.
- `lake build` was not run, by rule.
