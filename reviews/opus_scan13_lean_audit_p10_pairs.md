# Independent audit of a Lean file, round 13, part p10_pairs (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The files in `scratch/` (including the reviewer's own check files), the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. One theorem of the audited file (`pair_divergence_isGreatest`) was written by the reviewer and added after the review; Lean checks it.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict | Problems |
|---|---|---|
| `DPLean/Prediction/PairSelectionOrderTwo.lean` | **PASS WITH TEXT FIXES** | T1, T2 moderate; T3, T4, T5, T6 minor. No problem in a definition or a theorem. |

## 1. Compile and axioms
The file compiles alone with no output. I ran `#print axioms` for 14 of the 15 public theorems (`pairSum_formula` is `rfl` and was not included). They use only `propext`, `Classical.choice`, `Quot.sound`. There is no `sorry`, `axiom`, `native_decide` or `admit`.

## 2. Text problems and exact replacements

**T1 (moderate, line 16-25). HTML table in place of the Markdown table of the library.** Old text: the block from `<table>` to `</table>`. New text:

```
| Choice | Setting |
| --- | --- |
| Adjacency | The weights `w` against the weights `w * r` on the same finite set, with all factors in `[l, R * l]`. No data set is in Lean. |
| Observer | The selected unordered pair of positions only. The drafts are fixed. |
| Sampling | One draw of two distinct positions. The mass of a pair is proportional to the product of its two weights. |
| Construction | At even sizes `m ≥ 4`: `r = R` on half of the positions, `r = 1` on the other half, and `w = 1 / r`. |
```

**T2 (moderate, line 75-77). The prior art is not complete.** The bounded-range value was already in an earlier paper, arXiv 2510.25746v1, Theorem 26 (tight, for each order above 1). The docstring names only
Corollary 5 of arXiv 2610.19573v1. It gives neither the value nor the depth. Old text:

```
The result is partly known. Corollary 5 of arXiv 2610.19573v1 on posterior
sampling gives a bound from the range of a log likelihood ratio. We did not find
the sharp even-size product-weight formula in the sources searched.
```
New text:
```
PARTLY KNOWN; a small exact answer. The log likelihood ratio of two pair laws has range
at most `2*t`. For this range the sharp bound at order two over all laws is
`2 * log (cosh t)`. It is KNOWN: Theorem 26 of arXiv 2510.25746v1 (bounded-range
mechanisms) and Corollary 5 of arXiv 2610.19573v1 (posterior sampling), both at order
two. These sources do not treat pairs. The sharp product-weight formula for
even sizes: NOT FOUND in the search of 29 December 2026.
```

**T3 (minor, line 9-11). The headline has no theorem of its own.** It gives the "exact worst case" as a divergence. The file proves attainment only for `pairSum`. The divergence form follows from
`pairSum_attained`, `pair_divergence` and `pair_privacy`, so the headline is true. Best fix: add this theorem before the last `end` (it compiles in a patched copy of the file):

```
/-- For even `m ≥ 4` and `t ≥ 0`, the largest divergence of order two over all positive weights
and all factors in some interval `[l, exp t * l]`, `l > 0`, is `2 * log (pairFactor m (cosh t))`. -/
theorem pair_divergence_isGreatest (hm : 4 ≤ m) (he : Even m) {t : ℝ} (ht : 0 ≤ t) :
    IsGreatest {d | ∃ (w r : Fin m → ℝ) (l : ℝ), (∀ i, 0 < w i) ∧ 0 < l ∧
      (∀ i, l ≤ r i ∧ r i ≤ exp t * l) ∧ d = finRenyiDiv 2 (subsetLaw (w*r) 2 1) (subsetLaw w 2 1)}
      (2 * log (pairFactor m (cosh t))) := by
  have h2 : 2 ≤ m := by omega
  refine ⟨?_, ?_⟩
  · have hR := one_le_exp_iff.mpr ht
    obtain ⟨w, r, hw, hr, h⟩ := pairSum_attained (ι := Fin m) (by simpa using hm) (by simpa using he) hR
    have hr' : ∀ i, 1 ≤ r i ∧ r i ≤ exp t * 1 := fun i => by
      rcases hr i with e | e <;> simp [e, hR]
    have hp : ∀ i, 0 < r i := fun i => one_pos.trans_le (hr' i).1
    refine ⟨w, r, 1, hw, one_pos, hr', ?_⟩
    have hZ := pairSum_pos (v := w*r) (by simpa using h2) fun i => mul_pos (hw i) (hp i)
    have hF := pairFactor_pos h2 t
    rw [pair_divergence h2 hw hp, h, Fintype.card_fin, ← exp_neg, ← cosh_eq,
      log_mul (by positivity) (by positivity), log_pow, log_pow]
    push_cast
    ring
  · rintro d ⟨w, r, l, hw, hl, hr, rfl⟩
    exact (pair_privacy h2 hw hl ht hr).2.2.1
```
Then add to Results, before the line of `pairFactor_log_le`:
```
* `pair_divergence_isGreatest` gives the exact worst case for the divergence on `Fin m`,
  for even `m ≥ 4` and `t ≥ 0`.
```
If the theorem is not added, add this sentence after line 12: ``The divergence form of attainment follows from `pairSum_attained` and `pair_divergence`; it is not a separate theorem.``

**T4 (minor, line 72). The order is missing.** `min (2*t) (t^2)` is Lemma 3 only at order two; the general term is `min (η Δ) (α η² Δ² / 8)`.
Old: `Lemma 3 gives `min (2*t) (t^2)``. New: `At order two, Lemma 3 gives `min (2*t) (t^2)``.

**T5 (minor, line 67). "This gives no patient-level adjacency."** The meaning is right, but the paper mentions the records of one patient as an example of a group of sensitive tokens in its attack game. A more precise text:
`This is not a relation between data sets that differ in the records of one patient.`

**T6 (minor, line 82-84). Odd sizes.** The text is correct but can say more, because `pairSum_eq_iff` excludes equality at odd sizes. Old: `The sharp value at odd sizes above
three is outside the result.` New: `At odd sizes above three and for `R > 1` the bound is strict, by `pairSum_eq_iff`; the sharp value there is outside the result.`

A patched copy with T1 to T4 and the new theorem compiles with no output. T5 and T6 change only comment text and were not compiled.

## 3. Statements in plain mathematics
`Z(v) = Σ_{i<j} v_i v_j`, `F_m(y) = 1 + (m-2)/(2(m-1)) (y-1)`, `Y = (R + 1/R)/2`.

| Theorem | Statement |
|---|---|
| `pairSum_le` | `m ≥ 2`, `w > 0`, `l > 0`, `R ≥ 1`, `l ≤ r_i ≤ R l`: `Z(wr²) Z(w) ≤ F_m(Y)² Z(wr)²` |
| `pairSum_attained` | even `m ≥ 4`, `R ≥ 1`: some `w > 0` and `r ∈ {1,R}^m` give equality |
| `pairSum_eq_iff` | `m ≥ 4`, `R > 1`, the same hypotheses: equality iff `r = R l` on exactly half, `r = l` on the rest, and `w r` is constant |
| `pairSum_two`, `pair_privacy_two` | `m = 2`: identity for all real `w, r`; divergence 0 for positive `w, r` |
| `pairSum_three_le`, `_attained` | `m = 3`: the sharp multiplier is `(1 + Y)/2` |
| `pair_isLaw` | `m ≥ 2`, `w > 0`: the pair law is nonnegative and sums to 1 |
| `pairMoment_formula`, `pair_divergence` | `Σ P²/Q = Z(wr²) Z(w) / Z(wr)²`, and `D₂(P‖Q)` is its logarithm |
| `pair_privacy` | `m ≥ 2`, `w > 0`, `l > 0`, `t ≥ 0`, `l ≤ r_i ≤ e^t l`: both second moments are at most `F_m(cosh t)²`, both `D₂` at most `2 log F_m(cosh t)` |
| `pairFactor_log_le` | `m ≥ 2`, `t ≥ 0`: `2 log F_m(cosh t) ≤ min(2t, t²)` |
| `pairFactor_mono`, `pairFactor_log_mono` | `2 ≤ m ≤ n`, every real `t`: monotone in the size |

**Definitions.**
- `pairSum` is defined by `((Σv)² - Σv²)/2`. The private lemma `inside_eq` proves that this is the sum of products over the subsets of size two. I also compared it with a direct pair sum.
- `subsetLaw w 2 1` is a function on the subsets of `Fin m` with exactly two elements. The third argument is the identity permutation. The mass is `w_i w_j / Σ w_a w_b`. There are `m(m-1)/2` outcomes (Lean check: 10 for `m = 5`).
- `finRenyiDiv 2 p q = log(Σ p² q^(-1)) / (2-1)`. This is `D₂`. Both laws are strictly positive here, so `q^(-1)` has no junk value.
- `pairFactor` has the denominator `2(m-1)` over the reals. There is no natural subtraction. The junk case `m = 1` is excluded by `m ≥ 2` in each theorem that uses it.

**Not vacuous.** Lean examples, all compiled: `pair_privacy` at `m = 5`, `w = (1,…,5)`, one factor `e`, `t = 1`; `pairSum_le` on five positions; `pairSum_attained` at `m = 64`, `R = 3`; `pairSum_three_attained` at `R = 3`;
`pair_isLaw` at `m = 4`; the divergence form with `IsGreatest`; strictness for odd `m ≥ 5` from `pairSum_eq_iff`.

**One direction and both directions.** For the extremal `(w, r)` only `D₂(wr‖w)` attains the bound. Example, `m = 4`, `R = 2`: the moments are `169/144` and `198/169 ≈ 1.1716`, and the bound is `169/144 ≈ 1.1736`.
The worst case of the other direction is also the bound, with the pair `(wr, 1/r)`. The docstring does not say the opposite.

**Proof sketch in the docstring.** Correct. The step to an endpoint is strict for at least three positions, as the text says.

**Against the brief.** All required and wanted targets are there. All optional targets are there too (`m = 2`, `m = 3`, monotonicity, maximisers). The upper bound is proved for all `m ≥ 2` (the brief asked for `m ≥ 4`), and `pairFactor_log_le` also for `m ≥ 2`.
Not in the file: the exact value at odd `m ≥ 5`, and the remark that the paper's mechanism attains the bound only at `κ = η/2`. The Limits section makes no attainment claim.

## 4. Numbers (own programs)
- Exact fractions, `m = 4, 6, 8, 10`, `R = 2, 7/3`: equality in the direction `(wr‖w)`.
- 60000 random cases, `m = 2,…,9`, `t` up to 8, both directions: no value above the bound.
- Annealed search over free `w` and `r`, 12 starts for each case. `D₂`:

| m | t | search | file's bound | exact odd value |
|---|---|---:|---:|---:|
| 4 | 1 | 0.33276859 | 0.33276859 | |
| 5 | 1 | 0.36261093 | 0.37072592 | 0.36261093 |
| 5 | 3 | 2.92604531 | 2.96337873 | 2.92604531 |
| 6 | 3 | 3.06384543 | 3.06384543 | |
| 7 | 3 | 3.11879233 | 3.12812467 | 3.11879233 |
| 9 | 6 | 8.96850532 | 8.97306812 | 8.96850532 |

The bound holds at odd sizes and is not sharp there. The odd value `(1 + u/(1+u) (cosh t - 1))²`, `u² = (1-1/a)(1-1/b)`, `a + b = m` balanced, is numerical here and not in Lean.
At `m = 3` the floating-point search was up to `7·10⁻⁸` above the exact value. A separate random test with 50 digits gave no value above it, so this is rounding.
- `pairFactor_log_le`: 80-digit arithmetic, `t` from `10⁻¹²` to about `3·10⁴`, seven sizes from 2 to `10¹²`: no violation. The largest ratio is `0.99996`, at large `t`. Near `t = 0` the ratio tends to `(m-2)/(2(m-1))`, which is below `1/2`.
- Total for `α = 2`, `k = 2`, `B = 64`, `L = 896`, `β = 0.01`, `η = 30`, `κ = 10`, `δ = 10⁻⁶` (`t = 1.063304`). I implemented Theorem 2 with its minimum and envelope:

| Selection term | One term, m = 64 | ε |
|---|---:|---:|
| printed `min(2t, t²)` | 1.13062 | 798.796 |
| known bounded-range value `2 log cosh t` | 0.96562 | 727.186 |
| limit `4 log cosh(t/2)` | 0.54053 | 542.698 |
| this file | 0.53299 | 531.144 |

All three numbers of the referee agree, and also `542.698`.

## 5. The paper and the mapping (HTML pages, read by me)

| Sentence of the docstring | Check |
|---|---|
| Definition 2: a document against its own redaction | Correct. The graph is a set of stars. See T5. |
| Algorithm 1, Eq. (16), `Δ_U = 1` | Correct. One draw, weight `exp(κ A(S) + η U(S)/(2 Δ_U))`; `A` and `U` are means over `S`. |
| Weights `exp((κ + η/2) a_i / 2)`, factors `exp(η (s_i - a_i)/4)` | Correct for `k = 2`: the mean gives the factor `1/2`. |
| `t = η Δ / 2` from Lemma 2 | Correct. The factor ratio is at most `exp(2Δ · η/4)`. |
| Lemma 3 gives `min(2t, t²)` | Correct at order two. See T4. Lemma 3 fixes the history and the candidates. |
| Term of Proposition 1 and Theorem 2 | Correct: the second term of Eq. (28). Theorem 2 takes the minimum with a second bound. |
| Commit size two and order two in the experiments | Correct, in all settings that I found. |
| "The paper's bounds stay valid" | Correct, and supported by `pairFactor_log_le`. |
| Corollary 5 of arXiv 2610.19573v1 | Correct: a bound from the range `b - a`. With `b - a = 2t` and order two it is `2 log cosh t`. |

The required scope statements are there: one term, fixed drafts, commit size two, order two, no sharp bound for the trajectory, and the adjacency.
Monotonicity in `m` is important for the use in Theorem 2: the real number of eligible positions can be odd or smaller than the public envelope. The file proves what is necessary for this.

## 6. Prior art and importance
- Bounded-range value at order two: **KNOWN** (arXiv 2510.25746v1, Theorem 26, and arXiv 2610.19573v1, Corollary 5). At order two both formulas reduce to `2 log cosh t` for range `2t` (my algebra; the second one also by program).
- Sharp formula for pairs with product weights: **NOT FOUND**. Searches: subset selection with product weights, conditional Bernoulli, k-DPP, elementary symmetric polynomials with Kantorovich-type inequalities, bounded range and top-k, the paper itself.
- Depth: **a small exact answer**. The proof is one-coordinate monotonicity plus Cauchy. It is not a result that the field would cite much.
- Practice: the total decreases by 34 % from the printed value and by 27 % from the known bounded-range value. Most of this gain comes from the simple limit `4 log cosh(t/2)`; the exact finite-size formula gives only 2 % more.
  A total of 531 still has no formal meaning. The result does not change the practical conclusion on the certificate.

## 7. Not checked
The proof scripts line by line (Lean checks them); the paper's own proofs of Lemma 1, Proposition 2 and Theorem 2; the other rows of its settings table; PDFs, OpenReview and citation lists; the prover's scratch files (not opened);
the referee's numbers for attainment by the paper's mechanism. Order of reading: the Lean file first, then the brief (which contains parts of the referee's proof), then the referee report after the Lean checks and the first tests. So my checks are not blind to the referee's formulas.
