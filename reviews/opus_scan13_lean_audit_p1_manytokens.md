# Independent audit of a Lean file, round 13, part p1_manytokens (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The files in `scratch/` (including the reviewer's own check files), the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict | Problems |
|---|---|---|
| `DPLean/Prediction/SpeculativeManyTokens.lean` (691 lines) | **PASS WITH TEXT FIXES** | No serious problem. T1 moderate (lines 68-69). T2 to T5 minor. T6 minor, in two other files. |

The theorems are correct in meaning and not vacuous. The file does not claim that its range is sharp. It is not sharp (Section 3).

## 1. Text problems and replacements

**T1 (moderate), lines 68-70.** The text calls "attainment with fewer than four vocabulary symbols" open.
It is settled for `ε ≥ T ε₀`, `ε₀ > 0`, `T ≥ 1`, by the hand argument that `SpeculativeDecoding.lean` already gives: with at most three symbols the one-token value at each `ε ≥ ε₀` is at most `t < V`.
So for `ε ≥ T ε₀` the value of `T` tokens is at most `1 - (1 - t)^T < R(T)`: the bound is not attained. My search with three symbols found exactly `t` (Section 4).
Also, "the least log level" is open only for `T ≥ 3`. For `T = 1` it is `ε*`, and for `T = 2` the library formula gives it.

Old:
```
Open here are the values for `T ≥ 3` below the proved ranges, attainment with
fewer than four vocabulary symbols and the least log level from which the value
equals `R(T)`. The results give no value for one specified pair of target laws.
```
New:
```
Open here, for `T ≥ 3`: the values below the proved ranges, and the least log level
from which the value equals `R(T)`. The proved ranges are sufficient. No theorem says
that they are the largest ranges. With fewer than four vocabulary symbols the file has only the
upper bound. For `T ≥ 1`, `ε₀ > 0` and `ε ≥ T ε₀` it is not attained there (hand argument: the
one-token value is then at most `t < V`, see `DPLean.Prediction.SpeculativeDecoding`).
The results give no value for one specified pair of target laws.
```

**T2 (minor), lines 36-37 and 358-359.** `many_tokens_ranges` holds for every natural `T`, but `(T-2)ε₀ + ε*` is a sufficient level only for `T ≥ 3`.
For `T = 2` it is `ε*`. There the value is larger than `R(2)` for `ε₀ = 1` (`0.7848 > 0.7647`). The docstring of the theorem calls both numbers "the sufficient log levels".

Old (358-359): `/-- The sufficient log levels for positive `ε₀`. The comparison is algebraic for any` / `` `T`, and the two sufficient conditions apply together for `T ≥ 3`. -/``
New: ``/-- The order of the two log levels, for positive `ε₀`. The comparison is algebraic for every natural `T`. The level `b` is sufficient for each `T`, the level `a` only for `T ≥ 3`. The number `c` is larger than `2`. -/``
Add after "`1 + ε₀/(ε₀ - ε*)`." in line 37: "The first level is known to be sufficient only for `T ≥ 3`."

**T3 (minor), lines 41-44.** The text does not say how much the iteration gives, and does not mark strictness as unproved. `iterationThreshold_le` proves only `≤`. Add after line 44:
```
  Numerical (not in Lean): the threshold is strictly smaller than both on the grid that was
  tested (14 values of `ε₀` from `0.01` to `6`, `T = 3, …, 6`).

  | `ε₀` | `T` | threshold | `(T-2)ε₀ + ε*` | `T ε*` | `R(T)` |
  |---|---|---|---|---|---|
  | `0.1` | `10` | `0.0769` | `0.8428` | `0.4281` | `0.5481` |
  | `0.3` | `5` | `0.3403` | `1.0792` | `0.8959` | `0.6668` |
  | `1` | `3` | `1.5339` | `1.7816` | `2.3449` | `0.8858` |
  | `1` | `8` | `2.7166` | `6.7816` | `6.2530` | `0.9969` |
```

**T4 (minor), lines 73-77.** The paragraph has no date, no status words, and omits two sources that the older files name. Replace by:
```
Adaptive composition of dominating pairs is KNOWN: arXiv 2106.08567v3, Theorem 10. The form
`1 - (1 - δ)^T` for adaptive steps is KNOWN from optimal composition, arXiv 1311.0776v4,
Theorem 3.3. Side channels of speculative decoding are KNOWN: arXiv 2411.01076, without
differential privacy. The joint law of a public draft and the output, relative to a public
reference, appears in arXiv 2610.38126v1, Proposition 3.2. We did not find the many-token value
in the stated range or the recursion for neighbouring laws in the sources that we examined
(29 December 2026).
```
(Theorem 3.3 of 1311.0776v4 is quoted from the older library file. I read only the abstract page.)

**T5 (minor), line 61.** "over a finite family of events": the maxima run over the opening observations, each with its continuation event.
New: "The proof takes three maxima over the finite set of opening observations and interpolates".

**T6 (minor, other files; not edited).**
- `SpeculativeAccount.lean`, "Limits", item `T ε*`: "This also gives some smaller levels for `T ≥ 3`, by basic composition with the one-token bound (hand argument, not in Lean)." Add: "`DPLean.Prediction.SpeculativeManyTokens` proves smaller levels for `T ≥ 3`."
- `SpeculativeDecoding.lean`, "Limits": "Two later files have more." New: "Three later files have more." Add to that list: "`DPLean.Prediction.SpeculativeManyTokens`: the value `1 - (1 - V)^T` for `T ≥ 3` and `ε ≥ (T-2) ε₀ + ε*`, and from a smaller level that is defined by recursion."
- "The complete curve for `T ≥ 3` is open" stays true in both files.

## 2. The theorems in plain mathematics

Notation: `E = e^ε₀`, `t = tanh(ε₀/2)`, `V = draftCost ε₀`, `s = crossLevel ε₀`, `ε* = log s`, `R(T) = 1-(1-V)^T`, `F_T(u)` = supremum of the values at `u = e^ε`. Always `ε₀ ≥ 0`.

**The set of values.** `adaptiveValues C T ε` is the set of `P(S) - e^ε Q(S)`, where `P, Q` give a conditional law for every history, each pair `(P h, Q h)` is in `C`, and `S` is any set of transcripts.
For `C = draftPairs Ω ε₀` the pair is `(draftView p q, draftView p' q)` with laws `p, p', q`, one `q` for both sides, and `RatioAdj ε₀ p p'`. The history contains output, accept bit and rejected draft.
So it is the set over all deterministic adaptive choices with fixed `T`, as the docstring says. Laws at unreachable histories must also be admissible. This is no restriction.

- **`many_tokens_step`.** Any finite vocabulary, any `n ≥ 0`, any real `ε`. If `F_n(u) ≤ B ≤ 1`, `F_n(u/E) ≤ L` and `L ≥ B`, then `F_{n+1}(u) ≤ max(B+(1-B)V, t+(L+B)/(E+1))`. No lower limit on `u` is needed: the proof uses the one-token divergences only at levels `1` and `E`. This is more than the brief asks (it asks for "the range where it is valid").
- **`three_tokens_le`, `many_tokens_le`.** Any finite vocabulary, `T ≥ 3`, `e^ε ≥ E^(T-2) s`: `F_T ≤ R(T)`. In Lean `T - 2` is natural subtraction, harmless because `T ≥ 3` is a hypothesis.
- **`isGreatest_three_tokens`, `isGreatest_many_tokens`.** The same with at least four symbols: the maximum exists and is `R(T)`. Membership is proved with `exists_draftView_adaptive_ge`.
- **`many_tokens_ranges`.** For `ε₀ > 0` and natural `T`, with `a = (T-2)ε₀+ε*`, `b = Tε*`, `c = 1+ε₀/(ε₀-ε*)`: `a<b ⇔ T<c`, `a=b ⇔ T=c`, `b<a ⇔ c<T`. Here `T - 2` is a subtraction of real numbers. By hand: `a-b = (T-1)(ε₀-ε*) - ε₀`, and `ε₀-ε* > 0`. The denominator is not zero. For `T = 0, 1, 2` always `a < b` and `T < c` (`c > 2` because `0 < ε* < ε₀`), so the statement is true there and has no content.
- **`many_tokens_ranges_zero`, `_example`.** Correct. For `E = 4/3`: `r = 1/2`, `s = 32/27`.
- **`iterationExcess`, `iterationThreshold`.** The definition is what the docstring says. Threshold `0` at `T = 0`. At `n+1` it is the infimum over `z ≥ 0` with `e^z ≥ s^(n+1)`, or `n+1 ≥ 3` and `e^z ≥ E^(n-1) s`, or `z ≥` the threshold for `n` and `excess_n(z-ε₀) ≤ (V-t)(E+1)(1-V)^n`. The set is nonempty and bounded below, so `sInf` has no junk value.
- **`iterationThreshold_le`.** `T ≥ 3`: threshold `≤ min(Tε*, (T-2)ε₀+ε*)`. Not strict in Lean.
- **`iterated_tokens_le`, `isGreatest_iterated_tokens`.** For every `T ≥ 0` and `ε ≥` threshold, the bound, and with four symbols the exact value. With `iterationThreshold_le` this contains `isGreatest_many_tokens`.

**Vacuity.** No hypothesis is equivalent to a conclusion. For the empty vocabulary `draftPairs` is empty, so the upper bounds are empty statements there (Lean `example`). For one to three symbols they are true, but see T1.

**Lean checks.** The file compiles with no output. Nine main theorems (all except `three_tokens_le` and `many_tokens_le`, which the `IsGreatest` theorems use) have only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `axiom`, `native_decide`, `admit`.
Examples compile for `Fin 4`, `ε₀ = 1`: `T = 3, ε = 2`; `T = 5, ε = 4`; the set is nonempty; and the closed theorem follows from the iterated one.

**Against the brief.** Items 1 to 4 are all delivered. The step has no level `uE` as a hypothesis (it follows by monotonicity) and no range. The numerical table of the referee report is not in the docstring (T3).

## 3. Is the range sharp? No.

Method: `F_T(u) = sup over first pairs of Σ P(o) F_{T-1}(u Q(o)/P(o))`, with `F_1` the exact one-token curve. I searched first pairs with 3, 4 and 5 symbols by an evolution search, and used a library of extremal pairs and their exchanges.

*Check of the method, `T = 2`.* In the proved range the search never exceeds the library formula. Its distance is at most `7·10⁻⁹` at most points, and up to `3·10⁻⁴` where the pair for `V` is optimal.

*`T = 3`.* In the proved range the largest value found equals `R(3)` to `10⁻¹⁵`. Below it:

| `ε₀` | `R(3)` | strategies with a value `> R(3)` exist up to `ε =` | `iterationThreshold` | `ε₀+ε*` | `3ε*` |
|---|---|---|---|---|---|
| 0.1 | 0.212034 | 0.0428 | 0.0514 | 0.1428 | 0.1284 |
| 0.5 | 0.658494 | 0.4692 | 0.5467 | 0.8391 | 1.0173 |
| 1 | 0.885829 | 1.2012 | 1.5339 | 1.7816 | 2.3449 |
| 2 | 0.990642 | 3.2998 | 3.5524 | 3.7358 | 5.2075 |

So the least level for `T = 3` is between columns 3 and 4 (numerical). The range `(T-2)ε₀+ε*` is not sharp: the iterated theorem goes lower. Whether the iterated threshold is sharp is open.

*A lower limit (hand argument, not in Lean).* The least level does not decrease with `T`. The pair for `V` has an outcome with `P = Q = (1-r²)/(2-r²) > 0`. Take it first; then `F_{T+1}(u)-R(T+1) ≥ (1-r²)/(2-r²)·(F_T(u)-R(T))`. So for `ε₀ = 1` and `T ≥ 3` the least level is at least the two-token level `1.2014`.

*The step.* With the values found for `F_2` and `F_3` on 800 levels, also `u < 1`, the largest violation is `1.1·10⁻¹⁶` (rounding). Because these are lower bounds of `F_2`, this is a plausibility test, not a proof. The proof is in Lean.

## 4. Other numbers

- *Full transcripts, `T = 3`, `ε = ε₀+ε*`, `ε₀ ∈ {0.1, 0.5, 1, 2}`.* 150 random adaptive strategies each, best event: never above `R(3)`. The constant strategy with the pair for `V` gives `R(3)` to `10⁻¹⁵`.
- *Three symbols, one token, `u = E`.* Best of 40000: `0.04996, 0.24492, 0.46212, 0.76159`, equal to `t`; `V` is `0.07636, 0.30102, 0.51488, 0.78927`.
- *`many_tokens_ranges`.* 120 values of `ε₀` in `[0.05, 6]`, `T = 0, …, 59`: 7200 cases, no failure.
- *Threshold.* My own program gives `0.0769` (0.1, 10), `0.0405` (0.05, 30), `0.3403` (0.3, 5), `1.5339` (1, 3), `2.7166` (1, 8): all five entries of the earlier referee table. A second method (root of a closed expression, 40 digits) gives `1.533891` for (1, 3) and `1.201407` for (1, 2).
- *Strictness of `iterationThreshold_le`.* Strict in all 56 tested cases (`ε₀` from `0.01` to `6`, `T = 3, …, 6`). For example `0.0514 < 0.1284` for (0.1, 3).
- *The order of the closed ranges.* `c < 3` for `ε₀ ≤ 0.16`, so there `Tε*` is the better closed level for every `T ≥ 3`.

A note on my own work: the first version of my search covered only pairs with a ratio spread of `E` instead of `E²`, and did not reach the known values. I corrected it and ran it again. The numbers above are from the corrected version. The old outputs are in a subfolder `superseded`.

## 5. Prior art

| Statement | Status |
|---|---|
| Adaptive composition of dominating pairs | KNOWN, arXiv 2106.08567v3, Theorem 10 (checked in the HTML page; the conditions hold for every earlier output) |
| Form `1-(1-δ)^T` | KNOWN, optimal composition, arXiv 1311.0776 |
| Joint law of public draft and output against a public reference | KNOWN, arXiv 2610.38126v1, Proposition 3.2 (checked: one position, infinite Rényi divergence, additive total variation bound; no neighbouring data sets) |
| Accept pattern as a side channel | KNOWN, arXiv 2411.01076, abstract without differential privacy |
| `R(T)` for `ε ≥ (T-2)ε₀+ε*`, the step, the iterated range | NOT FOUND. The upper bound follows with moderate work from `draftView_mixture` and the two-token bound of the library. |

Searches also returned arXiv 2610.08678 (jailbreak security of speculative decoding), 2410.02016, 2507.02974 and 2507.04531 (private decoding). From abstracts and search results, none treats visible rejected drafts with differential privacy.

Depth: a small exact answer. It extends the range of a known value. The practical message (`δ` does not fall when `ε` grows) was already in the library.

## 6. Not checked

- The proofs line by line; Lean checks them. The proofs of the older files.
- The exact least level for `T ≥ 3`, and a proof that `iterationThreshold_le` is strict.
- `T ≥ 4` by direct search. Blocks of drafts and private drafts.
- arXiv 1311.0776 beyond the abstract page; the last part of the pages 2610.38126v1 and 2106.08567v3.
