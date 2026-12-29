# Independent audit of a Lean file, round 13, part p9_reference (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The files in `scratch/` (including the reviewer's own check files), the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict | Problems |
|---|---|---|
| `DPLean/Selection/FixedNoisyReference.lean` | **PASS WITH TEXT FIXES** | T1, T2, T3 moderate; T4, T5, T6, T7 minor. No problem in a definition or a theorem. |

## 1. Compile and axioms
The file compiles alone with no output. The three main theorems use only `propext`, `Classical.choice`, `Quot.sound`. There is no `sorry`, `axiom`, `native_decide` or `admit`.

## 2. The statements in plain mathematics
`H(a) = E[Φ((a + τZ)/σ)^T]`, `Z ~ N(0,1)`, `g = e^ε`.
`referenceProfile = max( sup_a [H(a+Δ) - g H(a)], sup_a [1 - H(a) - g(1 - H(a+Δ))] )`, `a` real.

1. `stopValues_isGreatest`. Hypotheses: `T ≥ 1`, `σ, τ, Δ > 0`, `ε ≥ 0`. Take all challenger scores `v ∈ ℝ^T` (the same on both sides), all events
   `A` of the `T + 1` outcomes, all real reference means `μ, ν` with `|μ - ν| ≤ Δ`. The largest value of `P_μ(A) - g P_ν(A)` is `referenceProfile T σ τ Δ ε`.
2. `oneCountValues_isGreatest`. Hypotheses: `K ≥ 2`, `σ, Δ > 0`, `ε ≥ 0`. Take all `n ∈ ℝ^K`, **any** coordinate `a`, and any `d` with `|d| ≤ Δ`. The noises are i.i.d.
   `N(0, σ²)`. The largest hockey-stick divergence of the winner is `referenceProfile (K-1) σ σ Δ ε`.
3. `referenceProfile_one`. Hypotheses: `σ, Δ > 0`, `ε ≥ 0`. For `T = 1`, `τ = σ` the value is `gaussProfile (Δ/(√2 σ)) ε`.

**Definitions.**
- `stopValues`: both directions are in the set, because `|μ - ν|` is symmetric and `P_μ` has the factor 1. An element is the gain of one event. The hockey-stick
  divergence of a pair is the maximum over `A`, so the greatest element is the largest divergence, that is, the smallest `δ` for this `ε`.
- `stopChance` uses the same number `μ + τz` as the threshold of all checks, and then integrates over `z`. This is one draw, kept fixed.
  It is an iterated integral. The file does not state it as the law of a joint experiment. By Fubini it is the same number.
- `stopTime c x` is the smallest `t` with `c t ≤ x t`, or `none`. `scoreLaw` is the product of `N(v t, σ²)`.
- `winnerDelta` is `Σ_j max(p_j - g q_j, 0)`. `winnerDelta_isGreatest` says that it is the maximum over events. `winProb` has strict inequalities; ties have probability 0.
- `OneCountAdj Δ n n'`: `n' = n + d e_a` for some `a` and `|d| ≤ Δ`. It is symmetric.
- `keepGap` and `replaceGap` are the two brackets above.

**Junk values.** None is reached. `peaks` proves for each of the two gaps: each value is at most the `⨆` (so the range is bounded above), the `⨆` is attained, and it is
strictly positive. So `referenceProfile > 0`. The hypotheses `T ≥ 1`, `K ≥ 2` remove the empty cases; `K - 1` does not underflow. `σ : ℝ≥0` has the hypothesis `0 < σ`.

**Not vacuous.** Lean `example`s in `scratch/night13/audit_p9_reference/Test.lean` (they compile): (1) at `T = 2`, all parameters 1, `ε = 0`, and at `T = 3, σ = 1/2, τ = 2, ε = 1`;
(2) at `K = 10, σ = 2, Δ = 1, ε = 1/2`; (3) at `σ = Δ = 1, ε = 0`; positivity in general; both ranges are bounded; an arbitrary coordinate with the change `-1`; an arbitrary event and
arbitrary challengers.

**`referenceProfile_one`.** The difference of two noisy scores has the standard deviation `√2 σ`, so `μ = Δ/(√2 σ)` is right. The proof uses the uniqueness of the
greatest element of `oneCountValues 2 σ Δ ε`, so it agrees with `oneCountValues_two_isGreatest` by construction. Numerical: `0.2763263902` (`ε = 0`) and `0.0396325930` (`ε = 1`), equal to the closed form.

**Against the brief.** The file proves all that the brief asks for, not only the minimum deliverable: both releases, both directions, attainment. It states
`T = 1` only for `τ = σ`. For general `τ` the value is `gaussProfile (Δ/√(σ²+τ²)) ε` (easy, not in the file).

## 3. Numbers (own programs)
Two quadrature rules (Gauss-Hermite; fine trapezoid), `mpmath` with 25 digits for the first line, Monte Carlo of the complete protocol with `4·10^6` runs for five values.

| Quantity | Value |
|---|---|
| `T = 9, τ = σ = 2, Δ = 1, ε = 0.5` (parameters from the brief) | keep `0.0348726871411` at `a = -0.21116`; replace `0.0304321646065` at `a = 5.19422` |
| The same, Gaussian mechanism on the reference alone | `0.0524403` (the exact value is 33.5 % lower) |
| `T = 2, τ = 1, σ = 0.5, Δ = 1, ε = 0`, formula | `0.3560884` |
| The same noises, winner, one challenger raised by 1 | `0.4640921` (Monte Carlo `0.4636`) |

**Brute force.** Maximisation over challenger scores, the reference change in `[-Δ, Δ]`, both directions, all events, for `T = 1, 2, 3` in eleven settings; the winner also for `τ = σ`.
The maximum agrees with the formula to all ten printed digits in each setting. No search value is higher. The maximum is reached by equal challengers.

**Which supremum is larger?** Grid of 1200 settings (`T ∈ {1,2,3,9,50}`, `σ, τ ∈ {0.5,1,2,5}`, `Δ ∈ {0.5,1,2}`, `ε ∈ {0,0.1,0.5,1,3}`), 1016 of them with a value above `1e-9`.
"Keep" is never lower than "replace" beyond rounding. They are equal for `ε = 0` (the two gaps are then the same expression) and for `T = 1` (symmetry). For `T > 1` and
`ε > 0` "keep" is strictly larger on the grid. So the order did not depend on the parameters. This is numerical, not proved. The `max` in the definition is correct and harmless.

**Comparison with the simple bound** `gaussProfile (Δ/τ) ε` (`Δ = 1`):

| Setting | exact | simple bound |
|---|---|---|
| `T = 2, σ = τ = 1, ε = 1` | 0.0584 | 0.1269 |
| `T = 9, σ = τ = 1, ε = 1` | 0.0854 | 0.1269 |
| `T = 9, σ = τ = 2, ε = 0.5` | 0.0349 | 0.0524 |
| `T = 99, σ = τ = 2, ε = 0.5` | 0.0425 | 0.0524 |
| `T = 2, τ = 1, ε = 0.5`, `σ = 2; 1; 0.5; 0.1` | 0.0626; 0.1506; 0.2088; 0.2371 | 0.2384 |

Smallest `σ = τ` for `(1, 1e-5)`: `2.638` (`T = 1`), `2.967` (`T = 2`), `3.348` (`T = 9`), `3.539` (`T = 99`); the simple bound needs `3.731`. So the
saving in noise is 29 %, 20 %, 10 %, 5 %. The gain disappears for many challengers (`tendsto_winnerProfile`, for `τ = σ`) and for small challenger noise. The docstring does not say this (T3).

## 4. Scope
**Where the hypothesis holds.**
- Winner theorem: a noisy plurality vote. One voter gives one vote and is added or removed. Exactly one count changes, and it can be any count. This is the best use. For integer counts the value is an upper bound.
- Stopping theorem: a baseline score or a threshold computed from a private set, and challenger scores from public or disjoint data that do not depend on the patient.
- All challengers move by one common amount and the reference does not move (or moves too): only the difference matters. It must be at most `Δ` in absolute value.

**Where it fails.** One patient is in the validation set on which all candidates are scored; the scores then move by different amounts. One moved vote changes two counts. The incumbent is replaced
during the window. A challenger was trained on the patient's data. A noisy score is also released.

**The counterexample.** The number is right. The description has a problem (T2). The example uses the winner rule with `σ ≠ τ`. No theorem of the file covers that release. With `τ = σ`, a change of one
challenger alone is **inside** `oneCountValues_isGreatest`, and the formula holds. So "the formula fails for unequal challenger changes" is too broad for the winner.
Examples inside the two proved settings (computed with two quadrature rules and Monte Carlo):
- Winner, `σ = τ = Δ = ε = 1`, `K = 4`: scores `(0, -2, 0, -2)` with the first as the reference; the two scores `-2` rise to `-1`. Divergence `0.0772`, formula `0.0675`.
- Stopping time, `T = 2`, `τ = 1`, `σ = 0.5`, `Δ = ε = 1`: reference mean `0`, challengers `(0.25, 1.25)` against `(1.25, 1.25)`. Divergence `0.1413`, formula `0.1019`.

I also confirm the referee's `0.4468` against `0.3605` (stopping time, `T = 3`).

**Proof text.** I compared each sentence of "Proof" with the lemmas (`powerTangent`, `products`, `stopTest`, `topShift`, `selectTest`, `otherDecrease`, `matchCurve`, `crossGap`, `bothBounds`, `peaks`).
Each sentence agrees with its lemma.

## 5. Prior art
Read as HTML through a page reader that answers questions.
- arXiv 2402.06137v2. Theorem 8: pure DP for the Gaussian noisy maximum, bounded queries. Theorem 10: a bound for each output (ex-post) for Gaussian Above Threshold with one threshold draw,
  bounded queries. Theorems 6 and 7: Rényi bounds. In the worst case of Theorem 8 all queries move, the winner against the others. No profile for one changed score. The sentence in the file is right, but it does not say "ex-post".
- arXiv 2402.06701v1. Theorem 3.2: the divergence of the noisy maximum is at most `m δ(ε)`. Theorem 3.3: `m^k δ(ε)` for `k` adaptive steps. Upper bounds; no claim that they are tight. The sentence in the file is right.
- arXiv 2506.12553v2, Theorem 2: the private argmax has the guarantee of the full noisy vector, for each number of candidates. It is the published form of the simple bound. The file does not name it.
- arXiv 2501.05309: selection with different sensitivities, pure DP, exponential or Laplace noise. No exact value.
- Five searches (exact Gaussian noisy max; fixed noisy Gaussian threshold; dispersive order; one changed score; trade-off function for a fixed number of candidates) gave no earlier statement.

| Result | Status |
|---|---|
| Exact profile, stopping time, fixed noisy reference | NOT FOUND |
| Exact profile, winner, one changed real count, `K ≥ 3` | NOT FOUND |
| `T = 1` | FOLLOWS EASILY (test of two Gaussian laws) |
| Upper bound by the Gaussian mechanism on the changed score | KNOWN |

Depth: a small exact answer. The tools (log-concavity, one crossing) are classical, so an old source is possible. It closes the real-count case `K ≥ 3` that `GaussianWinnerSup.lean` leaves open.

## 6. Text problems and replacements
**T1 (moderate, line 9). The table is wrong for the winner.** It says that only the reference changes. The theorem allows a change of any one of the `K` counts.
Old: `| Adjacency | Only the real reference mean changes, by at most `Δ` in absolute value. |`
New: `| Adjacency | Stopping time: only the real reference mean changes, by at most `Δ` in absolute value. Winner: any one of the `K` real counts changes by at most `Δ`; "reference" is then the name of the changed count. |`

**T2 (moderate, lines 52-54). The counterexample is outside both theorems, and the sentence is too broad.**
Old: `Numerical, not in Lean. The formula fails for unequal challenger changes. With `T = 2`, `τ = 1`, `σ = 0.5`, `Δ = 1` and `ε = 0`, start with all scores zero and raise one challenger by `1`. The winner divergence is about `0.4641` against `0.3561` from the formula.`
New: `Numerical, not in Lean. The formula can fail if the challengers change by different amounts. Stopping time, `T = 2`, `τ = 1`, `σ = 0.5`, `Δ = ε = 1`, reference mean `0`: the challenger scores `(0.25, 1.25)` against `(1.25, 1.25)` give about `0.1413`, and the formula gives `0.1019`. Winner, `K = 4`, `σ = Δ = ε = 1`: the counts `(0, -1, 0, -1)` against `(0, -2, 0, -2)` give about `0.0772`, and the formula gives `0.0675`. For the winner with `τ = σ`, a change of one challenger alone is covered. For the winner with `τ ≠ σ`, which has no theorem here, it is not: with `T = 2`, `τ = 1`, `σ = 0.5`, `Δ = 1`, `ε = 0`, all scores zero and one challenger raised by `1`, the divergence is about `0.4641` against `0.3561`.`

**T3 (moderate, before line 52). The practical message is missing.** Add before "Numerical, not in Lean":
`The simple bound is the Gaussian mechanism on the changed score alone, `gaussProfile (Δ/τ) ε`. Numerical, not in Lean: for `T = 9`, `τ = σ = 2`, `Δ = 1`, `ε = 0.5` the two suprema are `0.03487` and `0.03043`, and the simple bound is `0.05244`. For `(1, 1e-5)` and `Δ = 1` the smallest `σ = τ` is `2.97` for `T = 2`, `3.35` for `T = 9` and `3.54` for `T = 99`, against `3.73` from the simple bound. So the gain is small for many challengers or for small challenger noise.`

**T4 (minor, lines 46-47). No real procedure is named.**
Old: `One added or removed patient fits this setting when only the reference changes. A patient who affects all scores is outside the hypotheses.`
New: `The winner theorem fits a noisy plurality vote in which one voter with one vote is added or removed; for integer counts the value is an upper bound. The stopping theorem fits a private baseline or threshold against challenger scores from public or disjoint data. If all candidates are scored on the same private validation set, one patient can change all scores, and the theorems do not apply. One moved vote changes two counts and is also outside.`

**T5 (minor, lines 47-48). Common translation: the size is missing.**
Old: `A common translation of all challengers with a fixed reference can be subtracted from every score.`
New: `If all challengers move by the same amount and the reference does not move, subtract this amount from every score. This is the setting above if the amount is at most `Δ` in absolute value.`

**T6 (minor, lines 57-60). Prior art.**
Old: `discusses Rényi bounds and gives pure privacy bounds for bounded queries.`
New: `discusses Rényi bounds (Theorems 6 and 7). For bounded queries it gives a pure bound for the noisy maximum (Theorem 8) and an ex-post bound for the stopping time (Theorem 10).`
Old: `bounds selection using additive noise profiles.`
New: `bounds selection using additive noise profiles (Theorems 3.2 and 3.3, upper bounds). *Beyond Laplace and Gaussian* (arXiv 2506.12553v2, Theorem 2) gives the winner the guarantee of the full noisy vector, for each number of candidates.`
The last sentence of the paragraph is under "Not in Lean", but its content is a theorem. Old: `The earlier two-candidate result `oneCountValues_two_isGreatest` gives the same value in its range.`
New: `For two candidates the value was already in `oneCountValues_two_isGreatest`; `referenceProfile_one` proves in Lean that the two values agree.`

**T7 (minor, other file, line 110).** `GaussianWinnerSup.lean`, "Limits", says "only bounds for `K ≥ 3`". This is true for that file. Add: `For `K ≥ 3` see `oneCountValues_isGreatest` in `DPLean/Selection/FixedNoisyReference.lean`.`

## 7. Not checked
Proof scripts line by line (Lean checks them). Paper appendices and the last parts of arXiv 2506.12553v2 and 2501.05309 (long pages were cut). OpenReview, ePrint, Google Scholar. "Keep is at least replace" is not proved.
Scripts: `profile.py`, `unequal.py`, `more.py`, `second.py`, `sign.py`, `recheck.py` in `scratch/night13/audit_p9_reference/`. In `more.py` and `second.py` the comparisons of the two suprema
have errors (a fixed search range; too few quadrature nodes); `sign.py` replaces them. The `σ = 0.1, 0.2` values of `more.py` are replaced by `recheck.py`.
