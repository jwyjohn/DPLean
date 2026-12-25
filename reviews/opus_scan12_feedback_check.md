# Referee check of round 12: error feedback with batches of a fixed size (Claude Opus 5.6, 25 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan12.md`; its claim names differ from the theorem names of the final document `docs/训练程序的细节、评委与版本、提前停止与三个公开问题.md`. Claims that are not in the final document were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan12_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper or reads the code of a public program, the comparison is the reviewer's reading; a person should compare it with the source before any outside use. This repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

Question file: `reviews/prompt_scan12_feedback_check.txt` (claims E1 to E4). Note under review: `research_notes/DP LLM 训练近期顶会论文调研/scan12_own_open.md`, Section 2.
My scripts: `scratch/night12/opus_s12_feedback/`. I did not reuse a script of the scout. I read two scripts of the scout only to explain differences in numbers.
**Order of reading.** Kept: the paper (Section 1), the two Lean files, then the note. The paper was read through a web tool that returns extracts, so I did not see each line of the HTML text.

## 1. What the paper prints (arXiv 2311.14632v2, 17 April 2024)

- *Algorithm 2.* `v^t = (1/B)Σ clip(g_i, C₁) + clip(e^t, C₂)`, `x^{t+1} = x^t − η^t(v^t + w^t)`, `e^{t+1} = e^t + (1/B)Σ g_i − v^t`, `e⁰ = 0`. Only `x^t` is released.
- *Sampling.* The text says that a minibatch of size `B` is drawn at random. The proof lets each record enter independently with the rate `B/N`.
- *Adjacency.* The text says: the sets differ in one sample. The proof adds one record.
- *Theorem 3.7.* `σ₁² ≥ 32 T G̃ log(1/δ)/(N²ε²)`, `G̃ = C₁² + 2 min{C², G'²}`, `G' = max{0, G + σ − C₁}`, `0 < C₁ ≤ C₂ ≤ C/B`, `B/N ≤ 1/5`. The gradients can be arbitrarily large.
- *Only in the proof.* A lemma for the subsampled Gaussian mechanism, with conditions on the noise (`σ₁ > 8C₁/B`) and on the Rényi order.
- There is no version 3 and no comment on the arXiv page.

## 2. Verdict table

| Claim | Correctness | Attained? | Prior art | Closest source | Collision risk |
|---|---|---|---|---|---|
| **E1** | **FULLY PROVED**. Can be sharpened (3.1) | upper bound, not attained in general | FOLLOWS EASILY from the library (U4) | `BudgetMixture.lean` | low |
| **E1'** | **FULLY PROVED** | attained in the abstract class. For the algorithm: the sharpened form is attained for `T = 1` (numerical, 4 digits); not for the cases tested with `T ≥ 2` | PARTLY KNOWN for one step (sampling without replacement, replacement; from memory, not read again) | – | low |
| **E1''** | **FULLY PROVED**, needs `N − 1 ≥ B` and `H` for all records | upper bound | FOLLOWS EASILY | `errorFeedback_account_outside` | low |
| **E2** | **FULLY PROVED**. The comparison "a factor `√T` is missing" is right only for `H > C₂` and `T·H/N` up to about `C₂` | sufficient condition | FOLLOWS EASILY (Gaussian tail, Chernoff) | – | low |
| **E3** | **FULLY PROVED, and stronger than the note**: the hypothesis "conditionally on the other records" is not needed | the DP-SGD bound is not attained for finite `T`; for full batches the ratio tends to 1 | NOT FOUND | – | low to medium (short proof) |
| **E4**, exact divergence | **FULLY PROVED** (true for `T ≥ 2`, and for `C₁ = 0`) | equality for one pair of data sets | extends U3 of the library | `errorState_eq` | low |
| **E4**, noise inequality | **FULLY PROVED** with its constants | not sharp (3.4) | FOLLOWS EASILY | – | low |
| **E4**, "E2 is optimal up to a constant" | **PROVED WITH A CHANGE**: `ε ≤ 1` and `δ ≤ ε^{1+c}` for a fixed `c > 0` are also needed | – | – | – |
| **E4+ (new, mine)**: `H − C₂` can be replaced by `H + C₂` after a short fill phase, so the worst case **jumps** at `H = C₂` | **FULLY PROVED** (3.4) | equality for the last output | NOT FOUND | two-sided remark in the docstring of `ErrorFeedbackRelease.lean` | low |
| Table of numbers | reproduced, except that the "two-sided example" needs the fill phase; corrected values in Section 4 | – | – | – |

## 3. The claims

### 3.1 E1, E1', E1''

**Hypotheses.** `N` records, `1 ≤ B ≤ N`, `C₁, C₂, H ≥ 0`, `σ > 0`, `ε` real. Batches: independent uniform `B`-subsets. One record is replaced. The observer sees all `v^t + noise`. Public: `N, B, T, C₁, C₂, σ, H`, step sizes, start.
The gradients are measurable functions of the released history. They must not depend on hidden quantities (`e^t`, the batches).

**E1, line by line.**
1. *Conditioning.* The batch sequence `b` has the same law in both runs, because the index set does not change. Correct.
2. *State.* `e^{t+1} = e^t − P e^t + s_t` with `s_t = (1/B)Σ(g_i − clip g_i)`. For fixed `b` and fixed history only the special term differs. The input difference is at most `2H/B` in the `k` participation steps, else 0. `errorFeedback_energy` gives `Σ‖ΔP e‖² ≤ (2Hk/B)²`. Correct.
3. *Path norm.* Minkowski in `ℓ²({0..T−1}; E)`: `(Σ‖a_t + ΔP e^t‖²)^{1/2} ≤ 2C₁√k/B + 2Hk/B`. Correct.
4. `adaptive_budget_mixture_le` with one scenario, both orders. Joint convexity over `b`. The count is `Bin(T, B/N)`. Correct.

The variant with `min(2Hk, 2C₂B√(T−1−J))` is also correct: each `ΔP e^t` has norm at most `2C₂` and is 0 for `t ≤ J`.

**Sharpening (proved).** The residual of a participation in step `T − 1` is never released. Apply the energy lemma with the horizon `T − 1` for the state inputs. So

    R_S = (2C₁√|S| + 2H·|S \ {T−1}|)/(Bσ).

The gain is small for many epochs, but this form is the attained one for `T = 1`.

**E1'.** *Coupling lemma*: correct. `A_t` is a uniform `(B−1)`-subset of the others, and `u_t` is uniform on the rest. Given `I_t = 1` the batch is uniform among the `B`-sets with the special record; given `I_t = 0` it is uniform among those without it.
The run `O` uses `A_t ∪ {u_t}` and does not depend on `I`. In the steps of `S` the runs differ by one exchanged record: special (version 1), special (version 2) or `u_t`. So the three path distances are at most `R_S`, and `H` is needed for all records.

*Step (3), the quantile argument*: correct. Fix `ω` and a test set `A`, `α = Φ⁻¹(O_ω(A))`. The one-scenario bound for all real `ε` is the trade-off function of `N(0,1)` against `N(R,1)`. It gives `P_S(A) = Φ(y)` with `α − R ≤ y ≤ α + R`, `Q_S(A) ≥ Φ(α − R)` and `Q_S(A) ≥ Φ(y − R)`.
So the term is at most `Φ(y) − e^ε Φ(max(α, y) − R)`. For `y < α` it increases in `y`. So the maximum is on `[α, α + R]`, at `y = R/2 − ε/R` cut to this interval. The value depends on `S` only through `R_S`; one `α` serves all `S` because `O_ω` does not depend on `S`. The average over `ω` is at most the supremum over `α`.
The cases `O(A) ∈ {0, 1}` are limits (value 0, or at most `1 − e^ε`). The supremum over `α` must therefore include the limits.

**E1''.** `D` has `N − 1 ≥ B` records and `D'` has one more. Correct with `2C₁, 2H`.

**Test** (`search_small.py`, `sharp_e1.py`). Dimension one, `N ≤ 3`, `T ≤ 3`, all batch sequences, grid integration. Gradients of all records depend on the noisy history (three bins for each earlier output). Random starts plus local search, both orders, `ε ∈ {0, 0.3, 1, 2}`. No violation. This covers the adaptive case, which the note left out.

| `T, N, B, C₁, C₂, H, σ` | largest ratio to E1' | to the sharpened form |
|---|---|---|
| 1, 3, 1, 1, 1, 2, 1 | 0.685 | **1.0000** |
| 2, 3, 2, 1, 1, 3, 1 | 0.735 | 0.869 |
| 2, 3, 1, 1, 0.5, 2, 1.5 | 0.565 | 0.690 |
| 2, 2, 1, 0.1, 3, 3, 1.5 | not run | 0.995 |
| 3, 2, 1, 0.2, 2, 2, 1.5 | 0.746 | 0.890 |

(The scout reports that E1' is reached for `T = 1`. The scout's script uses the minimum with `2C₂B√(T−1−J)`, which is 0 there. This agrees with my sharpened form.)

### 3.2 E2

- `δ_R(ε) ≤ Φ(R/2 − ε/R) ≤ exp(−(ε/R − R/2)²/2)` for `R² ≤ 2ε`. The quadratic inequality gives `R ≤ √2(√(L+ε) − √L) = √2 ε/(√L + √(L+ε))`. Correct.
- Chernoff: `P(K ≥ 2κ) ≤ (e/4)^κ ≤ e^{−κ/3}`, because `log 4 − 1 = 0.386 > 1/3`. With `κ ≥ 3 log(2/δ)` this is at most `δ/2`. Correct.
- `2C₁√(2κ)/B = 2√2 C₁√(T/(NB))` and `4Hκ/B = 4HT/N`. Correct.
- *Free gain:* `Φ(−x) ≤ e^{−x²/2}/2`, so `L = log(1/(2δ₁))` is sufficient for `δ₁ < 1/2`.

**The comparison with the printed condition needs a condition.** The printed residual term is `8√T·G'√log(1/δ)/(Nε)`. The valid term of E2 is about `4√2·T·H√log(2/δ)/(Nε)` for small `ε`. The ratio is about `√(T/2)`.
- For `H ≤ C₂` the rate `√T·H/N` is right (E3). Then E2 is too large by the factor `√T`, and not the printed term too small.
- For `H > C₂` and `TH/N` up to about `C₂`, the rate `T·H/N` is needed (E4+).
- For `TH/N` much larger than `C₂`, the bound `2C₂√(T−1−J)` for the state can be smaller than `2Hk/B`. Then E2 is not the best valid formula.

So the sentence of the note must say "for `H > C₂`".

### 3.3 E3

**Statement that I can prove.** Let all raw gradients satisfy `‖g_i − clip(g_i, C₁)‖ ≤ H`, and let `|B_t|·H ≤ B·C₂` for each batch (for batches of size `B`: `H ≤ C₂`). Put `λ = C₁/(C₁+H)` and

    ψ(g) = ( clip(g, C₁)/√λ , (g − clip(g, C₁))/√(1−λ) ) ∈ E × E,   ‖ψ(g)‖ ≤ C₁ + H.

Then the transcript of Algorithm 2 is a data-independent function of the transcript of a DP-SGD run in `E × E`: step `t` releases `(1/B)Σ_{i∈B_t} ψ(g_i) + N(0, σ²I)`, with the same batches and adaptive gradients.
(If `H = 0` or `C₁ = 0`, drop the empty component.)

**Consequence.** Each privacy theorem for "adaptive sum of per-record vectors of norm at most `C`, Gaussian noise `σB`, this sampling, this adjacency" that holds in each dimension applies with `C = C₁ + H`: add/remove, replacement, zero-out, Poisson, fixed size, shuffled or fixed batches, user level.
The map `ψ` acts on **each** record. So the extra hypothesis of the note ("holds conditionally on the other records") **is not needed**. The hypothesis that is needed instead: the theorem must not depend on the dimension, since the dimension becomes `2d`.

**Block argument, line by line.**
1. `e⁰ = 0`. If `‖e^t‖ ≤ C₂`, then `clip(e^t, C₂) = e^t` and `e^{t+1} = r_t := (1/B)Σ_{B_t}(g_i − clip g_i)`, with `‖r_t‖ ≤ |B_t|H/B ≤ C₂`. Correct.
2. `v^t = c_t + r_{t−1}`, `r_{−1} = 0`. Output `y_t = c_t + r_{t−1} + w_t`.
3. `w_t = w'_t + w''_t`, independent, variances `λσ²` and `(1−λ)σ²`. Block `U_t = (c_t + w'_t, r_t + w''_{t+1})`, and the public block `U_{−1} = w''_0`.
4. `y_t = U_t^{(1)} + U_{t−1}^{(2)}`. Correct. The note does not mention `U_{−1}`; it does not depend on the data.
5. *Order of information.* The gradients of step `t` are functions of `y_0..y_{t−1}`, so of `U_{−1}, …, U_{t−1}`. The noise of block `t` is `(w'_t, w''_{t+1})`. It is independent of all earlier blocks and of all batches. So the blocks are an adaptive composition. Correct.
6. *Batches.* `B_t` enters only block `t`. So the sampling law is that of DP-SGD. Correct.
7. Multiply the components by `1/√λ` and `1/√(1−λ)`: the noise is `N(0, σ²I)` in `E × E`, and the vectors are `ψ(g_i)/B`. `‖ψ(g)‖² ≤ C₁²/λ + H²/(1−λ) = (C₁ + H)²`. Correct. This `λ` is the best one.
8. The block transcript also contains `r_{T−1}`, which Algorithm 2 never releases. More information is allowed for an upper bound.

**Numerical test** (`test_e3.py`, `test_e3b.py`). Exact divergences by grid integration; general search with adaptive gradients of all records; both orders; `ε ∈ {0, 0.3, 1, 2}`.

| Setting (`T, N, B, C₁, H, σ`) | largest ratio to the `T`-step account of DP-SGD with `C₁ + H` |
|---|---|
| Poisson, add/remove: 2, 2, 1, 1, 1, 1 | 0.776 |
| 2, 2, 1, 0.2, 1, 0.8 | 0.708 |
| 2, 3, 2, 0.3, 1, 0.7 | 0.736 |
| 3, 2, 1, 0.3, 1, 1 | 0.813 |
| 3, 2, 1, 1, 0.3, 1 | 0.909 |
| Fixed size, replacement: 2, 2, 1, 1, 1, 1 | 0.849 |
| 2, 3, 2, 0.3, 1, 0.8 | 0.702 |
| 2, 3, 1, 0.2, 1.5, 1 | 0.644 |
| 3, 2, 1, 0.3, 1, 1.2 | 0.736 |

- No violation. In the Poisson rows `C₂ = HN/B`, so that the batch condition always holds.
- *A smaller clip norm is not enough.* With `√(C₁² + H²)` in place of `C₁ + H` the search finds ratios of 1.39, 1.23 and 1.83. So the sum `C₁ + H` is really needed.
- *Control with small `T`:* with `C₂ = H/4`, `T = 3` I found no violation (ratio 0.57). Three steps are too few to store much. So the small tests alone do not show the threshold.
- *Control with large `T`* (`test_e3c.py`, `N = 42000`, `B = 1000`, `C₁ = C₂ = 1`, `ε = 1`, `δ = 8·10⁻⁶`). Take the noise that DP-SGD with clip norm `C₁ + H` needs, and the attack E4+. For `H = 1.1`: `T = 420` gives `δ = 0.611`, `T = 4200` gives `0.997`. For `H = 2`, `T = 4200`: `0.997`.
  So 10 percent above the threshold the ordinary account fails completely. (My run for `T = 42000` is not usable: the discretisation error of my accountant was too large.)

**Is the conclusion of the note right?** "After the repair the method releases the same gradient as DP-SGD with clip norm `C₁ + C₂`, one part one step later": **yes, with three remarks.**
1. With `ĝ = clip(g, C₁ + C₂)`: `clip(ĝ, C₁) = clip(g, C₁)`, and `v^t = mean_{B_t} clip(g_i, C₁) + mean_{B_{t−1}}(ĝ_i − clip(ĝ_i, C₁))`. So `Σ_t v^t + e^T = Σ_t mean_{B_t} ĝ_i`. The last residual `e^T` is never released. "Same gradient" means the same function of the gradients at its own iterates; the iterates differ from those of DP-SGD.
2. "No privacy advantage" is right for the account, and in the limit of many steps. It is not exact for finite `T`. Example: full batches, add/remove with a fixed divisor. The largest path norm is `√(C₁² + (T−1)(C₁+H)²)/B`, against `√T(C₁+H)/B`. For `C₁ = H` the ratio is 0.79 for `T = 2`, 0.962 for `T = 10`, 0.9991 for `T = 420`.
3. After the repair the method has the clipping bias of the radius `C₁ + C₂`. So the reason for error feedback (no bias for each threshold) is lost.

**Poisson batches.** The condition `|B_t|H ≤ BC₂` is right, and it can fail for a large random batch. A simpler repair for all batch laws: clip the raw gradients to `C₁ + H` and **do not clip the error state** (`C₂ = ∞`). Then `e^{t+1} = r_t` always, and E3 holds without a condition on the batch size.

### 3.4 E4, and a stronger form

**The construction of the note: correct.** I ran Algorithm 2 with exact fractions for all batch sequences (5 triples `(T, N, B)`, 3 parameter sets, 1323 sequences, `test_e4.py`). All `v^t`, `t < T − 1`, agree. The last ones differ by exactly `min(kh/B, C₂)`, with `k` the participations in the steps `0..T−2`.

| Step | ordinary raw gradient | special raw gradient | state before the step (ordinary / special world) | released part of the state |
|---|---|---|---|---|
| `0` | `C₁+C₂` | `C₁+H` | `0 / 0` | `0 / 0` |
| `1..T−3` | `C₁+C₂` | `C₁+H` | `C₂ / C₂ + kh/B` | `C₂ / C₂` |
| `T−2` | `C₁` | `C₁+h` | `C₂ / C₂ + kh/B` | `C₂ / C₂` |
| `T−1` | `0` | `0` | `0 / kh/B` | `0 / min(kh/B, C₂)` |

All residuals are at most `H`. It is also true for `T = 2` and for `C₁ = 0`. The neighbours are a replacement (special record against an ordinary one). The gradients depend on the step only; for one fixed loss see U3.

**The inequality: correct.** I re-derived each step:
- `P(K' < κ'/2) ≤ e^{−κ'/8} ≤ ε/4`.
- `Φ(μ−s) ≥ e^{μs−μ²/2}Φ(−s)` for `μ ≥ 0`.
- With `s = 2ε/μ + μ/2`: `(1−ε/4)e^{2ε} − e^ε ≥ e^ε(3ε/4 − ε²/4) ≥ ε/2` for `0 < ε ≤ 1`.
- `μ₀ = 2.5ε/√ℓ` gives `s = 0.8√ℓ + 1.25ε/√ℓ ≤ √ℓ` if `ℓ ≥ 6.25ε`.
- `Φ(−s) ≥ e^{−s²}/4` is true. A short proof with a better constant: `s x ≤ (s² + x²)/2` gives `Φ(−s) = ∫₀^∞ φ(s+x)dx ≥ e^{−s²}∫₀^∞ e^{−x²}dx/√(2π) = e^{−s²}/(2√2)`.
- The value for this fixed `s` increases in `μ`, so all `μ ≥ μ₀` are excluded.
Grid test: at the threshold noise the exact divergence is at least 350 times `δ`. So the inequality is safe and far from sharp.

**"Optimal up to a constant".** The clipped term of E2 divided by its residual term is about `(C₁/H)/√(2κ)`, so it is dominated. The logarithms are `log(2/δ)` and `log(ε/(8δ))`. They have the same order only if `δ ≤ ε^{1+c}`. Add this and `ε ≤ 1`.

**E4+ (new).** The factor `h = H − C₂` is not the truth. It vanishes for `H ↓ C₂` and suggests a gradual loss. A fill phase removes this.

*Statement.* Let `H > C₂ > 0`, `C₁ ≥ 0`, `1 ≤ B < N`, `n₀ = 1 + ⌈C₂/(H−C₂)⌉`, `M ≥ 1`, `T = n₀ + M + 2`, `M(H+C₂) ≤ BH`. There are two neighbours by replacement, with step-dependent gradients in dimension one and all residuals at most `H`, such that the last output has the laws

    Σ_k Bin(M, B/N)(k) · N(−min(k(H+C₂)/B, C₂), σ²)   and   N(0, σ²).

*Proof.* Write a raw gradient through its residual `r`: `C₁ + r` for `r ≥ 0`, `r − C₁` for `r < 0`.

| Phase | ordinary residual | special residual | state after the phase (ordinary world) |
|---|---|---|---|
| fill, `n₀` steps | `H`, the last one smaller | equal to ordinary | `C₂ + H` |
| store, `M` steps | `C₂` | `−H` | `C₂ + H` |
| drain, 1 step | `−H` | equal to ordinary | `0` |
| release, 1 step | raw gradient 0 | equal to ordinary | – |

The first fill step gives `e = H`; each next one adds at most `H − C₂`. So `n₀` steps reach `C₂ + H` exactly with a last input in `[0, H]`. In the store phase each participation changes the state of the special world by `−(H+C₂)/B`. After `k ≤ M` participations it is `C₂ + H − k(H+C₂)/B ≥ C₂`, so both worlds release `C₂`.
The drain step releases `C₂` in both worlds and leaves `0` and `−k(H+C₂)/B`. The last step releases the clipped value. ∎
Checked with exact fractions on 4280 participation patterns, for `H/C₂ ∈ {1.1, 1.25, 1.5, 3}`.

*Remarks.* (1) In the store phase the clipped gradients of the special record are visible with the opposite sign. This only helps the observer; the statement is about the last output, so it is a lower bound for the transcript. (2) If `M(H+C₂) > BH`, use a higher fill level and more drain steps. The number of extra steps is about `M(H+C₂)/(B(H−C₂)) + M/B`. (By the same induction; I did not run this case exactly.)

*Consequence.* The noise inequality of E4 holds with `m⁺ = min{ M(H+C₂)/(2N), C₂ }` and `MB/N ≥ 8 log(4/ε)`. For fixed `H > C₂` and large `T` (with `T` at most about `B`) `m⁺` is about `min{T(H+C₂)/(2N), C₂}`. So **the worst case jumps at `H = C₂`**: below, nothing is stored; just above, a shift of about `2C₂/B` for each participation is stored. This is a stronger reason for the word "threshold" than the one of the note.

## 4. The table of numbers

`table.py`, `orders.py`; `N = 42000`, `B = 1000`, `C₁ = 1`, `δ = 8·10⁻⁶`.

| `T, H, C₂, ε` | printed | E4 of the note | E4+ one-sided | two-sided with fill phase (order `+H` against `−H` / other order) | (note: two-sided) | E1' | E1 | E2, `δ₁ = δ/2` |
|---|---|---|---|---|---|---|---|---|
| 420, 10, 1, 8 | 0.0168 | 0.0697 | 0.0847 | 0.1142 / **0.1230** | 0.115 | 0.1884 | 0.2001 | 0.391 |
| 420, 2, 1, 8 | 0.0035 | 0.0077 | 0.0231 | 0.0187 / **0.0277** | 0.0189 | 0.0413 | 0.0435 | 0.0842 |
| 420, 10, 1, 1 | 0.1341 | 0.3552 | 0.4311 | 0.7448 / **0.7522** | 0.750 | 0.8676 | 1.1175 | 2.80 |
| 4200, 10, 4, 1 | 0.4239 | 2.278 | 5.295 | 7.513 / **7.543** | 7.54 | 7.873 | 8.118 | 15.07 |

- The columns printed, E1, E1' and E2 agree with the note.
- **The two-sided column of the note is not justified as printed.** The state of its example is exactly `C₂`. A participation with the residual `−H` then leaves the saturated range at once, and the store phase leaks. "Probability near 0" is not right for this example without a fill phase. With the fill, drain and release phases (4 steps for `T = 420`, 18 for `T = 4200`) the values in the order of the note are about 1 percent smaller or less.
- **The other order of the same pair needs more noise.** The note computed one order only. So the noise that is needed in the second row is at least 0.0277, and not 0.0189. The conclusion of the note becomes stronger.
- The one-sided values of E4 and E4+ are for the order (special, ordinary). It is the larger one in all four rows for E4+.
- The last row: the account E1' is within 5 percent of the need. Confirmed (7.87 against 7.54). It uses remark (2) of E4+.

## 5. What stays valid of the printed theorem; relation to U3 and U4

1. **If all raw gradients have norm at most `C₁`:** the state is 0 (`errorState_eq_zero`).
2. **If all residuals are at most `H ≤ C₂` (raw norm at most `C₁ + C₂`), and `|B_t|H ≤ BC₂`:** the printed *form* is right, with `H` in the place of `G'` (always `H ≤ G'` is possible). Proof for Poisson, add/remove: E3 and the lemma of the paper give per step the RDP rate `2(C₁+H)²α/(N²σ₁²) ≤ 4(C₁²+H²)α/(N²σ₁²)`. The printed noise makes the sum over `T` steps at most `αε²/(8L)`, `L = log(1/δ)`. The conversion gives `ε²/(8L) + ε/√2 ≤ ε` if `ε ≤ 2.3 L`.
   The conditions of the lemma on the noise and on the order must also hold; the theorem does not print them.
   For fixed-size batches with replacement I have no proof with the constant 32. Numerically, for the constant data pair, the printed noise leaves a wide margin at six points (`T ∈ {420, 4200}`, `ε ∈ {1, 2, 8}`, `H ≤ 1`): all `δ` are below `10⁻¹⁰`. This is a value for one pair and not a guarantee.
3. **If one record can have `H > C₂`:** the inequality as printed fails for suitable parameters and fixed-size batches: U3 (fixed losses), E4, E4+ (step-dependent gradients).
4. **The convergence theorem** is not touched by any claim here.
5. **Readings.** Text (fixed size, replacement): U3, E4 and E4+ apply. Proof (Poisson, one record added): U4 gives a valid account; the fill construction with a random batch size is not analysed here, and the failure is not claimed for this reading.

*U3* shows the failure for fixed smooth losses. *E4+* shows that each `H > C₂` is enough, also `H = 1.1 C₂`. *E3* shows that `H ≤ C₂` is safe. *E1* closes the gap that `BudgetMixture.lean` names (replacement, fixed `B`).

## 6. Rules for a practitioner

1. Clip each raw gradient to `C₁ + C₂` before the error feedback, and account as DP-SGD with clip norm `C₁ + C₂` (E3). With Poisson batches: do not clip the error state at all.
2. Without this pre-clipping, use E1' (or E2 for a short formula). There is no amplification by sampling for the stored part.
3. A check of the code: if some raw gradient norm is above `C₁ + C₂`, the ordinary accountant is not valid.

## 7. Prior art

Searched (web search, arXiv pages, Pith): corrections, comments and issues on DiceSGD; error feedback with hidden state; delayed residuals. **NOT FOUND**: a correction, an account for fixed batches, the threshold.
- 2305.18929 (Clip21): the noisy clipped message is released. No hidden sum of this type in the part that I read.
- 2502.13482 (normalised error feedback) and 2502.11682 (Clip21-SGD2M): other algorithms. I found no mention of DiceSGD in the parts that I read.
- 2601.15061 (21 January 2026): **uses this error feedback** for image generation, with the noise `N(0, σ²C₁²(1+2C₂))`, and refers to the paper for the proof. So the question has practical weight.
- 2404.10995: reuses Theorem 3.7 for its experiments and does not prove its own condition.
- 2511.08841: says only that the method needs more noise.
- 2605.15648 (abstract only): normalisation by the batch size. Not related to error feedback.
- Pith: no review of the paper.

**Not read:** OpenReview, Google Scholar, the ICLR version (PDF only), the public code and its issues, the last part of 2305.18929, 2502.13482, 2502.11682, 2404.10995 and 2511.08841, Zenodo (only through one web search).

## 8. Targets for a Lean proof

| Rank | Target | Importance | Collision | Length (guess) |
|---|---|---|---|---|
| 1 | **E3**, first the short form 8.1, then the block form 8.2 | high: a positive rule | low to medium | 120 + 250 lines |
| 2 | **E4+** (threshold is sharp) | high together with E3 | low | 250 lines |
| 3 | **E1** for replacement | medium to high: closes a named open problem | low | 200 lines |
| 4 | E2 | medium | low | 120 lines after E1 |
| 5 | E1' | medium | low | 250 lines |

### 8.1 E3, short form (minimum deliverable)

*Statement.* `E` a finite dimensional real inner product space; `0 ≤ C₁`, `0 ≤ H ≤ C₂`, `B ≥ 1`, `σ > 0`. Fix batches `b_t` with `|b_t| = B`. Let `g, g' : ℕ → ι → (history) → E` be measurable, equal for `i ≠ i₀`, with `‖g − clip C₁ g‖ ≤ H` for both and all records. Let `k = #{t < T | i₀ ∈ b_t}`. Then
(i) for each history and `t ≥ 0`: `e^{t+1} = (1/B)Σ_{i∈b_t}(g_{t,i} − clip C₁ g_{t,i})`;
(ii) the path norm of the mean difference is at most `2(C₁ + H)√k/B`;
(iii) for each real `ε`, in both orders, the divergence of the two runs is at most that of `N(2(C₁+H)√k/B, σ²)` against `N(0, σ²)`; with random batches, at most `Σ_k P(K=k)δ_{2(C₁+H)√k/(Bσ)}(ε)`.

*Proof.* (i) Induction: `‖e^t‖ ≤ H ≤ C₂`, so `clip C₂ e^t = e^t` (`clip_of_norm_le`), and the update cancels `e^t`. The norm of the mean of `B` vectors of norm at most `H` is at most `H`.
(ii) The difference in step `t` is `a_t + d_{t−1}`, `‖a_t‖ ≤ 2C₁/B` if `i₀ ∈ b_t`, else 0; `‖d_t‖ ≤ 2H/B` if `i₀ ∈ b_t`, else 0. Minkowski: `(Σ‖a_t + d_{t−1}‖²)^{1/2} ≤ 2C₁√k/B + 2H√k/B`.
(iii) `adaptive_budget_mixture_le` with one scenario, baseline = run 1, shift = difference; then `hockeyStick_bind_le_lintegral` (`Sampling/TwoLevelMultiStep.lean`) for the random batches. (`hockeyStick_bind_le` and the private `hockeyStick_outside_le` need one bound for all batches, so they are not sufficient here.)
This is E1 with `√k` in the place of `k` for the residual part.

### 8.2 E3, block form

*Statement.* As in Section 3.3: the law of the transcript is the image, under a fixed measurable map, of the law of the adaptive Gaussian run in `WithLp 2 (E × E)` with the means `(1/B)Σ_{i∈b_t} ψ(g_{t,i})` and the noise `σ`. Hypotheses `0 < C₁`, `0 < H`, `|b_t|H ≤ BC₂`.

*Proof.* Steps 1 to 8 of Section 3.3. For Lean, prove the equality of laws by induction on `T`, with the pair (outputs `y_0..y_{t−1}`, pending second component) as the state. One step needs only: the sum of two independent centred Gaussians with variances `λσ²` and `(1−λ)σ²` is a Gaussian with variance `σ²` (convolution of Gaussian measures), and the scaling of a Gaussian. Then `hockeyStick_map_le`.
*Corollary to state:* a bound for all adaptive runs with per-record vectors of norm at most `C₁ + H` in `E × E` is a bound for Algorithm 2.
*Norm bound:* `C₁²/λ + H²/(1−λ) = C₁(C₁+H) + H(C₁+H)`.

### 8.3 E4+

*Statement.* As in Section 3.4 (with `M(H+C₂) ≤ BH`), for `E = ℝ`, plus: for each real `ε` the divergence of the transcripts is at least that of the two laws of the last output, and for `0 < ε ≤ 1`, `δ ≤ (ε/8)e^{−6.25}`, `MB/N ≥ 8 log(4/ε)`, an `(ε, δ)` guarantee implies `σ ≥ (2/5)·min{M(H+C₂)/(2N), C₂}·√log(ε/(8δ))/ε`.

*Proof.* Phase table of Section 3.4. Prove by induction the state after each phase. Then:
1. `hockeyStick_map_le` with the last coordinate.
2. The last output is a mixture over `K`, the participations in the `M` store steps: `map_participations`, `shiftMixture_apply`, `gaussian_Ici_shift`.
3. The inequality: the steps of Section 3.4, with the bound `Φ(−s) ≥ e^{−s²}/(2√2)`.
*To save work:* replace Chernoff by `cantelli_lower`: `P(K < κ/2) ≤ 4/(4+κ)`. Then the hypothesis becomes `κ ≥ 16/ε`.
*Simplest first version:* `H = 2C₂`, `n₀ = 2`, fill residuals `H, H − C₂ + C₂ = H`, state `C₂ + H = 3C₂`; condition `3M ≤ 2B`.
*Minimum deliverable:* the exact identity of the visible parts (no measure theory), beside `errorState_eq_zero` and 8.1 (i). These two together show the threshold.

### 8.4 E1

*Statement.* As in Section 3.1, with `R_k = (2C₁√k + 2Hk)/(Bσ)`. *Proof.* The four steps of 3.1. Lemmas: `errorFeedback_energy`, `isMetricProjection_clip`, `adaptive_budget_mixture_le` (one scenario; the baseline is the first run for the fixed batch sequence), `budgetPair_mono`, `hockeyStick_bind_le_lintegral`, `map_participations`. The existing `errorFeedback_shift_le` is for one added record; the version for two different records needs the same proof with `2C₁` and `2H`.

### 8.5 E2

From E1: `gaussian_mechanism_approx` or `deltaGauss_exact` for the profile, the tail bound `gaussian_Ici_le`, and the quadratic inequality of 3.2. State it with a free integer `k₀` and the tail `P(K > k₀)`; leave the Chernoff form for later.
