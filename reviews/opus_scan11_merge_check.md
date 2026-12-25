# Referee check of round 11: merge (Claude Opus 5.6, 24 December 2026)

> Note for this repository: this is the text of the review; in some reports a remark about local working files is shortened. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan11.md`; its claim names differ from the theorem names of the final document `docs/数据处理、误差反馈、模型合并与推测解码.md`. Claims that are not in the final document were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan11_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

Question file: `reviews/prompt_scan11_merge_check.txt` (claims M1 to M4). Note under review: `research_notes/DP LLM 训练近期顶会论文调研/scan11_distill_merge.md`.
My scripts: `scratch/night11/opus_s11_merge/`. I did not reuse a script of the scout. I did not open the folders of the other reviewer.
**Order of reading.** I read the note (with its proof sketches) before the papers. So my reading of the papers was not blind. I rebuilt the constructions
and the proofs myself, and they differ from those of the note.

## 1. Verdict table

| Claim | Correctness | Attained? | Prior art | Closest source | Collision risk |
|---|---|---|---|---|---|
| **M1**, formula `μ*² = Σ_{t<T} Σ_i μ_{i,t}² + μ_{merge,T}²` | **FULLY PROVED** (Sections 2.2 to 2.5) | Least upper bound. **Not attained** by any finite data set with clipping if `N ≥ 2`, `T ≥ 2` (proof in 2.6). But 50 records per hospital already agree with it to 8 decimals of `δ` in the small case | **PARTLY KNOWN**. The formula: NOT FOUND. The idea "other records copy the hidden signal": KNOWN for one model | Annamalai, 2407.06496 (July 2024); Cebere et al., 2405.14457 (May 2024), Section 6 | medium |
| **M1 (new, mine)**: convex losses, no amplification: the value `T/(σ√(T+N-1))` is reached, and it is larger than `√(T/N)/σ` for all `T, N ≥ 2` | **FULLY PROVED** (2.4) | Least value for this family, not attained with clipping | NOT FOUND in this form. The mechanism ("ordinary clients forget their noise") is in `LocalStepsAggregation.lean` | the library file; 2005.04763, last section | medium |
| **M1(i)** 2407.19286v2, Theorem 4.6, 4.7, Table 1 | The inequality as printed fails if the auxiliary values are the hidden local states. The text supports this reading | – | NOT FOUND (no public comment) | – | medium |
| **M1(ii)** 2604.20985v3, Section 6.2 | Reading A (whole gradient clipped): **the theorems are right**. Reading B (per-example clipping): the accountant fails for the MNIST parameters. The experiments use reading B | – | NOT FOUND | – | medium |
| **M2**, token and accept bit | **FULLY PROVED, and stronger than the note**: the value is `tanh(ε₀/2)` for **each `ε ≥ 0`**, not only for `ε ≥ ε₀` | Attained | exact value NOT FOUND; phenomenon PARTLY KNOWN | 2610.38126v1 (28 Oct 2026), Prop. 3.2 | low to medium |
| **M2, open case** (the rejected draft is visible) | **SOLVED, FULLY PROVED** for `ε ≥ ε₀`: `δ = 2 tanh(ε₀/2) / (1 + √(1 - e^{-ε₀}))`. For `ε₀ = 1`: `0.51488` | Attained with 4 tokens | NOT FOUND | the same, Prop. 3.1 and 3.2 | low to medium |
| **M2**, damped acceptance | **FULLY PROVED** for the view (token, bit). **It fails if the rejected draft is visible.** A small change repairs both views (3.4) | Attained for (token, bit) | NOT FOUND | – | low |
| **M3** | **FULLY PROVED**, elementary proof in Section 4 | Attained | FOLLOWS EASILY (extreme points of the ball of the top-`h` norm) | noise-aware weights, 2406.03519 (search summary only) | medium |
| **M4** | **FULLY PROVED** (Chebyshev, Section 5) | limit statement | FOLLOWS EASILY | `Sampling/RealizedDivisor.lean` | medium |

## 2. M1: merging helps only in the last local step

### 2.1 What the two papers say

**arXiv 2407.19286v2** (24 March 2025; TMLR 03/2025). Read: all of the HTML text, Sections 1 to 6 and Appendix A. v1 (27 July 2024, title "On Joint Noise
Scaling …"): searched for the theorem and its proof; the proof has the same sentences about the auxiliary values. There is no v3.

- *Setting.* `N` clients with disjoint data. Each runs `S` local DP-SGD steps. A trusted aggregator releases only the sum of the updates. Equation (7) divides by the public number `N_t`.
  Algorithm 2 adds a **sum** of clipped per-sample gradients and noise `C·N(0, σ²I)`. It has no divisor by a batch size.
- *Assumption 4.1.* Each local mechanism is DP in its first argument for each fixed value of the auxiliary inputs. Definition 4.2 (sum-dominating) compares `Σ_i A_i(x_i)` with `Σ_i A_i(x'_i)` and does not write the auxiliary values.
- *Theorem 4.6.* The release has the guarantee of the vector `(A^(1)(x), …, A^(S)(x))`, so each step has the noise of all clients. Theorem 4.7: the local noise can scale as `1/√N`.
- *Hidden local states.* The proof describes `z_{i,s}` as "auxiliary values (e.g., state after the previous step)". It then says that they do not affect the guarantee. Algorithm 2 computes the gradient at
  the previous **local** iterate. The last paragraph of A.2 says that the analysis permits a free choice of the number of local steps in Algorithm 2 with the total noise of all clients. Section 4 says that there is no
  communication between the clients during the local steps. Nowhere does the paper say that the local states are hidden **and** depend on the protected record. It cites Annamalai (2024) only in a remark on the tightness of its bound.
- *The step that fails.* Lemma 4.4 uses adaptive composition. Adaptive composition permits a state that is a function of the **previous outputs of the composed mechanisms**. The local state `z_{i,s}` is not a function of the
  previous sums `Σ_i A_i^(r)`, `r < s`. Given these sums, its law depends on the protected record.

| Reading of Theorem 4.6 | Status |
|---|---|
| R1: `z_{i,s}` is the same fixed value for both data sets, or a function of earlier released sums (synchronisation after each step) | Theorem right, but it is not about Algorithm 2 |
| **R2: `z_{i,s}` is the hidden local state** (proof, Algorithm 2, all experiments with one local epoch, Table 1) | **The inequality as printed fails** |
| R3: Definition 4.2 holds uniformly for two different values `z ≠ z'` | Theorem right, but the Gaussian mechanism of Example 4.3 with its noise is then not sum-dominating, and Table 1 does not follow |

The paper supports R2.

**arXiv 2604.20985v3** (18 December 2026). Read: Sections 2, 3 (start), 6.1, 6.2, 9, Appendices C.6, C.7, D.1, D.2, D.3 (start). v1 and v2: only the statement of Theorem 6.2 and its conditioning. v1 conditions on all local models up to step
`t - 1`; v2 and v3 condition on the previous merged model.

- *Hidden local states.* This paper **does see the problem**. Section 6.2 has a paragraph about "conditioning on the previous merged parameter". It says that the single gradients are then not fixed and that the law is a mixture. Its repair is a
  bound that is uniform over all pairs of hidden states `H, H'`: because of the clipping, the two merged means differ by at most `2 Σ λ_i η_i C_i`.
- *Reading A.* Section 6.2 prints `g̃_i = clip(g_i, C_i)` with `‖g̃_i‖ ≤ C_i` for the **whole** clipped gradient. Then the uniform bound is true for all `H, H'`, also after conditioning on the full history of merged models. Joint convexity gives the
  theorems. **I found no error under reading A.**
- *Reading B.* Section 2 defines DP-SGD with **per-example** clipping. D.1 uses Opacus, full batch, 60000 records. D.2 says per-sample clipping. Then the whole gradient is a sum of 60000 clipped terms, and the uniform bound over `H ≠ H'` is false.
- *Which reading holds for the experiments: B.* Two independent reasons. (1) The text of D.1 and D.2. (2) The noise: if `g̃_i` were a mean with norm at most `C_i = 2` and the noise had the standard deviation `σ_i C_i = 64` in each of 7850 coordinates, the
  training would very probably not work (my inference, not tested). In Opacus the noise is divided by 60000. Also the joint cost 1.783 of the paper agrees with my value 1.7827 for a difference of `2C_i` for each model.
- So: Theorems 6.2, 6.3 and Corollary 6.4 are right as printed with their literal formula. They do not cover the algorithm of Section 2 and Appendix D. Theorem 6.1 (joint release) is valid and covers it.

### 2.2 The model, with clipping and divisor

`N` hospitals. Hospital `i` holds a finite list of records. All start from the public point 0. Full batch. For `t = 1..T`:
`θ_i ← θ_i - η (Σ_{records r} clip_C(∇ℓ_r(θ_i)) + σ C ξ_{i,t})`, `ξ_{i,t} ~ N(0, I)` independent. Release: `(1/N) Σ_i θ_i`. A public divisor `B` only replaces `η` by `η/B`. So take `η = C = 1` and read `Y = Σ_i θ_i`.
Adjacency: add or remove one record (sensitivity 1). For replacement use the gradients `±1` (sensitivity 2); all formulas have a factor 2.
If the divisor is the **private** batch size, the statement changes (compare M4). If the clipping is of the whole gradient, reading A applies.

### 2.3 Upper bound (complete proof)

Let the unit change the clipped sum of model `i` at step `t` by at most `Δ_{i,t}` **from the same local state**. Release more: all states of all models up to step `T-1`, and then `U = Σ_i λ_i (update of model i at step T)`.
(1) Given the past states, step `t < T` of model `i` is a Gaussian mechanism with parameter `μ_{i,t} = Δ_{i,t}/(σ_i C_i)`. The noises are independent. (2) Given all states before step `T`, the gradients of all other records are equal for both data sets. So `U` is
Gaussian, its two means differ by at most `Σ_i λ_i η_{i,T} Δ_{i,T}`, and its variance is `Σ_i (λ_i η_{i,T} σ_i C_i)²`. (3) Adaptive GDP composition gives `μ*`. (4) The released model is `Σ_i λ_i θ_i^{(T-1)} + U`, a function of this release. ∎

Hypotheses: independent noises; public weights, divisors, step sizes and clipping norms; the unit acts only through its clipped terms. The number of other records is free. **Poisson sampling:** the same proof gives the composition of `T-1` local sampled Gaussian steps and one
merged sampled Gaussian step, for each direction (add, remove) separately.

### 2.4 Lower bound A: convex losses, stable steps, no amplification

*Data.* Hospital 1: the unit with the gradient `-1` (a linear loss, or a Huber loss with a far target). Hospitals `2..N`: `r` records with the gradient `clip(y/r)` (Huber loss with minimum 0; the sum has curvature 1, so the step size 1 is stable). Dimension one. `b = 1` with the unit, `b = 0` without.

*Computation.* Hospital 1 ends at `Tb + σ Σ_t ξ_{1,t}`. For `i ≥ 2`, if `|y| ≤ r` then `y - r·clip(y/r) = 0`. So on the event `G = {σ|ξ_{i,t}| ≤ r for all i ≥ 2, t < T}` the final state of hospital `i` is `σ ξ_{i,T}`: only its last noise stays. Hence on `G`
`Y_b = Tb + σ(Σ_t ξ_{1,t} + Σ_{i≥2} ξ_{i,T}) =: L_b ~ N(Tb, σ²(T+N-1))`, and `P(Gᶜ) ≤ τ := 2(N-1)(T-1) Φ(-r/σ)`.

> **Theorem A.** For all `N, T ≥ 1`, `σ > 0` and each `μ₀ < μ_c := T/(σ√(T+N-1))` there is an `r` such that the averaged model is not `μ₀`-GDP. If `N, T ≥ 2`, then `μ_c > √(T/N)/σ`, because `TN - (T+N-1) = (T-1)(N-1) > 0`.

*Proof.* Event `{Y > 0}`. The law of `Y_0` is symmetric (the clip is odd) and has no atom, so `P(Y_0 > 0) = 1/2`. Also `P(Y_1 > 0) ≥ Φ(μ_c) - τ`. A `μ₀`-GDP release has `P(Y_1 > 0) ≤ Φ(μ₀ + Φ^{-1}(1/2)) = Φ(μ₀)`. Take `r` with `τ < Φ(μ_c) - Φ(μ₀)`. ∎

So **the printed bound fails for each `N ≥ 2`, each `S ≥ 2` and each `σ`, with convex, Lipschitz and smooth losses and stable steps**. The note says that its natural example needs a step size beyond the stability limit; this is not necessary.
For `T ≫ N` the value tends to `√T/σ`, the value of one local model.

### 2.5 Lower bound B: the least upper bound

*Data.* As before, and hospital 1 has `m` more records. In the **last** step their gradient is `-clip((N-1) x / m)`; in the other steps it is 0. On `G ∩ {|x^{(T-1)}| ≤ m/(N-1)}` hospital 1 multiplies its hidden state by exactly `N` in the last step:
`L_b = N(Σ_{t<T} (b + σξ_{1,t})) + b + σ Σ_i ξ_{i,T}`. Its mean is `(N(T-1)+1) b` and its variance is `σ²(N²(T-1) + N) = σ² N (N(T-1)+1)`. So

`μ² = (N(T-1)+1)² / (σ² N (N(T-1)+1)) = ((T-1) + 1/N)/σ² = μ*²` **exactly**.

The proof of Theorem A then gives: no `μ₀ < μ*` is valid. *General case:* a linear read-out with positive weights `w_j` for independent Gaussian terms with means `m_j` and variances `v_j` has `μ² = (Σ w_j m_j)²/Σ w_j² v_j`. Cauchy–Schwarz has equality for `w_j ∝ m_j/v_j`. Each positive weight can be made with
gains of the copying records. The last merged step is one term. This gives `Σ m_j²/v_j = μ*²` for all step sizes, noise levels, weights and `h`.

*Two differences from the note.* (1) No limit `m·a → ∞` is needed: the gain `N-1` is optimal, and `m → ∞` is only for the clipping. (2) **The other hospitals must also forget their early noise** (reset records). The sketch in Section 1.2 of the note puts copying records only in the
hospitals that hold the unit, and says that "coordinate 0 gives the last step". Without reset records the noise of the early steps of the other hospitals stays, and the best value for `T = 2` is `√(1 + 1/(2N-1))/σ`, less than `μ*`. This is a small gap in the sketch. It is closed here.

*Losses that do not depend on the time.* For `T = 2` nothing is needed: all start at 0, where the copy gradient is 0. For `T ≥ 3` use one more coordinate as a clock: `m'` records push it by `m'` in each step, and the copy loss is `ψ(clock)·Φ(x)` with a smooth step `ψ`. The extra
gradient `ψ'(clock)Φ(x)` is 0 except in the transition zone, which is reached with a probability that tends to 0. Simulation for `T = 5`, `N = 10`, `σ = 5/3` (`clock.py`): `δ(2) = 0.0590 ± 0.0005`; formula `μ*`: `0.0600`; printed: `2.7·10⁻⁷`.
These losses are not convex. **Open:** the exact worst case for convex smooth losses with stable steps. It is between `T²/(T+N-1)` and `T - 1 + 1/N` (times `1/σ²`).

*Poisson sampling.* Use one coordinate for each step, so that the hidden participation bits are visible. The random gains are `Bin(m,q)/(mq) → 1`. So the composition of 2.3 is also a least upper bound (written argument; I checked it only through the numbers in 2.7).

### 2.6 Not attained for finite data

*Claim.* With per-record clipping, finite data, `N ≥ 2` models with noise, `T ≥ 2`, `Δ > 0`: the trade-off function of the release is never equal to that of `μ*`-GDP.
*Proof.* Equality forces equality in the data processing step of 2.3. So the log-likelihood ratio of the larger release (states, `U`) must be a function of the released `y` alone, almost everywhere (all densities are positive). It has the terms `⟨y - Σλ_i θ_i - g(θ), v(θ)⟩/s²` from the
last step, with the state `θ` before step `T` and a **bounded** `g`. Its dependence on `y` must not depend on `θ`, so `v` is constant. Then the last state `θ_1` of a hospital with the unit appears as `⟨θ_1, v_{T-1}⟩/(η²σ²C²) - ⟨λ_1 θ_1 + g(θ), v⟩/s²`, and this must not depend on `θ_1`. Since `g` is bounded, the linear
parts must cancel: `v_{T-1}/(η²σ²C²) = λ_1 v/s²`. Do this for each hospital. Equality of the KL divergences needs maximal norms: `‖v_{T-1}‖ = ηC`, `‖v‖ = λ_1 ηC` (one hospital with the unit). This gives `s² = λ_1² η²σ²C²`: there is no noise from the other hospitals, so `N = 1`. ∎ (I wrote the case of one hospital with the unit and constant
hyperparameters in full. The general case is the same calculation; I did not write it.) For `N = 1` the value is attained with constant gradients.

### 2.7 Numbers

*Small case* `N = 10`, `S = 2`, `σ = 5/3`, full batch, add/remove (`m1_small.py`, exact one-dimensional integrals; `m1_mc.py`, `convex_mc.py`, simulation of all 10 hospitals with clipping, only the sum is read):

| Quantity | GDP parameter | `δ(1)` |
|---|---|---|
| Printed (Theorem 4.6 with Example 4.3) | `√(2/10)/σ = 0.26833` | `1.0173·10⁻⁵` |
| Convex losses (2.4) | `2/(σ√11) = 0.36181` | `5.05·10⁻⁴` (simulation `4.7·10⁻⁴ ± 0.5·10⁻⁴`) |
| Copy with gain 18, other hospitals passive | `0.61559` | `2.1495·10⁻²` (with clipping, 100 records) |
| **Copy with gain 9, other hospitals reset** | `√1.1/σ = 0.62929` | `2.38562·10⁻²` (with clipping, **50 records**: `2.385617·10⁻²`; simulation `2.36·10⁻² ± 0.03·10⁻²`) |
| Hinge copy, `-1[x > 3.3]`, 100 records, others passive | – | `1.896·10⁻²` |

The note gives `9.58·10⁻³` for 100 other records and `1.89·10⁻²` for 5000. These are valid lower bounds, but far from the best. I did not reproduce its construction.

*Table 1 of 2407.19286v2* (`table1.py`). My own RDP accountant with the conversion of Mironov (Proposition 3) reproduces **all 12 rows** (`σ_total` and `ε`) up to rounding, with continuous Gaussian noise in place of Skellam. So the reading "total noise in each step" is certain. One local epoch (10 steps, `q = 0.1`):

| `N` | printed `ε` | worst case: `δ` at the printed `ε` (PLD) | worst case: `ε` at `10⁻⁵` | **convex losses (2.4)**: `δ` at the printed `ε` |
|---|---|---|---|---|
| 2 | 2.61 | `1.3·10⁻⁴` | 3.45 | `3.6·10⁻⁶` (no violation) |
| 5 | 1.19 | `7.2·10⁻³` | 3.43 | `5.0·10⁻⁴` |
| 10 | 0.72 | `2.5·10⁻²` | 3.43 | `2.0·10⁻³` |

The note has 3.46, 3.45, 3.44; the difference is 0.01. A simulation of the last convex case with Poisson sampling and 4800 records in each other hospital (`poisson_forget.py`) gives `2.2·10⁻³ ± 0.1·10⁻³`. One local model alone has a tight `ε = 3.53`. The "1 step" rows of Table 1 are right. How far from the experiments: `N`, `q`, `S`, `σ` are those of
the table; the losses are built for the test. I do not say that a trained model of the paper exceeds its budget.

*MNIST parameters of 2604.20985v3* (`neurips.py`, `common_loss.py`, `mc3.py`), reading B, `T = 20`, `n = 60000`, replacement:

| `λ` | printed `ε` | worst-case `ε` | own loss for each model, finite `n`: `ε`; `δ` at the printed `ε` | one common non-convex loss: `δ` at the printed `ε` (constant step; warm-up and linear decay) |
|---|---|---|---|---|
| (.02,.02,.96) | 0.524 | 1.598 | 1.581; `2.4·10⁻²` | `1.1·10⁻²`; `1.2·10⁻³` |
| (.1,.1,.8) | 0.687 | 1.602 | 1.602; `1.1·10⁻²` | `4.3·10⁻³`; `2.1·10⁻³` |
| (.2,.2,.6) | 0.975 | 1.610 | 1.610; `2.0·10⁻³` | `5.4·10⁻⁴`; `1.9·10⁻⁴` |
| (.33,.33,.34) | 1.428 | 1.628 | 1.628; `6.5·10⁻⁵` | not evaluated |

The printed `δ` is `10⁻⁵`. The first three columns agree with the note. My finite-`n` values are larger than the certified values of the note (`8.7·10⁻⁴`, `9.2·10⁻³`, `1.8·10⁻³`, `4.8·10⁻⁵`), because the gain is optimised. The simulation for (.1,.1,.8) reads only the merged model and gives `4.2·10⁻³ ± 0.2·10⁻³`.
My schedule (two warm-up steps, then linear decay, last step size positive) is an assumption about D.1. If the last step size is 0, the last step with a positive step size takes its place.

*Not checked:* the logistic regression example, the column "one simple event", the simulation with 4800 records, and the example with one common **convex** loss of the note.

### 2.8 What stays valid

- One local step; synchronisation after each step; clipping and noise on the whole client update; the guarantee of each local model; composition over rounds; the joint release.
- *Positive class (proved).* If the summed gradient of all **other** records of model `i` is `A_t θ + b_{i,t}` with the **same** linear part `A_t` for all models (and equal step sizes), then `Σ_t μ_{merge,t}²` is valid. Proof: given the history of merged models, the merged update is `A_tθ̄ + b̄` plus the bounded term of
  the unit plus `N(0, s_t²)`; mix over the hidden states and use joint convexity. The gradient of the unit can be arbitrary. Theorem A shows that different linear parts in different hospitals are enough for a failure.
- *Weights cannot buy privacy.* With constant hyperparameters, each vector of positive weights has `μ*` between `√((T-1)/T)` and 1 times the joint value. Correct (Cauchy–Schwarz for the last step).
- *A patient in `h` equal hospitals:* `μ* = √(h(T-1) + h²/N)/σ`. Correct.

**Rule for practice.** Account for all local steps with the local noise. Use the summed noise only for the last step before each synchronisation. One averaged model of `N` hospitals is then almost as costly as one local model.

### 2.9 What is new against `DPLean/Sampling/LocalStepsAggregation.lean`

| Topic | In the file | New |
|---|---|---|
| Upper bound, `m` local steps | `fedAggregate_gdp`: `√m/σ`; `FedAlg.run_gdp`: `√(mT)/σ` | `√((T-1) + 1/N)/σ`: a gain, but only in the last step. A refinement by one step |
| One local step | `fedAggregate_one_gdp`: `1/(σ√K)` | nothing (special case `T = 1`) |
| Lower bound | asymptotic: `K = N = n³`, `m = n⁷`, `n ≥ 50000`, one sampled record in each step, `E|X_j| ≤ v + 1/4` | **all `N, T ≥ 2`, all `σ`, few records**; the reset is exact with a full batch |
| Exactness | none ("sufficient bounds") | **the least valid GDP parameter**, for all `N, T, σ` |
| Mechanism | the other clients forget their noise | the same, **and** amplification by the other records of the same hospital |
| Papers | FedASK; "no verdict" on 2111.09278 and 2407.19286 | verdicts on 2407.19286v2 and 2604.20985v3 |

So it is an extension. Theorem A uses the idea of the file. The document must say this.

### 2.10 Prior art

- **Annamalai, 2407.06496** [read: Section 4.2, 4.3]. One model. A gradient function decodes the iterate, computes the likelihood ratio, removes the raw value, and writes the ratio into high digits; the write is divided over many records because of the clipping. This is the same idea as 2.5, including the reset. It gives directly that
  the merged model has at least about `√(T-1)/σ`. **The note must credit it for this idea and not only for "the same phenomenon".**
- **Cebere et al., 2405.14457** [read: the section on crafted loss landscapes]. One model; the signal enters in step 1, and the gradients of the other records in later steps amplify it with a threshold function. Same idea, with audit numbers. Also: with a small batch, some amplification stays.
- **Feldman, Koren, Talwar, 2005.04763** [read: the last section]. The average of the **iterates of one run** can be much less private than the last iterate; the construction resets the state to 0. Not about several models.
- **Noble et al., 2111.09278** [read: Sections 3.2, 4.1, Appendix B.4 Step 1, HTML of the latest version]. Theorem 4.1 scales the noise by `1/√M` for a third party who sees the final model, with `K` local steps. Step 1 of the proof gives the aggregate the noise variance `σ_g²/(lM)` for all `K` steps. The formula "without approximation" is `K ε''(α, lM σ_g²)`.
  For full batches, all users and one round it has the same structure as Theorem 4.6, so Theorem A applies to that formula. I give no verdict on the printed `O(ε)` statement under its Assumption 1. This is the natural next check, because 2407.19286 presents its theorem as an extension of this one.
- **Sun and Zhang, 2408.15621** [search summary and a text search]: noise once for each client update. Not affected.
- arXiv API (five queries on merging, secure aggregation with local steps, hidden state): nothing on several models. Web searches: no critique of either paper. pith.science: no review of 2407.19286; for 2604.20985 only a reading of the abstract of v2. OpenAlex: 5 and 2 works name 2407.19286 (v2 and v1 title); by title none is a critique; I did not read them.
  Semantic Scholar: refused (rate limit).

## 3. M2: speculative decoding

*Setting.* Draft `x ~ q`, `q` public. Accept with probability `min(1, p(x)/q(x))`. Else draw `y` from `(p-q)₊/Z`, `Z = Σ(p-q)₊`. Neighbouring data: `p, p'` with `e^{-ε₀} ≤ p/p' ≤ e^{ε₀}`. Put `E = e^{ε₀}`, `c = E - 1`, `s = 1/(E+1)`, `t = cs = tanh(ε₀/2)`. Known fact: `Σ(p-p')₊ ≤ t`.

### 3.1 View (token, bit): the note is right, and the result is stronger

> **Theorem.** For all laws `p, p', q` and **each `ε ≥ 0`**: `H_ε(view ‖ view') ≤ Σ(p-p')₊`, with equality if `q = p'`. So for the pure `ε₀` class the exact value is `tanh(ε₀/2)` for each `ε ≥ 0`, and `1 - (1 - tanh(ε₀/2))^T` for `T` adaptive tokens and each `ε ≥ 0`.

*Proof.* Let `e = e^ε ≥ 1`. One token has the terms `(min(p,q) - e·min(p',q))₊ + ((p-q)₊ - e(p'-q)₊)₊`. If `p ≤ p'`, both are 0. If `p > p'`: for `q ≤ p'` the first is 0 and the second is at most `p - p'`; for `p' < q ≤ p` the sum is `(q - ep')₊ + p - q ≤ p - p'`; for `q > p` it is `(p - ep')₊ ≤ p - p'`. For `q = p'`: the first term is 0 and the second is `(p-p')₊`. The view is
therefore `(0, TV)`-DP, and the composition of `(0, δ_t)` mechanisms gives the product formula. Equality: two tokens, `p = (E,1)s`, `p' = (1,E)s`, `q = p'`; when no token is rejected the likelihood ratio is at most 1. ∎
Test: `1.2·10⁶` random triples with 2, 3 and 5 tokens, no violation (`m2a.py`). The restriction `ε ≥ ε₀` of the note is not needed. This also answers the question about `0 ≤ ε < ε₀`: the profile is constant.

### 3.2 The rejected draft is visible: closed form (open in the note)

View: `(x, accept)` with mass `min(p,q)(x)`, or `(x, reject, y)` with mass `A_x B_y/Z`, `A = (q-p)₊`, `B = (p-q)₊`.

> **Theorem.** For each `ε ≥ ε₀ > 0` the supremum of `H_ε` over all finite vocabularies, all `q` and all `p, p'` is
> `V = 2 tanh(ε₀/2) / (1 + √(1 - e^{-ε₀})) = 2t (E - √(E(E-1)))`. It is attained with four tokens. For `T` adaptive tokens and `ε ≥ Tε₀` it is `1 - (1-V)^T`.

Values: `ε₀ = 0.1`: 0.0764 (bit only: 0.0500); `ε₀ = 1`: **0.51488** (0.4621); `ε₀ = 2`: 0.7893 (0.7616). For small `ε₀` the visible draft doubles the cost. The value 0.502 of the note is a valid but not sharp lower bound.

*Attained.* `w = s(√(cE) - c)`, `0 < w < s`. Tokens 1 to 4: `p = (s-w, Es, w, 0)`, `p' = (E(s-w), s, Ew, 0)`, `q = (E(s-w), s, 0, Ew)`. All sums are 1. `A = (c(s-w),0,0,Ew)`, `B = (0,cs,w,0)`, `Z = cs + w = s√(cE)`. Under `p'` only the pair (4,3) can be rejected, with mass `Ew`. Under `p` this pair has the mass `Ew·w/Z < Ew`. The accepted masses are not
larger under `p`. So `H_ε = Z - Ew²/Z = V` for each `ε ≥ 0`. (`p₄ = p'₄ = 0` is permitted; for full support take a limit.)

*Upper bound, `e = e^ε ≥ E`.* The accepted part is 0, because `min(p,q) ≤ E min(p',q)`. If `Z = 0` the rejected part is 0. If `Z' = 0` then `q = p'` and `H = Z ≤ t`. Else let `κ = EZ/Z'`, `λ = min(κ, E)`, `A' = (q-p')₊`, `B' = (p'-q)₊`, `Z' = ΣA' = ΣB'`. Then
`H ≤ (1/Z) Σ_{x,y} (A_xB_y - λA'_xB'_y)₊`. Put `u = (A-A')₊`, `v = (B-λB')₊`, `α = Σu`, `β = Σv`. Since `(A-u)(B-v) = min(A,A')·min(B,λB') ≤ λA'B'`, each term is at most `AB - (A-u)(B-v)`, and `ΣA = ΣB = Z`. So
**(1)** `H ≤ α + β - αβ/Z`.

- **(2)** `α ≤ t`: `A - A' ≤ (p'-p)₊`.
- **(3)** `β ≤ t`: if `λ ≥ 1`, `v ≤ (B-B')₊ ≤ (p-p')₊`. If `λ = κ < 1`: `Σ(B-B')₊ = Σ(B'-B)₊ - (Z'-Z) ≤ t - Z' + Z`, so `β ≤ Σ(B-B')₊ + (1-κ)Z' ≤ t - Z' + Z + Z' - EZ = t - cZ ≤ t`.
- **(4)** `α + β ≤ c(1-Z)`. Let `m = min(p,q)`, `m' = min(p',q)`, so `Σm = 1-Z`, `Σm' = 1-Z'`.
  *Case `Z' ≤ Z`* (`λ = E`): for each token `u + v ≤ cm`. If `q ≥ p`: `v = 0`, `u ≤ (p'-p)₊ ≤ cp`. If `q < p`: `u = 0`; for `p' ≥ q`, `p - q - E(p'-q) ≤ cq`; for `p' < q`, `p - q ≤ Ep' - q ≤ cq`.
  *Case `Z' > Z`* (`λ = EZ/Z' < E`): for each token `u + v ≤ cm + (E-λ)B' - E(m-m')`. If `q ≥ p`: `v = 0`, `u = (m'-p)₊`, and the right side is at least `Em' - p`; this is `≥ (m'-p)₊`, because `m' < p` implies `m' = p'` and `Ep' ≥ p`. If `q < p ` and `p' ≥ q`: `u = 0`, `m = m' = q`, the right side is `(Ep' - q) - λ(p'-q)`, which is `≥ p - q - λ(p'-q)`
  and `≥ 0`. If `q < p` and `p' < q`: the right side is `Ep' - q ≥ p - q = v`. Now sum: `(E-λ)Z' - E(Σm - Σm') = E(Z'-Z) - E(Z'-Z) = 0`.
- **(5)** *Optimisation.* Let `S = α + β`. By (4), `Z ≤ z := 1 - S/c`, and (1) increases in `Z`, so `H ≤ S - αβ/z`. If `S ≤ t`, then `H ≤ t ≤ V`. If `S > t`, then (2) and (3) give `(t-α)(t-β) ≥ 0`, so `αβ ≥ t(S-t)`. With `S = c(1-z)`: `H ≤ c(1+t) - [cz + t(c-t)/z] ≤ c(1+t) - 2√(ct(c-t))`. Here `1 + t = 2Es` and `c - t = cEs`, so the right side is
  `2cEs - 2cs√(cE) = V`. ∎
- *`T` tokens.* Each view is `(ε₀, V)`-DP. Composition gives `(Tε₀, 1-(1-V)^T)` (`approx_composes_sharp`). The product of the example reaches it, because outside the exclusive events the ratio is at most 1.

Tests (`m2c.py`): `(2)`, `(3)`, `(4)`, `(1)`, `(5)` on about `10⁶` random instances for `ε₀ = 0.05, 0.3, 0.6, 1, 2.5`: the largest excess is `5·10⁻¹⁵`. The best random `H` is within 0.3 percent of `V`. A direct search (`m2b.py`) gives 0.51485 for `ε₀ = 1`.
**Only numeric:** for `0 ≤ ε < ε₀` the supremum is larger than `V`. For `ε₀ = 1` the search gives 0.632 at `ε = 0` (this equals `1 - e^{-1}`), 0.595 at 0.3, 0.531 at 0.7. I have no closed form there.

### 3.3 Damped acceptance `min(1, βp/q)`

The formula `log((E-β)/(1-β))` is right for the view (token, bit). Accepted masses `min(q, βp)` have ratios in `[1/E, E]`. The residual is `max(p-q, (1-β)p)`; its largest ratio is at `p = Ep'`, `q = βp'`. Attained. **Limit that the note does not state:** if the rejected draft is visible, this repair fails. For `βp' < q < βp` the rejected mass is 0 under `p` and positive under `p'`. So no finite pure parameter exists.

### 3.4 A better repair

Accept with `β·min(1, p/q)`, and draw the replacement from `p - β min(p,q)`. The token still has the law `p`. For (token, bit) the exact pure parameter is the **same** `log((E-β)/(1-β))` (largest ratio `(Ep'-βq)/(p'-βq)` for `q ≤ p'`, at `q = p'`). For the full view with the rejected draft the parameter is finite: at most `log((E-β)³/(E²(1-β)³))`
(three factors: residual, draft, normaliser; crude). Test in `m2_repair.py`: for `ε₀ = 0.1`, `β = 0.5` the search gives 0.317, the bound 0.373.

### 3.5 Prior art

2610.38126v1 [read: Section 3 with Propositions 3.1 and 3.2]: public draft with coupling; the joint view has an infinite divergence from a **public reference**, and an additive bound `Σ TV` stays. It has no neighbouring data sets, no exact value and no repair. Its remark that the cloud knows the draft is exactly our case 3.2. 2411.01076 [abstract]: packet sizes show the accept pattern; attacks and
padding, no DP. arXiv API, "speculative decoding" and "differential privacy": 0 hits. One web search: nothing with neighbouring data sets. Verdict: exact values and repairs NOT FOUND.

**Rule for practice.** If timing or packets show which tokens were accepted, a pure `ε₀` guarantee for each token becomes `(0, tanh(ε₀/2))` for each token. Hide the pattern, or use the acceptance rule of 3.4.

## 4. M3: best merging weights, one synchronised step

`μ(w) = max_{|S| ≤ h} Σ_{i∈S} w_iΔ_i / √(Σ (w_iσ_iC_i)²)`, `μ_i = Δ_i/(σ_iC_i) > 0`, `w ≥ 0`, `w ≠ 0`, `1 ≤ h ≤ H`. Claim: `min_w μ(w) = min(min_i μ_i, h/√(Σ μ_i^{-2}))`. **Correct.**
*Elementary proof.* Put `x_i = w_iΔ_i`, `a_i = μ_i^{-2}`. Let `L` be the sum of the `h` largest `x_i`, let `r` be the `h`-th largest, and let `M = max(max a_i, Σa_i/h²)`. We need `Σ a_i x_i² ≤ M L²`. Now `Σ a_i x_i² ≤ Σ_{top h} a_i(x_i² - r²) + r² Σ a_i ≤ M [Σ_{top h} x_i² + h(h-1) r²] ≤ M L²`, because the `h(h-1)` mixed products
in `L²` are each at least `r²`. Equality: `w_i ∝ 1/Δ_i` gives `h/√Σa_i`; only hospital `j` gives `μ_j`. ∎ Equal hospitals: `hμ/√H < μ` if and only if `H > h²`. Correct.
Test: 150 random instances, no violation; the search reaches the formula within `2·10⁻⁵` (`m34.py`). **Limits:** only for one step, or synchronisation after each step (M1). Weights `1/Δ_i` ignore the utility. Prior art: easy convex geometry; I made one web search only.

## 5. M4: weights from private sizes

**Correct.** `v = Σn_i²/(Σn_i)²`. *Proof.* Give the observer only the noise part: laws `N(0, s²vI_d)` and `N(0, s²v'I_d)`, `v ≠ v'`. The event `| ‖X‖²/(ds²) - v | < |v-v'|/2` and Chebyshev (the variance of `‖X‖²/(ds²)` is `2v²/d`) give `δ(ε) ≥ 1 - 8(v² + e^ε v'²)/(d (v-v')²) → 1`. If the means also change, subtract the known mean of the first law and use the same
event when the mean difference is `o(√d)`-small; in general the larger parameter vector only adds information, but this last step needs a proof for each case. ∎ (for equal means)
Numbers reproduced (`m34.py`): sizes (200, 500, 1000, 5000), relative change `2.83·10⁻⁴`, `δ(1) = 2.0·10⁻⁸`, `2.5·10⁻²`, `0.511` for `d = 10⁶, 10⁷, 10⁸`. The sign of the change is `+` for a removal and `-` for an addition. The first-order change is 0 if and only if `n_k = Σn_i²/Σn_i`; equal sizes are one case.
Rule: use public or noisy sizes, or add the noise after the weighting. Same effect as `Sampling/RealizedDivisor.lean`; I read only its name in the note, not the file.

## 6. Targets for Lean, in order

**L1. The convex failure (Theorem A).** Highest value for its length. Dimension one, no limit in `δ`, no enclosure of `Φ`.
- *Definitions.* `localFinal (g : ℝ → ℝ) σ T`: the law of `T` steps `x ↦ x - g x + σξ` from 0. Hospital 1: `g = -b`. Others: `g y = r·max(-1, min(y/r, 1))`. `avg b`: the law of the sum of `N` independent final states.
- *Statement.* `N ≥ 2`, `T ≥ 2`, `σ > 0`, `μ₀ < T/(σ√(T+N-1))` → `∃ r : ℕ, 0 < r ∧ ¬ Indist (Curve.gdp μ₀) (avg 1) (avg 0)`. Corollary with `μ₀ = √(T/N)/σ`, from `(T-1)(N-1) > 0`.
- *Proof.* Section 2.4. Steps: (a) coupling on the noise space, equality on `G`; (b) union bound for `Gᶜ`, and a Gaussian tail that tends to 0; (c) symmetry of `avg 0` (or: `P(L_0 > 0) = 1/2` and the same `τ`; then continuity of the curve is needed); (d) the GDP inequality for one event.
- *Library.* `Curve.gdp`, `Indist`, `isoGaussian_gdp_iff`, `gaussian_centres_gdp`, `pi_gdp_of_one`, `Phi_neg_lt_mills`, `fedAggregate`-style products. Guess: 250 to 400 lines.
- State in the docstring that each record is clipped at 1, that the losses are convex, and that hospital 1 has only the unit (other records can have zero gradient in this coordinate).

**L2. The exact value.** Upper bound 2.3: `√((T-1) + 1/N)/σ`-GDP for `N` parallel hospitals (from the pattern of `FedAlg.run_gdp` and `fedAggregate_one_gdp`, `gdp_composes`). Lower bound 2.5 with a step-dependent copy gradient, same skeleton as L1. Together: `IsLeast`-type statement "`μ₀` is valid for all data sets if and only if `μ₀ ≥ √((T-1)+1/N)/σ`"
(for the class of measurable per-record gradient fields with `|g| ≤ 1` that can depend on the step number). For `T = 2` the fields do not depend on the step. About 400 to 700 lines more. Main work: `N` parallel states in the upper bound.

**L3. Speculative decoding.** Finite sums only. (a) Theorem 3.1 for all `p, p', q` and each `ε ≥ 0` (short, 80 to 150 lines). (b) Theorem 3.2: the four-token example and steps (1) to (5) (200 to 350 lines; all steps are case distinctions and `nlinarith`-type facts). (c) The repair of 3.4 for (token, bit). `approx_composes_sharp` gives the `T`-token upper bound.
Collision risk is low to medium, the topic is current, and the closed form is new as far as I can see.

**L4. M3** with the elementary proof of Section 4 (60 to 120 lines). A good companion of L1 and L2. **M4**: low priority.

Order by importance for hospitals: L1, L2, L4. By novelty and short proofs: L3, L1.

## 7. Corrections for the note

1. Section 1.2(b): add the reset records in the other hospitals; the gain `N-1` is enough.
2. Section 1.3: a step size beyond the stability limit is not needed (Theorem A). "`≥ 9.58·10⁻³` with 100 records" can be replaced by `2.3856·10⁻²` with 50 records.
3. Section 1.7: credit Annamalai and Cebere et al. for the copying idea.
4. Section 1.4: say first that Theorems 6.2 to 6.4 are right as printed for a clipped whole gradient, and that the paper itself discusses the conditioning problem.
5. Section 2.1: "each `ε ≥ 0`" in place of "each `ε ≥ ε₀`"; add that the damped rule fails if the rejected draft is visible; replace the open value by the closed form.
6. "I expect that no finite data set attains it": true for `N ≥ 2`, proof in 2.6.

## 8. What I did not read or check

OpenReview pages and the TMLR and NeurIPS versions; any PDF; the public code of both papers; Semantic Scholar (refused). 2407.19286v1 and 2604.20985v1, v2 only in part. The OpenAlex works that name the papers: titles only. Claim D5 and the table in Section 5 of the note: not in my questions. Lean code: I read the docstring, the list of statements and the proofs of `fedAggregate_gdp`,
`fedAggregate_one_gdp`, `FedAlg.run_gdp`; I did not compile anything. The line counts are guesses. No PDF was fetched and no page was saved.
