# Referee check of round 13: lifetime privacy when the sampling rate of each version comes from the private size of the data (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that chose the targets and coordinates this work. The candidates under review came from a search by a different model (gpt-6.3-astra); the Lean proofs were written later by that model. The scouting notes and brief files that the review names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. A short list of the claims is `reviews/claims_scan13.md`; the claim names of the review differ from the theorem names of the final document `docs/高斯阈值检验、装批与抽样率、用户级均值与白化、多个词的推测解码.md`. Claims that are not in the final document were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan13_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

Order of work: library docstrings I4 and J3, document sections 1.5, 2.4 and 6; then my own question and expectations (`scratch/night13/opus_s13_lifetime/question_before_note.md`);
then the scout's note. I saw the text of the scout's script when I opened the note. I did not run it and did not use its code. My scripts are in the same folder: `one_step.py`, `example.py`, `lean_target.py`.

## 0. Verdicts

| Part | Correctness | Prior art | Collision risk |
|---|---|---|---|
| Series finite ⇒ one finite budget for all prefixes | **Correct.** I checked each step of the note's proof. | Method: FOLLOWS EASILY (KL chain rule, Bernoulli masks, Gaussian mixtures). The two-term step bound: NOT FOUND | low |
| Series infinite ⇒ no budget, also from the final models only | **Correct** for an update that is the plain sum of the noisy steps, with a constant step size. No normal approximation is used. | FOLLOWS EASILY (weighted Cantelli; same idea as Kakutani 1948). The statement: NOT FOUND | low |
| Example, `L = 803.709`, `δ(3) > 0.895` | **Correct**, and very loose (`1 - δ(3) < 10^-80`). **But this finite example does not isolate the rate rule**: the public-rate account is also large there (about 0.78). | The jump itself is I4 of the library | low |

Depth: a small exact answer. It closes one listed open part of J3 (rates from the real patient number) and part of the item "observer of the published models only". It is a convergence criterion, not an account.
The most useful content is a corollary: the ratio rule `B/N` has a finite lifetime budget exactly when the public-rate plan has one; the loader rule can lose this.

## 1. The model

Fixed size sequences `n_j, k_j ≥ 1`, rates `p_j` (with the patient), `q_j` (without), public `T_j ≥ 1` and `σ_j ≥ s₀ > 0`. The same patient is deleted from all versions. Two runs. Records are sampled
independently. A contribution has norm at most 1 and depends on the own record and on the noisy history. Budget: for a given `δ`, `sup` over prefixes `J` and over all contributions of the least `ε`, in both directions.
The converse in the note is for a FAMILY of size sequences: the supremum over the family. The short form in my task has one sequence.

| Part | Status |
|---|---|
| Poisson sampling, adaptive contributions, public steps and divisor, worst-case gradients | library (I4, J3) |
| rates that differ for the shared records | library (I4), one run |
| many versions, growing cohort | library (J3), public rates |
| patient with `k_j` separately sampled records; `σ_j` that changes; both rates and versions; only the final models seen | new |

Readings that need care.
1. **Which pairs.** The criterion is for given size sequences. A guarantee for all data needs the supremum over all sequences that can occur. For the loader rule this supremum contains the cohorts that are at a jump in every version.
2. **Final model.** The converse needs that the change of the model is a public linear function of the sum of the steps: constant learning rate, no projection, no weight decay or momentum, start at a public point or
   at the previous RELEASED model. With public learning rates `η_t` inside a version, the linear test sees `(Σ η_t)² / Σ η_t²` steps, not `T_j`. For `η_t = 2^-t` this is at most 3. Then the proof of the converse gives a smaller series.
   I did not decide if other (adaptive, nonlinear) gradients recover `T_j`. The upper direction holds for each such rule, by post-processing.
3. **Fixed epochs.** `T_j` computed from the private `N` is outside of the claim. Divisor and noise computed from `N` also.
4. `T_j` must be at least 1 for the versions that count (used in both directions). The gradient must be allowed to be equal for all shared records.

## 2. Notation

`A = (k p / σ)²`, `v = p(1-p) + q(1-q)`, `B = n²(p-q)² / (σ² + n v)`, `S = Σ T (A + B)`.

## 3. Sufficiency: checked

The claim to prove is `KL ≤ E [48 (A + B) + 96 B² / s₀²]` for one step, both directions, `E = exp(2/s₀²)`.
- **Split of the noise** into halves of variance `σ²/2`: valid. The shared sum and the patient sum are independent, and the released sum is an image. The shared vectors agree at the same history.
- **Few arrivals** (independent bits, expected count `λ`, vectors of norm ≤ 1, against pure noise): `6 E λ²/σ²`. For `λ ≥ 1/2`: `E H²/σ² ≤ (λ + λ²)/σ² ≤ 3 λ²/σ²`. For `λ < 1/2`: the part `H ≥ 2` costs at most
  `2 λ²/σ²`; the part `H ≤ 1` costs at most `(P(H=1)²/P(H=0)) (e^(2/σ²) - 1) ≤ 2 λ² · 2 E/σ²`. The sum is at most `6 E λ²/σ²`. Correct in both directions.
- **Masks**, if `n v ≥ σ²` and both coin variances are at least `v/4`: `n (p-q)² · 4/v ≤ 8 B`. Correct.
- **Other case**, `a = n|p-q|`: if `n v < σ²`, then `a²/σ² ≤ 2 B`. If one coin variance is below `v/4`, the two variances differ by more than `v/2`, so `v < 2|p-q|` and `a² ≤ B(σ² + 2a)`. Both give `a²/σ² ≤ 2B + 4B²/σ²`. Correct.
- **Common base mask**: the extra bits have the rate `|p-q|/(1-m) ≤ 2|p-q|` (lower rate `m ≤ 1/2`), or `|p-q|/M ≤ 2|p-q|` (both rates above `1/2`). Expected count `≤ 2a`. This gives `24 E a²/σ² ≤ E(48 B + 96 B²/s₀²)`. Correct.
- **Composition.** The conditional bound holds for each history, so the chain rule covers adaptive gradients. `Σ T B² ≤ S²` because `T ≥ 1`. The final models are an image.
- **From KL to a budget.** If `P(F) = u > e^ε Q(F)`, then `KL ≥ u ε - log 2`. So `δ(ε) ≤ (KL + log 2)/ε`, uniformly. This is what a finite budget for every `δ > 0` needs.

**The term `B²` is needed.** The short form "KL of one step ≤ constant · (A + B)" is false for `σ = 1`: with `p = 0`, `B ≈ n q` but `KL(Q‖P) ≈ (n q)²/2` for large `n q`. Numbers: `n = 1000`, `p = 0`: ratio `KL/B` = 10.7 at `q = 0.02` and 45.9 at `q = 0.1`.
The criterion is not affected.

**Second proof of the scale (my own).** Let `f_r` be the output law with the rate `r`. Its Fisher information in `r` is at most `n/(r(1-r))` (masks) and at most `2 n² (e^(1/σ²) - 1)` (triangle inequality in `L²`; each record changes a
mixture with a weight at least 1/2). So it is at most `C(s₀) n²/(σ² + n r(1-r))`. The variance `r(1-r)` is concave; integrate the root from `p` to `q`. This gives (Hellinger distance)² `≤ C'(s₀) B` in each dimension. It confirms the second term.
A finite Hellinger sum alone gives only "total variation below 1"; a budget for every `δ` also needs `δ(ε) → 0` for each of the finitely many first steps.

## 4. Necessity: checked

Take all shared vectors `= e` and the patient `= 0`, or the reverse. In version `j` the coordinate of the sum along `e` has the mean gap `T d` and variances at most `T V`, where `(d, V) = (n|p-q|, σ² + n v)` or `(k p, σ² + k p)`. Use the statistic
`X = Σ_j (d_j/V_j) S_j` (signs chosen). Its mean gap is `L = Σ T d²/V`, and both variances are at most `L`. Cantelli: `δ(ε) ≥ 1 - (1 + e^ε)/(1 + L/4)`, both directions.
- **Final models only**: `S_j` is a function of them (readings of Section 1, item 2). Valid.
- **`σ_j` unbounded**: the weights include `σ_j`. Valid.
- **One large term**: no smallness is used. Valid.
- **Only the second term diverges**: `L = Σ T B` exactly. Valid.
- **Tiny `n p`, no normal approximation possible**: Cantelli needs only means and variances. Valid. I searched for a counterexample here and found none.
- **Patient term**: `d²/V ≥ A/(1 + √A/s₀)`. If `Σ T A/(1 + √A/s₀)` is bounded, each `A` is bounded, because `T ≥ 1`; so `Σ T A` is bounded. Valid, also uniformly over a family.
- The choice "shared or patient" is made one time for the whole sequence. One of the two series diverges, so this is enough. This also avoids cancellation inside one step.

## 5. My numbers for one step (binomial mixtures of Gaussians, quadrature, mass 1.000000000)

Shared aligned records, patient vector 0. `H²` is `1 -` affinity.

| n | q | p | σ | B | KL/B (two directions) | H²/B | TV²/min(1,B) |
|---|---|---|---|---|---|---|---|
| 400 | 0.5 | 0.49 | 1 | 0.0796 | 0.995, 0.995 | 0.246 | 0.313 |
| 10000 | 1/100 | 1/101 | 1 | 0.00495 | 0.993, 0.997 | 0.249 | 0.317 |
| 5 | 0.01 | 0.005 | 1 | 0.00058 | 0.779, 0.812 | 0.199 | 0.154 |
| 1000 | 1e-4 | 5e-5 | 1 | 0.00217 | 0.756, 0.812 | 0.196 | 0.160 |
| 100 | 0.001 | 0 | 1 | 0.00909 | 0.742, 0.883 | 0.201 | 0.156 |
| 400 | 0.1 | 0.09 | 10 | 0.0948 | 0.623, 0.635 | 0.156 | 0.198 |
| 1000 | 0.1 | 0 | 1 | 109.9 | 0.876, **45.9** | — | 1 |
| 50 | 0.5 | 0.5 | 1 | 0 | 0, 0 | 0 | — |

- `n = 0` (patient alone): KL/A between 0.0096 and 0.84. It is small only if `k p/σ²` is large, as the proof says.
- 400 random cases (`n < 120`, `k ≤ 7`, rates near 0 and 1, scalar aligned): the KL bound of the note holds; the largest part used is 2.0 %. `KL/(A + B + B²/σ²) ≤ 1.22`; `H²/(A+B) ≤ 0.28`; `H² ≥ 0.127 · B/(1+B)`. The term has the right order in the tested regimes. The constants of the note are large.
- **Cancellation.** Ratio rule, all vectors equal to `+e`, also the patient: `n(p-q) + p = 0`, and the KL drops from `2.6e-4` to `6.9e-8` (`N = 200`, `B₀ = 20`, `σ = 1`). With the patient at `-e` it is `1.07e-3`. So bad data need a direction for the patient.

## 6. The example

`n = j²`, batch `j`, `σ = 1`. My own program: `L = 803.709`; `1 - 4(1+e³)/L = 0.8951`; the sharper Cantelli form gives `0.8956`. **Reproduced.** A Chernoff bound with the exact moment generating function of binomial plus Gaussian (floating point) gives both error
probabilities below `e^-200`.

| T | versions | loader rule, real δ(3) at least | public rate `1/j`, δ(3) | ratio rule, δ(3) at most (target 2 below) |
|---|---|---|---|---|
| 1000 | 100..500 | 1 - 10^-80 | about 0.78 (normal approximation); the order-2 bound is above 1 | no information |
| 1000 | 100..110 | 0.9999 | ≤ 0.070 | no information |
| **10** | **100..10000** | **0.932** (Chernoff) | **≤ 0.0148** | **≤ 0.0214** |

The first row is the scout's. There the usual account already says that the privacy is bad. **Use the third row in any text.**

**How special is the example?** Each version must have a cohort (without the patient) that is an exact multiple of the batch. Away from a jump `p = q` and the second term is 0. If the position of `N` between two jumps is uniform, a jump has the probability `1/B`.
The average loader cost of a step is then about `(1/B) · B/(2m²) = 1/(2m²)`, the order of the ratio rule. My sum over positions gives `0.495/j²` at `j = 100`. In the example the expected total cost is then finite, so for independent uniform positions the cost is finite with probability 1.
The divergence is a true worst case, not typical behaviour. DP asks for the worst case.

## 7. Consequences (checked by hand)

1. **Ratio rule.** With `N = n + k`: `n(B₀/n - B₀/N) = k B₀/N = k p`, exactly. So `B ≤ A` always (with rates cut at 1: `≤`). The lifetime budget is finite iff `Σ T_j k_j² p_j²/σ_j² < ∞`, the same criterion as for a public plan. The private size does not change finiteness. It can change the value of `ε`.
2. **Loader rule, one record, at the jump `n = m B₀`**: term `B₀²/((m+1)²(σ² + n v))`, about `B₀/(2m²)` for large `B₀` and `m`. With a bounded batch size it is at most `B₀²/((m+1)²σ²)`, so finiteness is the same as for the public rate; but the total can be much larger (batch 500,
   `10000 j` records, `T = 1000`, `σ = 1`: 1009 against 3.83). The loader rule loses finiteness only if the batch size grows.
3. **For a hospital:** use a planned rate. If this is impossible, `B/N` keeps a finite lifetime budget where a public plan has one; `1/⌈N/B⌉` with growing batches may not. To hide the intermediate steps does not repair this in the worst case.
   Do not read a value of `ε` from the criterion: the proof gives `ε ≈ (KL + 0.7)/δ`, useless at `δ = 10^-5`.

## 8. Prior art

- **Kakutani.** For FIXED non-adaptive gradients the dichotomy is Kakutani's theorem. The uniform statement "`δ(ε) → 0` along the sequence" is contiguity; for product measures the exact criterion is Oosterhoff and van Zwet (1979): bounded sum of squared Hellinger distances plus a
  tail condition (read only through search summaries and arXiv 1411.3609 as a secondary source). What remains is (a) the size `B` of one step in all regimes and dimensions, (b) adaptive gradients, (c) final models only. (b) and (c) are routine. (a) is an elementary page. So: **FOLLOWS EASILY from known tools; the statement NOT FOUND.**
- arXiv 2405.20769v2, Section 9: the real size is accessed, this violates add/remove DP; proposes a private estimate. No number, no theorem.
- arXiv 2602.17454v1, Section 4.3.7, Figure 8: the loader rule in a program. No magnitude, no repeated training (page read by a tool, first part only).
- arXiv 2605.15648: the divisor (abstract only). arXiv 1803.06416 (first part only): summable budgets on a growing database; the size is used as a public time index; no converse. arXiv 2203.03594 and 2305.03783: finite cost for continual release by other mechanisms (search summaries only).
- arXiv 2512.00734: limits of compositions; from the search summary, no such criterion.
- Searches for 2026 work on "private data set size", "lifetime budget", "retraining", also Zenodo and GitHub: nothing closer. Not read: Google Scholar, OpenReview, Project Euclid, pith.science. A search cannot prove absence.

## 9. Targets for Lean, ranked

| Rank | Target | Importance | Collision | Length |
|---|---|---|---|---|
| 1 | Two rules, two fates: ratio rule finite for ever, loader rule at the jumps `δ → 1` (targets 1 and 2 together) | high in this library | low | medium, about 500 to 800 lines |
| 2 | Weighted lower bound alone (target 1) | medium | low | short, about 250 to 350 lines |
| 3 | Full criterion for all `k, p, q, σ_j` | medium | low | long; set aside |

Already in the library: one run at one jump (`loader_jump_ge`, `hockeyStick_two_rates_ge`); the dichotomy for public rates (`RepeatedVersions.lean`); the valid pair with step-dependent rates (`dominates_rateRun`); the moment of the mask (`patternMoment_eq`, `ratio_rule_term`). `DPSGD.lean` needs equal rates, so it gives
only the public case. New: weights over versions with different sizes and rates, an observer of the version sums only, and the closed bound for the ratio rule (the docstring of I4 says that this is missing).

**Setting for both.** Finite `U`, `x ∈ D`, active sets `A_t ⊆ D \ {x}` with `N_t = |A_t|`, one record of `x`, one `σ > 0`, `rateRun` with step-dependent rates. A record outside `A_t ∪ {x}` has the contribution 0; give it the rate `1/2` in both runs, so that `patternMoment_eq` applies with the factor 1.

### Target 1: weighted lower bound for the version sums
*Statement.* Versions `j < J` with `T_j` steps, `n_j` shared active records, rates `q_j, p_j ∈ [0,1]`, `σ > 0`. Let `d_j = n_j (q_j - p_j)`, `V_j ≥ σ² + n_j max(q_j, p_j)`, `L = Σ_j T_j d_j²/V_j`. There are contributions of norm at most 1 (`e` for the shared active records, 0 for `x`) such that, for each real `ε` and both directions,
the divergence between the laws of the vectors of version sums `(S_j)_{j<J}` is at least `1 - (1 + e^ε)/(1 + L/4)`.

*Proof.* If `L = 0`, the bound is at most 0. Let `L > 0`, `w_j = d_j/V_j`, `X = Σ_j w_j ⟨e, S_j⟩`. The coordinates of the steps are independent with the law count + `N(0, σ²)`; the mean is `n_j r` and the variance is `n_j r(1-r) + σ² ≤ V_j`, for `r = q_j` or `p_j`. So the means of `X` differ by
`Σ T_j w_j d_j = L`, and both variances are at most `Σ T_j w_j² V_j = L`. Apply `hockeyStick_ge_of_means` with `h = L/2`, `v = L`: `h²/v = L/4`. For the other direction use `-X`. ∎
*Corollary (loader).* `N_j = j²`, batch `j`, rates `1/j` and `1/(j+1)`, `T_j ≥ 1`: `d_j = j/(j+1) ≥ 1/2`, `V_j = σ² + j`. So `L ≥ Σ_j 1/(4(σ² + j)) → ∞` and `δ(ε) → 1` for each real `ε`.
*Lemmas.* `hockeyStick_ge_of_means`, `SGD.adaptiveRun_map_eq_pi`, `sampledStep_map_inner` (needs a version for `rateStep`), `mean_countLaw`, `variance_countLaw_le`, `variance_sum_pi`, `hockeyStick_map_le`, `loaderRate_mul`, `loaderRate_mul_add_one`.

### Target 2: the ratio rule has a finite budget for ever
*Statement.* Steps `t < M`, integers `1 ≤ B_t ≤ N_t/2`, rates `q_t = B_t/N_t` without `x` and `p_t = B_t/(N_t + 1)` with `x`; `‖g(x)‖ ≤ 1`; other contributions free and adaptive. Let `a = e^(1/σ²) - 1` and `S ≥ Σ_{t<M} (B_t/N_t)²`. Then for each real `ε`, in both directions,
`δ(ε) ≤ (1/4) exp((2 + 2a) S - ε)`. The bound does not depend on `M`. With `N_j = j²`, `B_j = j`, `T_j = T`, `j ≥ 2`: `S ≤ T Σ 1/j² < ∞`.

*Proof.* `dominates_rateRun` reduces to products of (mask) × (noisy value of `x`). By `hockeyStick_le_secondMoment` it is enough to bound the product of the second moments of the likelihood ratios. Drop the index `t`; `1 - B/N ≥ 1/2`.
(i) With against without. Mask: `(1 + (p-q)²/(q(1-q)))^N ≤ exp(B N/((N+1)²(N-B))) ≤ exp(2B/(N+1)²) ≤ exp(2q²)`, since `B ≤ B²`. Patient: `1 + p² a ≤ exp(a q²)`.
(ii) Without against with. Mask: `N (p-q)²/(p(1-p)) = B/(N(N+1-B)) ≤ 2B/N² ≤ 2q²`. Patient: let `f = 1 + p g ≥ 1 - p` be the ratio of the mixture to the noise, with `E g = 0` and `E g² = a` under the noise. Then `1/f = 1 - p g + p² g²/f ≤ 1 - p g + p² g²/(1-p)`, so `E(1/f) ≤ 1 + p² a/(1-p) ≤ exp(2a q²)`.
The factor per step is at most `exp((2 + 2a) q²)` in both directions. Multiply over `t`. ∎
Numerical check of (i) and (ii): `σ ∈ {0.5, 1, 3}`, `N` from 2 to 10000; the largest ratio (log moment)/(bound) is 0.982.
*Lemmas.* `dominates_rateRun`, `patternMoment_eq`, `ratio_rule_term`, `hockeyStick_le_secondMoment`, `integral_rateRatio_sq`. To do: the step from `patternMoment` (a finite sum) to the `lintegral` of the squared density, and the density of the noise against the mixture. The private helpers in both files must be repeated or made public.

*Minimum deliverable.* Target 1 with the loader corollary, and direction (i) of target 2 with the schedule `N_j = j²`, `B_j = j`. *Full deliverable.* Both directions, and one theorem that states both fates for the same schedule.
*Say in the docstring:* the jump must occur in each version; for uniform random positions the expected cost is finite; no `ε` for practice; learning rate constant inside a version.

**Advice.** Do targets 1 and 2 in one file. Set the full criterion aside: its constants have no practical value, and the proof needs a KL chain rule for mixtures.
