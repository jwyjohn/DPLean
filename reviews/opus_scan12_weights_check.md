# Referee check of round 12: weights before the clip (Claude Opus 5.6, 25 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan12.md`; its claim names differ from the theorem names of the final document `docs/训练程序的细节、评委与版本、提前停止与三个公开问题.md`. Claims that are not in the final document were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan12_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper or reads the code of a public program, the comparison is the reviewer's reading; a person should compare it with the source before any outside use. This repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

Question file: `reviews/prompt_scan12_weights_check.txt` (claims W1 to W4). Notes under review: `scan12_batch_architecture.md` (note A) and `scan12_rl_rollouts.md` (note B).
My scripts: `scratch/night12/opus_s12_weights/`. I did not run or copy a script of a scout. I read the first 40 lines of `token_mean_poisson.py` to learn which rule it tests, after my own test.
**Order of reading.** I read the question file first, so I knew the claims. I read 2411.05733v1 and passages of 2610.07212v1 before the two notes. I opened the library code, 2303.00654 and the other papers after the notes.

Notation: `clip_C(v) = v·min(1, C/‖v‖)`; `n` is the number of old records; `ρ = min(s/s', s'/s)`. "Fails" means: the inequality as printed fails for the stated parameters.

## 1. Verdict table

| Claim | Correctness | Attained? | Prior art | Closest source | Collision risk |
|---|---|---|---|---|---|
| **W1** lemma `C(1-ρ)` | **FULLY PROVED** | yes, at `‖h‖ = C/max(s,s')` | FOLLOWS EASILY; formula NOT FOUND | 2303.00654v3, Section 5 (principle only) | medium |
| **W1** theorem `C(1+Σ(1-ρ_j))` | **PROVED WITH A CHANGE**: the old gradients must be parallel **with signs** that follow the direction of each weight change | yes | FOLLOWS EASILY; NOT FOUND | the same | medium |
| **W2** Prop. 12 with weights from private counts | **Fails in that reading. FULLY PROVED** for one full-batch step; numeric for 20 epochs | yes, by 3 records | NOT FOUND | the paper itself; 2612.01358v1 pays for its class counts | low to medium |
| **W2** Theorem 11, K ≥ 3 | **Fails** (number reproduced: 1.4174) | – | NOT FOUND | – | low |
| **W2** Theorem 11, **two classes** (new, mine) | **The note is incomplete: the printed ε also fails for BINARY labels**, in the determinant step. 30 records are enough at ε = 1 | – | NOT FOUND | – | low |
| **W3** rules A, B, replacement | **FULLY PROVED**; the two notes agree | yes; the suprema over `n` are not attained | NOT FOUND | 2303.00654v3 (principle) | medium |
| **W3** "L/ℓ must be about √(batch)" | **True for rule B in my test, FALSE for rule A** | – | – | – | – |
| **W4(i)** `(2n-1)C` | **FULLY PROVED**, for each `G ≥ 2` (even `G` is not needed) | yes | principle KNOWN | 2610.07212v1, Section III-D (one sentence) | medium |
| **W4(ii)** `2(1-1/n)C` | **FULLY PROVED, and stronger**: true for each `G`, `n ≥ 2` | yes | NOT FOUND | – | low |
| **W4(iii)** `2√(n-1)C` | The value is reached, but it is **not the worst**. For rewards in [0,1] the true order is `n`, not `√n` | least upper bound only | NOT FOUND | – | low |
| **W4(iv)** own group | **FULLY PROVED** | yes, binary rewards | FOLLOWS EASILY | – | low |

## 2. W1: the lemma and the theorem

**Hypotheses.** Real inner product space `E ≠ 0`, `C ≥ 0`, weights `s, s' > 0`. The raw gradient `h` is the same in both data sets. The weights do not depend on the choice of the gradients in the lower bound (the upper bound holds in every case).

**Proof of the lemma.** Let `0 < s ≤ s'`, `x = ‖h‖`. Both vectors are non-negative multiples of `h`, so the norm of the difference is `d = min(C, s'x) - min(C, sx)`.
- If `s'x ≤ C`: `d = (s'-s)x = (1-s/s')·s'x ≤ (1-s/s')C`.
- If `s'x > C`: `d = C - min(C, sx)`. Here `sx = (s/s')·s'x ≥ (s/s')C` and `C ≥ (s/s')C`, so `d ≤ C - (s/s')C`.
Equality at `x = C/s'`. ∎

**Theorem.** Old records `j = 1..n` with weights `s_j, s'_j > 0`; one record is added. Then the maximum over all gradients of the change of the clipped sum is `C(1 + Σ_j(1-ρ_j))`. For replacement the first term is 2.
*Upper bound:* triangle inequality. *Attainment:* take a unit vector `e`, `h_j = sign(s'_j - s_j)·(C/max(s_j,s'_j))·e`. Each old change is `+C(1-ρ_j)e`. The new record adds `+Ce`; for replacement the removed record was `-Ce`. ∎

**Change to the note.** The note asks for parallel old gradients. If some weights rise and others fall (this is the case for class weights), equal signs give partial cancellation. The sign above is needed.

**Test.** General search in ℝ³ (lemma, 300 weight pairs) and ℝ² (theorem, 60 cases, add and replace): no value above the formula; the explicit example attains it to 1e-10.

**Extensions.** A weight 0 on one side gives `C`. Two nonzero weights of opposite sign give the maximum `2C` (large `‖h‖`). A record with `min(s,s')·‖h‖ ≥ C` does not move.

**When does the direction change?** Then the lemma does not apply and only `2C` per old record is valid in general.
- Direction fixed, lemma applies: token divisor, class weights, division by a batch standard deviation, loss scale. TRL's `scale_rewards="batch"` is of this type: it centres with the group mean and divides by the batch standard deviation.
- Direction can change: centring with a batch mean, batch whitening, batch normalisation, contrastive or in-batch-negative losses, a load-balancing loss, and a sum of two loss terms when only one has a batch-dependent coefficient.

## 3. W2: class weights from private label counts (2411.05733v1)

### 3.1 What the paper prints

Only v1 exists on arXiv (8 November 2024). I read Sections 2, 4.2, 4.3, 5 (settings), B.2.1, B.3 and the model summary of Appendix C.

- *Adjacency:* replace one entry, `|D| = |D'|`. The paper says that all results extend to add/remove.
- *Algorithm 4:* labels are in {0,1}. The per-sample gradient is `w_i(ŷ_i - y_i)x_i`; the clip comes after the weight. **`w` is not an input of the algorithm and its origin is not stated.** `L`, `q = L/n`, `B`, `T` are free.
- *Noise:* the line adds `N(0, σ²C²I)` to each `∇̃L_i`, so as printed the noise is **per record**. The proof and the experiments (Opacus) mean noise once per batch.
- *Proposition 12:* Algorithm 4 is (ε,δ)-DP. The proof bounds each clipped gradient by `C` and says that weights before the clip do not affect the guarantee. The sentence before it says: "we are free to re-weight our gradient updates by class prevalence".
- *Section 4.2.2:* for Algorithm 3 in the experiments, `W(D)` is the inverse class frequency with `π̂_k = (1/n)Σ 1[y_i = k]`. These are exact counts of the private labels.
- *The formula for the weights:* the printed formula is `‖π̂^{-1}‖_1/π_{y_i}`, with the range [0,1]. As printed it is larger than 1. The l1-normalised form `(1/π_c)/Σ_j(1/π_j)` is the natural correction. Appendix B.3 prints `‖π̂‖_1/π_k = n/n_k`, which is also larger than 1.
- *Section B.2.1:* it says that such distribution knowledge cannot be checked under DP without noise, and then that the weighted methods set weights inversely to class prevalence "by default".
- *Theorem 11:* Algorithm 3 with a convex loss, `|ℓ'| ≤ 1`, `|ℓ''| ≤ c`, is ε-DP. The weight function is `W : D → [0,1]^n`, **a function of the data**. The proof also uses `‖x_i‖ ≤ 1`. The printed objective has no `λ` term; the proof has one. I use the version of the proof.
- *Experiments:* ε in {0.05, 0.1, 0.5, 1, 5}, 20 epochs, "recommended parameters" of Opacus. I found no batch size for DP-SGD and no δ in Section 5; Figure 2 has δ = 1e-5.
- I found **no sentence that the weights are public or released with noise**, and no code link.

### 3.2 Readings of Proposition 12

| Reading | Status |
|---|---|
| R1: `w_i` is a public constant per class, or a function of record `i` only | Right, with the usual constants: `C` for add/remove, `2C` for replace-one. The proof writes `C`; under the paper's own replace-one adjacency the sum moves by up to `2C` |
| R2: `w` comes from a DP release of the counts, and its cost is added | Right |
| **R3: `w` = inverse class frequency from the private labels, no noise** | **Fails** |
| R4: R3 with noise on every record | Fails for very rare classes (3.5); at Table 2 sizes it depends on the batch size |

For Algorithm 3 the paper states R3 explicitly. For Algorithm 4 the phrase "by class prevalence" and Section B.2.1 support R3, but the paper does not say it for Algorithm 4. Write "the proposition does not hold for weights computed from the private counts", not "the experiments are not private".

### 3.3 Exact sensitivity (reproduced)

Two classes, `n_0 ≥ 2`, `n_1 ≥ 1`, one record goes from class 0 to class 1, full data set.
- l1 form: weights `n_1/n, n_0/n → (n_1+1)/n, (n_0-1)/n`. Then `1-ρ = 1/(n_1+1)` for `n_0-1` records and `1/n_0` for `n_1` records. Total **`C(2 + (n_0-1)/(n_1+1) + n_1/n_0)`**. ✓
- balanced form: `C(2 + (n_0-1)/n_0 + n_1/(n_1+1)) < 4C`, supremum not attained. ✓
- *Missing in the note:* for a given data set the other direction (minority to majority) is slightly worse. abalone_19: 131.5 C instead of 127.6 C.
- *Add/remove, l1 form* (a minority record joins; derived by hand only): `C(1 + n_0²/(n(n_1+1)) + n_1/(n+1))`.

**Why the two forms differ.** The l1 weight is the balanced weight times the common factor `n_0n_1/n²`. This common factor moves all majority records together. It is the same mechanism as the token divisor of W3.

### 3.4 Smallest violation, rebuilt (`class_weights_check.py`)

One full-batch step, noise for `2C` (this favours the paper).

**Three records are enough.** Labels (0,0,1) → (0,1,1), `C = 1`, dimension 1. Weights: class 0 `1/3 → 2/3`, class 1 `2/3 → 1/3`.
Old majority: raw `3/2`, clipped `1/2 → 1`. Old minority: raw `-3/2`, clipped `-1 → -1/2`. Changed record: raw `-3` (label 0) → `-1`; raw `3` (label 1) → `1`. The sum goes from `-3/2` to `3/2`: **a change of 3 instead of 2.**

**How large must the raw gradients be?** This has a clean answer for the l1 form.
- *If all raw norms are at most `C`, there is no violation.* The weights are at most 1, so nothing is clipped, and the change is at most `2C(n-1)/n`. Proof: `(n_0-1)/n + n_1/n + n_1/n + (n_0-1)/n = 2(n-1)/n`.
- *Just above `C` a violation exists.* The threshold is 1.003 C (ecoli), 1.0007 C (yeast_me2), 1.0001 C (mammography), 1.0002 C (abalone_19). The note gives 1.5 C to 2 C, because it asks for a true δ above 1e-5 after 20 sampled epochs. Both statements are right.
- For the balanced form 0.015 C to 0.10 C is enough, because the weights are up to 130.

True δ at claimed (1, 1e-5), one full-batch step, exact Gaussian curve:

| data set | raw ≤ 1.5 C | raw ≤ 2 C | any raw |
|---|---|---|---|
| yeast_me2 | 2.6e-4 | 1.5e-3 | 0.92 |
| car_eval_4 | 2.6e-4 | 1.5e-3 | 0.90 |
| mammography | 2.5e-4 | 1.5e-3 | 0.995 |
| abalone_19 | 2.3e-4 | 1.4e-3 | 1.0 |

### 3.5 Twenty epochs with Poisson sampling

My RDP accountant (integer orders), noise doubled, δ = 1e-5, observer sees only the sum of all noisy steps. Lower bounds for δ at claimed ε = 1. The values use a normal approximation. 200,000 simulated runs confirm the large values. The simulation cannot resolve values near 1e-4 (for mammography, raw ≤ 2C, it gave no signal).

| data set | L = 64, any raw | L = 64, raw ≤ 2C | L = 512, any raw | L = 64, noise per record | L = 512, noise per record |
|---|---|---|---|---|---|
| yeast_me2 | 0.67 | 4.1e-4 | 0.73 | 2.7e-3 | none found |
| car_eval_4 | 0.59 | 3.8e-4 | 0.65 | 1.5e-3 | none found |
| mammography | 0.41 | 6.5e-5 | 0.43 | 1.4e-2 | 5e-7 |
| abalone_19 | 1.00 | 3.0e-4 | 1.00 | 0.44 | 3.3e-2 |

The note has 0.62, 0.54, 0.39, 1.0. My values are slightly larger; both are lower bounds, so they agree. The claim "δ at least 0.39 to 1.0" is confirmed for parallel majority gradients **with raw norms far above `C`** (up to `n/(n_1+1)`, about 127 C for abalone_19). With raw norms of 2 C the true δ is only 6e-5 to 4e-4. **The question file joins these two numbers in one sentence. They belong to different instances.**

*Noise per record, one full-batch step:* a violation needs `2 + (n_0-1)/(n_1+1) + n_1/n_0 > 2√n`. No data set of Table 2 satisfies it. With `n_1 = 1` it holds for all large `n` (the left side grows like `n/2`).

**Distance to the experiments.** The sizes are those of Table 2. Parallel gradients are a worst case; gradients in random directions move much less. Batch size and δ are my choice. I did not check the note's simulation with a sigmoid model.

### 3.6 Theorem 11

**K ≥ 3 classes: reproduced.** Counts (1000,1,1000), one label 0 → 1: the sum `Σ_others|w_i-w'_i| + w_z + w'_z` is 2.988 instead of at most 2. With `ε = 1`, `nλ = 10`, `c = 1/4`, dimension 1, softplus loss: log density ratio **1.4174**. For K = 10: 4.6274. Minority 20: 1.315. Minority 100: 0.978 (no violation). All agree with the note.

**Two classes: the note stops too early. This is a new finding.** The note says that the sum is `2(n-1)/n < 2` and that it did not re-prove the determinant step. The noise step is indeed right. **The determinant step is not.** The proof uses that `E` has rank at most 2, with only the changed record in `E`. But all weights change, so `E` has full rank.

*Construction.* Logistic loss (`c = 1/4`), binary labels, orthonormal features, evaluation at `β = 0`, where `ℓ'' = 1/4` for each record. `Λ = nλ`, `a = c/Λ`, `Δ = 0`, `ε' = ε - 2log(1+a) > 0`. One minority record. One majority record `z` gets the minority label and a new orthogonal feature. Then

`det A'/det A = [(Λ+2c/n)/(Λ+c/n)]^{n-2} · Λ/(Λ+c/n) · (Λ+c(n-2)/n)²/(Λ(Λ+c(n-1)/n))`.

For `n → ∞` this tends to **`(1+a)e^a`**, but the proof allows only `(1+a)²`. The noise density at these points changes the log ratio by at most `ε'` in absolute value. So the printed bound fails in the limit if `a - log(1+a) > 2ε'`, which holds when `a` is close to `e^{ε/2} - 1` (then `ε' → 0`).

*Numbers* (`erm_two_classes.py`; closed form and a numerical Jacobian agree to 9 digits for n = 61):

| ε | n | largest log density ratio | range of nλ with a violation |
|---|---|---|---|
| 1 | 20 | 0.965 | none found |
| 1 | 40 | 1.056 | 0.385 to 0.407 |
| 1 | 1000 | 1.145 | 0.385 to 0.442 |
| 5 | 20 | 7.43 | 0.022 to 0.044 |
| 5 | 1000 | 13.46 | 0.022 to 0.068 |
| 0.1 | 1000 | 0.1010 | 4.876 to 4.915 |

At `nλ = 0.39`, ε = 1: n = 25 gives 0.989, **n = 30 gives 1.013**. The densities are continuous, so a ratio above `e^ε` at one point gives an event that breaks ε-DP.

*Low dimension.* With one minority record, dimension 6 is enough (n = 4177, log ratio 1.022, `nλ = 0.3854`). With the counts of the paper the construction needs more dimensions: 114 for (4145, 32), 286 for (1433, 51), 381 for (1664, 64); none found for ecoli. Table 2 has at most 32 features. **So I found no violation at the counts and dimensions of the experiments.** The range of `nλ` at ε = 1 is narrow. The printed theorem has no condition on `λ`, dimension or counts.

**What stays valid.** Theorem 11 is right for weights that are fixed for each old record (public, or from a DP release). For binary private counts this repair is valid:

> **Corrected binary statement.** l1 weights, `‖x_i‖ ≤ 1`, `|ℓ'| ≤ 1`, `0 ≤ ℓ'' ≤ c`. The output is `(ε' + 2c/(n(λ+Δ)))`-DP. So use `ε' = ε - 2c/(nλ)` instead of `ε - 2log(1+c/(nλ))`.

*Proof.* `‖b-b'‖ ≤ 2(n-1)/n`, so the noise part is at most `ε'`. Write `E = E₊ - E₋`, both positive semidefinite, where `E₊` contains the records whose weight grows and the new form of `z`. Then `det(A+E)/det A ≤ det(I + A^{-1/2}E₊A^{-1/2}) ≤ exp(tr(A^{-1}E₊)) ≤ exp(tr E₊/(n(λ+Δ)))`.
For majority → minority, `tr E₊ ≤ c((n_0-1)/n + (n_0-1)/n) ≤ 2c`. For the other direction `tr E₊ ≤ 2c·n_1/n ≤ 2c`, where `n_1` is the count of old minority records. ∎

**An arbitrary `W : D → [0,1]^n`** (as Algorithm 3 allows): one label can switch all weights between 0 and 1. The noise step then moves by order `n`.

### 3.7 Repairs
1. Public class weights. 2. One noisy histogram, then weights from it, and the cost of the histogram is added. 3. For two classes and the full batch: clip first, then multiply with the l1 weight. The same sum gives replace-one sensitivity `2C(n-1)/n`. This is not a proof for Poisson batches.

### 3.8 Public comments
pith.science: page exists, "has not reviewed this paper". Two web searches: no erratum, no comment, no code repository. The ICML 2025 abstract page appeared in the search. **The proceedings PDF is not read; it can differ.**

## 4. W3: loss divided by the tokens of the batch

**Setting.** `n` old records with token counts in `[ℓ, L]`, `0 < ℓ ≤ L`, sum `N`. One record with `m` tokens is added. `S_j` is the token-summed gradient. The clip follows the division.

**Rule A** (weight `1/N → 1/(N+m)`). `1-ρ = m/(N+m)`. It is largest for `m = L`, `N = nℓ`. **Sensitivity `C(1 + nL/(nℓ+L))`**, supremum `C(1+L/ℓ)`.

**Rule B** (weight `n/N → (n+1)/(N+m)`). Two cases; the note gives only the first.
- Weight falls (`nm ≥ N`): `n(1-ρ) = (nm-N)/(N+m) ≤ n(L-ℓ)/(nℓ+L)`.
- Weight grows (`nm < N`): `n(1-ρ) = (N-nm)·n/((n+1)N) ≤ (n/(n+1))·(1-ℓ/L)`. This is not larger than the first bound, because `nℓ+L ≤ (n+1)L`.
**Sensitivity `C(1 + n(L-ℓ)/(nℓ+L))`**, supremum `C·L/ℓ`.

**Replacement** (batch size `B` fixed, both rules). `1-ρ = |m-m'|/(R + max(m,m'))` with `R ≥ (B-1)ℓ`. **`2C + (B-1)C(L-ℓ)/(L+(B-1)ℓ)`**.

All three are attained by finite data (Section 2); the suprema over `n` are not. The formulas of notes A and B are the same with `B = n+1`. Equal lengths: rule A `(2-1/(n+1))C`, rule B `C`, replacement `2C`.
**Test.** All length profiles for `n ≤ 6`, `ℓ ≤ 4`, `L ≤ 8`: 156 cases, 0 mismatches.

**AUTO-S clip** `g/(‖g‖+γ)`: the note's supremum `1+(L/ℓ-1)/4` for rule B is right. The largest change per record is `(1-√ρ)/(1+√ρ)`. With `r = L/ℓ`, `ρ = (n+1)/(n+r)`, the sum is `n(r-1)/(√(n+r)+√(n+1))² < (r-1)/4`.

**Effect in one Poisson step** (q = 0.01, σ = 1, ε = 0.5, claimed δ = 2.2e-7; `token_poisson.py`):

| rule, expected batch | L/ℓ = 1 | 4 | 10 | 32 | 100 |
|---|---|---|---|---|---|
| A, 16 | none | 6.5e-4 | 6.0e-3 | 9.3e-3 | 9.9e-3 |
| A, 64 | **1.2e-4** | 5.7e-3 | 9.8e-3 | 1.0e-2 | 1.0e-2 |
| A, 256 | **3.1e-4** | 7.8e-3 | 1.0e-2 | 1.0e-2 | 1.0e-2 |
| B, 16 | none | none | 2.2e-4 | 4.9e-3 | 9.3e-3 |
| B, 64 | none | none | 6.7e-6 | 3.7e-3 | 9.8e-3 |
| B, 256 | none | none | none | 4.6e-4 | 8.9e-3 |

**Correction to note A.** Its √(batch) rule was computed only for rule B. My rule B values agree with it. **For rule A it is false.** If no record is clipped, `Σ_j S_j/N` is a mean, so the random batch size cancels and does not hide the shift. Under rule A, equal lengths are enough for a violation at batch 64, and the effect does not decrease with the batch size. This agrees with note B (ε ≥ 3.83 instead of 1.03), which I did not recompute.

**Public code** (main branches, read on 25 December 2026, not run):

| File | Commit | What it does |
|---|---|---|
| transformers, `src/transformers/loss/loss_utils.py`, lines 36 to 49 | f49b28caecaa | `reduction = "sum"` and division by `num_items_in_batch` if it is given, else `"mean"` over all tokens |
| verl, `verl/trainer/ppo/core_algos.py`, lines 1202 to 1213; `config/actor/actor.yaml`, line 128 | 10ad34e263a8 | default `token-mean`: masked sum divided by the batch token count |
| trl, `trl/trainer/grpo_trainer.py`, about lines 3518 to 3545 | 39b0927efdad | **loss type `grpo` (and `sapo`) uses a mean per sequence, so it is not rule A.** `bnpo` uses the batch token mean; `cispo`, `dapo`, `vespo` divide by `num_items_in_batch` |
| opacus, `opacus/grad_sample/grad_sample_module.py`, lines 401 to 404 | df040e4a1594 | with `loss_reduction="mean"` (default) multiplies by the batch length `n`. With a token mean this gives rule B |
| dp-transformers, `src/dp_transformers/dp_utils.py`, lines 250 to 264 | 544390cb9453 | calls `compute_loss(model, inputs)` without a token count, so a model with the default loss gives a token mean. With Opacus this is rule B |

I found no paper that prints rule A or B as its DP algorithm (three web searches, keyword reading of 2603.03054v2). So W3 is a trap in implementations, not a printed statement that fails. For the libraries without DP it is not an error.

**Prior art.** 2303.00654v3 says that losses which do not split into per-example losses can break the argument. It gives no constant and does not name the token divisor in the passages that I read.

## 5. W4: reward baselines

**(i) Centre with the batch mean, then clip per prompt: `(2n-1)C`.** Upper bound: `n-1` old prompts move by at most `2C`, the removed one gives at most `C`. *Attained for each `n ≥ 2`, `G ≥ 2`*: each old prompt has `k` correct rollouts, `1 ≤ k < G`; prompt `u` has only correct ones. The batch means with and without `u` differ, `m ≠ m'`. Choose `m₀` between them and score vectors `v = (1-k/G)m₀·Me` for correct and `v = (1-m₀)(k/G)·Me` for wrong rollouts. The gradient is a positive multiple of `(m₀-m)·M·e`, so it changes sign. For large `M` all are clipped, and `u` adds `C` in the right direction. Whitening divides by a positive number, so the example stays. Tested for (n,G) = (2,2), (3,3), (5,3), (8,4), (4,5). The raw scores must be of order `n` times `C`, so this is far from practice. For `G = 1` real-valued rewards also work.

**(ii) Clip scores to `C`, then centre: `2(1-1/n)C`**, rewards in [0,1], `n ≥ 2`, any `G ≥ 1`, mean over `G`.
*Proof for G = 1.* Let `m'` be the mean without `u`. Then `r_u - m = (1-1/n)(r_u-m')` and `m'-m = (m'-r_u)/n`. The change is `(r_u-m')[(1-1/n)v_u - (1/n)Σ_{j≠u}v_j]`, with norm at most `1·2(1-1/n)C`. Attained: `r_u = 1`, others 0, `v_j = -v_u`.
*For G ≥ 2.* The bound `(1/G)Σ_g|r_ug-m| + (n-1)|m-m'|` is convex in `(r_u, m')`, so the maximum is at a vertex. With `m' = 0` and a share `p` of ones it equals `2p(1-p/n)`, which grows in `p` for `n ≥ 2`; the value at `p = 1` is `2(1-1/n)`. `m' = 1` is symmetric. ∎ Search agrees for seven pairs (n,G).
*Caution.* For `n = 1`, `G ≥ 2` the change is up to `C/2`, not 0. The final divisor must be public.

**(iii) Clip, then whiten.** `2√(n-1)C` is reached by binary rewards with the population standard deviation. My enumeration for `G = 1` gives exactly this binary maximum for `n = 3, …, 129`. **For real rewards in [0,1] it is not the worst.** Let the old rewards be `0` and a tiny `η`, and the new reward 1. Without `u` whitening blows the tiny differences up to `±1`. With `u` they vanish.

*Upper bound (`G = 1`, population standard deviation, `z = 0` if the deviation is 0, `n ≥ 3`).* `C(√(n(n-1)) + √(n-1))`. Proof idea: on the old records the two whitened vectors are related by `z = αz' + β` with `α ≥ 0`, `β = -z_u/(n-1)`. So `Σ_old(z_j-z'_j)² = (α-1)²(n-1) + z_u²/(n-1)`, and `z_u² ≤ n-1`. Use Cauchy–Schwarz; the worst case is `z_u² = n-1`, `α = 0`.
*Lower bound* (least upper bound within two-valued old rewards, not attained): `√N + max_k[2√(k(N-k)) + (2k-N)/√N]`, `N = n-1`.

| n | `2√(n-1)` | reached with real rewards | upper bound |
|---|---|---|---|
| 4 | 3.46 | 5.14 | 5.20 |
| 9 | 5.66 | 11.28 | 11.31 |
| 33 | 11.31 | 38.15 | 38.15 |
| 129 | 22.63 | 139.81 | 139.81 |

So clip-then-whiten costs about `nC`, close to half of the trivial maximum. A constant in the denominator (TRL has 1e-4) limits the blow-up only for spreads below that constant. With the sample standard deviation the binary value is `2(n-1)/√n`.

**(iv) Own group.** Rewards of the group only, sample standard deviation (`G-1`), advantage 0 if the deviation is 0, scores clipped to `C`, mean over `G`, add/remove one prompt.
*Proof.* `ΣA_g = 0`, `ΣA_g² = G-1`. Let `P` be the sum of the positive `A_g` and `k` their number. Then `ΣA_g² ≥ P²/k + P²/(G-k) = P²G/(k(G-k))`. So `(1/G)Σ|A_g| = 2P/G ≤ (2/G)√((G-1)k(G-k)/G)`. Even `G`: `k = G/2` gives `√((G-1)/G)`. Odd `G`: `k(G-k) ≤ (G²-1)/4` gives the factor `√(1-1/G²)`. Attained by binary rewards and signs. ∎ Search agrees for `G = 2..9`.
A stabiliser `c > 0` makes it smaller. The population standard deviation gives exactly `C` for even `G`. Replacement doubles the value.

**2610.07212v1.** It clips the whole gradient of one prompt, adds noise, and divides by the public `qn`. The advantages use only the own group. Section III-D says that batch-level reward normalisation or whitening "would break it". Its rule has sensitivity `C`. Nothing against it.

## 6. Numbers of the notes that I cannot confirm
- Note A, √(batch) rule: valid only for rule B.
- Note A, "I have nothing against" the binary case of Theorem 11: the printed theorem also fails there, but I found no violation at the counts and dimensions of the experiments.
- Note B, "even G" in A2: not needed. "The exact value for clip-then-whiten is open": the upper bound above is close to the reached value.
- Not checked: sigmoid simulation, the real Opacus run, the random-text sizes (0.03 to 0.11 C), the per-ε table of the smallest raw gradients, the ε table of note B, the PrivMedChat code and its ε values.

## 7. Design of the Lean file and ranking

**One file "weights before the clip" is the right design.** Put W1 first, then W3, then the l1 and balanced formulas, then one Gaussian counterexample. W4(ii) and (iv) do not use the lemma; put them in a second short file "reward baselines". Theorem 11 needs a change of variables in ℝ^d; do not put it in this file.

| Rank | Target | Importance | Collision risk | Length |
|---|---|---|---|---|
| 1 | T1: W1 + W3 (token divisor) | high: default loss, notes of different length | medium | short |
| 2 | T2: W2 l1 form, exact price, "raw ≤ C is safe", Gaussian counterexample | high: rare diseases, printed statement | low to medium | short |
| 3 | T3: W4(ii) and (iv), the safe rules | medium to high | low | short |
| 4 | Theorem 11, binary case, with the corrected ε | medium | low | long |
| 5 | W4(i), W4(iii) | medium | medium / low | medium |

Library: `clip`, `norm_clip_le`, `clip_of_norm_le`, `norm_clip_sub_clip_le` in `DPLean/Core/Sensitivity.lean`; `gaussian_mechanism_gdp_iff`, `gaussian_mechanism_gdp_lower`, `gaussian_mechanism_approx_iff` in `DPLean/Core/GaussianTight.lean`; `deltaGauss` in `DPLean/Core/GaussianProfile.lean`. `clip_smul_unit` in `Paper/Tight.lean` is private: copy its proof.

### T1. Lemma, theorem, token divisor
**Definitions.** `E` a real normed space with an inner product, `C ≥ 0`, `ι` a finite type, `s s' : ι → ℝ`.
**(a)** `0 < s`, `0 < s'` ⟹ `‖clip C (s•h) - clip C (s'•h)‖ ≤ C(1 - min s s'/max s s')` for all `h`; equality for `‖h‖ = C/max s s'`.
*Steps.* 1. Without loss of generality `s ≤ s'`. 2. For `t > 0`, `h ≠ 0`: `clip C (t•h) = (min(t‖h‖, C)/‖h‖)•h`. 3. The norm of the difference is `min(s'x,C) - min(sx,C)`. 4. The two cases of Section 2. 5. `h = 0` is trivial.
**(b)** For all `h`, `u` : `‖(Σ_j clip C (s'_j•h_j) + clip C u) - Σ_j clip C (s_j•h_j)‖ ≤ C(1 + Σ_j(1-ρ_j))`; if `E` is nontrivial there are `h`, `u` with equality.
*Steps.* Upper: `norm_add_le`, `norm_sum_le`, (a), `norm_clip_le`. Lower: `h_j` with the sign of Section 2, `u = C•e`; each term is `C(1-ρ_j)•e`.
**(c)** Token counts `0 < ℓ ≤ t_j ≤ L`, `ℓ ≤ m ≤ L`, `N = Σt_j`, `n = |ι| ≥ 1`. Rule A: `s_j = κ/N`, `s'_j = κ/(N+m)`, `κ > 0` public: the change is at most `C(1 + nL/(nℓ+L))`, with equality for `t_j = ℓ`, `m = L` and the gradients of (b). Rule B: `s_j = n/N`, `s'_j = (n+1)/(N+m)`: `C(1 + n(L-ℓ)/(nℓ+L))`.
*Steps.* Rule A: `m/(N+m) ≤ L/(nℓ+L)` ⟺ `m(nℓ+L) ≤ L(N+m)` ⟺ `mnℓ ≤ LN`, true by `m ≤ L`, `nℓ ≤ N`. Rule B: the two cases of Section 4.
**(d)** `s_j = s'_j`, for example a mean per record or a public divisor: the change is at most `C`.
**Minimum deliverable:** (a), (b), rule A with equality, (d).

### T2. Class weights
**Setting.** `n_0 ≥ 2`, `n_1 ≥ 1`, `n = n_0+n_1`, `C > 0`. `n_0-1` old majority records with raw `g_i`, `n_1` old minority records with raw `h_j`, the changed record with raw `z` in D and `z'` in D'.
`F(D) = Σ_i clip C ((n_1/n)•g_i) + Σ_j clip C ((n_0/n)•h_j) + clip C ((n_1/n)•z)`,
`F(D') = Σ_i clip C (((n_1+1)/n)•g_i) + Σ_j clip C (((n_0-1)/n)•h_j) + clip C (((n_0-1)/n)•z')`.
**(a)** `‖F(D')-F(D)‖ ≤ C(2 + (n_0-1)/(n_1+1) + n_1/n_0)`, attained. *Steps:* T1(a) with `1-ρ = 1/(n_1+1)` and `1/n_0`; signs as in Section 2 (majority `+e`, minority `-e`, `z = -(nC/n_1)e`, `z' = (nC/(n_0-1))e`).
**(b)** If all raw norms are at most `C`, then `‖F(D')-F(D)‖ ≤ 2C(n-1)/n`. *Steps:* weights are at most 1, `clip_of_norm_le`, then `(n_0-1)/n + n_1/n + n_1/n + (n_0-1)/n`.
**(c)** Counterexample: the three records of Section 3.4. `F(D) = -3/2`, `F(D') = 3/2`, distance `3 > 2C = 2`. With `gaussian_mechanism_gdp_lower`: for each `σ > 0`, the step `F + N(0,σ²)` is not `(2/σ)`-GDP; each valid `μ` is at least `3/σ`. With `gaussian_mechanism_approx_lower`: each valid `δ` is at least `deltaGauss ε (3/σ)`.
**(d)** No constant repairs it: for `n_1 = 1` the sensitivity is at least `C(n_0+3)/2`.
**(e)** Balanced form: at most `C(2 + (n_0-1)/n_0 + n_1/(n_1+1)) < 4C`. Public weights: at most `2C`.
**Minimum deliverable:** (a) upper bound and equality, (c), and public weights `2C`.

### T3. Safe reward baselines
**(ii)** `n ≥ 2`, `r_i ∈ [0,1]`, `‖v_i‖ ≤ C`: removal of `u` changes `Σ(r_i-m)v_i` by at most `2(1-1/n)C`, attained. Proof: Section 5, five lines; use the case `G = 1`.
**(iv)** `G ≥ 2`, `ΣA = 0`, `ΣA² = G-1`, `‖v_g‖ ≤ C`: `‖(1/G)ΣA_g v_g‖ ≤ C√((G-1)/G)`. Short proof for Lean: Cauchy–Schwarz, `Σ|A_g| ≤ √(G(G-1))`. Equality for even `G` with `A = ±√((G-1)/G)`. The odd factor is optional.

### Rules for a practitioner
1. Before the clip, multiply a gradient only by public numbers or numbers of the same record. 2. Use a token mean per record, or a public divisor. 3. Take class weights from public prevalence, or release the counts once with noise. 4. In RL use the group's own statistics, or clip the scores first and then centre. Do not whiten over the batch.

## 8. Not read
ICML 2025 proceedings PDF of 2411.05733; OpenReview; eprint; citing papers; GitHub issues (the API limit was reached); Zenodo; other formal-proof collections. 2307.13127v3, 2502.11329v1, 2512.03238v1, 2612.01358v1, 2303.00654v3, 2603.03054v2: keyword passages only. 2610.07212v1: passages of Sections I to V only. My own prior-art search was five web queries, so "NOT FOUND" is weak evidence; notes A and B searched more.
