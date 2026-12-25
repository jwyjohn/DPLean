# Referee check of round 12: sampling rates from private sizes (Claude Opus 5.6, 25 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan12.md`; its claim names differ from the theorem names of the final document `docs/训练程序的细节、评委与版本、提前停止与三个公开问题.md`. Claims that are not in the final document were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan12_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper or reads the code of a public program, the comparison is the reviewer's reading; a person should compare it with the source before any outside use. This repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

Question file: `reviews/prompt_scan12_rates_check.txt` (claims K1 to K3). Note under review: `research_notes/DP LLM 训练近期顶会论文调研/scan12_continual_training.md`.
My scripts: `scratch/night12/opus_s12_rates/`. I did not open or reuse a script of the scout.
**Order of reading.** I read the public code, the issues and the relevant parts of the papers first, then the note, then I wrote my scripts. The question file already
states the claims, so the reading was not blind.

## 1. Verdict table

| Claim | Correctness | Attained? | Prior art | Closest source | Collision risk |
|---|---|---|---|---|---|
| **1a** domination | **FULLY PROVED** (3.1), under the hypotheses listed there | A bound. Not attained in my cases | FOLLOWS EASILY (joint release, dominating pairs) | Zhu, Dong, Wang (dominating pairs); library `Dominates.compProd` | low |
| **1b** order-2 factor | **FULLY PROVED** for `D'` against `D`. The other direction has `q'(1-q')` in the denominator | exact for the pattern | FOLLOWS EASILY | – | low |
| **1c** `E/(N(1-q))` | **PROVED WITH A CHANGE**: the exact value is `E N/((N+1)^2 (1-q))` | limit | NOT FOUND | 2405.20769v2 (one remark, no number) | medium |
| **1d** sharpness | **PROVED WITH A CHANGE** (3.3): the limit needs `sigma -> infinity`, so also `B -> infinity` | limit, not attained | NOT FOUND | – | low |
| **1e** loader length | **FULLY PROVED** (Section 4). The formula and all rows of the table are right. I add a cleaner and stronger theorem (4.3) | lower bound; the example is within 0.002 of the upper bound for row 2 | **PARTLY KNOWN, and more than the note says** | **2602.17454v1, Section 4.3.7 and Figure 8 (19 Feb 2026)**, not cited in the note | **medium to high** |
| **1f** repair | **PROVED WITH A CHANGE**: a public rate is not enough. Rate, divisor, number of steps and sigma must all be public | – | FOLLOWS EASILY | library `patient_one_direction` | low |
| **2a** | **FULLY PROVED** | bound reached by the one-gradient data | FOLLOWS EASILY | Rényi composition | low |
| **2b** | **FULLY PROVED**, with an explicit bound (5.2) | limit | FOLLOWS EASILY from Kakutani; NOT FOUND for this use | 1803.06416 (no sampling, no dichotomy) | low to medium |
| **2c** | **FULLY PROVED** for `B <= n` | exact at order 2 | NOT FOUND | Euler product | low |
| **3** upper bound | **FULLY PROVED** (6) | – | **PARTLY KNOWN**: same exponent as 2206.07234, Theorem 3.6(2) | 2206.07234v4; 2508.15183, Lemma 7 | medium |
| **3** sharpness | Proved in continuous time (6); discrete steps: numeric 0.96 to 0.99 | supremum, not attained by finite discrete data | NOT FOUND | – | medium |
| **3** best order at the stop fails | ONLY NUMERIC: 3.11 at 120 versions, reproduced | – | KNOWN in kind | 2203.05481 | medium |

## 2. The public code (read on the web on 25 December 2026; not run)

Repository `meta-pytorch/opacus`. Branch `main`; `opacus/version.py` says 1.6.0. PyPI: 1.6.0, uploaded 5 May 2026. Tag `v1.6.0` has the same line numbers for the lines below.
I could not read the commit dates of the single files (rate limit).

| File and line | What it does |
|---|---|
| `data_loader.py` 349 (`from_data_loader`) | `sample_rate=1 / len(data_loader)`, with the length of the loader **of the user**. **The sampler uses this rate** |
| `utils/uniform_sampler.py` 52, 60 to 63 | steps per pass `int(1 / sample_rate)`; one Bernoulli mask over all `len(dataset)` records |
| `utils/uniform_sampler.py` 133 | the same number of steps for the distributed sampler |
| `privacy_engine.py` 432 to 440 (`make_private`) | builds the new loader first, then `sample_rate = 1 / len(data_loader)` of the **new** loader |
| `privacy_engine.py` 441 | `expected_batch_size = int(len(data_loader.dataset) * sample_rate)`: **the divisor** |
| `privacy_engine.py` 461 to 463; `accountants/accountant.py` 77 to 84 | the **accountant** gets this rate for each step |
| `privacy_engine.py` 573, 587 to 594 (`make_private_with_epsilon`) | sigma is computed from `1 / len(data_loader)` and `epochs` |
| `optimizers/optimizer.py` 485 to 504 | noise on the sum, then division by `expected_batch_size` if `loss_reduction="mean"` |
| `data_loader.py` 287 to 290 | `drop_last` is ignored for the new loader (with a warning) |

PyTorch `main`, `torch/utils/data/sampler.py` 353 to 356: the length is `n // B` with `drop_last`, else `(n + B - 1) // B`. `dataloader.py` 268: the default is `drop_last=False`. So the default is the `ceil` rule.

**Answers.**
- *Sampler or accountant?* Both use the rate. The accountant is right for the rate in use. The missing part is the change of the rates of the other records.
- *With `drop_last=True`.* The new loader ignores it, but the rate is still `1/len` of the old loader, so `1/floor(N/B)`. The jump is then between `N = kB - 1` and `N = kB`. It has the same size.
- *Does the number of steps change?* **Yes.** One pass has `L` steps for `D` and `L + 1` for `D'`. A program with a fixed number of epochs makes `E L` or `E(L+1)` steps. If the observer can count the steps, the two data sets are
  separated with certainty (`delta = 1`), without any gradient. The claim of the note is for a fixed public `T` (for example `max_steps`).
- *The divisor changes too*: `int(50000/100) = 500` and `int(50001/101) = 495`. This is a second large leak, see 4.4.
- *Sigma and the reported epsilon also depend on `L`.* A published epsilon shows `L`.
- *Rounding.* `int(1/(1/L))` is `L - 1` for 70 of the 999 values `L = 2..1000` (93, 99, 105, ...). Then the sampler uses `1/L` and the accountant `1/(L-1)`. This error is on the safe side.
- *Which `N` are bad?* `ceil` rule: adding a record costs if `N = 0 mod B`; removing one costs if `N = 1 mod B`. The note names only the first. **For patients with `n` records, a removal changes `L` for about `min(1, n/B)` of all
  cohort sizes.** With `n >= B` it always changes `L`. In Opacus `N` counts records, not patients. So at patient level this is not a rare case.

## 3. K1 (1a) to (1d)

### 3.1 (1a) Domination: FULLY PROVED
**Hypotheses.** Add/remove one patient `x`. Fixed public `T`, `sigma`, divisors and update rule. The others have rates `q_j` (under `D`) and `q'_j` (under `D'`), chosen before the run; `x` has rate `p`. All bits independent. The gradient of each
record is a function of the **released sums so far** and of this record only, the same function for `D` and `D'`; norm at most 1 for `x`. No bound is needed for the others.
**Proof.** Fix the history `h`. Release the pattern `b` of the others with the noisy sum. This only gives the observer more. Given `h` and `b` the sum of the others `s(h, b)` is a known vector, the same for `D` and `D'`. Subtract it (a bijection).
The step is then the pair `prod Bern(q'_j) x [(1-p) N(0) + p N(g_x(h))]` against `prod Bern(q_j) x N(0)`. The second factor does not depend on `b`. The sampled Gaussian with `|g_x| <= 1` is dominated by the one with shift 1, in both directions.
Products keep domination. The bound does not depend on `h`, so adaptive composition gives the `T`-fold product. QED.
**So "give the observer the pattern" is valid for adaptive gradients.** It is *not* valid if a gradient depends on `N`, on the divisor (when it differs), on the batch (batch normalisation), or on hidden state.
**Test.** `dom.py`: 250 random one-step cases (dimension 2, two others with unequal rates, both directions, four eps) and 120 cases with two steps, where the second gradients depend on the first output. No case above the bound.

### 3.2 (1b), (1c)
`r^2/q + (1-r)^2/(1-q) = 1 + (r-q)^2/(q(1-q))` (checked with sympy). This is the order-2 moment of `Bern(r)` against `Bern(q)`; it needs `0 < q < 1`. Rule `q = B/N`: `T N (q'-q)^2/(q(1-q)) = T B N/((N+1)^2 (N-B)) = E N/((N+1)^2 (1-q))`.
The formula of the note is this value up to the factor `(N/(N+1))^2`.

### 3.3 (1d) A short proof, exact at order 2 for finite parameters
Put `V = B(1-q)`, `p = q' = B/(N+1)`. Then `N(q'-q) = -p` and `N(q'-q)^2/(q(1-q)) = p^2/V`, both exactly. Under `D` the released vector has the covariance `diag(V + s^2, s^2)`.
The mean moves by `p (-(1+c), sqrt(1-c^2))`. The Cauchy-Schwarz inequality gives `chi^2 >= p^2 [(1+c)^2/(V+s^2) + (1-c^2)/s^2]`. The maximum over `c` is at `c = s^2/V` (needs `s^2 <= V`), with the value `p^2 (1/s^2 + 1/V)`. So for the best data

    p^2 (1/s^2 + 1/V)  <=  chi^2(D' || D)  <=  (1 + p^2 (e^(1/s^2) - 1)) (1 + p^2/V) - 1.

The quotient goes to 1 if `s -> infinity` and `p^2/V -> 0`. For the curve: let `T p^2 (1/s^2 + 1/V) -> mu^2` with `s -> infinity`, `s^2 <= V`. The test with the linear statistic has the power of `N(mu,1)` against `N(0,1)` in the limit (Lindeberg), and 1a gives the same upper bound.
**Change to the note:** for a fixed `sigma` the term of `x` is `p^2 (e^(1/s^2) - 1)`, not `p^2/s^2`, and the two sides do not meet. At `sigma = 4` the difference is 3 %.

**Table of rule `B/N`, my program `k1cd.py`** (exact two-dimensional step law, FFT for `T` steps, delta = 1e-5). All eight rows agree with the note to 0.005 in eps.

| N, B, T, sigma | reported | example, `D'` against `D` | example, `D` against `D'` | bound 1a | true delta / 1e-5 (note) |
|---|---|---|---|---|---|
| 500, 50, 300, 5 | 1.367 | 1.714 | 1.678 | 1.718 | 19.8 (20) |
| 500, 30, 420, 4.717 | 1.000 | 1.346 | 1.327 | 1.351 | 36.3 (37) |
| 1000, 50, 500, 3 | 1.524 | 1.655 | 1.575 | 1.658 | 3.4 (3.4) |
| 1000, 100, 1000, 8 | 1.551 | 2.075 | 2.063 | 2.077 | 42.6 (43) |
| 2000, 100, 1000, 4 | 1.584 | 1.715 | 1.670 | 1.716 | 3.3 (3.3) |
| 5000, 250, 1000, 4 | 1.584 | 1.638 | 1.589 | 1.638 | 1.7 (1.7) |
| 5000, 100, 2500, 1.5 | 3.232 | 3.262 | 3.019 | 3.262 | 1.17 (1.17) |
| 20000, 500, 2000, 1.5 | 3.680 | 3.687 | 3.374 | 3.687 | 1.03 (1.03) |

## 4. K1 (1e): the length of a data loader

### 4.1 The Cantelli bound, derived again
Data: the others have the gradient `e` (norm 1), `x` has the gradient 0. `S` is the sum over the steps of the coordinate along `e`. `D`: mean `T N q`, variance `V = T(Nq(1-q) + s^2)`. `D'`: mean `T N q'`, variance `V'`. Event `S >=` the midpoint.
Cantelli: `P_D(S < mid) <= V/(V+h^2)` and `P_D'(S >= mid) <= V'/(V'+h^2)`. So the printed formula is right, **for the direction `D` against `D'`** (the smaller data set first). The other direction has `V` and `V'` exchanged.
**The Cantelli bound does not prove the example of the question.** For `N=50000, B=500, T=100` its value is `-0.36`. The value 0.63 comes from the exact law. Cantelli gives 0.463 for `T = 1000` at eps 1.828, as the note says.

### 4.2 The table, my program `k1e.py` (exact law of `Bin(NT, q) + N(0, T s^2)`)

| N, B, T (sigma 1) | reported eps | true delta >= (note) | upper bound 1a at this eps | true eps at 1e-5 >= (note) |
|---|---|---|---|---|
| 50000, 500, 1 | 0.199 | 0.0253 (0.025) | 0.0255 | 0.84 |
| 50000, 500, 100 | 0.718 | **0.631** (0.63) | **0.633** | 11.48 (11.4) |
| 50000, 500, 1000 | 1.828 | 0.999 (0.998) | 0.999 | 54 (54; mine by the Gaussian formula) |
| 1000000, 1000, 3000 | 0.256 | 0.563 (0.56) | 0.563 | 8.38 (8.3) |
| 5000, 50, 1000 | 1.828 | 0.443 (0.44) | 0.465 | 11.36 (11.3) |
| 2000, 20, 1000 | 1.828 | 0.126 (0.12) | 0.156 | 6.41 (6.4) |
| 5000, 50, 1 | 0.199 | 9.0e-5 (8.9e-5) | 1.05e-4 | 0.25 |

The upper bound shows that no data are much worse. **Simulation with all 50001 records** (`sim_all.py`, one random bit per record and step, 3300 runs for each side, `x` with the gradient `-e`): means 49999.8 and 49505.8; with the best single
threshold `delta >= 0.597 +- 0.013`. The exact value for one threshold is about 0.60 (the note: 0.595). The best test uses the likelihood ratio and gives 0.631.
A shorter first run (350 runs, other seed) gave 0.535 +- 0.044 at the middle threshold; I repeated it with more runs for this reason.

### 4.3 A cleaner and stronger theorem (new here)
Let `N = m B`, rule `q = 1/ceil(N/B)`, so `q = 1/m` and `q' = 1/(m+1)`. Then `h = T B/(2(m+1))` and `V, V' <= T(B + sigma^2)`. So for each eps

    delta(eps)  >=  1 - (1 + e^eps) / (1 + T B^2 / (4 (m+1)^2 (B + sigma^2))).

**Consequence.** Fix `m`, `sigma`, `T`. The usual account sees only the rate `1/m`, `sigma` and `T`, so its answer does not change with `B`. But the true `delta(eps)` goes to 1 for each eps when `B` grows, **even for one step**.
So under this rule no function of (rate, sigma, steps) with values below 1 is a valid account. This is an impossibility statement, not one example. Under the rule `B/N` with a fixed ratio the opposite holds: the extra term goes to 0.

| m, B, T, sigma, eps | this bound | exact law of the count | usual account (order 2) |
|---|---|---|---|
| 1, 100, 1, 1, 1 (full batch, 100 records) | 0.483 | 1.0000 | delta <= 0.25 |
| 1, 1000, 1, 1, 3 | 0.668 | 1.0000 | <= 0.034 |
| 100, 10000, 100, 1, 2 (one epoch, N = 10^6) | 0.671 | 1.0000 | <= 0.035 |
| 100, 10000, 1000, 1, 3 | 0.914 | 1.0000 | <= 0.015 |

**Full batch** is the extreme case: with `N = B` the rate is 1. One more record gives the rate 1/2.

### 4.4 The divisor is a second large leak in the same code
At `N = 50000, B = 500` the divisor goes from 500 to 495, so the noise of the released mean grows by 1 %. With **all gradients zero** and `K` released numbers (steps times parameters), the exact chi-square computation (`real.py`, part B) gives at eps 0.718:
`delta >= 0.016, 0.35, 0.965, 1.000` for `K = 10^3, 10^4, 10^5, 10^6`. So one step of a model with `10^5` parameters is enough, and no aligned gradients are needed. The dependence on the dimension is known (2605.15648v1, Appendix A; issue 819), but
there the divisor moves by 1 for a fixed `q`. Here it moves by about `B^2/N`. The note is right that the rate is a separate channel: a public divisor does not remove it.

### 4.5 The smallest violation
Let the clipped gradients of the others have the mean `g` with the norm `a` and the second moment `M`. The best linear test has `mu^2 = T (N|q'-q|)^2 g^T (s^2 I + N q(1-q) M)^(-1) g`. If the rest is spread over many directions this is about `T (B^2/N)^2 a^2/(s^2 + B a^2)`.
The noise from sampling also falls with `a`, so **little alignment is needed; the turning point is `a ~ sigma/sqrt(B)`**. Table: true delta at the reported eps (`real.py`, 10^6 directions, `x` orthogonal with norm 1).

| setting (sigma 1) | a = 1 | 0.1 | 0.03 | 0.01 | 0.003 |
|---|---|---|---|---|---|
| 50000, 500, T = 100 | 0.63 | 0.57 | 0.28 | 0.024 | 5.3e-5 |
| 50000, 500, T = 1000 | 0.999 | 0.997 | 0.89 | 0.20 | 8.7e-4 |
| 5000, 50, T = 1000 | 0.46 | 0.11 | 7.8e-4 | 1.8e-5 | none |
| 2000, 20, T = 1000 | 0.14 | 2.7e-3 | 2.5e-5 | none | none |

These values use the Gaussian formula for the others. Check with all records, `N = 5000, B = 200, T = 100`, 20 directions: exact separation 2.119 and 2.118, simulated `2.07 +- 0.05` and `2.20 +- 0.05` (two seeds, 1500 runs, `realsim.py`).
A shorter first run (350 runs, `real.py` part C, `a = 0.03`) gave 1.84 against 2.13, about 2.8 standard errors low. The two longer runs do not confirm a difference.
**What a realistic cohort gives.** I have no measured value of `a` for a clinical model, so this is a table of conditions, not a measurement. The observer must see all noisy sums, know the direction and roughly the mean gradient, and `N` must be at a jump.
For an observer who sees only the final model I computed nothing. Without the size condition (`N` not at a jump) the effect of 1e is zero. The smallest case of the note (one step, `N=5000, B=50`) is confirmed: 9.0e-5 against 1e-5.

### 4.6 Is it already reported?
- **arXiv 2602.17454v1** (19 Feb 2026, audit of 12 libraries) [read: abstract, Sections 4.2, 4.3.7, Figure 8]. **The note misses this source.** It audits `make_private`. The text is about `expected_batch_size`. **The caption of Figure 8 says that `sample_rate` is private under
  add/remove, and calls this a "parameter instability bug".** It gives no size. It says that the loss falls as `n` grows and that the violation is for small data sets. It does not mention the jump of `ceil`. For rule 1e the last statement about small sets does not hold: `N = 10^6` is bad.
- **2605.15648v1** (15 May 2026) [part: Sections 5.4, 5.5, Appendix A]. The divisor `floor(Nq)`. The theorems fix the sampling ratio `q` for both data sets. No change of `q`. It has a pith.science page: a first read of the abstract only, no comment on rates.
- **2405.20769v2** (8 Apr 2025) [discussion]. It says that a rate from the batch size uses the true data set size and that this violates add/remove DP; "only a small detail under Poisson subsampling". No number.
- **Issue 571** (3 March 2023, closed): divisor, 2 to 3 records. **Issue 819** (13 July 2026, open): divisor, with 2605.15648. **Issue 813** (9 April 2026, open), **PRs 814 (open), 815, 816 (closed)**: weighted samplers.
  **PR 849** (18 Oct 2026, open): `batch_size / len(dataset)` or an explicit `sample_rate`. As a default this turns 1e into 1c. **The explicit public rate is the right repair for the rate**; the divisor stays private.
- **2406.06231v4** (4 Sept 2026) [searched by keyword]: inference with a private `n`. I found no sampling rate or DP-SGD statement.
- Not found: the jump, its size, or a proof. The repository FAQ has no warning about it.

**IDP-SGD, 2303.17046v2, Theorems G.1, G.2.** The proof compares `D` with `D \ {x}` and uses the same subset probabilities for both. So it assumes that the rates of the others and sigma are the same for `D` and `D'`. This assumption is not written in the statement.
Reading A (rates fixed and public): the theorems hold. Reading B (Algorithm 2 run on the real group sizes): the proof does not cover the change of rates. By 1c the effect is of order `E/N`, very small at the parameters of that paper.
**2501.17634v2** relies on G.1 for clients. Algorithm 1 sets `q = c/N` and gets the rates from the real group sizes `|G_p|`, so reading B applies. I did not recompute the numbers of the note for its cohorts, except `N=500, B=30` with delta 1e-5 (36 times the target).

### 4.7 (1f) The repair
Four quantities must be public constants: the rate, the divisor, the number of steps, sigma. Then the usual account is valid (library theorem `patient_one_direction`). In the code as read: take a public length `L0`, sample with `1/L0`, make `L0` steps per pass, and
replace the divisor by a public number (`loss_reduction="sum"` with a scaled learning rate, or set `expected_batch_size`). I did not run this. The last row of a rule for practitioners: **never compute the rate from the cohort; if you cannot avoid it, `B/N` is far safer than `1/ceil(N/B)`**.

## 5. K2: publishing for ever

**Hypotheses.** Add/remove; the patient takes part from version 1; public `q_j`, `T_j`; same sigma; the observer sees all noisy sums.

**5.1 (2a).** Order-2 cost of one step: `log(1 + q^2 (e^(1/s^2) - 1))`, reached by the gradient norm 1 with nobody else. Costs add under adaptive composition, and `log(1+u) <= u`. For delta: `delta(eps) <= (1/4) e^(cost - eps)` for each number of versions. The reverse direction is not larger for `eps >= 0` (library `patient_one_direction`).

**5.2 (2b), complete proof.** Data: only this patient has a gradient, of norm 1. `f = dN(1,s^2)/dN(0,s^2) - 1`. One step has the likelihood ratio `1 + q f`, `E f = 0`. So
`1 - rho = (1/2) E (1 - sqrt(1+qf))^2 = (q^2/2) E [f^2/(1+sqrt(1+qf))^2] >= c(s) q^2`, `c(s) = (1/2) E [f^2/(1+sqrt(1+max(f,0)))^2] > 0`, because `qf <= max(f,0)`. The affinity of all versions is `R_J <= exp(-c(s) sum_j T_j q_j^2) -> 0`.
Take the event `A = {dP/dQ > 1}`. `P(A^c) <= E_P sqrt(dQ/dP) = R_J` and `Q(A) <= E_Q sqrt(dP/dQ) = R_J`. Therefore

    delta_J(eps)  >=  1 - (1 + e^eps) exp(-c(s) sum_{j<=J} T_j q_j^2).

This is stronger than the statement of the note, which has only a limit. It holds in both directions. Check: `c(1) = 0.0908`; `(1-rho)/q^2 = 0.212, 0.186, 0.136, 0.118` for `q = 0.003, 0.05, 0.3, 1`. For 200 steps at `q = 0.3`, eps 1: simulated 0.951, bound with the exact affinity 0.685.

**5.3 (2c).** `prod_j (1 + x^2/j^2) = sinh(pi x)/(pi x)`. Needs `B <= n` (rates at most 1). Table reproduced: 4.287, 6.647, 7.013, 7.056, and 7.0562 for ever by both ways; constant epochs 4.29, 12.57, 22.27, 42.03; late patients 2.770, 0.951, 0.220.

**Rule for a hospital.** Constant steps per version with linear growth: finite for ever. Constant epochs per version: no finite budget. The rates must come from a public plan, not from the cohort (K1).
**Prior art.** 1803.06416 [ar5iv, keyword search]: infinite transcripts on growing data with decreasing budgets; no sampling, no converse. One more web search: nothing found.

## 6. K3 (short check)

**Upper bound, proof.** `L_t` = likelihood ratio, `V_t` = public sum of squared `mu`. `M_t = L_t^alpha exp(-alpha(alpha-1)V_t/2)` is a supermartingale under `Q`, so `E_Q M_tau <= 1` for each almost surely finite stopping time (Fatou). For `K = e^eps`: `(L-K)^+ <= c_alpha L^alpha K^(1-alpha)` with
`c_alpha = (1/alpha)(1-1/alpha)^(alpha-1)` (maximum of `(x-1)/x^alpha` at `x = alpha/(alpha-1)`). With `eps = alpha V_tau/2 + a` this gives `delta <= c_alpha e^(-(alpha-1)a)`. QED.
**Sharpness, proof in continuous time.** Equality needs `L/K = alpha/(alpha-1)` at the stop. Under the measure tilted by `M`, `log(L/K)` starts at `-a` and has the drift `(alpha-1)/2 > 0` per unit of `V`, so it reaches `log(alpha/(alpha-1))` almost surely if `a > -log(alpha/(alpha-1))`. Stop there.
Small discrete steps approach this value. My backward induction (`k23.py`, `mu = 0.05`, 4000 steps): 0.961, 0.991, 0.968 of the formula for `alpha = 3, 6, 11` (the note: 0.981, 0.991, 0.984 with other steps).
**Best order at the stop**: 0.59, 1.37, 3.11 times the target for `mu = 0.3` and 3, 12, 120 versions. This agrees with the note.
**Compared with the literature.** 2206.07234v4, Theorem 3.6(2), linear boundary: with `alpha/2 = 1/2 + b/Delta` and `a = Delta a'` its `delta = e^(-2a'b)` is exactly `e^(-(alpha-1)a)`. So the only gain is the constant `c_alpha` (0.148 at `alpha = 3`). 2508.15183, Lemma 7 has the same exponent without the constant. 2203.05481v3 gives filters with a fixed end.

## 7. Targets for Lean

Ranking: **(L1)** the loader theorem of 4.3. **(L2)** the upper bound 1a with 1b, and the repair. **(L3)** 2b with the explicit bound, then 2a and 2c. (L4) the upper bound of K3, only if there is time.
Collision: L1 medium to high (issue 819, PR 849 and two audit papers are close); L2 low; L3 low to medium.

### L1. One more record and the length of the loader
**Definitions.** `U` finite, `x` in `U`, `D' = U`, `D = U \ {x}`, `|D| = m B`, `m, B >= 1`. `E` a real inner product space, `|e| = 1`. `g u = e` for `u != x`, `g x = 0`. `P_T` = law of `T` independent copies of `sum_{u in D} b_u g u + sigma Z`, `b_u ~ Bern(1/m)`; `Q_T` = the same with `D'` and `Bern(1/(m+1))`. These are `dpsgd` with constant gradients.
**Statement.** For `sigma > 0`, `T >= 1` and each real `eps`: `hockeyStick eps P_T Q_T >= 1 - (1 + e^eps)/(1 + T B^2/(4 (m+1)^2 (B + sigma^2)))`.
**Corollary (no valid account).** For all `m, sigma > 0, T >= 1, eps` and `d < 1` there is a `B` with `hockeyStick eps P_T Q_T > d`. The usual curve `patientCurve 1 (1/m) 1 sigma T eps` does not depend on `B`.
**Proof.**
1. `S = sum_t <y_t, e>`. Under `P_T`: `S = K + G`, `K ~ Bin(TmB, 1/m)`, `G ~ N(0, T sigma^2)`, independent. Under `Q_T`: `K ~ Bin(TmB, 1/(m+1))`; the bit of `x` does not enter.
2. Means `TB` and `TmB/(m+1)`. The difference is `TB/(m+1) = 2h`.
3. Variances `TB(1-1/m) + T sigma^2` and `T (mB/(m+1)) (1 - 1/(m+1)) + T sigma^2`. Both are at most `v = T(B + sigma^2)`.
4. `A = {S > TB - h}`. Cantelli, and `u/(u+h^2)` increases in `u`: `P(A^c) <= v/(v+h^2)`, `Q(A) <= v/(v+h^2)`.
5. `P(A) - e^eps Q(A) >= 1 - (1+e^eps)/(1 + h^2/v)`, and `h^2/v = T B^2/(4(m+1)^2(B+sigma^2))`.
6. Corollary: `B^2/(B+sigma^2) >= B/(1+sigma^2)` for `B >= 1`, so the last term goes to 0.

**Minimum deliverable.** `T = 1`, `E = R`, the statement and the corollary. **Numbers:** `m = 100, B = 10000, sigma = 1, T = 1000, eps = 3`: at least 0.914; the order-2 account gives at most `(1/4) e^(1000 log(1+(e-1)/10^4) - 3) < 0.015`.
**Library.** `cantelli_lower` (`Correlated/ErrorFeedbackRelease.lean`; apply it to `-S` for the upper tail); `bin_mean`, `bin_variance` there are private, so make them public or use variances of sums of independent bits; `variance_id_gaussianReal`; `apply_le_hockeyStick`; `dpsgd`, `patientCurve` (`OneDirection/PatientSGD.lean`).
**Text for the docstring.** Public `T`, public divisor, observer sees all sums, `N` a multiple of `B`. Say "the usual account does not cover this rule". Cite 2602.17454, 2605.15648, 2405.20769, issues 571 and 819. Do not say "new bug in Opacus" and do not say that experiments are affected.

### L2. Upper bound and repair
**Statement.** Hypotheses of 3.1. For each real `eps`: `Dominates ((mask q').prod SG_p)^T ((mask q).prod N(0,s^2))^T (run D') (run D)`, and the same with the two sides exchanged. **Order 2:** the moment of the pattern is `prod_j (1 + (q'_j - q_j)^2/(q_j (1-q_j)))`, for `0 < q_j < 1`.
**Proof.** (1) The step is the image of (pattern, noisy value of `x`) under `(b, y) -> s(h,b) + y`. (2) An image does not increase `hockeyStick`. (3) `dominates_groupStep_remove` and `dominates_groupStep_add` for one record; `Dominates.compProd` with the same first factor for the product.
(4) `dominates_adaptiveRun`. (5) Order 2: product over `j` and the identity of 3.2. **Repair:** `q' = q` gives back `patient_one_direction`.
**Minimum deliverable.** One step, both directions, and the identity.

### L3. A zero-one law for publishing for ever
**Statement.** `s > 0`, `q_k` in `[0,1]` the rate of step `k`. (i) If `sum q_k^2 = infinity`, then for each eps the curve of the first `n` steps, for the data where only the patient has a gradient (norm 1), is at least `1 - (1+e^eps) exp(-c(s) sum_{k<n} q_k^2)` with `c(s) > 0`; so it goes to 1.
(ii) If `sum q_k^2 = C < infinity`, then for all data, all `n` and `eps >= 0` the curve is at most `(1/4) exp((e^(1/s^2)-1) C - eps)`. (iii) `sum_j T log(1 + x^2/j^2) = T log(sinh(pi x)/(pi x))` for `x > 0`.
**Proof.** (i) Section 5.2, five lines; affinities multiply over a product measure. (ii) `(L-K)^+ <= L^2/(4K)`, and `E_Q L^2 <= prod (1 + q_k^2(e^(1/s^2)-1)) <= e^((e^(1/s^2)-1)C)`. (iii) `Complex.tendsto_euler_sin_prod` at `z = i x`.
**Minimum deliverable.** (i) with any explicit positive constant, and (ii).

## 8. What I did not read or check
- No PDF, no OpenReview, no Zenodo search, no commit dates of the code files. The library was not run. PR 814, 815, 816: titles only.
- 2602.17454, 2605.15648, 2405.20769, 2406.06231, 2303.17046, 2501.17634, 2203.05481, 2206.07234, 2508.15183, 1803.06416: only the parts named above.
- No pith.science page for 2602.17454 (404). No check of the numbers of the note for `N = 725` and `3383`, nor for the price of a fixed order in K3.
- No worst case for `s^2 > B(1-q)`; no analysis of an observer who sees only the final model; no measurement of `a`.
- One run gave a wrong value: in `real.py` the rows `N = 100000` with `mu^2 > 40` overflow the FFT grid. I do not use these rows.
