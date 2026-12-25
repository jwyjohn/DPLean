# Referee check of round 12: training systems (Claude Opus 5.6, 25 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan12.md`; its claim names differ from the theorem names of the final document `docs/训练程序的细节、评委与版本、提前停止与三个公开问题.md`. Claims that are not in the final document were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan12_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper or reads the code of a public program, the comparison is the reviewer's reading; a person should compare it with the source before any outside use. This repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

Question file: `reviews/prompt_scan12_systems_check.txt` (S1 to S3). Note under review: `research_notes/DP LLM 训练近期顶会论文调研/scan12_training_systems.md`.
My scripts: `scratch/night12/opus_s12_systems/` (`s1_exhaustive.py`, `s1_direct.py`, `s2_account.py`, `page_text.py`). I read DPQuant, the library sources and the related abstracts before the note. I did not run a script of the scout, but I looked at three of them (`dpquant_pld.py`, `dpquant_acct.py`, `pld.py`) after I read the note, to see the setting of its table rows.

## 1. Verdict table

| Claim | Correctness | Prior art | Collision risk |
|---|---|---|---|
| S1(a) `abs(Q x - Q y)^2 <= 3 (x-y)^2 + k^2 max^2` | **FULLY PROVED**, and true for every p >= 1 (general proof here for p >= 3, exact finite check for p = 1..8). 3 is the best constant that serves all p; for one p >= 3 the best is `3 - 2k - k^2` (checked p = 3..8) | scalar effect KNOWN (2207.10635); this inequality NOT FOUND | medium |
| S1(a') new, stronger: `<= 3 (x-y)^2 + K^2 min^2`, `K^2 = 3k^2/(3-k^2)` | **FULLY PROVED** for p >= 3; FALSE for p = 1, 2 | NOT FOUND | medium |
| S1(b) `C sqrt(3 + k^2 n^2)` | **PROVED**; (a') improves it to `C sqrt(3 + K^2 (n-1)^2)` | the linear bound `C(1 + (2n-1)/(2^p+1))` FOLLOWS in one line from the error bound; the square-root form NOT FOUND, but it gains at most 15.5 % | medium |
| S1(c) lower bound `C sqrt(3 + k^2 (n-1)^2)` if `k(n-1) >= 1` | **PROVED** as a lower bound. It is not the exact supremum (relative gap below 1e-5 for bf16) | NOT FOUND | medium |
| S1(d) jump 32 C at n = 4113, first jump at n = 258 | **PROVED** for one cast of the exact sum. FALSE for one-by-one bf16 accumulation (the sum stops at 256) | KNOWN in kind | medium |
| S1 repair (fp32 accumulator, noise before the cast) | correct as a rule | **KNOWN: JAX Privacy documentation already prints this rule.** The note missed it | - |
| S2 DPQuant Prop. 2 | **PROVED WITH A CHANGE**: the proposition as printed fails for a batch statistic; the large epsilon excess needs a measurement batch that is NOT the printed default | factor 2 KNOWN; comment on this paper NOT FOUND | low to medium |
| S3 overflow skip `1-(1-q)^T` | **PROVED**; a remark | FOLLOWS EASILY | medium |
| S3 restart `1-(1-q)^(2k)` | **FALSE as an exact value** (k = 1: `2q(1-q)` plus a small Gaussian term). Valid as an upper bound | FOLLOWS EASILY | medium |

## 2. S1: rounding before the noise

### 2.1 Check of (a)

Method. `Q` is constant on each cell. For a fixed pair of cells the right side is smallest at the nearest ends of the cells (for a': at the vertex of a quadratic). So a finite list of cell pairs is a complete check for one p. I took x in one binade (scaling by 2), y in the same binade, in six lower binades, and y = 0. For smaller y and for opposite signs the far case of the proof is enough. Exact rationals.

| p | (a) violations | best constant A in place of 3 | (a') violations |
|---|---|---|---|
| 1 | 0 | 20/9 | yes |
| 2 | 0 | 20/9 | yes (excess 0.0112 at x in [1,2)) |
| 3 | 0 | 203/81 = 2.506 | 0 |
| 4 | 0 | 795/289 = 2.751 | 0 |
| 5 | 0 | 2.875 | 0 |
| 8 (bf16) | 0 | 197115/66049 = 2.98438 | 0 |

- For p = 3..8 the best constant is exactly `3 - 2k - k^2`. It comes from a jump of two steps: x one step above the first midpoint, y at the first midpoint. It tends to 3. So "3" is best only uniformly in p.
- The coefficient `k^2` cannot be smaller: x and y on the two sides of the first midpoint give a jump of one step with `x - y -> 0`.
- `p >= 3` is not needed for (a). It is needed for (a').
- A direct test of 96000 random pairs with signs (p = 1, 2, 3, 4, 5, 8, 11, 24) gives 0 violations of (a), and violations of (a') only for p = 1 and 2.
- The tie rule has no influence. The proof uses only "nearest point of the grid".

### 2.2 (b), (c) and the true supremum

Model: S is the exact sum of n-1 records with norm at most C, g is one more record, release `Q(S+g)` against `Q(S)`. Removal of one record. The clipped gradients themselves are real vectors.

- (b): sum (a) over the coordinates; the vector of the maxima has norm at most `|S| + |g| <= nC`. Correct. With (a') the vector of the minima has norm at most `|S| <= (n-1)C`.
- So for p >= 3 and `k(n-1) >= 1` the squared supremum in units of C lies in `[3 + k^2 (n-1)^2, 3 + K^2 (n-1)^2]`. For bf16 the relative width of `K^2/k^2` is 2.0e-5. The gap of the note (up to 0.008 C) is closed almost completely.
- My explicit vectors: n = 4113: jump 32.04684 in dimension 16777216 and 32.04611 in dimension 65536; the lower value is 32.04684, the new upper value 32.04716. n = 258: 2.64572 / 2.64575 / 2.64577.
- The value of (c) is not the supremum. Move the coordinates of S that have a jump of one step from the midpoint m to `m(1-t)`, and let g pay `m t` there. The first-order gain is `2 t k^2 R^2`, the cost is `3 t^2 R^2`. The net gain is positive for `0 < t < 2k^2/3`. The effect is of relative size 1e-5. Say "at least" and never "exactly".
- Whether the supremum is attained by finite data: not decided. The values of (c) are limits (binade to 0, dimension to infinity).
- For `k(n-1) < 1` the square-root bound is not sharp. The linear bound is then the better one.
- **Size of the improvement.** The linear bound is about `C(1 + kn)`. The ratio `(1+t)/sqrt(3+t^2)` is at most `2/sqrt(3) = 1.155` (at t = 3). So the vector statement is new in form, but a practitioner gets the same message from the one-line bound.
- Replacement of one record: `|x - y| <= 2C`, so (a) gives `C sqrt(12 + k^2 n^2)`. Not studied for sharpness.

### 2.3 (d) and the smallest violation

Exact: jumps 2, 4, 8, 16, 32, 64 at n = 258, 515, 1029, 2057, 4113, 8225. First jump above 1: n = 258 (bf16), n = 2050 (fp16). All reproduced.

Changes to the note:
- **The smallest batch is 2 in dimension 1, not 3.** S = 129.5/256 - 1e-9, g = 1: jump 1.00390625. In high dimension one record is enough, because `Q(g)` can have norm up to `(1 + k/2) C`.
- **(d) needs the word "one cast of the exact sum".** If ones are added one by one in bf16, the sum stops at 256 and the jump is 0. The example is right for a reduction with a wide internal accumulator and one final cast. I did not check which kernels do this.
- The micro-batch examples are right in my exact run: 192, 832, 3200, 4880 for 4264, 4744, 6544, 8224 records. Each micro-batch sum is an integer that bf16 represents.
- Not reproduced by me: the table for random directions, the Poisson experiment, the simulation "noise first, then bf16 accumulation", the fp32 bound of the repair.

### 2.4 Public code (main branches, read 25 December 2026; I could not get the commit dates)

- **Opacus**, `opacus/optimizers/optimizer.py`, `clip_and_accumulate`, lines 461 to 473: the per-sample gradient and the clip factor are cast to `p.dtype`, then `einsum`, then `p.summed_grad += grad`. `add_noise`, lines 485 to 491: noise with the type of `summed_grad` is added after that. The comment in the code says that parameters are usually fp32 in mixed precision. **Concerned:** the trainable parameters themselves are bf16 or fp16 ("low precision training" in the PyTorch blog). **Not concerned:** mixed precision with fp32 parameters. The blog reports a low-precision run with LoRA on an 8B model, so the configuration is real.
- **fastDP**, `fastDP/supported_layers_grad_samplers.py`, `_create_or_extend_private_grad`, lines 380 to 390: the first micro-batch gets the noise in `param.dtype`; later micro-batches are added to the noisy value. The sum of the first micro-batch is formed before the noise, in the promoted type of activations and backprops.
- **JAX Privacy**, `jax_privacy/clipping.py`, lines 566 to 569 and 643: `dtype=None` keeps the type of the function output. This docstring speaks of overflow. **But the documentation page "Mixed Precision Training" (Sharp Edges) recommends to accumulate clipped gradients in at least float32 through this argument, and to add noise in at least float32.** Its reason is stability and efficiency. It does not name sensitivity. The sentence of the note that the documentation speaks about overflow only must be changed.

### 2.5 Prior art

- arXiv 2207.10635v2 (10 November 2022): sensitivity of rounded float sums, scalar, with an upper bound by reduction to accuracy (sensitivity <= ideal + two rounding errors). It names bf16 (a reference), names Opacus, and suggests that the attack applies to DP-SGD with a chosen loss. The linear vector bound is this argument with the triangle inequality in l2.
- arXiv 2612.32043v1 (19 December 2026): hidden states of mixed precision (loss scale, amax buffers). It lists rounding hazards as separate and cites 2207.10635 for them. It does not treat the type of the sum.
- arXiv 2611.01411v1 (1 November 2026): batch-dependent int8 routing. Different mechanism.
- JAX Privacy issue 538 (11 December 2026, open, no maintainer answer): fp32 clipping leaves the integer grid radius by 4.9e-9 relative.
- Mironov 2012: 2207.10635 reports that it already warns about the sensitivity of float sums. I did not open it.
- I found no source with `sqrt(3 + k^2 n^2)` or with a bf16 statement for DP-SGD. Three web searches, not a complete search.

**Rule for a practitioner:** fp32 accumulator, noise before the cast. If the sum was cast once to p bits, use `sigma / min(1 + (2n-1)/(2^p+1), sqrt(3 + k^2 n^2))` in the accountant. n is the number of records in the step, so with Poisson sampling a public cap is necessary.

## 3. S2: DPQuant

### 3.1 What v2 prints (15 April 2026, HTML)

- Definition 2: datasets that differ on at most one example. Add/remove or replacement is not said. Definition 3 is the sampled Gaussian mechanism with Poisson sampling.
- Algorithm 1: B is an input. For each policy and each repetition it runs DP-SGD updates on B, then takes the **mean** loss over B. The vector of differences to the baseline is clipped **once** to norm C, then `N(0, sigma^2 C^2)` is added. It calls the accountant with rate `|B|/|D|`, one step, noise sigma.
- Proposition 2: this is a sampled Gaussian mechanism with that rate and noise `sigma_measure`.
- Appendix A.11: noise `sigma^2 C^2` is called equivalent to `sigma^2` "when the sensitivity of R-hat is 1". The clip bounds the norm. The proof does not bound the difference of two clipped vectors.
- Table 3: 60 epochs, one measurement every 2 epochs, R = 2, `sigma_measure` = 0.5, `C_measure` = 0.01, and **`n_sample` = 1, "test samples for loss measurement"**. Table 5: training sigma 1, delta 1e-5, batch 1024 or 512, physical batch 128.
- v1: Proposition 2 in the body has the rate `n_sample/|B|`; its appendix has `|B|/|D|`. The same one clip.

### 3.2 Readings

| Reading | Proposition 2 |
|---|---|
| R1: Poisson batch, one clip of the batch statistic, add/remove (Algorithm 1 as printed) | fails; the sensitivity is 2C |
| R2: fixed batch size, replacement | the sensitivity is also 2C; the accountant also has the wrong relation |
| R3: `n_sample = 1` is the expected size of a Poisson batch | the single step fails by a little (a second record can be in the batch); the total epsilon has no violation in the ResNet18/GTSRB row |
| R4: at most one record in the batch, and without the record the batch is empty with output 0 | right; not a Poisson batch and not one uniform draw |
| R5: "clip the resulting loss value" (Section 5.4) means one clip for each record, then a sum | right, but Algorithm 1 does not do this |

**The printed default is nearest to R3.** The size 128 is the physical batch of Table 5, not a printed measurement batch. The note says that several readings exist, but the headline 20.8 needs a sentence that it is not the default.

Can the bad pair occur? Let the other m records each have loss difference -C. The new record must have a difference of at least `(2m+1)C`. With C = 0.01 and m = 128 this is 2.57. This is a possible size for a cross-entropy under fp4, but I have no measurement. Algorithm 1 also has internal DP-SGD noise that is not released. The value 2C is therefore a supremum over statistics, reached if the sign of the difference does not depend on this noise.

### 3.3 Numbers (own accountant; claimed value by RDP; Poisson, add/remove, 26640 and 50000 records)

| Setting | claimed | delta at the claimed eps, sensitivity 2C | eps at 1e-5, 2C | eps, sensitivity C |
|---|---|---|---|---|
| GTSRB, batch 128, 28 epochs | 8.00 | 6.9e-3 to 7.3e-3 (Monte Carlo 7.3e-3 +- 0.2e-3) | 20.7 to 20.9 | <= 7.0 |
| CIFAR10, batch 1024, 10 epochs | 7.61 | 1.55e-2 to 1.61e-2 (Monte Carlo 1.57e-2 +- 0.04e-2) | 24.1 to 24.2 | <= 5.7 |
| CIFAR10, batch 128, 56 epochs | 7.97 | 5.6e-3 to 7.0e-3 | 19.8 to 20.3 | <= 7.2 |
| **GTSRB, batch 1 (R3), 28 epochs** | 7.69 | 6.0e-6 to 6.9e-6 | **7.2 to 7.4: no violation** | <= 6.9 |
| GTSRB, batch 1 (R3), 60 epochs | 11.33 | 3.9e-6 to 5.7e-6 | 10.6 to 10.9: no violation | <= 10.6 |
| DenseNet121/GTSRB, batch 1, 16 epochs | 3.83 | 1.6e-5 to 1.9e-5 | 4.6 to 4.8 | <= 3.5 |

- I confirm the table of the note. My upper bounds add what the note did not have: for ResNet18/GTSRB with batch 1 the total is really below the claimed value.
- The rows with batch 1 count each batch as non-empty. With Poisson rate 1/N the batch without the record is empty with probability about 0.37. So the DenseNet121 row (4.6 against 3.83) is pessimistic, and I do not call it a violation.
- The epoch numbers are the largest that keep the claimed value at 8 (or 4). The paper truncates training at the budget, so this is a fair model. The paper does not print these epoch numbers.

What stays valid: the scheduling idea, the utility results, and the accounting after one of the repairs (`sigma_measure/2` in the accountant, or one clip per record).

### 3.4 Difference to round 11 (arXiv 2306.08173)

That paper also clips the batch gradient once, **but its proof uses the correct sensitivity 2c**. Its problem was the order of sigma in b. In DPQuant the factor 2 itself is missing in the proof. So S2 is a real, but small, correction.

Public comments: the pith.science page of the paper has a machine review. It asks for the sensitivity formula and the budget split of the estimator. It does not name the factor 2. OpenReview was not read. I found no code repository.

## 4. S3: visible events

- **Overflow skip.** Proof. Couple the two runs until the first step that samples the record; the probability of no such step is `(1-q)^T`, and the two laws agree there. So `delta(eps) <= 1-(1-q)^T`. A record that always overflows, with others that never do, makes each use visible, so the value is attained for every eps >= 0. Other direction: `max(0, 1 - e^eps (1-q)^T)`. Hypotheses: Poisson sampling, add/remove, the observer sees each skip. It is a remark.
- **Restart with the same noise.** The formula `1-(1-q)^(2k)` is only an upper bound. Take k = 1. Both versions start from the same checkpoint. If the record is in both batches (probability `q^2`), its gradient is the same in both and cancels in the difference. The exact value for a record with a gradient orthogonal to the others is `2q(1-q) + int max(0, (1-q)^2 f_0 + q^2 f_(1/sigma) - e^eps f_0)`. For q = 0.1, sigma = 1, eps = 1 this is 0.1800, not 0.1900; for q = 0.3 it is 0.4201, not 0.51. For k >= 2 the states can differ from the second step on, so only the first step loses this part. The note must change "the curve is" to "at most".

Neither statement is more than a remark. The rule (replace a non-finite record gradient by zero before the sum; new noise after a restart) is useful.

## 5. Ranking of the Lean targets

1. **S1(a) + (b) + (d)**: importance medium to high (all-bf16 fine-tuning), collision medium, about 250 to 400 lines. Recommended.
2. **S1(a')** as an addition: about 100 lines more. Optional.
3. **S2, general rule** (one clip for a batch has sensitivity exactly 2C, multiplier sigma/2): `norm_clip_sub_clip_le_two` in `DPLean/Core/Sensitivity.lean` has the upper half. About 50 lines. Only as an example, no numeric certificate.
4. S3 skip: a remark. (c): not recommended (limit over dimensions).

### 5.1 Definition and statements

No floating-point library is necessary. Use a relation:

```
/-- X is a nearest number with p significant bits to x. Every tie rule is allowed. -/
def IsRnd (p : ℕ) (x X : ℝ) : Prop :=
  (x = 0 ∧ X = 0) ∨
  ∃ (e j : ℤ), (2:ℝ)^e ≤ |x| ∧ |x| < (2:ℝ)^(e+1) ∧
    X = j * (2:ℝ)^(e+1-p) ∧ |X - x| ≤ (2:ℝ)^(e-p)

theorem rnd_sub_sq_le {p : ℕ} (hp : 3 ≤ p) {x y X Y : ℝ}
    (hx : IsRnd p x X) (hy : IsRnd p y Y) :
    (X - Y)^2 ≤ 3*(x - y)^2 + (2/(2^p+1))^2 * (max |x| |y|)^2
```

A concrete `Q` with ties to even (`e = Int.log 2 |x|`) must satisfy `IsRnd`; this one lemma connects the two. Overflow and subnormal numbers are excluded by the free exponent e; say this in the docstring.

**(b)** For `S g : EuclideanSpace ℝ (Fin d)`, `‖S‖ ≤ (n-1)C`, `‖g‖ ≤ C`, `1 ≤ n`, `0 ≤ C`, and coordinatewise `IsRnd` vectors `A` of `S+g`, `B` of `S`: `‖A - B‖ ≤ C * sqrt(3 + (2/(2^p+1))^2 * n^2)`.
**(d)** `IsRnd 8 4113 4128`, `IsRnd 8 4112 4096` (a tie; ties to even select 4096), so the pair has distance 32 at `C = 1`.

### 5.2 Proof of (a), p >= 3, elementary steps

Symmetry: exchange x and y, and change both signs. So let `x > 0`, `|y| <= x`. Let `b = 2^e <= x < 2b`, step `u = b/2^(p-1)`, `m0 = b + u/2`. Facts: `k m0 = u`; `k b >= u/2`; `|X - x| <= u/2`; X is a multiple of u with `b <= X <= 2b`. Relative error: `|X - x| <= x/2^p`, `|Y - y| <= |y|/2^p`. Let `a = x - y >= 0`, `r = 1 + 2^-p`, so `r^2 <= 3`. If `X > b` then `X >= b + u`, so `x >= m0` and `k x >= u`.

1. **y <= 0.** `|X - Y| <= r x + r |y| = r a`. Done.
2. **y >= b.** Y is a multiple of u in `[b, 2b]`, `|Y - y| <= u/2`. Let `|X - Y| = J u`, J a natural number. Then `a >= (J-1)u`. J = 0: trivial. J >= 1: the larger of X, Y is above b; since x >= y, `x >= m0` holds in both cases, so `k x >= u`. Then `3(J-1)^2 + 1 - J^2 = 2(J-1)(J-2) >= 0`.
3. **0 < y < b, X = b.** Then `Y <= b`.
   - `y < b/2`: `b - Y <= x - y + y/2^p <= r a`, because `y < b/2 <= a`.
   - `y >= b/2`: Y is a multiple of `v = u/2`, `|Y - y| <= v/2`. Let `b - Y = J v`. Since `x >= b`: `a >= (J - 1/2) v`. J = 0: trivial. J = 1: `k x >= k b >= v`. J >= 2: `3(J-1/2)^2 >= J^2`.
4. **0 < y < b, X > b.** `k x >= u`. `|Y - y| <= u/4`, `Y <= b`, `|X - x| <= u/2`. Let `D = (X - Y)/u`. So `a >= (D - 3/4) u`.
   - It is enough that `3 (D - 3/4)^2 + 1 >= D^2` for `D >= 3/4`. This is `2D^2 - 4.5 D + 43/16 >= 0`. The discriminant is `20.25 - 21.5 < 0`. Done. (`D >= 1` always, because `X >= b+u` and `Y <= b`.)

Step 4 needs no split into the binades of y, so the proof is shorter than the one in the note. Steps 1 to 4 need only `r^2 <= 3` and `k b >= u/2`, so they also hold for p = 2. Note for step 2: x >= y and nearest rounding on the same grid give X >= Y; if X < Y were allowed by a strange tie rule, then x = y = a midpoint, J = 1, and `x >= m0` still holds.

### 5.3 Proof of (b)

Apply (a) to each coordinate i with `x = S_i + g_i`, `y = S_i`. `max(|S_i+g_i|, |S_i|) <= |S_i| + |g_i|`. Sum: `‖A-B‖^2 <= 3‖g‖^2 + k^2 Σ (|S_i|+|g_i|)^2`. The vector `(|S_i|+|g_i|)_i` has norm at most `‖S‖+‖g‖ <= nC` (triangle inequality for the vectors of absolute values). Take the root (`Real.le_sqrt`, `EuclideanSpace.norm_eq`, `Finset.sum_le_sum`).

### 5.4 Proof of (a'), p >= 3 (optional)

`K^2 = 3k^2/(3-k^2)`.

**Lemma L.** `k^2 (y+a)^2 <= 3a^2 + K^2 y^2` for all real a, y. Proof: multiply by `3 - k^2 > 0`; right minus left is `(3a - k^2 (y+a))^2`-type: `(3-k^2)(3a^2 - k^2(y+a)^2) + 3k^2 y^2 = ((3-k^2) a - k^2 y)^2`. Expand to check.

Each case of 5.2 that uses only "`(jump)^2 <= k^2 x^2`" becomes an application of L. The cases that use no `k` term do not change. Three cases remain, with units u = 1, `b = 2^(p-1)`, `m0 = b + 1/2`, `k m0 = 1`:
- Step 2, J = 2: the smaller value is at least b, so `X >= b+2`, `x >= m0+1`, `a >= 1`. The function `3a^2 + K^2 (x-a)^2` increases for `a >= 1` because `K^2 (x-1) < 3`. At a = 1 it is at least `3 + K^2 m0^2 >= 4`. J >= 3: `3(J-1)^2 >= J^2`.
- Step 4, `y < b/2`: `a >= m0 - b/2 >= 5/2`, so `a + 3/4 <= sqrt(3) a`.
- Step 4, `b/2 <= y < b`: D is a multiple of 1/2. If `Y = b`: D = 1 by L; D >= 2: `a >= D - 1/2` and `3(D-1/2)^2 >= D^2`. If `Y < b`: D >= 3/2. D >= 2: `3(D-3/4)^2 >= D^2`. D = 3/2: `Y = b - 1/2`, `y <= b - 1/4`, `x >= m0`. The function `3(m0-y)^2 + K^2 y^2` decreases in y here, so it is at least its value at `y = b - 1/4`, which is `27/16 + K^2 (m0 - 3/4)^2 >= 27/16 + (1 - 3k/4)^2 >= 27/16 + 9/16 = 9/4`, because `k <= 1/3`. For p = 2, k = 2/5, this step fails, as the exact search shows.

Summation as in 5.3 with `min(|S_i+g_i|, |S_i|) <= |S_i|` gives `‖A-B‖ <= C sqrt(3 + K^2 (n-1)^2)`.

### 5.5 Proof of (c), for the text only

Fix R = (n-1)C and `k R >= C`. Take the binade with step u and first midpoint `m0 = u/k`. Use `d = floor(R^2/m0^2)` coordinates with S slightly below m0 (S is n-1 equal records S/(n-1)). On about `C^2/u^2 <= d` coordinates g is slightly above u: jump 2u. On the others g is tiny: jump u. The squared jump is about `d u^2 + 3 C^2`, and `d u^2 -> k^2 R^2` for `u -> 0`.

### 5.6 Minimum deliverable

`IsRnd`, (a), (b), the instance (d), and the Gaussian consequence through the existing Gaussian mechanism of the library. The docstring must say: single cast of the exact sum; known scalar effect (2207.10635); the rule is already in the JAX Privacy documentation; no library was executed.

## 6. Not read, not checked

- OpenReview and the ICLR proceedings text of DPQuant; Mironov 2012; 2112.05307; 2212.05796; 2606.16809; 2610.07212; 2605.15648 (a search hit); all PDF files. 2207.10635, 2612.32043 and 2611.01411: abstract and passages found by keyword, not the complete text.
- GitHub: commit dates (rate limit). My issue searches for Opacus returned no readable result, so this check is not complete. fastDP issue titles: nothing on this topic. Zenodo was not searched again.
- Not reproduced: Poisson and random-direction simulations of S1, the "noise first" simulation, the visible-event mixture formula (Statement 2 of Candidate 3), the "Checked, no candidate" list of the note.
- No library was run.
