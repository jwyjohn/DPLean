# Referee check of round 13: reward whitening with a positive stabiliser when one patient's rollouts are deleted (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that chose the targets and coordinates this work. The candidates under review came from a search by a different model (gpt-6.3-astra); the Lean proofs were written later by that model. The work belongs to round 14; the file name keeps the prefix of round 13. The scouting notes and brief files that the review names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. A short list of the claims is `reviews/claims_scan14.md`; the claim names of the review differ from the theorem names of the final document `docs/高斯胜者的精确曲线、排行榜、检索过滤器、接连的批与图训练的裁剪.md`. Claims that are not in the final document were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan13_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. Where the review reads the code of a public program, that is the reviewer's reading of the source pages (the program was not run); this repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

Order of work: Lean file, T8 and the audit first; then the two source papers; then my own statement and expectation (`expectation.txt`); then the scout's note. The task text already gave the scout's main claims.
The programs are in `scratch/night13/opus_s13_stabwhite/`. I did not run `whitening.py`. The Lean target is a hand proof with numerical checks. It is not compiled.

## 0. Verdicts

| Claim | Verdict | Prior art | Collision risk |
|---|---|---|---|
| Sensitivity is exactly `(C/b) max F`; `(b, rho) = (m, m/n)` for actual counts | **Correct** (re-derived) | FOLLOWS EASILY (`update_le`, `exists_update_eq`) | low |
| Two levels in each block, with a used 0 and a used 1 | **Correct**. Each step re-derived; no counterexample | NOT FOUND | low |
| Public divisor, `D < d`: `F <= 2q/(sqrt q + nc)` | **Correct** (re-derived) | NOT FOUND | low |
| Private divisor, `c = 0`: the sign formula | **Correct**, a supremum | FOLLOWS EASILY from T8 | low |
| Example `134.54641 C` and `1.08114 C`; supremum `1.18901447 C` | **Reproduced**. The first two are not maxima: the maxima are `142.44415 C` and `1.14283 C` | - | - |
| New here: a closed-form upper bound for each `c >= 0` and both divisors (section 5) | hand proof; no violation in 60,000 arrays for each divisor | NOT FOUND | low |

## 1. Statement

One full batch, `n = m + r`, `m, r >= 1`, rewards `x` in `[0,1]^n`, scores `g_i` with norm at most `C`, any dimension at least 1. One noisy update is seen. Noise is added after the division.
`w = (x - mean)/(D + c)` on the full batch, `w' = (x - mean')/(d + c)` on the retained batch, and `w' = 0` on deleted rollouts.

`U(full) - U(retained) = sum_i (w_i/b1 - w'_i/b2) g_i`. The triangle inequality gives `C sum |w_i/b1 - w'_i/b2|`. Scores `+e` or `-e` with `|e| = C` give equality. So the step is exact.

- Public divisor: `b1 = b2 = G`. This gives `(b, rho) = (G, 1)`.
- Actual counts: `b1 = n`, `b2 = m`. Then `w/n - w'/m = (1/m)((m/n) w - w')`. So `(b, rho) = (m, m/n)` is right.
- For `c > 0`, `F` is continuous on a compact set, so the maximum is attained. For `c = 0` it is in general only a supremum.
- The exactness needs free score vectors. It is a worst case.

## 2. The reduction to two levels, step by step

Write `z = u + v0`. `v0` is constant on the retained block, has sum zero, and is orthogonal to `u`. So `n D^2 = m d^2 + |v0|^2` and `D >= sqrt(m/n) d`. Take the signs `s` of the coefficient differences.
Put `A = -s.u`, `B = s.v0`. The signed objective is `L = A (1/(d+c) - rho/(D+c)) + rho B/(D+c)`.

| Step | Check |
|---|---|
| Slope on the retained block | `rho/(D+c) <= 1/(d+c)` if `D >= d` (public), and always for `rho = m/n`: `(m/n)/(sqrt(m/n) d + c) <= 1/(d+c)`. So the signs do not increase with the reward, and `A >= 0` |
| `B >= 0` | the deleted part is `sum |v0_i|`, which is at least the absolute value of the retained part, because `v0` has sum zero |
| Average the retained rewards in each sign class | `A, B, v0` do not change. `n D^2` and `m d^2` fall by the same amount. So `D - D' <= sqrt(m/n)(d - d')`, and `D' >= d'` stays true. The bracket does not fall. `L` does not fall |
| Average the deleted rewards, if `B >= A` | the numerator `B - A` of `1/(D+c)` is fixed and nonnegative, and `D` falls. `L` does not fall |
| Deleted rewards, if `B < A` | for fixed signs the numerator is affine in the deleted vector and `D + c` is convex. If each vertex of `{0,1}^r` had a smaller ratio than `(B-A)/(D+c) < 0`, averaging would give a contradiction. So a binary vertex is at least as good |
| New signs | `F(new) >= L(new) >= L(old) = F(old)` |
| Stretch the range to `[0,1]` | this replaces `c` by `c * range`. `dL/dc = -A/(d+c)^2 - rho(B-A)/(D+c)^2 <= 0`, because `B >= 0` and `rho/(D+c)^2 <= 1/(d+c)^2` |
| Public, `D < d`, also after a switch in a step | `|v0|_1 <= K |v0|_2`, `K = 2 sqrt(q/n)`; `m(d^2-D^2) = r D^2 - |v0|_2^2`; `4q >= nr`. Together with `D <= 1/2` they give `F <= 2q/(sqrt q + nc)`. This value is in the family |

**One detail for a formal proof.** If all retained differences are zero (`D = d` and equal means), the signs must be chosen the same way for all of them. With arbitrary signs at ties, `A >= 0` can fail.
My first step test showed this. The note says "breaking zero ties consistently", so it is not a gap.

**Search for counterexamples (own programs).**

| Test | Result |
|---|---|
| All `(m, r)` with `2 <= n <= 8`, `c` in `{1e-6, .01, .1, .3, 1, 3}`, both divisors (336 cases). General maximum: 16,000 starts of four types, then Nelder-Mead and Powell from up to 15 points. Final values with 60 digits | largest excess of the general maximum over the two-level maximum: **0** (no positive excess above rounding) |
| All sorted grid vectors, `2 <= n <= 9`, 5 or 6 grid levels, same `c`, both divisors | largest relative excess `3.0e-16`, at `(3, 6, c = 1, public)`: rounding |
| Each step of the table on 60,000 random and near-degenerate arrays, `n <= 18`, both divisors | largest relative loss `8e-11`: rounding |

The two-level value in the first test is the better of (i) a grid and local search over all `(i, j)` and (ii) a local search from the sign-class averages of the general optimum. Part (ii) was needed.
Two earlier versions with part (i) only showed false excesses: `2.0e-3` at `(4, 2, 1e-6, private)` and `2.5e-4` at `(2, 3, 0.1, private)`. In both cases the two-level search had missed the optimum.
A practitioner who codes the "finite" computation can make the same error. The two retained levels can differ by only `1e-5`, so the search needs a logarithmic scale.

## 3. Numbers

Exact sensitivity in units of `C`. Public divisor `G = 4`. "T8" is `c = 0`. Two different searches over `(i, j)` and the two free levels agree to all printed digits. These are numerical maxima, not certified ones.

| n | r | public T8 | 1e-8 | 1e-4 | 1e-2 | private c=0 | 1e-8 | 1e-4 | 1e-2 |
|---|---|---|---|---|---|---|---|---|---|
| 64 | 1 | 17.857 | 17.848 | 16.980 | 10.277 | 1.1316 | 1.1311 | 1.0763 | 0.6534 |
| 64 | 4 | 19.363 | 19.357 | 18.776 | 13.864 | 1.2709 | 1.2706 | 1.2328 | 0.9131 |
| 64 | 16 | 20.785 | 20.781 | 20.466 | 17.551 | 1.5225 | 1.5223 | 1.4984 | 1.2736 |
| 256 | 1 | 67.867 | 67.816 | 62.864 | 28.940 | 1.0643 | 1.0635 | 0.9860 | 0.4547 |
| 256 | 4 | 71.435 | 71.400 | 67.922 | 41.108 | 1.1317 | 1.1311 | 1.0763 | 0.6534 |
| 256 | 16 | 77.460 | 77.436 | 75.107 | 55.460 | 1.2709 | 1.2706 | 1.2328 | 0.9132 |
| 512 | 1 | 133.526 | 133.405 | 121.656 | 47.039 | 1.0451 | 1.0442 | 0.9523 | 0.3686 |
| 512 | 4 | 138.768 | 138.683 | 130.361 | 69.585 | 1.0919 | 1.0912 | 1.0260 | 0.5489 |
| 512 | 16 | 148.255 | 148.197 | 142.444 | 95.949 | 1.1890 | 1.1886 | 1.1428 | 0.7726 |

- **T8's conclusion does not change for a common stabiliser.** The loss against `c = 0` is at most 0.1 % for `1e-8`. It is between 1.5 % and 8.9 % for `1e-4`. For `1e-2` it is 16 % to 65 %, but the change is still of the order of the batch.
- T8's sentence that a positive `c` can make the change much smaller "for such rewards" is right for fixed rewards. The worst rewards then move: the retained spread becomes about `sqrt(c D)` (`d = 0.004` for `(512, 16, 1e-4)`).
- **The private divisor is not a remedy.** The two columns have different units. For `(512, 16, 1e-4)`, `142.444 * G/m = 1.149`, against `1.143`. After rescaling the two conventions cost nearly the same. One patient can move an *averaged* update by more than `C`.
- In the optima that I found, one level in the deleted block was enough in most cases. I did not prove that it is always enough.

**Form of the stabiliser in code.** TRL v0.11.0 `masked_whiten` multiplies by `rsqrt(var + 1e-8)`, with Bessel's correction by default. A search summary says the same for verl. I did not open the verl source.
This is not `sd + c`. For `(512, 16)` my restricted search gives at least `145.85 C` (public) and `1.1706 C` (private) with the population variance, and `145.71 C` and `1.1694 C` with Bessel. So the conclusion is the same.
The two-level proof is only for population `sd + c`. I did not prove it for these other forms. Algorithm 1 of 2610.07212 uses `c = 1e-4` and `G - 1`, but inside one prompt group.

## 4. Prior art

- **arXiv 2610.07212v1** (Section III-D, Algorithm 1, Theorem 1; read through a page tool, not the last 23,000 characters). Unit: one prompt slot, present or absent. Advantages use the group of one prompt. The noisy sum is divided by the public `qn`.
  The text says that whitening across prompts would break the isolation of records. It gives no number. It says that a person with `k` prompts has only group privacy. The theorem is not affected by our result.
- **arXiv 2403.13041v4, Proposition 6** (statement and Appendix C.4). `2/(sigma_min^3 n) + 2/(n sigma_min)` for one common point in the unit ball. The proof uses a mean change of `2/n`. No stabiliser, no group deletion, no change of a whole update.
- **arXiv 2310.16960v2** and **2510.21060v2** (first 100,000 characters of the second): no batch normalisation of advantages in the parts read.
- Searches: DP with GRPO, PPO or policy gradient and normalisation; z-score sensitivity with a stabiliser; Zenodo, GitHub and pith.science by search engine; work of December 2026. A machine analysis of 2610.07212 (hypepaper.app) has no number for this.

Status: "batch statistics break the per-record bound" is **KNOWN**. The sensitivity as an L1 norm **FOLLOWS EASILY**. The two-level reduction and the closed-form bound with `c`: **NOT FOUND**. Collision risk **low**.

## 5. Importance and depth

A small exact answer. The message is more useful than the formula: a stabiliser of `1e-8` to `1e-4` does not repair whole-batch whitening, and division by the actual count does not repair it.
The advice of T8 stays: use statistics inside one prompt or one patient, or a public baseline.

The two-level reduction is usable, but it is a set of `(m+1)(r+1)` nonconvex problems with two variables, and it is easy to miss the optimum. An optimiser gives a value from below, which is the unsafe side for calibration.
A closed-form **upper** bound is more useful. I recommend this one.

**Bound.** For `c >= 0` and `rho` in `{1, m/n}` put `kappa = 2 rho c/(1+2c)` and

`H = max_{s,t} [ (1 - sqrt kappa)^2 sqrt(m^2 - s^2) + (rho/(1+2c)) sqrt(n(r + s^2/m) - (s+t)^2) ]`

over sums `s, t` of `m, r` signs. Then `F <= H`. At `c = 0` it is `signBound m r` (public) and `m` times the private sign formula. So it is sharp there.

| (n, r) | c | public exact | public H/4 | private exact | private H/m |
|---|---|---|---|---|---|
| (512, 16) | 1e-8 | 148.197 | 148.221 | 1.1886 | 1.1887 |
| (512, 16) | 1e-4 | 142.444 | 144.824 | 1.1428 | 1.1618 |
| (512, 16) | 1e-2 | 95.949 | 116.102 | 0.7726 | 0.9333 |
| (512, 1) | 1e-4 | 121.656 | 129.941 | 0.9523 | 1.0171 |
| (512, 1) | 1e-2 | 47.039 | 100.180 | 0.3686 | 0.7843 |
| (64, 4) | 1e-4 | 18.776 | 18.956 | 1.2328 | 1.2444 |

For `c <= 1e-4` it is at most 7 % too large in this table. For `c = 1e-2` and `r = 1` it is a factor 2.1 too large.

## 6. Ranking and Lean target

1. **Recommended: closed-form bound, transfer for both divisors, explicit witness** (about 350 to 500 lines, my estimate).
2. Optional: the two-level reduction (section 2 is the complete proof). The cost is high because of sign classes, vertices and the case change. The practical gain is small.

### Definitions
`changeR rho c x = sum_i |rho * white c x i - Sum.elim (white c (x o inl)) 0 i|`. So `changeR 1 c = change c`.
`stabBound m r c rho = H`, as `univ.sup'` over `Fin (m+1) x Fin (r+1)`, like `signBound`.

### Statements
Finite nonempty `M`, `R`; `m = #M`, `r = #R`, `n = m + r`.

- **(A) Transfer.** `C >= 0`, `b1, b2 > 0`, any real normed space, any real rewards and real `c`:
  `|(1/b1) sum_i white c x i . clip C (g i) - (1/b2) sum_{i in M} white c (x o inl) i . clip C (g (inl i))| <= C sum_i |white c x i/b1 - w'_i/b2|`. If a vector of norm `C` exists, some `g` gives equality.
  Corollaries: `b1 = b2 = G` gives `(C/G) changeR 1 c x`. `b1 = n`, `b2 = m` gives `(C/m) changeR (m/n) c x`.
- **(B) Upper bound.** `x i` in `[0,1]`, `c >= 0`, `rho = 1` or `rho = m/n`: `changeR rho c x <= stabBound m r c rho`.
- **(C) Witness.** `m, r` even, `c > 0`, `rho` as in (B), `0 < h <= 1/2`, `D = sqrt((m h^2 + r/4)/n)`. Retained rewards: half `1/2 - h`, half `1/2 + h`. Deleted rewards: half 0, half 1. Then
  `changeR rho c x = m h (1/(h+c) - rho/(D+c)) + rho r/(2(D+c))`.
  With `D0 = sqrt(r/n)/2` and `h = sqrt(c(D0+c)/rho) - c`, if `0 < h <= 1/2`:
  `changeR rho c x >= m (1 - sqrt(rho c/(D0+c)))^2 + rho r/(2(D+c))`.
- **(D) Release.** One update with noise `N(0, s^2 I)`, `s > 0`, `C >= 0`: `mu`-GDP for add or remove of the patient if `(C/b) stabBound m r c rho <= mu s` for each allowed size pair.

### Proof of (A)
Pad the smaller batch with zeros, take the difference inside the sum, use the triangle inequality and `norm_clip_le`. For equality take `g i = e` where the coefficient difference is nonnegative, and `-e` elsewhere.

### Proof of (B)
0. `D, d <= 1/2`: `n D^2 = sum (x-mu)^2 <= sum (x-1/2)^2 <= n/4`. So `D/(D+c) <= 1/(1+2c)`.
1. *Case `rho/(D+c) <= 1/(d+c)`* (or `d = c = 0`; then the retained coefficients in the smaller batch and `Q` below are zero). It holds for `rho = m/n` from `D >= sqrt(m/n) d`, and for `rho = 1` if `d <= D`.
   Let `w` be signs of the differences, `a = leftPart w`, `s = sum a`, `t` the sum of the deleted signs, `Q = sum_i a_i (y_i - mean y)`. As in `dot_split`,
   `changeR = -Q (1/(d+c) - rho/(D+c)) + rho sum_i pooled w i * white c x i`.
2. Cauchy-Schwarz: `|Q| <= sqrt(m - s^2/m) sqrt(m) d = sqrt(m^2 - s^2) d`.
3. `d (1/(d+c) - rho/(D+c)) <= d/(d+c) - rho d/(1/2+c) = d/(d+c) - 2 rho d/(1+2c)`. If `c = 0`, this is at most `1`. If `c > 0`, put `e = d + c`. It equals `1 + kappa - (c/e + kappa e/c) <= 1 + kappa - 2 sqrt kappa = (1 - sqrt kappa)^2`.
4. Cauchy-Schwarz after centring `pooled w`: the last sum is at most `sqrt(n (r + s^2/m) - (s+t)^2) * D/(D+c)`, and `D/(D+c) <= 1/(1+2c)`.
5. Add 2, 3 and 4. The pair `(s, t)` is one index of the maximum.
6. *Case `rho = 1`, `D < d`.* With `a = D/(D+c)`, `beta = d/(d+c)`: `beta >= a` and `d/(D+c) >= beta`. By `shift_energy` the squares of the differences sum to
   `n a^2 + m beta^2 - 2 m d^2/((D+c)(d+c)) <= n a^2 - m beta^2 <= r a^2`. So `change <= sqrt(n r) a <= sqrt(n r)/(1+2c)`.
   The index of `sign_floor` (`s = m`, `t = 0` or `t = -1`) has first term 0 and second term at least `sqrt(n r)/(1+2c)`. So this is at most `stabBound`.

### Proof of (C)
All means are `1/2`. The retained deviation is `h`, and the full deviation is `D >= h` because `h <= 1/2`. Each retained difference has absolute value `h(1/(h+c) - rho/(D+c))`. Each deleted one has `rho/(2(D+c))`. Sum them.
For the second part use `D >= D0` and step 3 with equality at `h + c = sqrt(c(D0+c)/rho)`.

### Proof of (D)
(A), (B) and `gaussian_mechanism_gdp`, as in the last lines of `patient_gdp_iff`.

### Minimum deliverable
(A) for both divisors, (B), and the first formula of (C). `change_le_binary` and `exists_binary_eq` already give the exact value `2q/(sqrt q + nc)` for 0/1 rewards. So the public sensitivity is never smaller than `(C/G) 2q/(sqrt q + nc)`.

### Library lemmas that help
In `WhiteningPatientUnit.lean`: `shift_energy`, `energy`, `energy_white`, `centered_zero`, `dot_split`, `weighted_le`, `self_pair`, `pooled_energy`, `signScore`, `sign_index`, `sign_floor`, `sign_exists`, `half_signs`, `update_le` and `exists_update_eq` as patterns.
Several are `private`, so the new theorems should go in the same file, or the lemmas must be made public. `weighted_le` drops the factor `D/(D+c)`; step 4 needs a version that keeps it, from `energy_white`.

### Numerical check of the target
(B): no violation in 60,000 random and near-degenerate arrays for each divisor (`n <= 18`, `c` from `1e-6` to `5`). (C): `ref_witness.py` compares the formula with `F` for four size pairs and three `c`; they agree.
For `(496, 16)` and `c = 1e-4` the witness gives `138.40 C` (public) and `1.1114 C` (private).

## 7. Not read or not checked
- The last part of 2610.07212v1 and the second half of 2510.21060v2. The verl and OpenRLHF source files. Google Scholar, OpenReview, and direct searches inside Zenodo and pith.science.
- Pages were read through a tool that returns summaries. I did not see the raw text of the formulas.
- Correlated scores, sampling, several updates, a batch with one patient only (`m = 0`), and the two-level reduction for Bessel's correction or for a stabiliser inside the root.
- The table in section 3 has no certificate from above except `H`.
