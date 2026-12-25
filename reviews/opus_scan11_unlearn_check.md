# Referee check of round 11: unlearning (Claude Opus 5.6, 24 December 2026)

> Note for this repository: this is the text of the review; in some reports a remark about local working files is shortened. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan11.md`; its claim names differ from the theorem names of the final document `docs/数据处理、误差反馈、模型合并与推测解码.md`. Claims that are not in the final document were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan11_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

Scripts: `scratch/night11/opus_s11_unlearn/` (`disc.py`, `u1.py`, `u1b.py`, `u1c.py`, `u2.py`, `u2b.py`, `u3.py`, `rows.py`, `lower.py`, `lower2.py`, `last.py`).
They are my own. I did not open the scout's scripts or the folder of the other reviewer.
Order of work: I read the scout's note before the source papers, because the note was in my task. So the reading was not blind.

Notation. `Q` = upper Gaussian tail, `φ` = Gaussian density, `u(r) = ε/r − r/2`,
`G(ε;r) = Q(ε/r − r/2) − e^ε Q(ε/r + r/2)` for `r > 0`, `G(ε;0) = 0`. This is `deltaGauss ε r` in the library.
`E_ε(P‖Q) = sup_S (P(S) − e^ε Q(S))` (`hockeyStick ε P Q`).

## 0. Verdict table

| Claim | Correctness | Prior art | Closest source | Collision |
|---|---|---|---|---|
| U1a. Worst δ = `p·G(ε;B/σ)` for `B/σ ≤ √(2ε)` | **FULLY PROVED**. Exact range: `B/σ ≤ r₁(ε)`, not `√(2ε)`. Least upper bound, not attained | **FOLLOWS EASILY** (upper half known) | Balle, Barthe, Gaboardi 2018 (1807.01647), Theorems 7, 10; Polyanskiy and Wu (1405.3629), Theorem 4 | medium |
| U1b. Constants κ₁, κ₂, three regimes | **FULLY PROVED** | NOT FOUND | same | low |
| U1c. The printed noise is valid but above the plain worst-case noise | **correct**, but the headline number "270 000" of the note must be 27 000 | NOT FOUND | none | low |
| U1d. The strongly convex bullet fails | **correct** (two methods) | NOT FOUND | none | low |
| U1e. "Calibrate to δ·n/m" as advice for this algorithm | **WEAK ADVICE**. The same coupling gives a binomial law. It needs 63 to 2700 times less noise | law form FOLLOWS EASILY | 1807.01647, Theorem 10; Chen, Lee, Kifer 2019 | medium |
| U2a. The table noise does not give (ε, 1e-5) | **correct** for the paper's own reference run; **depends on the reading** for ε = 10 | **KNOWN** (public machine review, 7 Aug 2026) | pith.science/paper/2506.06985 | high |
| U2b. T = 1: δ = `1/2 − e^ε Q(√(2ε))` = 0.286 at ε = 1 | **FULLY PROVED. 0.286 is right, 0.264 is wrong** | review gives "about 0.29"; closed form is in the library (`necThreshold`) | same | low |
| U2c. Repair: final model is μ-GDP, μ = shift/scale, all clipped maps | **FULLY PROVED** (Section 2.4) | FOLLOWS EASILY; no exact statement found | 2403.00278, Theorem C.3; 2506.06985, Theorem A.9 | medium |
| U3. Recursion exact for each T | **FULLY PROVED if the map may change with the step. FALSE for one fixed threshold map** (ε > 0, T ≥ 2) | upper bound KNOWN, one-step attainment KNOWN, T-step form FOLLOWS EASILY | 1905.12264, Theorem 1(2); 2001.06546, proof of Theorem 2; the authors' public code | medium |
| U4. Lemma C.2 of 2512.08443 fails; true iff `m ≤ 2 log(1/δ̃)` when δ₀ = 0 | **FULLY PROVED** | failure NOT FOUND; correct law classical | group privacy | low |
| U5. Exact contractive steps | **FULLY PROVED** | **KNOWN** up to a substitution | 2403.00278, Theorem C.3 | high |

## 1. U1: a distance that is small in the mean

### 1.1 What the source says (2511.15983, v1 and v2 read through a fetch tool that restates text)

- Lemma 4.4, `0 < ε ≤ 1`: `E‖x−y‖ ≤ Σ` gives (ε, 2δ) with `σ = Σ√(2 log(1.25/δ))/(εδ)`. `E‖x−y‖² ≤ Σ²` gives it with `σ = (Σ/ε)√(2 log(1.25/δ)/δ)`.
- Theorem 4.5: projected SGD, bounded convex set, per-record gradient bound G on the set, batches of b records **with replacement**.
- Unit: a forget set of m of n records, one request. Reference: retraining on the kept records. Observer: the final model with noise.
- Bullets for Σ: general `2Gm((1+ηL)^T−(1+ηL)^K)/(nL)`; convex `2ηGm(T−K)/n`; strongly convex `2ηGm(γ^K−γ^T)/(nμ)`, `γ = √(1−ημ)`.
- The appendix (Theorem A.14) has the denominator `n(1−γ)`. Both versions print `nμ` in the main theorem and in the corollary.

### 1.2 Exact range (answer to the main question)

**Theorem 1.** Let ε > 0, 0 < p < 1, R = B/σ > 0. Let S(p,R) be the supremum of `E_ε(x+σZ ‖ y+σZ')` over all coupled pairs with `‖x−y‖ ≤ B`
almost surely and `E‖x−y‖ ≤ pB`. Then `S(p,R) = p·G(ε;R)` **if and only if** `G(ε;R) ≤ R·φ(ε/R − R/2)`.
This condition is `R ≤ r₁(ε)`, where r₁ is the unique maximiser of `G(ε;r)/r`.

| ε | √(2ε) | r₁(ε) | G(ε;r₁) | κ₁ = G(ε;r₁)/r₁ | r₂(ε) | κ₂ = G(ε;r₂)/r₂² |
|---|---|---|---|---|---|---|
| 0.1 | 0.4472 | 1.1565 | 0.4088 | 0.35350 | 0.1630 | 1.06227 |
| 0.5 | 1.0000 | 2.0109 | 0.6025 | 0.29960 | 0.7748 | 0.24903 |
| 1 | 1.4142 | **2.5686** | 0.6866 | 0.26729 | 1.3933 | 0.14313 |
| 3 | 2.4495 | 3.8366 | 0.8025 | 0.20917 | 2.8995 | 0.06312 |
| 10 | 4.4721 | 6.1094 | 0.8920 | 0.14601 | 5.4125 | 0.02549 |

- In terms of δ: the rule "solve `G(ε;B/σ) = δ/p`" is exact if and only if `δ ≤ p·G(ε;r₁)`. At ε = 1 this is `δ ≤ 0.6866 p`. So the range covers all practical cases.
- At ε = 0 the range is empty. There the value is `G(0;pR) = 2Φ(pR/2) − 1`.
- Heuristic for small ε: `r₁ ≈ (6ε/φ(0))^{1/3}` (2.4684 against 2.5686 at ε = 1). This is a numeric remark, not a theorem.
- For p = 1 the formula is trivially right for all R.

Test: a linear program over all laws of the distance (2001 atoms) for ε = 1, ten values of R in [0.3, 8], three values of p. It agrees with
`pG(R)` for R ≤ 2.56 and differs from R = 2.6 on. It agrees with the three regimes in all cases (error below 1e-7, from the grid).
1500 random joint laws, exact integral of the mixtures: the largest ratio to `E G(ε;d)` is 1.000003 (quadrature error).

### 1.3 Proof

**Lemma A (derivative).** `∂G/∂r = φ(u(r))`. Proof: `(ε/r + r/2)² − (ε/r − r/2)² = 2ε`, so `e^ε φ(ε/r + r/2) = φ(ε/r − r/2)`.
Then `G' = φ(u)(ε/r² + 1/2) + φ(u)(−ε/r² + 1/2) = φ(u)`.

**Lemma B (shape).** `φ(u(r))` increases on `(0, √(2ε)]` and decreases on `[√(2ε), ∞)`, because u decreases and is 0 at `√(2ε)`.
So G is convex on `[0, √(2ε)]` and concave after it.

**Lemma C (chord).** If `G(R) ≤ R φ(u(R))`, then `G(r) ≤ (r/R) G(R)` for `0 ≤ r ≤ R`.
Proof. Let `k(r) = (r/R)G(R) − G(r)`. Then `k(0) = k(R) = 0` and `k'(r) = G(R)/R − φ(u(r))`.
Case R ≤ √(2ε): −G is concave on [0,R], so k is concave, so k ≥ 0. (Here the hypothesis is automatic.)
Case R > √(2ε): for r in [√(2ε), R] we have `φ(u(r)) ≥ φ(u(R)) ≥ G(R)/R`, so k' ≤ 0, so `k(r) ≥ k(R) = 0`.
On [0, √(2ε)] k is concave with k(0) = 0 and k(√(2ε)) ≥ 0, so k ≥ 0. ∎ (No limit and no maximiser is necessary.)

**Upper bound.** Joint convexity: `E_ε ≤ E G(ε; ‖x−y‖/σ)`. By Lemma C with `r = ‖x−y‖/σ`, this is at most `E[‖x−y‖] G(R)/(σR) ≤ p G(R)`.

**Lower bound, with an explicit rate.** Take σ = 1 and a unit vector e. With probability p let `x = (M+R)e, y = Me`; else `x = y = 0`. Let M ≥ 0.
Test the half-space `S = {⟨z,e⟩ > M + ε/R + R/2}`. This is the optimal event of the first branch. So
`P(S) − e^ε Q(S) = p G(ε;R) − (1−p)(e^ε − 1) Q(M + ε/R + R/2)`. The last term goes to 0 as M → ∞. ∎
Test at ε = 1, R = 2.5, p = 0.01: the ratio to pG is 0.972 at M = 2, 0.999998 at M = 4 and 1.000000 at M = 6.

**Not attained.** For ε > 0 and R ≤ r₁ the optimum needs mass on distance 0. In that branch the integrand `(1−e^ε)·density` is negative everywhere,
so joint convexity is strict. The value is attained if and only if `pR ≥ r₁` (a constant shift).

**The range is necessary.** Let `h(r) = rφ(u(r)) − G(r)`. Then `(G/r)' = h/r²`. If h(R) < 0, there is r in [pR, R) with `G(r)/r > G(R)/R`.
Put distance r with probability `pR/r` and distance 0 else. The mean is pR and the bound R holds. The value is `pR·G(r)/r > pG(R)`. ∎
Also `h'(r) = rφ(u)u(ε/r² + 1/2)`. So h rises from 0 up to √(2ε), then falls to −1. It has one zero r₁ > √(2ε). This gives "iff R ≤ r₁".

**Other regimes (note, 1.3 (iii)): correct.** `κ₁pR` for `pR ≤ r₁ < R`, `G(pR)` for `pR ≥ r₁`. They come from the concave envelope of Lemma B.
**Second moment.** If `d ≤ B` and `E d² ≤ p₂B²`, the value is `p₂G(ε;R)` iff `2G(R) ≤ Rφ(u(R))`, that is `R ≤ r₂(ε)`. A simple sufficient condition is
`R² ≤ 2(√(1+ε²) − 1)`. Here **√(2ε) is not sufficient**: r₂(1) = 1.3933 < 1.4142. (`(G/r²)' = (rφ−2G)/r³`, and `(rφ−2G)' = φ(u)(ε²/r² − r²/4 − 1)`.)
A linear program agrees at ε = 0.5, 1, 3.

### 1.4 General law of the distance

**Theorem 2.** Let ν be a law with finite support on [0,∞). The supremum of `E_ε` over all pairs whose distance has the law ν is exactly `∫ G(ε; r/σ) dν(r)`.
Upper bound: joint convexity. Lower bound: put the atoms at far places (`x = (kM + r_k)e`, `y = kM e`) and let M → ∞.
Theorem 1 is the maximum of this formula over the laws with two constraints. So Theorem 2 is the better Lean target.

### 1.5 The advice "calibrate to δ·n/m" is far from the best use of the same coupling

The per-step distance is at most `(2ηG/b)·(number of deleted records in the batch)`. I read this step in the proof of Lemma A.13.
So in the convex case (each step is non-expansive) `‖x−y‖ ≤ (2ηG/b)·N` with `N ~ Bin(b(T−K), m/n)`. The certificate is then

> `Σ_k P(N = k) · G(ε; 2ηG k/(bσ)) ≤ δ`.

The two-bound rule keeps only `max N = b(T−K)` and `E N`. But N is concentrated near its mean. Noise in units of `2ηG/b`, ε = 1, total δ = 1e-5, b = 64, n = 94 449:

| m | steps T−K | mean of N | printed (4.5) | worst case only | two bounds (U1) | **binomial law** | two bounds / law |
|---|---|---|---|---|---|---|---|
| 10 | 100 | 0.68 | 6.76e5 | 2.39e4 | 7081 | **10.3** | 686 |
| 10 | 1475 | 9.99 | 9.97e6 | 3.52e5 | 1.04e5 | **53.9** | 1940 |
| 10 | 24 780 | 168 | 1.67e8 | 5.92e6 | 1.76e6 | **651** | 2700 |
| 944 | 1475 | 943 | 9.41e8 | 3.52e5 | 2.43e5 | **3545** | 68.6 |
| 944 | 24 780 | 15 851 | 1.58e10 | 5.92e6 | 4.08e6 | **5.92e4** | 69.0 |

With b = 1 and one step both rules are equal (2.575). So the U1 formula is exact for its class of pairs, but it is not a good rule for this algorithm.
**The rule for a practitioner is the binomial one.** In the general case replace N by `Σ_t (1+ηL)^{T−1−t} N_t`, `N_t ~ Bin(b, m/n)` independent, t = 0, …, T−K−1.
I make no claim that the algorithm attains the bound. ε and δ in the table are mine, not the paper's.

### 1.6 The defects of the source

1. **Valid but large.** With total δ = 1e-5 (ε = 1) the printed noise is 9972, 997, 99.7 in units of B for m/n = 1e-2, 1e-3, 1e-4. The exact worst-case noise is 3.7306. The ratios are
   2673, 267, 26.7. For ε = 0.5, δ = 1e-6, m/n = 0.01 the ratio is 26 946. **The note says "27 to 270 000"; its own table gives 27 to 27 000.** All table entries of the note reproduce.
2. **Strongly convex bullet.** `1−γ = ημ/(1+γ)`. So the printed Σ is too small by the factor `η/(1+γ)`. I rebuilt the instance (`ℓ = θ²/2 − zθ` on [−a,a], all hypotheses hold).
   At η = 0.01, K = 10, T = 300: `E‖x−y‖` is 58.6 times the printed Σ. True δ at ε = 1: 0.993 (allowed 0.4), **0.690** (allowed 0.2); for η = 0.001, K = 100, T = 3000: 0.470 (allowed 0.02).
   Methods: law of the distance by simulation with exact Gaussian tails (0.6894) and Fourier inversion (0.6902).
   The bullet fails for δ above about 0.038 (η = 0.01) or 0.0029 (η = 0.001) in this instance. At δ = 1e-5 it holds: the Markov factor 1/δ hides the error.
   Reading: there is no reading under which the main-text bullet agrees with Theorem A.14, except η of order 1. Repair: `n(1−γ)` in place of `nμ`.
3. **Experiments.** The networks are not convex, so they use the first bullet, not the wrong one. Appendix B uses ε = 1e7 and δ = 0.2 for one comparison, outside `ε ≤ 1`.
   No experiment that I read depends on the strongly convex bullet. v1 has no experiments in the part that I read.

### 1.7 Prior art for U1

- **Balle, Barthe, Gaboardi 2018, 1807.01647** [read, ar5iv]. Theorem 7 bounds the divergence by `min_π Σ π(y,y') δ_{M,d(y,y')}(ε)`, the mean of the group profile over a coupling.
  Theorem 10 (sampling with replacement) has binomial weights. This is the upper half of Theorems 1 and 2 for integer distances. **The note does not name it.**
- **Polyanskiy and Wu, 1405.3629** [read, ar5iv, first part]. Theorem 4: coupling, concave envelope, moment constraint, for total variation (our ε = 0).
- **Pierquin et al., 2312.13985** [read, first part]. Theorem 4.5: a Rényi bound with a mean of an exponential cost over the best coupling. It is the Rényi form of Theorem 2, upper half.
- **Chen, Lee, Kifer, AISTATS 2019** (PMLR 89) [abstract only]: output perturbation for SGD with a "randomized sensitivity". This is the closest source for 1.5. **Read it before any claim of novelty.** The full text is a PDF, so I did not read it.
- Ganesh, 2401.10294 [read]: random sensitivity for noise in each step (mixture of Gaussians). Ding, 2201.07388 [read]: Gaussian noise with the largest transport distance, not the mean.
- Not found: κ₁, κ₂, r₁, r₂, the "iff", the δ/p rule, the comparison with the plain worst-case bound. No public review of the source found (pith.science page empty).

### 1.8 Extension to T noisy steps

Let a coin c with law π (independent of the noise) fix the sampling. Given c, step t has shift at most `s_t(c)` for each history. Then
`E_ε ≤ E_c G(ε; ‖s(c)‖/σ)`. Equality holds for the worst pair if the coin is public. This is already in the library:
`hockeyStick_publicCoin_adaptiveRun_le` and `hockeyStick_revealCoin` (`Sampling/TwoLevelMultiStep.lean`).
New corollary: if `‖s‖ ≤ B` and `Σ_t E s_t² ≤ p₂B²`, then `δ ≤ p₂ G(ε;B/σ)` for `B/σ ≤ r₂(ε)`. The second moment is the natural one here, because it adds over the steps.
For DP-SGD with a hidden coin the mixture accountant is better. So this gives no new rule for DP-SGD.

## 2. U2: the noise in the tables of 2506.06985v2

### 2.1 The open discrepancy: resolved

**The expression is right and 0.286 is right. The number 0.264 is wrong.**
`Q(√2) = 0.0786496`, `e·Q(√2) = 0.2137918`, `1/2 − 0.2137918 = 0.2862082`. Three methods agree to 12 digits:
the closed form, the profile `G(1;√2)`, and the direct integral of `(p − e·q)₊`. The simulated T = 1 row of Table 5 gives 0.2862 too.
The library already has this value (docstring of `Noise/GaussianNecessaryScale.lean`: `necThreshold 1 ≈ 0.286208`).
To get 0.264 one needs shift/scale = 1.3585 in place of 1.4142. No row has this ratio. `1 − 2/e = 0.2642` is a possible origin of the wrong number; I cannot confirm it.

### 2.2 Rows

`shift = 2C₀ρ^T + 2γC₁Σ_{j<T}ρ^j`, `scale² = σ²Σ_{j<T}ρ^{2j}`, `ρ = 1−γλ`. I recomputed all distinct rows of Tables 7 and 12 (19 rows) and 8 rows of Tables 5, 14, 15 with full parameters.
**All 27 have shift/scale = √(2ε)** to four digits or better. No row depends on δ. The text fixes δ = 1e-5.

| ε | exact δ at T = 1, upper bound for T > 1 | real ε at 1e-5 | σ needed / σ printed |
|---|---|---|---|
| 0.1 | 0.13821 | 1.7601 | 13.75 |
| 1 | 0.28621 | 6.5730 | 5.276 |
| 10 | 0.41471 | 28.374 | 2.236 |

T > 1, lower bounds with maps that may change with the step (gradient `±C₁` on two sides of a threshold): T = 5: 0.0691; T = 6: 0.1681; T = 10: 0.1288 and 0.1273; T = 93: 0.1057;
T = 5, ε = 0.1: 0.0175. **All these values of the note reproduce.** New: T = 11, C₀ = 20: 0.0165. With one fixed sign map the values are smaller (0.035, 0.145, 0.102, 0.077) but still refute 1e-5.

**Cause.** The proof has the line `σ² ≥ γλ(2−γλ)S²/(2ε(1−ρ^{2T}))` without δ and without the Rényi order. The public file `src/training/trainer.py` (read through its web page, not run)
uses it with `epsilon_renyi_target`. Its conversion adds the Rényi value without the factor α. New detail: the branch λ = 0 has the denominator `4·ε_R·T`.
There shift/scale would be `√(4ε)`, a second factor √2. No table row that I saw has λ = 0 with gradient clipping.

### 2.3 Readings (the note misses one)

- **Reading A.** The reference is the same noisy fine-tuning, started from the model trained without the forget set. The proofs of Theorems 4.1 and 4.2 use this one. Then the table above holds, and T = 1 is attained.
- **Reading B.** Definition 2.1 as printed asks only that **some** certifying algorithm exists. The paper says that it does not fix this algorithm. Then a better reference is allowed, for example one that starts at 0 with zero gradient. It halves the shift.
  For T = 1 the exact value lies in `[G(2ε;√(2ε))/(1+e^ε), G(ε;√(2ε)/2)]`:

| ε | lower bound, any certifier | upper bound, reference at the centre |
|---|---|---|
| 0.1 | 0.04976 | 0.05029 |
| 1 | **0.03080** | **0.03963** |
| 10 | 3.6e-7 | 1.48e-4 |

  Lower bound: two training sets with the same kept part give P₁ and P₂; `P₁ ≤ e^ε C + δ ≤ e^{2ε}P₂ + (1+e^ε)δ`. A linear program over all C in dimension one gives 0.0308 and 3.5e-7.
  Lower bounds for T > 1 under reading B at ε = 1: T = 5: 1.3e-3; T = 6: 0.0104; T = 10: 5.8e-3; T = 11: 2.9e-5; T = 93: 3.7e-3. At ε = 0.1, T = 5: 1.9e-3.
- **So at ε = 0.1 and ε = 1 the claim (ε, 1e-5) fails under both readings for each configuration that I tested. At ε = 10 it fails under reading A in the rows that I tested (T = 1 and T = 6). Under reading B it is not refuted** (in dimension one, T = 1, a certifier with δ ≈ 3.5e-7 exists).
- Observer: only the model after the noisy steps. The later noise-free fine-tuning is post-processing. The worst case does not improve in general, because that step can be one-to-one.

What stays valid: Theorem A.9; Theorem 4.2 (10); the model-clipping tables; all gradient-clipping rows as ρ-zCDP with ρ = ε.
Printed (5) fails at T = 1 for ε from 10.98 (δ = 1e-5), 8.90 (1e-3), 11.90 (1e-6) up to its limit `3 log(1/δ)`; reproduced. Near the limit at 1e-5 the true δ is 0.034 (the note has 0.031; the point is not the same).
Printed (11) at T = 1 without start noise: 7.65e-4 (ε = 0.5) and 1.91e-3 (ε = 0.99); reproduced. The cause is a misplaced factor ln 1.25.

### 2.4 The repair holds for all clipped maps: complete proof

**Theorem 3.** Let `u_t : E → E` be measurable, `‖u_t‖ ≤ a`, `0 < ρ ≤ 1`, `‖x₀‖, ‖y₀‖ ≤ C₀`, `X_{t+1} = ρX_t + u_t(X_t) + ξ_t`, the same for Y with the same maps and fresh noise, `ξ_t ~ N(0,σ²I)`.
Then the pair (X_T, Y_T) is μ-GDP in both directions with `μ = (2C₀ρ^T + 2aΣ_{j<T}ρ^j)/(σ√(Σ_{j<T}ρ^{2j}))`. (Here a = γC₁.) **No Lipschitz condition is necessary.**

Proof. 1. Condition on (x₀, y₀), drawn independently. A bound that holds for each value holds for the mixture (reveal the pair, then discard it).
2. Let `w_j = ρ^j`, `c = shift/Σ_{j<T}w_j²`, `a_t = c·w_{T−1−t}`. So `Σ_t w_{T−1−t}a_t = shift`.
3. Define Z by `Z₀ = y₀`, `Z_{t+1} = ρZ_t + u_t(Z_t) + v_t + ξ_t` with the noise of X, where `v_t` is the projection of `ρ(X_t−Z_t) + u_t(X_t) − u_t(Z_t)` to the ball of radius a_t.
Then `‖X_{t+1}−Z_{t+1}‖ ≤ max(0, ρ‖X_t−Z_t‖ + 2a − a_t)`.
4. Unroll: `‖X_T−Z_T‖` is at most the maximum of 0, the full sum `2C₀ρ^T + Σ_{j<T}w_j(2a − cw_j) = 0`, and the partial sums `A_k = Σ_{j<k}w_j(2a − cw_j)`, k < T.
We have `c ≥ 2aΣw_j/Σw_j² ≥ 2a`, so the terms are first ≤ 0 and then possibly ≥ 0. So `A_k ≤ max(0, A_T) = max(0, −2C₀ρ^T) = 0`. So `X_T = Z_T`.
5. X_t is a function of x₀ and of the past path of Z (each ξ_t can be read from the path). So v_t is a function of the past path, with `‖v_t‖ ≤ a_t`.
The path of Z against the path of Y is an adaptive composition of Gaussian shifts of size at most a_t. It is μ-GDP with `μ² = Σa_t²/σ² = shift²/(σ²Σw_j²)`.
6. X_T = Z_T and Y_T are post-processing of the paths. The other direction is the same with X and Y exchanged. ∎

Closest sources. 2403.00278, Theorem C.3 [read, restated] has the same bound for c-Lipschitz maps. 2506.06985, Theorem A.9 has the Rényi form for exactly these maps.
2607.05898v2 (7 Dec 2026), Appendix H.2: I could read only its set-up (weighted shifts and Theorem A.9). The tool cut the final formulas. So I do **not** confirm the note's "generally looser" remark.
μ is exact at T = 1. For T > 1 it is an upper bound; the lower bounds above are smaller (0.168 against 0.286 at T = 6).

### 2.5 Credit

**The public machine review on pith.science (machine-made, dated 7 August 2026, no human check) already reports the error in the tables.** It says that the noise follows an intermediate Rényi expression without the conversion,
it computes about 0.29 for row 1 of Table 5, and it names Tables 7, 12, 13, 14. It gives no real ε, no T > 1 value, and three repairs that disagree (σ ≥ 0.16, "an order of magnitude", "around 9").
The correct repair for that row is `σ = 5.276 × 0.02827 = 0.1492`. Any text about this point must credit the review first.

## 3. U3: steps for model clipping

**Theorem 4.** γ = e^ε ≥ 1, r = 2C₂/σ, `F(δ) = δ·G(log(1+(γ−1)/δ); r)`, F(0) = 0. For steps `X_{t+1} = f_t(X_t) + N(0,σ²I)`, `f_t` measurable into the ball of radius C₂,
the same in both worlds: the largest `E_ε` after T steps is `F^T(δ₀)`, where δ₀ = `E_ε` of the start pair (1 if the starts differ and have no noise). It is attained.

Proof. Let `μ(S) − γν(S) = δ = E_ε(μ‖ν)` with S optimal. The positive part of μ − γν has mass δ and the negative part has mass δ+γ−1. Call A, B the two parts after normalisation.
With K the noisy step, `μK − γνK = δ·AK − (δ+γ−1)·BK`. So `E_ε(μK‖νK) = δ·E_{log γ'}(AK‖BK)`, `γ' = 1+(γ−1)/δ`. Joint convexity and monotonicity in the distance give ≤ F(δ).
Equality: `f = C₂e` on S and `−C₂e` off S. F is non-decreasing: `F(δ) = sup_H [δ(N₊(H) − N₋(H)) − (γ−1)N₋(H)]` over upper half-lines H, and `N₊(H) ≥ N₋(H)`. Induct on T. ∎

Tests: threshold maps against the recursion for ε in {0, .5, 1, 2}, r in {.7, 2, 3.9}, T ≤ 5: relative error below 4e-8. 300 random maps in each case are below.
ε = 1, δ = 1e-5, no start noise: C₂/σ = 1, 1.25, 1.95 gives **6, 9, 36** steps; printed (10) gives 18, 29, 134. All reproduce.

**Limit that the note does not state clearly.** The attaining map has a threshold that moves with t. If one fixed threshold map must serve all steps (one loss, full gradient, fixed step size), the largest δ is smaller:
at ε = 1, r = 2, T = 4 it is 0.00544 against 0.00955. The smallest numbers of steps are then 5, 7, 26 within fixed threshold maps. I did not prove that threshold maps are optimal among all fixed maps.
At ε = 0 both agree. With mini-batches in a fixed order the maps can differ between steps, so the exact claim fits SGD. Discontinuous maps are limits of smooth ones, so for smooth losses the value is a least upper bound.

**Prior art.** Upper bound: Balle et al. 2019, 1905.12264, Theorem 1(2) [read]. **The recursion is already in the authors' public code** (`contractive_coefficients`).
**The two-point laws with γ' = 1+(γ−1)/δ are in the proof of Theorem 2 of Asoodeh, Diaz, Calmon 2020, 2001.06546** [read, restated]. So the one-step attainment is known. 2601.16845v2 (Eq. II.3) states the one-step bound and says nothing about equality.
F_γ curves come from "E_γ-Mixing Time" (ISIT 2024) [abstract only]; read it before a claim. Verdict: FOLLOWS EASILY. The T-step statement with the step counts: NOT FOUND.

## 4. U4: group bound of 2512.08443v1, Lemma C.2

Printed: (ε₀, δ₀)-network DP for a change of one user's data gives, for up to m users, `ε_m ≤ √(2m log(1/δ̃))ε₀`, `δ_m ≤ mδ₀ + δ̃`, for any δ̃ > 0. No proof is printed, only a pointer to Rényi DP and advanced composition.

**Theorem 5.** Let 0 < δ̃ < 1, δ₀ = 0. The bound holds for all ε₀ > 0 and all mechanisms iff `m ≤ 2 log(1/δ̃)`.
Proof. If `m ≤ 2log(1/δ̃)`, then `mε₀ ≤ √(2m log(1/δ̃))ε₀`, and pure group privacy gives δ = 0. If m is larger, take a count with Laplace noise of scale 1/ε₀, seen by all users.
A shift by m has `E_ε = 1 − exp((ε − mε₀)/2)` for `0 ≤ ε ≤ mε₀`. With `ε = √(2m log(1/δ̃))ε₀` this is `1 − exp(−ε₀(m − √(2m log(1/δ̃)))/2)`, which goes to 1 as ε₀ → ∞. ∎

At δ̃ = 1e-5 the limit is 23.03. With ε₀ = 0.1: m = 23 holds; **m = 24 already gives δ = 0.0243** (new, sharper than the note); m = 30: 0.1696; m = 100: 0.9258. Closed form and quadrature agree.
Only reading: one user per change, as printed. I see no reading that makes it true for all m. The proof of Theorem 3.5 uses `ε₀ = ε/m`, the correct linear rule, so the result does not depend on the lemma.
I did not check the Gaussian example of the note (m = 20). I did not read the proceedings version.

## 5. U5: contractive steps

`X_T` has the shift `c^T D` and the variance `σ²(1−c^{2T})/(1−c²)`. So `μ_T² = (D/σ)²(1−c²)/(c^{−2T}−1)`. Checked for c in {.5, .9, .99}, T in {1, 5, 55}. The step counts 55 and 230 of the note reproduce.
Upper bound for all c-Lipschitz maps: Theorem C.3 of 2403.00278 with `s_k = 0`, `z_τ = D` and Cauchy–Schwarz. Theorem C.5 there is the version with equal starts and different maps.
**KNOWN up to a substitution. Do not start it.** I did not check Lemma 2.6 of 2403.17105.

## 6. Ranking and Lean statements

1. **U1, law form, with the binomial certificate and the sharp two-bound corollary** (one file, 300 to 500 lines). Low collision for the constants and the range; the upper half must credit 1807.01647.
2. **U2, exact T = 1 value under both readings, plus Theorem 3** (T = 1 part: 100 lines; Theorem 3: 300 to 500). Credit the public review.
3. **U3** (200 to 300 lines). Say "maps that may change with the step". Credit 1905.12264, 2001.06546 and the public code.
4. **U4** (under 100 lines). 5. U5: no.

### 6.1 Statements for target 1

Setting: E a finite-dimensional real inner product space, σ > 0, ε > 0, π a probability measure on a **countable** discrete space Ω (as in `hockeyStick_bind_le_lintegral`), `x y : Ω → E`.
`P = π.bind (fun ω => N(x ω, σ²I))`, `Q = π.bind (fun ω => N(y ω, σ²I))`. Countable Ω is enough for SGD with finite batches.

- **(a)** `hockeyStick ε P Q ≤ ∫⁻ ω, deltaGauss ε (‖x ω − y ω‖/σ) ∂π`. Proof: `hockeyStick_bind_le_lintegral`, then the Gaussian pair (`deltaGauss_exact` and the scaling in `GaussianNecessaryScale.lean`).
  Distance 0 is a separate case: `deltaGauss_zero` (in `Paper/Result6Steps.lean`; needs 0 ≤ ε) with `hockeyStick_self`.
- **(b)** If `‖x ω − y ω‖ ≤ B` for all ω, `∫‖x−y‖ dπ ≤ pB`, R = B/σ > 0 and `G(ε;R) ≤ R·φ(ε/R − R/2)`, then `hockeyStick ε P Q ≤ p·G(ε;R)`. Proof: (a) and Lemma C.
  Corollary: the condition holds if `R² ≤ 2ε`. Direct proof: φ(u) increases there, so `G(R) = ∫₀^R φ(u(r))dr ≤ Rφ(u(R))`.
- **(c)** For 0 ≤ p ≤ 1, R > 0, M ≥ 0 there is a two-point Ω with these bounds and `hockeyStick ε P Q ≥ p·G(ε;R) − (1−p)(e^ε−1)·Q(M+ε/R+R/2)`. So no constant below `p·G(ε;R)` is valid for all pairs.
- **(d)** If 0 < p < 1 and `R·φ(ε/R−R/2) < G(ε;R)`, there is a pair with these bounds and a value above `p·G(ε;R)`. Proof: Section 1.3, last step, then (c) with the new distance.
- **(e)** Convex rewind. Let `x_{t+1} = Π(x_t − (η/b)Σ_{i<b}∇ℓ(z_{t,i};x_t))`, `y` the same with `z'_{t,i}`, `z' = z` if z is kept, else any kept record. Let each map `θ ↦ Π(θ − (η/b)Σ∇ℓ(z'_i;θ))` be 1-Lipschitz and `‖∇ℓ‖ ≤ G₀`.
  Start at one point, s steps, then K common steps. Then `‖x−y‖ ≤ (2ηG₀/b)·N`, N = the number of deleted draws. With independent draws of deletion probability q:
  `hockeyStick ε P Q ≤ Σ_{k≤bs} C(bs,k)q^k(1−q)^{bs−k}·deltaGauss ε (2ηG₀k/(bσ))`.
  Proof: per-step bound `d_{t+1} ≤ d_t + (2ηG₀/b)N_t`, induction, (a), monotonicity of `deltaGauss` in the distance (`deltaGauss_strictMono`).
  For a short file, state (e) with the abstract hypothesis `‖x ω − y ω‖ ≤ c·N ω`.

Library names that I saw: `hockeyStick_bind_le_lintegral`, `hockeyStick_bind_of_decode`, `hockeyStick_revealCoin`, `hockeyStick_self`, `deltaGauss_exact`, `deltaGauss_strictMono`, `continuousAt_deltaGauss`, `calibProfile_sqrt`, `gaussScaleMech_dp_iff`.
`∂G/∂r = φ(u)`: not a public lemma. The proof of `calibProfile_strictAntiOn` (`Noise/GaussianNecessaryScale.lean`) contains the same derivative in the variable z = ε/r: `−(ε/z²)·φ(ε/(2z) − z)`. Move it out to its own lemma.

### 6.2 Statements for target 2

- **(a)** T = 1, `σ = Δ/√(2ε)`, `Δ = 2(ρC₀+γC₁) > 0`: the pair of the scheme and its own reference is (ε, δ)-close for all inputs iff `δ ≥ necThreshold ε`. Use `gaussScaleMech_dp_iff`, `calibProfile_sqrt` (z = √(ε/2)),
  and the instance `x₀ = C₀e`, `y₀ = −C₀e`, gradient `−C₁e` at C₀e and `C₁e` at −C₀e.
- **(b)** Reading B: if some law C is (ε, δ)-close to both `N(−Δe/2, σ²I)` and `N(Δe/2, σ²I)` in both directions, then `(1+e^ε)δ ≥ deltaGauss (2ε) (Δ/σ)`. At ε = 1, σ = Δ/√2 this gives δ > 0.03. Proof: Section 2.3, two lines.
- **(c)** Theorem 3 above.

### 6.3 Rules for a practitioner

- Output noise after rewinding: use the binomial law of the number of deleted draws. If only the two bounds are known, calibrate to δ/p. A bound on the mean alone always costs the factor 1/δ.
- Gradient-clipping unlearning: calibrate `G(ε; shift/scale) = δ`. At δ = 1e-5 the tables need 13.75, 5.28, 2.24 times more noise at ε = 0.1, 1, 10.
- Model clipping: use the recursion, not the printed formula (10). The public code does this.
- Group of m users: multiply ε by m, not by √m.

## 7. What I did not read or check

- Not read: all PDFs, OpenReview, Project Euclid, Google Scholar; the full texts of Chen, Lee, Kifer 2019 and "E_γ-Mixing Time" 2024; Appendix H.2 (end) to H.5 of 2607.05898; the CVPR 2026 version of 2512.08443; proceedings PDFs.
- My web tool restates pages and cuts long ones. I did not see the raw text. Formulas of theorems were cross-checked by numbers where possible. Table 13 was not recomputed.
- Not checked: the note's Section 5 table; the claim that `dp-theory-verified` has U5; the Gaussian example in U4; the statement on 2403.17105; the claims about OpenAlex citations.
- The public code was read on its web page through the tool. I did not run it.
- "NOT FOUND" means about a dozen searches (random or expected sensitivity, Pufferfish and Wasserstein, concave envelope, Dobrushin curve, E_γ contraction, output perturbation) without a hit.
