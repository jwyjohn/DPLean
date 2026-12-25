# Referee check of round 12: stopping times and noisy thresholds (Claude Opus 5.6, 25 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan12.md`; its claim names differ from the theorem names of the final document `docs/训练程序的细节、评委与版本、提前停止与三个公开问题.md`. Claims that are not in the final document were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan12_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper or reads the code of a public program, the comparison is the reviewer's reading; a person should compare it with the source before any outside use. This repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

Question file: `reviews/prompt_scan12_stopping_check.txt` (T1 to T3). Note: `research_notes/DP LLM 训练近期顶会论文调研/scan12_evaluation_release.md`, Sections 1 to 3.
My scripts: `scratch/night12/opus_s12_stopping/`. I did not use a script of the scout.
**Order of reading.** For T2 I read arXiv 2509.08804v1, 2402.06137v1, 2407.20068v1 and the public NeurIPS 2020 review page before the note. For T1 I read the related papers after the note, only by keyword.

Notation: `G = 1 - Φ`; `δ_μ(ε) = Φ(-ε/μ + μ/2) - e^ε Φ(-ε/μ - μ/2)` (library: `deltaGauss ε μ`, `gaussProfile μ ε`).

## 1. Verdict table

| Claim | Correctness | Attained? | Prior art | Closest source | Collision risk |
|---|---|---|---|---|---|
| **T1, Lemma A** | **FULLY PROVED** (2.2). "The best test is one bit" is true for the family, not for each instance (2.3) | bound for each instance | NOT FOUND (thin search) | – | medium |
| **T1, Theorem B** | **FULLY PROVED** (2.4), shorter proof, no citation needed | **Attained** by a constant threshold and finite data | NOT FOUND | 2612.17559 (target charging, 10 Dec 2026), other bound | medium |
| T1, table of sigma/Delta | Reproduced: all six rows | – | – | – | – |
| **T2, Theorem C** (supremum of delta is 1 for each ε) | **FULLY PROVED** (3.3) | Least upper bound, not attained | **PARTLY KNOWN**: a T-free guarantee is already impossible for small constant δ and ε ≤ 1/2, by a general theorem | **Cohen, Lyu, Nelson, Sarlós, Stemmer, 2403.00028 (Feb 2024), Theorems 7 and 13** | medium to high for "no T-free guarantee"; medium for the collapse to 1 |
| **T2, Theorem D** | Upper half **FULLY PROVED, and stronger** (3.4). Lower half: complete for SVT-Gauss at κ = 1 (3.6); general κ only as an outline | asymptotic | Upper half KNOWN (Zhu and Wang 2020); matching lower half NOT FOUND | Zhu and Wang 2020 | medium |
| **NEW (mine): finite-T bound** `δ ≤ T·δ_{μ0}(ε) + δ_{1/sT}(ε)`, `μ0² = 1/sT² + 4/sq²` | **FULLY PROVED**, five lines (3.4) | not attained | FOLLOWS EASILY; not found in this form | Zhu and Wang 2020 (Rényi form) | medium |
| **T2, printed theorem** (2509.08804v1, Theorem 1) | **The inequality as printed fails** for the printed adjacency, for every ε when N is large (proof in 3.6), and already at (ε, N) = (8, 800) and (38, 25). **It is right if all queries move in the same direction** (proof in 3.5) | – | NOT FOUND (no comment, no later arXiv version) | – | low |
| T2, Table 1 of 2407.20068 | It needs a condition (bound on T or on the query range) | – | – | – | – |
| **T3**, AUC and F1 | AUC FULLY PROVED; F1 ONLY NUMERIC (brute force) | attained | PARTLY KNOWN | 1411.5428 (not opened by me) | high |

**Three corrections to the note.**
1. "What stays valid" is incomplete. The printed constants 5/32 and √5/2 are exactly those of the same-direction adjacency, and with it the theorem is true.
2. The prior-art verdict "NOT FOUND" for the impossibility is too strong because of 2403.00028.
3. The smallest violation is much smaller than the note says: N = 800 at ε = 8, not 3162; and N = 25 is enough at ε = 38.

## 2. T1: only the stopping time is published

### 2.1 Hypotheses
- Check `t = 1..T`. Stop if `v_t + Z_t` is on the stop side of `c_t`. `Z_t ~ N(0, σ²)` independent. Output: τ in {1, ..., T, never}.
- **`v_t`, `c_t` and the model of check t are functions of public data, of t, and of independent training randomness U. They do not depend on the validation patient in another way, and not on the hidden noisy scores.**
  U may be published: the bound holds for each value of U, so it holds for the average.
- Add or remove one validation patient. The contribution lies in `[0, Δ]` for each t (sum of clipped terms, no private divisor). `s = Δ/σ`. T is public.
- Ties have probability 0.

**Is "the history is only: not stopped" a real restriction? Yes.** If the program uses earlier noisy scores (moving average, patience rule, learning rate on plateau), the theorem fails. Example:
never stop before check T, then stop if the sum of all T noisy scores is above a constant. The last bit is a test with shift `√T s`. For s = 1, ε = 0: total variation 0.520 (T = 2), 0.614 (T = 3), 0.736 (T = 5);
the formula gives 0.458, 0.501, 0.553. So this rule costs as much as the best single-threshold test on the complete noisy curve. The note names patience rules as "not covered"; the statement must have the hypothesis in this explicit form.

**Same direction is also necessary for T ≥ 3.** With mixed signs I find 0.5097 for T = 3 (s = 1, ε = 0) against 0.5011, already with non-adaptive thresholds. This agrees with the note. For T = 2 I find no difference.

### 2.2 Lemma A, checked proof
`p_t ≤ q_t` in [0, 1], `g ≥ 0`. Put `H_T(g) = sup_A [P(τ∈A) - g Q(τ∈A)]` and `M_T(g) = max(0, max_J [∏_J (1-p_t) - g ∏_J (1-q_t)])`. Claim `H_T ≤ M_T`. For T = 0: `H = max(0, 1-g) = M`.
Step, with `p = p_1`, `q = q_1`:
- *p = 1.* Then q = 1 and `H = max(0, 1-g) ≤ M` (J empty).
- *p < 1.* Put `g' = g(1-q)/(1-p) ≤ g`. Then `H_T(g) = max(0, p - gq) + (1-p) H_{T-1}(g')`, and by induction `H_{T-1}(g') ≤ M_{T-1}(g')`.
- *p ≤ gq.* `(1-p)(P' - g'Q') = (1-p)P' - g(1-q)Q'`. This is the term of `J ∪ {1}`.
- *p > gq.* Then g < 1, because p ≤ q.
  - If `M_{T-1}(g') = 0`: `p - gq ≤ 1 - g`, because `1-p ≥ 1-q ≥ g(1-q)`. This is the term of the empty set.
  - Else let J be the best set, with products P', Q'. The value is `(P' - gQ') + p(1-P') - gq(1-Q')`. J is at least as good as the empty set, so `1-P' ≤ g'(1-Q')`.
    Then `p(1-P') ≤ g(1-Q')·p(1-q)/(1-p) ≤ gq(1-Q')`, because `p(1-q) ≤ q(1-p)`. So the value is at most `P' - gQ'`. ∎

The proof is right, also for g < 1 and at the ends. Test: 60,000 random cases, T ≤ 5, with zeros, ones and g = 0: largest excess 3e-16.

### 2.3 Reading of "one bit"
`∏_{t∈J}(1-p_t)` is not the probability of "no stop at the checks of J" in the given run. It is the survival probability of another run in which only the checks of J exist. So Lemma A is a bound for one instance, and it is sharp for the family.

### 2.4 Theorem B, complete proof
Statement: for T ≥ 1, s > 0, ε ≥ 0, the largest hockey-stick values are
`δ_T(ε) = max_a [Φ(a+s)^T - e^ε Φ(a)^T]` (P is the data set that stops less often) and `δ'_T(ε) = max_a [1 - Φ(a)^T - e^ε(1 - Φ(a+s)^T)]`.

1. *Reduction.* Let the larger stop probabilities be `q_t = 1 - Φ(a_t)`. The smaller ones are `p_t = 1 - Φ(a_t + s_t)` with `0 ≤ s_t ≤ s`. The bound of Lemma A increases in `1-p_t`. So replace `s_t` by s. **The convexity argument of the note for smaller patient terms is not needed.**
2. *Ratio function.* `r = φ/Φ`. For X ~ N(0,1) given X < a: mean `-r(a)`, second moment `1 - a r(a)`, so the variance is `1 - a r - r² > 0`. Hence `r' = -r(a+r) > -1`. This is an elementary proof; Sampford is not needed. Also `r' < 0`:
   the mean `-r(a)` is smaller than a. Since `(ln r)' = -(a+r)` has the derivative `-(1+r') < 0`, `ln r` is strictly concave. So `ρ(x) = r(x+s)/r(x)` is strictly decreasing.
3. *Equal thresholds are best.* Fix a and `λ = ρ(a) > 0`. Put `h(x) = ln Φ(x+s) - λ ln Φ(x)`. Then `h'(x) = r(x)(ρ(x) - ρ(a))`, so h has its maximum at a. `h(∞) = 0`, so `h(a) ≥ 0`. For J nonempty choose a with `Φ(a)^T = ∏_J Φ(a_t)`. Then
   `Σ_J ln Φ(a_t+s) ≤ |J| h(a) + λ Σ_J ln Φ(a_t) ≤ T h(a) + λ T ln Φ(a) = T ln Φ(a+s)`. So each term of Lemma A with g = e^ε is at most `Φ(a+s)^T - e^ε Φ(a)^T`. The empty set gives `1 - e^ε ≤ 0`.
4. *Reverse direction.* `H_g(Q,P) = 1 - g + g H_{1/g}(P,Q)`. Use Lemma A with 1/g ≤ 1; the empty set gives 0 here.
5. *Attained.* All `v_t = 0` or Δ and a constant threshold. The event is "never" (first direction) or its complement (second). For s > 0 and finite ε a finite best a exists: the function tends to at most 0 at both ends, and it is positive for very small a,
   because `(Φ(a+s)/Φ(a))^T → ∞`. In the second direction it is positive for large a in the same way.
6. *Dominating pair.* `d/da ln(density ratio of the two maxima) = (T-1)(r(a+s) - r(a)) - s < 0`. So threshold events are optimal, and the pair (max of T normals, the same maximum + s) has exactly these two profiles.

Tests (`t1_check.py`, `t1c.py`): local search over all thresholds and all partial shifts, T = 2, 3, 4; s = 0.3, 1, 2.5; ε = 0, 0.5, 1.5, 3; both directions: never above the formula (excess 3e-8, grid error).
The constant threshold reaches it in all 67 cases with a value above 1e-9.

**Table.** Reproduced: (1, 1e-5): 3.73, 7.20, 9.15, 11.30, 16.60 for T = 1, 5, 10, 20, 100, against 3.73, 8.34, 11.80, 16.68, 37.31. (8, 1e-5), T = 20: 1.94 against 2.68. "Effective checks" are also right.
The Laplace numbers 4.0 and 5.9 follow by hand: `√(2·8) = 4` and `√(2(1+4^{1/3})³) = 5.885`. The crossings "T = 2" and "about T = 4" are right (I get 5.03 at T = 2, 5.92 at T = 3, 6.62 at T = 4: in the general case the crossing is already T = 3, by 0.04).
Not checked: the row "also publish the score at the stop" (the note marks it as numeric).

**Prior art.** 2302.11044, 2612.17559, 2508.06377, 2402.06137: read by keyword. They have bounds, not this exact value. Searches for the exact value, for early stopping and for maxima of Gaussians gave nothing. Lemma A is an exercise-size lemma, so an old source is possible.

**Rule for practice.** Use this only if fresh Gaussian noise is already there and no hidden score is used again. Otherwise use Laplace AboveThreshold.

## 3. T2: AboveThreshold with Gaussian noise

### 3.1 Prior art (done first)
- **Zhu and Wang 2020.** The paper and its appendix are PDF only: **not read**. Indirect sources:
  - *Public reviews (papers.nips.cc, read).* Reviewer 2 asks if the expected stopping time is necessary, and suggests that an infinite `k_max` with a finite bound may be possible. So the question is public. The answer of the authors is not on the page.
  - *2402.06137v1 (read), Theorems 6 and 7.* A bound with `E[T|z]`, and a bound **free of T** for non-negative queries, threshold ρ ≥ 0 and `sq ≥ √3 sT`. The paper says that this version supports a potentially infinite number of queries.
  - *autodp, `autodp/rdp_bank.py`, function `RDP_gaussian_svt_c1` (master branch, read on 25 December 2026).* It implements Theorem 8 (needs k) and Proposition 10 (no k, non-negative queries). An assertion demands k when Proposition 10 does not apply. The text does not say that k is necessary in principle.
  - *Search summaries of the PDF.* They say that the bound may be meaningful for `k_max = ∞` "in some cases" and that `k_max` must be chosen with care. No summary shows an impossibility statement or a stated open problem. This is weak evidence.
- **Important source that the note does not have: arXiv 2403.00028v2** (Cohen, Lyu, Nelson, Sarlós, Stemmer; 28 February 2024), read: Sections 1 and 2. Theorem 13: for `k ≤ ½ log₂T - 5` no `(1/2, 1/(100k))`-DP algorithm solves the threshold monitor problem
  with success 0.99. *Consequence (mine):* Gaussian AboveThreshold with fixed sT, sq and threshold 3k/4 has error `O(sT + sq √(ln T))`, which is below k/4 for large T. So it solves the problem. So for fixed scales there is a `δ₀(sT, sq) > 0` such that
  no `(1/2, δ₀)` guarantee holds for all T. In particular no finite Rényi bound is free of T. This is already a T-dependence result for all mechanisms with error `o(log T)`.
  It does **not** give Theorem C: it needs small δ and `ε < ln 2`, and it gives no value near 1. 2403.00028 does not mention Gaussian noise. It has 29 citations in OpenAlex; I did not read the citing papers.
- 1603.01699: the text (ar5iv) has no occurrence of "Gaussian".
- Later work: arXiv API (AboveThreshold or sparse vector with "Gaussian"): only 2008.04500, 2402.06137, 2407.20068, 2508.06377, 2509.08804, 2206.07234. 2605.21601 (May 2026, private testing): lower bounds for another problem (keywords only). Zenodo: my query returned only unrelated records. GitHub: no repository found with the tool name DiPApprox.

**Verdict.** "A T-free guarantee is impossible": **PARTLY KNOWN / FOLLOWS** from 2403.00028. "δ → 1 for each ε and each scale" and "the constant of Zhu and Wang is optimal": **NOT FOUND**. An unread remark in the PDF appendix remains possible.

### 3.2 Hypotheses that the statement must show
- The query values, relative to the threshold, are **not bounded below**. The proof uses values near `m - b_n`, about `-sq √(2 ln n)`. With non-negative queries, a fixed threshold ρ ≥ 0 and `sq ≥ √3 sT` a T-free Rényi bound exists (Theorem 7 of 2402.06137), and Theorem C does not apply. This is no contradiction, but the note says it only in its prior-art part. It must be in the theorem.
- T is not fixed. For each fixed T the value is below 1.

### 3.3 Theorem C, complete proof with explicit errors
**Statement.** `sT, sq > 0`, ε ≥ 0, η > 0. There are T and `v, v' ∈ ℝ^T` with `v'_t ∈ {v_t, v_t - 1}` (one direction only) and a set A of stopping times with `P_v(τ∈A) ≥ 1-η` and `P_{v'}(τ∈A) ≤ η`. So `sup δ(ε) ≥ 1 - η(1 + e^ε)`, and the supremum over T and v is 1. The threshold is 0.

*Proof.* Scale sq to 1.
1. **Sharp test.** Let `n·G(b_n) = 1`. A block of n queries with the value `ℓ - b_n` fires at Z = z with probability `1 - Φ(z - ℓ + b_n)^n`. For d > 0: `G(b+d) ≤ e^{-db} G(b)`. So, for z ≥ ℓ+d, it fires with probability at most `e₁ = e^{-d b_n}`; and for z ≤ ℓ-d
   it does not fire with probability at most `e₂ = exp(-e^{d(b_n - d)})`. Both go to 0 for fixed d. **This is the private lemma `exists_quantile` in `DPLean/Selection/GaussianVote.lean`** (also `tail_shift_le`), already proved.
2. **Blocks.** Let u be the unit (one query step after scaling) and K a natural number. For `j = -K, ..., K` in this order: an odd block and an even block, both at the level `ju` for v. For v' the odd block is at `(j-1)u` and the even block stays at `ju`. So one patient lowers some queries by one unit and changes nothing else.
3. **Good set.** `S = {z : -Ku ≤ z ≤ Ku, |z - ju| > d for all integers j with |j| ≤ K}`. First choose K with `P(|Z| > Ku) ≤ η/4`, then `d < u/2` with `(2K+1)·2d/(sT√(2π)) ≤ η/4`, then n with `(4K+2)e₁ + e₂ ≤ η/2`.
4. **Under v**, z in S, `(j-1)u < z < ju`: all blocks with a level below z do not fire, except with probability `(4K+2)e₁`. The odd block j fires, except with probability e₂. So τ is in an odd block.
5. **Under v'**: levels in order are `(j-1)u` (odd), `ju` (even). The first level above z is that of the even block j. So τ is in an even block, with the same error. A = "τ in an odd block". ∎

No dominated convergence and no extreme-value theorem is needed. If only a qualitative statement is wanted, step 3 can use dominated convergence.
The proof uses the law of Z only in step 3, so each law of Z works (move the levels away from atoms). For another query noise one needs step 1 only: `P(Y > x+d)/P(Y > x) → 0`.
Two directions with step 2 between pairs also work. The two blocks of a pair must have the **same** level for D; the note says "pairs", which is right but easy to misread (I misread it first).

Numbers (`t2e.py`, sT = sq = 1, one step = 1, levels -6 to 6), P(odd) against Q(odd): two directions, n = 10⁴: 0.916 / 0.083; n = 10⁴⁰: 0.974 / 0.025. One direction, n = 10⁴: 0.836 / 0.164; n = 10⁴⁰: 0.949 / 0.052. So the collapse is real but very slow, as the note says.

### 3.4 A finite bound that a practitioner can use (new, replaces the upper half of Theorem D)
**Theorem U.** Gaussian AboveThreshold, T checks, `|v_t - v'_t| ≤ 1`. Values and thresholds may depend on "not stopped yet". For each ε ≥ 0 and each set S of outcomes in {1, ..., T, never}

    P(τ∈S) ≤ e^ε P'(τ∈S) + T·δ_{μ0}(ε) + δ_{1/sT}(ε),    μ0² = 1/sT² + 4/sq².

If all queries move in the same direction (`v'_t - v_t ∈ [0,1]` for all t, or `∈ [-1,0]` for all t), the same holds with `μ1² = 1/sT² + 1/sq²`.

*Proof.* Let γ be the law of the noise `(z, y_1, ..., y_T)`. Let `E_t`, `E'_t` be the events τ = t for v and v'. Let `w_t` add 1 to z and 2 to `y_t`. Then `E_t + w_t ⊆ E'_t`:
for i < t, `v_i + y_i < z` gives `v'_i + y_i < z + 1`; and `v_t + y_t ≥ z` gives `v'_t + y_t + 2 ≥ z + 1`. The Gaussian shift `w_t` has the scaled norm μ0. So `γ(E_t) ≤ e^ε γ(E_t + w_t) + δ_{μ0}(ε) ≤ e^ε γ(E'_t) + δ_{μ0}(ε)`.
For "never" only z moves: `δ_{1/sT}(ε)`. Sum over S.
Same direction up: add 1 to z and 1 to `y_t`. Same direction down: keep z and add 1 to `y_t`; the norm is `1/sq ≤ μ1`, and "never" costs 0. ∎

- *Consequence:* `ε = μ0²/2 + μ0 √(2 ln((T+1)/δ))` is enough, because `δ_μ(ε) ≤ exp(-(ε - μ²/2)²/(2μ²))` for `ε ≥ μ²/2`. With T = N and `δ = N^{-κ}` this is the upper half of Theorem D.
- Test (`t2c.py`): free search over all values and shifts for T = 1, ..., 4, three pairs of scales, three ε, both adjacencies. Largest value/bound: 0.31. So the bound is valid but not tight for small T.
- Noise at (1, 1e-5), as √(sT² + sq²), best split, one direction: 8.7 (T = 20), 10.2 (T = 1000), 12.4 (T = 10⁶). Fresh noise with only the stopping time (T1): 11.3 at T = 20. Laplace: 4.0 for all T.
  Two directions: 13.1, 15.3, 18.7; Laplace 5.9.
- **Rule:** pay for one Gaussian mechanism with parameter μ0 at δ/T. The dependence on T is only logarithmic, but it cannot be removed.

### 3.5 The printed theorem of arXiv 2509.08804v1
**Read.** Sections 1 to 3, Definition 1, Lemma 2 and the experiment section. v1 (10 September 2025) is the only arXiv version. The page calls the CCS 2025 publication (doi 10.1145/3719027.3765043) an extended abstract; not read.

- *Algorithm 1 (SVT-Gauss).* Threshold noise N(T, 2/ε), query noise N(q[i], 4/ε). Section 2 defines the second parameter as the **standard deviation**. Output: the 0/1 vector up to the first 1, which is the stopping time.
- *Adjacency.* `|q₁[i] - q₂[i]| ≤ 1` for each i. This is stated explicitly, and it allows mixed directions. In the experiments each pair in {0,1}^N is adjacent. An earlier sentence says that adjacent inputs come from D and D without one individual.
- *Theorem 1.* For ε > 0 and `0 < δ ≤ 1/(1+N)`: `(ε_prv, δ)`-DP for each `ε_prv ≥ 5ε²/32 + (√5/2) ε √(ln 1/δ)`. No proof; "follows from" Zhu and Wang.

| Reading | Status |
|---|---|
| **R1: as printed** (mixed directions, real queries) | **Fails** for N large |
| **R2: all queries move in one direction** (for example counts, D against D without one person) | **True for all ε, N and δ ≤ 1/(1+N)** (proof below) |
| R3: printed adjacency, queries only in {0,1}^N, threshold 0 (experiments) | Not decided in general. My violating queries need negative or shifted values. At the parameters of the paper it is true (below) |
| R4: 2/ε and 4/ε are variances | Contradicts Section 2; not examined |

*Proof of R2.* `μ1² = ε²/4 + ε²/16 = 5ε²/16`. So `μ1²/2 = 5ε²/32` and `2μ1 = (√5/2)ε`. Put `x = 2μ1 √(ln 1/δ)`. Then `δ_{μ1}(μ1²/2 + x) ≤ exp(-x²/(2μ1²)) = δ²`. By Theorem U the total is at most `(N+1)δ² ≤ δ`; `δ_{1/sT} ≤ δ_{μ1}` because the profile increases in μ. ∎
**So the printed constants are exactly those of adjacency R2.** The likely source of the problem is the sensitivity of the difference "query minus threshold", which is 2 for R1.

*Repair for R1.* The same proof with `μ0² = ε²/2` gives `ε_prv ≥ ε²/4 + √2 ε √(ln 1/δ)`. **Fully proved** by Theorem U (the note only tested it). The constant √2 is optimal (3.6).

*The parameters of the paper are safe also for R1.* At ε = 0.5, δ = 0.01 the printed bound is about 1.24. Theorem U gives there `δ_{μ0} ≈ 3e-5`, so the total is below 0.001 for N = 25. The inequality is true there, and up to N of a few hundred. The verification algorithm does not use Theorem 1.

**Violations, my own program** (`t2_check.py`, `t2b.py`): two blocks, P and Q by a float grid for the search, then 30-digit adaptive quadrature. `δ = 1/(N+1)`. v = (m₁ repeated n₁, m₂ repeated n₂), v' = (m₁+1, m₂-1), event: τ in block 2.

| ε | N | ε_prv printed | (true δ)/(printed δ), at least | n₂ | m₁, m₂ |
|---|---|---|---|---|---|
| 8 | 500 | 32.30 | 0.64 (no violation found) | 300 | -0.6486, -1.0148 |
| 8 | **800** | 33.13 | **1.089** | 480 | -0.7353, -1.0672 |
| 8 | 1,000 | 33.51 | 1.381 | 600 | -0.7740, -1.0920 |
| 8 | 3,162 | 35.39 | 4.161 | 1581 | -0.9856, -1.1909 |
| 4 | 20,000 | 16.57 | 2.562 | 15,000 | -2.0442, -2.8571 |
| 2 | 100,000 | 8.21 | 1.418 | 50,000 | -4.9255, -6.1613 |
| 1 | 1,000,000 | 4.31 | 1.986 | 750,000 | -10.846, -14.404 |
| 38 | **25** | 302 | 1.622 | 3 | -0.1053, 0.0115 |
| 40 | 25 | 331 | 2.781 | 3 | -0.1169, 0.0215 |

- Against the note: 4.16 (4.30 there) at ε = 8, N = 3162; 1.99 (2.01) at ε = 1; 2.56 (1.80) at ε = 4. All are lower bounds from different block sizes. They agree in size. The violation is confirmed.
- The row N = 25 has the size of the largest single-pair experiment, but at a privacy level without practical meaning.
- For ε → ∞ and a last block of size 1, the exponent of the best event exceeds `5ε²/32` as soon as `3n² - 6n - 105 > 0` with n = N-1 earlier queries, that is N ≥ 9 (paper computation, leading order only, not tested).
- With the repaired formula the same search gives ratios below 2e-4 at all these points.
- **Public reaction.** The pith.science machine review criticises other points (Lemma 7, Theorem 10); a search of its page for Theorem 1 of the SVT section gave nothing. OpenAlex lists 4 citing works; the titles are not about this. No comment or corrigendum found.

### 3.6 The printed inequality fails for every ε: complete proof
**Statement.** For each e > 0 there is N₀ such that for all even N ≥ N₀ the inequality of Theorem 1 with `δ = 1/(N+1)` fails for some adjacent pair `q, q' ∈ ℝ^N`.

*Proof.* Scale so that sq = 1. Then sT = 1/2, and one query step is `s = e/4`. Let n = N/2, `G(b) = 1/n`; b → ∞. Constants: η = 1/20, θ = 4/5, r = s/100, `m = (1-η)b/2`.
Block 1: n queries at `m - b`. Block 2: n queries at `m - b + 3r`. For v': block 1 is raised by s, block 2 is lowered by s. A = {τ in block 2}. Write `F(x) = Φ(x)^n`. Then `F(b+d) → 1` and `F(b-d) → 0` for each fixed d > 0 (`exists_quantile`).
1. *Lower bound for P.* Take `z ∈ [m+r, m+2r]`. Block 1 stays silent with probability at least `F(b+r)`. Block 2 fires with probability at least `1 - F(b-r)`. Since `P(Z > x) = G(2x)`,
   `P(A) ≥ F(b+r)(1 - F(b-r))·[G(2m+2r) - G(2m+4r)] ≥ ¼ G(2m+2r)` for large b (use `G(2m+4r) ≤ e^{-2r(2m+2r)} G(2m+2r)`).
   Also `2m + 2r ≤ b - 1` for large b, so `G(2m+2r) ≥ G(b-1) ≥ e^{b-1}/n`. Hence `P(A) ≥ 2/(N+1)` for large N.
2. *Upper bound for Q.* Let `t = m + θs`. If z < t, block 1 is silent with probability at most `F(b - (1-θ)s) ≤ exp(-exp((1-θ)s(b - (1-θ)s)))`. If z ≥ t, block 2 fires with probability at most `n G(b + (1+θ)s - 3r) ≤ e^{-((1+θ)s - 3r)b}`.
   So `Q(A) ≤ exp(-exp(...)) + G(2m+2θs)·e^{-(1.77 s) b}`.
3. *Ratio.* `G(2m+2θs) ≤ e^{-(2θs-2r)(2m+2r)} G(2m+2r) ≤ e^{-1.58·0.95·s b} G(2m+2r)`. The first term of Q is smaller than any `e^{-Cb²}`, so it does not matter. Therefore `ln(P/2Q) ≥ (1.501 + 1.77)sb - O(1) = 3.271 sb - O(1)`.
4. *Printed budget.* `G(b) ≥ φ(b) b/(1+b²)` (library: `mills_lt_Phi_neg`) gives `ln(N+1) ≤ b²/2 + O(ln b)`. So the printed ε_prv is at most `5e²/32 + (√5/2)(4s)(b/√2)(1 + o(1)) = (3.1623 + o(1)) sb + O(1)`.
5. For large N: `e^{ε_prv} Q(A) ≤ P(A)/2`, so `P(A) - e^{ε_prv} Q(A) ≥ P(A)/2 ≥ 1/(N+1)`. For a strict inequality use `P(A) ≥ 3/(N+1)` in step 1; the factor `e^{b-1}` permits it. ∎

Check of the proof (`t2d.py`, e = 1): these rough constants win from b of about 200 on (161.7 against 158.3; at b = 1000: 817 against 791). This N is astronomical. It is a proof for "all large N". The table above gives the real sizes.

*General κ (outline).* With η → 0, θ → 1, r → 0 the same proof gives `4sb`, which is `√(2(1+κ) ln N)·μ0` for κ = 1. For general κ take n₂ = N/2, `m = a√(2 ln N)` and block 2 at distance `y√(2 ln N)`. Maximise `a/sT² + 2y/sq²` under `a²/sT² + y²/sq² = κ+1`.
By Cauchy–Schwarz the maximum is `√(1+κ) μ0`. The condition `y ≥ sq` (block 2 is not saturated) is exactly the hypothesis `4(1+κ)/sq² ≥ μ0²` of the note. For SVT-Gauss this is κ ≥ 1; κ = 1 is the boundary case. So Theorem D is right in its leading constant; I did not write all error terms for general κ.

### 3.7 Table 1 of arXiv 2407.20068v1
It lists Gaussian noise as feasible for the query and for the threshold, without a condition in the table. The text cites Zhu and Wang for it, and it says that Gaussian noise suits few queries. So the table is incomplete, not false: the choice is feasible for fixed T.
I did not check the claim of the note about Theorem 2 of that paper.

## 4. T3 (short check)
- **AUC.** P, N ≥ 1 known, add or remove one patient with exactly k notes, ties count 1/2. M = PN. After adding a positive and k-a negative notes there are M+X pairs; the new pairs contribute Y in [0, X]. So the change is at most `X/(M+X)`. Attained: old AUC 0, each new positive above all, each new negative below all.
  Brute force on eight cases with ties agrees. With at most k notes the same maximum holds, because it increases in k. The value depends on the private P and N, so it is a local sensitivity. Noise with this scale is not DP by itself.
- **F1** (F1 = 0 if TP = 0). `2k/(m+2k)` with at least m positive notes before the addition: brute force agrees for m ≤ 15, k ≤ 5. Attained with TP = 0, FN = m and k new true positives. No general proof written.
- Rule: publish a noisy confusion table. Remark only, no Lean target.

## 5. Ranking for a Lean proof

| Rank | Target | Importance | Collision | Length |
|---|---|---|---|---|
| **1** | **Theorem U** and the corrected SVT-Gauss theorem (R1 with 1/4, √2; R2 with 5/32, √5/2) | high: a finite rule with explicit constants, repairs a printed theorem | medium | short |
| **2** | **Theorem C** (one direction) | high as a warning; cite 2403.00028 | medium | medium; the main lemma exists |
| **3** | **Lemma A and Theorem B** | medium | medium | medium |
| 4 | "The printed inequality fails for every ε" (3.6) | medium | low | medium to long |
| – | Theorem D for general κ, T3 | – | – | paper only |

Targets 1, 2 and 4 make one file: "the price of T is ln T: enough, and necessary".

**Target 1.** Hypotheses: `sT, sq > 0`, `T : ℕ`, `v v' : Fin T → ℝ`, `∀ t, |v t - v' t| ≤ 1`, `ε ≥ 0`. Noise: product of `gaussianReal 0 sT²` and T copies of `gaussianReal 0 sq²`. Outcome t: `(∀ i < t, v i + y i < z) ∧ z ≤ v t + y t`; outcome never: `∀ i, v i + y i < z`.
Conclusion: 3.4. Proof: 3.4. Steps: (a) inclusion of the shifted event (`linarith`); (b) shift bound for a product of Gaussians with two scales: whiten, then use the vector Gaussian profile
(`hockeyStick ε (Measure.pi fun i => gaussianReal (v i) 1) (stdPi ι) = gdpProfile ε ‖toE v‖` in `DPLean/OneDirection/CrossingRange.lean`; `map_scale_pi`, `apply_le_hockeyStick` in `DPLean/OneDirection/RandomShift.lean`); (c) finite sum.
Corollaries need `deltaGauss ε μ ≤ exp(-(ε-μ²/2)²/(2μ²))` for `ε ≥ μ²/2` (drop the negative term, then `G(x) ≤ e^{-x²/2}`) and monotonicity in μ (`gaussProfile_lt`).
*Minimum deliverable:* Theorem U for mixed directions and the repaired theorem.
Optional: thresholds that depend on "not stopped yet" need nothing new, because there is one history per t.

**Target 2.** Statement and proof: 3.3. Minimum deliverable: `∀ sT sq > 0, ∀ ε ≥ 0, ∀ η > 0, ∃ T v v', (∀ t, v t - 1 ≤ v' t ∧ v' t ≤ v t) ∧ ∃ A, P_v A - e^ε P_v' A ≥ 1 - η`. Use `P(A) = ∫ (block product) dγ(z)`, so that no order statistics are needed.
`exists_quantile` and `tail_shift_le` in `DPLean/Selection/GaussianVote.lean` are private: make them public or copy them. The docstring must name the unbounded query range, Theorem 7 of 2402.06137 (T-free for non-negative queries) and 2403.00028.

**Target 3.** Lemma A: induction on T over real sequences, proof 2.2. Theorem B: 2.4, steps 1 to 5. The only analytic fact is `r(a)(a + r(a)) < 1`. Prove it from the variance of the truncated normal, or show that `Φ² - aφΦ - φ² > 0`.
Mills lemmas that are present: `Phi_neg_lt_mills`, `mills_lt_Phi_neg` (`DPLean/Noise/ClassicalGaussianRange.lean`); they do not give this fact directly. The hypothesis "no hidden noisy score is used" must be in the docstring, with the example of 2.1. Minimum deliverable: Lemma A and the upper bound in the first direction.

**Target 4.** 3.6 as written.

## 6. Limits
- Not read: PDF of Zhu and Wang 2020 with appendix and author reply; the CCS and PVLDB proceedings versions; the papers that cite 2403.00028; OpenReview; Google Scholar; 1411.5428. No systematic search in the sequential-analysis literature.
- Ratios below 1 in the table are not proofs of safety. Safety follows only from Theorem U.
- Three of my first scripts had faults and were corrected: an underflow in the comparison of small values (`t1b.py`, replaced by `t1c.py`), a wrong block order in the collapse part of `t2c.py` (replaced by `t2e.py`), and a crash in the last rows of `t2_check.py` (ε ≥ 150; replaced by `t2b.py`). The table uses the corrected runs.
