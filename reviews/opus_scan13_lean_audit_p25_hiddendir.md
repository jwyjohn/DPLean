# Independent audit of a Lean file, round 13, part p25_hiddendir (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The work belongs to round 15; the title and the file name keep the numbering of round 13. The files in `scratch/` (including the reviewer's own check files), the brief, the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict | Problems |
| --- | --- | --- |
| `DPLean/Noise/HiddenGaussianDirection.lean` (1132 lines) | PASS WITH TEXT FIXES | No statement problem. Moderate: T1 (lines 65-69, the proved bound is above the profile at the quoted calibration), T4 (lines 71-75, source), T5 (lines 77-83, prior art). Minor: T2 (lines 33-35), T3 (lines 52-60). |

## 1. Compile, axioms, vacuity

- The single-file check has exit code 0 and no output. The file has no `sorry`, `axiom`, `native_decide` or `admit`.
- `#print axioms` for all 11 public theorems: only `propext`, `Classical.choice`, `Quot.sound`.
- Lean `example`s that compile (`AuditTest.lean`), with `σ = 2, k = 3`:
  - inside: `m = 1, ε = 1, d = 5` (`T = 1/6`): `hidden_eq_public` and `hidden_eq_public_iff`;
  - end point: `m = 1, ε = 3/8, d = 1` (`T = 1`): equality;
  - outside: `m = 1, ε = 3, d = 5` (`T = -5/2`): strict inequality;
  - `direction_gap_le` at `d = 1000, m = 0, ε = 0`, with the value of `directionCost` written out.
- I also proved in the test file: for `m < |T|`, the hidden supremum is at most `ofReal (G - directionSeparation)`. So the docstring of `directionSeparation` ("lower bound on the profile difference") is true, although no theorem of the file states it for the supremum.

## 2. Definitions in plain mathematics

- `directionLaw f σ a`: draw `U ~ N(0, I_d)`; given `U = u`, draw `X ~ N(a(u), σ²)`; output `f(u, X·u)`. The law of `U` is the same for all inputs, so it does not depend on the data.
- `f = id`: the observer sees the direction AND the product `(U, XU)`. This is as good as `(U, X)`, because `U ≠ 0` almost surely. `f = Prod.snd`: the observer sees only `Y = XU`.
- `DirectionPair k m a b`: two measurable FUNCTIONS `a, b : ℝ^d → ℝ`, not two numbers. For all `u`: `|a(u) - b(u)| ≤ k`. One of the two (the same one for all `u`) is at most `m` in absolute value. The other one can reach `m + k`. It is not "both scalars are at most `m`".
- `directionValues d f σ k m ε`: all hockey-stick divergences of `directionLaw f σ a` from `directionLaw f σ b` over these pairs. Both orders are in the set, because the bounded sum can be `a` or `b`.
- `directionCoeff j c u = c·sign(u_j)`. `scalarCut σ k ε = T = k/2 - εσ²/k`.
- `directionCost d σ k ε = (1 + e^ε) T² / (√(2πe) σ² (d - 2))`. It uses `T²`, so the sign of `T` has no effect. It agrees with the referee's bound.
- `directionSeparation`: with `l = |T| - m`, `A = k + m + εσ²/k`, `r = l/(32A)`, it is `conflictPenalty/(1 + r^{-d})`. The penalty is the smaller of the loss from a short shift and the loss on a small interval.

**The scalar may depend on the direction.** This is the correct model for a loss difference along `U`: for fixed parameters and fixed records the coefficient is a function of `U`. The docstring says so. The class is larger than the coefficients of real losses. Thus the upper bounds are safe for real losses. Equality and attainment need the special sums `c·sign(U_j)`. These sums are odd in `U`, as a symmetric finite difference is. A bounded loss that is a step in one coordinate gives them at a point on the step. Smooth losses are outside the file. T3 adds the direction of this simplification.

## 3. Main theorems

All have `σ > 0`, `k > 0`; `ε ≥ 0` except in `sign_gain` and `radius_gain`, which hold for every real `ε`.

| Theorem | Plain statement | Vacuous? |
|---|---|---|
| `direction_upper` | Each measurable observation of each admissible pair has divergence at most `G = deltaGauss ε (k/σ)`. | No. |
| `public_isGreatest` | `d ≥ 1`, `m ≥ 0`: `G` is the greatest public value, for each `m`, also `m = 0`. | No. |
| `sign_hockeyStick` | For each coordinate `j`, the hidden divergence of the sums `-T sign(U_j)` and `(k-T) sign(U_j)` is `G`. No condition on `m`, which does not occur. | No. `j` gives `d ≥ 1`. |
| `hidden_eq_public` | `d ≥ 1`, `m ≥ 0`, `|T| ≤ m`: `G` is the greatest hidden value. | No (example). |
| `radius_gain` | `d ≥ 3`: the event `sign(Y_j)‖Y‖ < T√d` has gain at least `G - directionCost` for the sums `0` and `k sign(U_j)`. | No. |
| `direction_gap_le` | `d ≥ 3`, `m ≥ 0`: public supremum minus hidden supremum is at most `directionCost`. | No. `d - 2 ≥ 1` is a real subtraction. |
| `hidden_strict_event` | `m ≥ 0`, `m < |T|`: each event has gain at most `G - directionSeparation`. | No. |
| `hidden_lt_public` | `d ≥ 1`, `m ≥ 0`, `m < |T|`: `directionSeparation > 0`, and the hidden supremum is strictly smaller. | No (example). |
| `hidden_eq_public_iff` | `d ≥ 1`, `m ≥ 0`: the suprema are equal iff `|T| ≤ m`. | No (both sides tested). |

- **`toReal` in `direction_gap_le`.** All values are at most `G ≤ 1`, so both suprema are finite and `toReal` loses nothing. The file proves the finiteness in the proof.
- **`hidden_lt_public`.** The two conclusions are separate. The second one is only strictness. The quantitative form is in `hidden_strict_event`.
- **The brief.** All three targets are complete. The file proves more than the minimum: strictness has an explicit constant and the moment `E[1/R²] = 1/(d-2)` is proved, not assumed. `k` is a positive real, not an integer.

## 4. Numbers (own programs)

Method. After division by the sign of one coordinate, the hidden law on a line is the mixture over `R ~ χ_d` of `N(c(R), σ²)` scaled by `R`. Method A: event = half-line, best admissible sums for each radius, 4000 equal-mass radii. Method B: arbitrary events on the line and arbitrary sums from a grid, alternating search from 8 starts, 60 radii; compared with method A at the same 60 radii. Method B never exceeded method A. Both are lower bounds up to discretisation; optimality of half-lines is numerical only.

| σ, k, m, ε | T | side | public | d=1 | d=2 | d=3 | d=5 |
|---|---|---|---|---|---|---|---|
| 2, 3, 1, 1 | 0.167 | in | 0.320392 | 0.320392 | 0.320392 | 0.320392 | 0.320392 |
| 2, 3, 1, 0.375 | 1 | end point | 0.460620 | 0.460620 | 0.460620 | 0.460620 | 0.460620 |
| 2, 3, 1, 0.3 | 1.1 | out | 0.477939 | 0.477320 | 0.477737 | 0.477928 | 0.477939 |
| 2, 3, 1, 1.875 | -1 | end point | 0.160188 | 0.160188 | 0.160188 | 0.160188 | 0.160188 |
| 2, 3, 1, 2.2 | -1.433 | out | 0.116550 | 0.109597 | 0.114814 | 0.116033 | 0.116491 |
| 2, 3, 1, 3 | -2.5 | out | 0.045800 | 0.030207 | 0.038380 | 0.041752 | 0.044316 |
| 2, 3, 0, 0 | 1.5 | out | 0.546745 | 0.461376 | 0.500252 | 0.516623 | 0.530085 |
| 2, 3, 0, 1 | 0.167 | out | 0.320392 | 0.318409 | 0.318974 | 0.319670 | 0.320078 |
| 1, 1, 0.5, 0.9 | -0.4 | in | 0.145949 | 0.145949 | 0.145949 | 0.145949 | 0.145949 |
| 1, 1, 0.5, 1.1 | -0.6 | out | 0.109627 | 0.108077 | 0.109307 | 0.109565 | 0.109626 |
| 3, 1, 2, 0.2 | -1.3 | in | 0.061675 | 0.061675 | 0.061675 | 0.061675 | 0.061675 |
| 3, 1, 2, 0.5 | -4 | out | 0.012418 | 0.009418 | 0.011227 | 0.011859 | 0.012262 |

The threshold of `hidden_eq_public_iff` agrees in all rows. For `T = 1.1, m = 1, d = 5` the gap is below `1e-8`; the theorem says that it is positive. A simulation of `Y` (2 million samples, `d = 1, 3, 5`) gives the sign gain `0.31971, 0.32076, 0.32087` against `0.32039` (standard error about `6e-4`).

My first run let the bounded sum change between `a` and `b` with the radius. This is not admissible, and its values were too high. The table is from the corrected run. The corrected values agree with the referee's table, which I had read before this run.

**`directionCost` against the gap and the profile.**

| case (`m = 0`) | d | cost | numerical gap | public profile |
|---|---|---|---|---|
| σ=2, k=3, ε=0 | 1000 | 2.7e-4 | 6.4e-5 | 0.547 |
| σ=2, k=3, ε=1 | 1000 | 6.3e-6 | 1.04e-6 | 0.320 |
| σ=2, k=3, ε=3 | 1000 | 8.0e-3 | 1.07e-4 | 0.0458 |
| σ=3.7306, k=1, ε=1 | 10^3 | 1.17e-2 | | 1e-5 |
| the same | 10^4 | 1.16e-3 | | 1e-5 |
| the same | 10^6 | 1.16e-5 | | 1e-5 |
| σ=1.0812, k=1, ε=4 | 10^6 | 2.0e-4 | | 1e-5 |
| σ=0.6002, k=1, ε=8 | 10^6 | 1.1e-2 | | 1e-5 |

For large `δ` the bound is useful. At `δ = 10⁻⁵` it is trivial (larger than the profile) up to `d ≈ 1.16·10⁶` for `ε = 1`, `2.0·10⁷` for `ε = 4`, and `1.1·10⁹` for `ε = 8`. This is the reason for T1.

**Numbers of the docstring.** `σ = 3.73063`, `|T| = 13.4176`, saving at most `0.0323%` (`d = 10⁴`) and `0.00032%` (`d = 10⁶`): all confirmed.

**`directionSeparation`** at `σ = 2, k = 3`: `10^-536` (`d = 1, m = 0, ε = 0`) and `10^-3674` (`d = 1, m = 1, ε = 3`). See T2.

## 5. Module docstring, sentence by sentence

| Part | Result |
|---|---|
| Opening, table | Correct. One step, one release, one direction. "No subsampling" is in the limits paragraph. Independence of `U` from the data is not said: T3. |
| Profiles, bullets 1, 2, 4 | Each sentence is a theorem. |
| Bullet 3 | Correct, but the size of the constant is not given: T2. |
| Proof | Agrees with the code. I checked the cut position, `E‖U‖² = d`, `E 1/‖U‖² = 1/(d-2)` and the quadratic loss (`directionCost` was never below the numerical gap). |
| Interpretation | Marked "not in Lean". The interval `εσ²/(2k) ≤ m` for replacement from `-k` to `k` is correct for sufficiency: shift `2k`, common sum of magnitude `εσ²/(2k)`. "Only if" is not proved; the text puts it out of scope. |
| Practical reading | Numbers correct and marked. The basis of the conclusion is not clear: T1. |
| Sources | T4, T5. |

No software product is named. "First" and "new" are not used as claims. No local path or research note is named.

## 6. Sources (HTML, through a page tool that returns extracts)

- **arXiv 2612.28713v1.** Algorithm 1: batch without replacement, layer mask, `K` directions `P_t w` with `w ~ N(0, I_d)`, clipped coefficient vector, noise on the sum, reconstruction, adaptive step, output `θ_T`. Theorem 1: `(ε, δ)`-DP if `σ_m ≥ √(T/2)(√(log(1/δ)+ε) + √log(1/δ))/ε`, padded add/remove of one record. On directions it says only that their generation is independent of the private records and that later operations are postprocessing. It does not say if an observer sees them. The main text refers to Appendix A.4 for the accounting; the appendix is not in the page. I could not read it either. At `T = 1, ε = 1, δ = 10⁻⁵` the condition gives `σ = 4.90`, above the exact public value `3.73`. Nothing printed is contradicted.
- **arXiv 2507.05610v2.** Section 5 asks if zeroth-order estimators can amplify additive noisy methods. The results (Theorems 3.3, 4.1, 4.5) are about no added noise.
- **arXiv 2506.00158v3.** Theorem 3.2, Corollary 3.3: upper bounds for the last iterate, with scalar and isotropic noise and orthonormal directions. It says that it gives a positive answer to the question above in the hidden-state setting. No lower bound and no exact one-step profile found.
- **arXiv 2601.21719v1.** Theorem 5: `M(V + noise)`, `M` a Wishart projection that is not part of the output. An upper bound; the proof conditions on `M`. No matching lower bound found.
- **arXiv 2403.05598v1.** Bounded support for the Gaussian mechanism; stochastic sign is an example. No random direction.
- **arXiv 2401.04343v3.** Noise on the scalar; the proof is for the scalar.
- **arXiv 2310.09639v3** (not in the docstring). Scalar noise times a random direction. It calls the direction "public information". This is the printed form of the public observer.
- **arXiv 2611.01373** (not in the docstring). Abstract only: privacy from the randomness of a ball-uniform two-point estimator.

My searches (zeroth-order privacy with hidden or secret directions; projection after noise; scale mixtures) found no earlier threshold and no `1/d` bound for this mechanism.

**Status.** Threshold: NOT FOUND. Sufficient half and public value: FOLLOWS EASILY. General question: KNOWN as an open question, with a different positive answer for several steps. **Depth: a small exact answer.** The `1/d` bound is the most useful fact for practice, but its constant is weak at small `δ`.

## 7. Text fixes

Each old text occurs exactly once in the file. The file with all five replacements compiles with no output.

### T1 (moderate, lines 65-69)

The practical conclusion rests on the numerical test, not on the proved bound. At this calibration `directionCost` is `1.16e-3` at `d = 10^4` and `1.16e-5` at `d = 10^6`. Both are above the whole profile `1e-5`, so `direction_gap_le` says nothing there. The text must say this. It must also say that the statement is about the worst case.

Old text:
```text
inside the interval. At `m = 0`, numerical integration of the signed length test
limits the possible noise saving to about `0.032%` at `d = 10000` and below `0.001%`
at `d = 1000000`. At language model dimensions, hiding the direction does not
justify appreciably less noise in this setting. The possible profile saving is at
most of order `1/d` at fixed parameters. Noise calibration here is numerical.
```
New text:
```text
inside the interval, and there the worst-case saving at this `ε` is zero. At `m = 0`,
numerical integration of the signed length test limits the possible noise saving to
about `0.032%` at `d = 10000` and below `0.001%` at `d = 1000000`. By
`direction_gap_le` the possible profile saving is at most of order `1/d` at fixed
parameters. The constant is not small: at this calibration and `m = 0`,
`directionCost` is about `1.16·10⁻³` at `d = 10000` and `1.16·10⁻⁵` at
`d = 1000000`, above the whole profile `δ = 10⁻⁵`. So outside the interval the
reading for small `δ` rests on the numerical test. With this support, hiding the
direction does not justify appreciably less noise for one worst-case release at
language model dimensions. Noise calibration here is numerical.
```

### T2 (minor, lines 33-35)

The constant is positive but has no numerical use. A reader can take "explicit constant" for a useful gap. The second conclusion of `hidden_lt_public` is strictness only; the quantitative form is `hidden_strict_event`.

Old text:
```text
  `hidden_strict_event` bounds the gain by `G` minus this explicit constant.
```
New text:
```text
  `hidden_strict_event` bounds the gain by `G` minus this explicit constant. The
  constant shows strictness only. It is far too small for use as a number (numerical,
  not in Lean: about `10⁻⁵³⁶` at `d = 1`, `σ = 2`, `k = 3`, `m = 0`, `ε = 0`, where
  the numerical gap is about `0.085`).
```

### T3 (minor, lines 52-60)

The text does not say that the law of the direction is independent of the data, and it does not say in which direction the free sums change the statement for real loss differences.

Old text:
```text
be unavailable. The results concern free measurable sums. Realization by smooth
losses,
```
New text:
```text
be unavailable. The law of the direction does not depend on the data. The results
concern free measurable sums, a larger class than the clipped differences of a given
loss family. The upper bound `direction_upper` therefore holds for each such family.
The attained values and the dimension bound use sums proportional to `sign(Uⱼ)`, and
a restricted family can have smaller profiles. Realization by smooth losses,
```

### T4 (moderate, lines 71-75)

The text does not say that the page is silent on the observer, that its privacy accounting (Appendix A.4) could not be read, or that the file takes one direction out of `K`. The validity for both observers is an inference of this file, not a printed statement.

Old text:
```text
tested. This extends the scalar step of Algorithm 1 with all layers active. Theorem 1
gives a sufficient noise condition for padded addition or removal of one record.
It stays valid for both observers under its hypotheses. The numerical parameters
```
New text:
```text
tested or contradicted. This extends the scalar step of Algorithm 1 with one direction
and all layers active. Theorem 1 gives a sufficient noise condition for padded addition
or removal of one record. The HTML page calls the generation of directions independent of
the private records and treats all later operations as postprocessing. It does not say
whether an observer sees the directions. Its Appendix A.4 with the accounting is not in
the HTML page and was not read. The postprocessing argument covers both observers, so
the condition is not affected by the results here. The numerical parameters
```

### T5 (moderate, lines 77-83)

Missing sources: arXiv 2310.09639v3 prints the public-direction view, and arXiv 2611.01373 studies privacy from the estimator randomness. Also missing: arXiv 2506.00158v3 itself claims a positive answer to the open question. Without this line a reader can see a conflict with the present file. The settings differ.

Old text:
```text
The closing questions of arXiv 2507.05610v2 ask about amplification of additive
noise. arXiv 2506.00158v3 gives bounds over multiple steps with hidden states.
The closest mechanism is arXiv 2601.21719v1, Theorem 5, with noise followed by a
hidden random projection. arXiv 2401.04343v3 analyzes a noisy scalar and
arXiv 2403.05598 studies Gaussian sign compression.
```
New text:
```text
The closing questions of arXiv 2507.05610v2 ask whether zeroth-order estimators can
amplify the privacy of additive noise. arXiv 2506.00158v3 reports a positive answer
when only the last iterate of several steps is released, with upper bounds. This is no
conflict: the present file treats one release. The closest mechanism is
arXiv 2601.21719v1, Theorem 5, an upper bound for noise followed by a random projection
that is not part of the output. arXiv 2310.09639v3 and arXiv 2401.04343v3 add noise to
the scalar, and the former treats the direction as public. arXiv 2611.01373 (abstract
only) studies privacy from the randomness of the estimator. arXiv 2403.05598 studies
Gaussian sign compression.
```

## 8. Not checked

- Appendix A.4 of arXiv 2612.28713v1 and the full text of arXiv 2611.01373.
- The papers were read as extracts of a page tool, not line by line. For some long pages the last part was not read.
- Optimality of half-line events for the hidden profile (numerical only), general replacement, several directions or steps, smooth losses.
- The file is not imported by `DPLean.lean` at this time. I did not run a full build.
- I read the referee report and the prover's report after the Lean file, but before I wrote the numerical programs.
