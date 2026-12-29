# Independent audit of a Lean file, round 13, part p14_winner (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The work belongs to round 14; the title and the file name keep the numbering of round 13. The files in `scratch/` (including the reviewer's own check files), the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

File: `DPLean/Selection/GaussianWinnerAllScores.lean` (1411 lines, SHA-256 `4dd1a032…e8b0fb`, the same before and after the audit).

| File | Verdict | Problems |
|---|---|---|
| `GaussianWinnerAllScores.lean` | **PASS WITH TEXT FIXES** | No statement problem. T1 moderate: the limit for large `K` has no source, but it is in the paper already cited. T2 minor: the open problem is described loosely, without a version. T3 minor: Efron's theorem is not named. T4 minor: "numerical, not certified" and "source not contradicted" are not said clearly. |

Order of reading. I read the first 420 lines of the Lean file, then opened the brief in the same step as the rest of the Lean file. So the brief was not read strictly after the file. The task message also contains the formula. My expectation was not blind. I opened the referee report last.

## 1. Compile and axioms

- The single-file check exits with 0 and prints nothing (18.6 s here, not several minutes).
- `sorry`, `axiom`, `native_decide`, `admit`: no hit.
- The six public theorems use only `propext`, `Classical.choice`, `Quot.sound`.
- My test file imports the compiled module. It compiles without errors.

## 2. Definitions

- `Phi`, `phi`: distribution function and density of N(0,1).
- `winProb σ n a`: probability that `n i + σ z i < n a + σ z a` for all `i ≠ a`, with independent standard normal `z`. The inequality is strict, so a tie has no winner. Ties have probability 0. For `K ≥ 1`, `σ > 0` the values sum to 1 (`sum_winProb`). The library theorem `argmax_law_eq_winProb` says that each measurable arg-max rule has this law.
- `winnerDelta σ ε n n'`: hockey-stick divergence of the law for `n` from the law for `n'`. It is the largest `P_n(S) − e^ε P_{n'}(S)` over all sets `S`, and a set attains it (`winnerDelta_isGreatest`). The direction is `n` against `n'`. The set of pairs is symmetric, so both directions are covered.
- `supValues K σ Δ ε`: all values `winnerDelta σ ε n n'` for real vectors with `|n i − n' i| ≤ Δ` for each `i`. There is no other condition.
- `keepGap`, `replaceGap`, `referenceProfile T σ τ Δ ε`: the gains for the event "the reference wins" and for its complement against `T` equal rivals; then the larger of the two suprema over the mean.
- `topPDF j`: density `j Φ^(j−1) φ` of the largest of `j` standard normals.
- `groupWin j l t = ∫ topPDF j x · Φ(x+t)^l dx = P(max of j normals + t > max of l other normals)`. The lead `t` is added to the group. For `j=2, l=3, t=0.7`: integral 0.647424, direct simulation 0.647963 (2·10⁶ draws). The other sign gives 0.18844. The convention in the docstring is right.
- `groupGain j l s ε t = groupWin j l (t+s) − e^ε groupWin j l t`. `groupValues K s ε`: these gains for `0 < j < K`, `l = K−j`, all real `t`. The subtraction `K−j` is safe because `j < K`.
- `blockScores K m N`: vectors of (sum of `m` rows with entries in [0,1]) / `N`. `panelValues K N k σ ε`: shared block of `N−k` rows plus one of two blocks of `k` rows, all rows arbitrary. This is replacement of one patient's `k` rows, divisor `N`.
- Constants. A block of `k` rows adds a number in `[0, k/N]`, so `d = k/(Nσ)`. The shared rows add a number in `[0,(N−k)/N]`, so `L = (N−k)/(Nσ)`. Both are right.
  - `k = N`: `L = 0`, only `x = 0` stays.
  - `k = 0`: `d = 0`, all gains are `(1−e^ε)·groupWin ≤ 0`, the value is 0. I proved this instance in Lean for `K=3, N=5, ε=1`.
- The value 0 in `panelGains` is necessary (empty event). Example `K=3, N=10, k=2, σ=0.75, ε=1`: the best group gain is −0.0461, the profile is 0.

## 3. Theorems

1. `referenceProfile_mem_supValues` (`K ≥ 2`, `σ>0`, `Δ>0`, `ε≥0`): the one-score value at sensitivity `2Δ` is the divergence of an admissible pair. It is a lower bound of the profile.
2. `supValues_isGreatest_small` (`K = 2, 3`; same conditions): this value is the exact profile.
3. `namedValues_isGreatest` (`K ≥ 2`; same conditions; any `a`): `namedValues a` contains the gains of the two events "`a` wins" and "`a` does not win" over all admissible pairs. The greatest element is the same `referenceProfile (K−1) σ σ (2Δ) ε`.
4. `groupQuantile` (finite nonempty index type, `u ≤ b i ≤ v`): there is an increasing bijection `e` of ℝ with `∏ Φ(e x − b i) = Φ(x)^|I|`, `e x − x` nondecreasing, `e x − x ∈ [u,v]`.
5. `supValues_isGreatest` (`K ≥ 2`, `σ>0`, `Δ>0`, `ε≥0`): put `M = sSup (groupValues K (2Δ/σ) ε)`. Then `M` is the greatest element of `supValues` and also of `groupValues`. So a group size and a finite lead attain it, and an admissible pair attains it.
6. `panelValues_isGreatest` (`K ≥ 2`, `N ≥ 1`, `k ≤ N`, `σ>0`, `ε≥0`): the same two statements for `panelValues` and `panelGains K d L ε`.

Vacuity and hidden weakness: none found.
- `IsGreatest` means "member and upper bound". The second half excludes the junk value of `sSup` for an empty or unbounded set.
- In Lean I derived the plain form for `K=8, σ=1, Δ=1/4, ε=1/2`: one `M` bounds all pairs and all events, a pair with an event attains it, and it is the maximum of the integral formula.
- In Lean the values of theorems 2 and 5 agree for `K = 2, 3`.
- `Δ = 0` is excluded. I proved in Lean that the profile is then 0. For `ε > 0` the group gains stay below 0 and tend to 0, so the second half would be false. The hypothesis is needed.
- `K = 8, N = 10, k = 2, σ = 3/4, ε = 1` and `k = N` instantiate the panel theorem.

Compared with the brief: all three stages are complete. The file proves more than the brief asks in one point (attainment in both sets). It proves nothing weaker.

## 4. Numbers (own programs)

Method: sum on a grid of step 0.01 on [−13, 20]; one value repeated with adaptive quadrature; simulation as a third check. These are numerical tests, not certified bounds.

| Quantity | Brief | Mine |
|---|---|---|
| `K=8, Δ/σ=0.25, ε=0.5` | 0.0536404760 | 0.0536404760 (`j=4`, `t=−1.20564`); quadrature 0.0536404760; direct arg-max simulation 0.05366 ± 0.00022 |
| Gaussian mechanism, full vector | 0.12372488 | 0.1237248796 |
| `K=3`, same parameters | 0.0236398373 | 0.0236398373 |
| Named candidate, `K=8` | 0.033488519 | 0.0334885188 |
| Panel (8, 10, 2, 0.75, 1) | 0.0044894811 | 0.0044894811 (`j=2`, `x=−L`) |
| Group privacy from one row | 0.00666908 | 0.0066690802 |

- Direct search, `K=3,4,5`, four pairs `(Δ/σ, ε)`, 3000 random pairs each with the best event, then free optimisation of both vectors for each event size. Largest excess over the formula: 1.1·10⁻¹⁶ (rounding).
  - Two of the 36 optimised cases stopped below the formula (by 0.013 and 0.019, `K=5`, `j=4`). This is a failure of the local search, not of the formula.
  - My first optimiser used the positive part and stopped on flat zero regions. I replaced it by one run for each event size.
- The two-level pair with all `2^K` events reaches the formula in all 12 cases (difference at most 1.1·10⁻¹⁶).
- Panel search (shared block and both patient blocks free, five parameter sets, each event size): largest excess 1.1·10⁻¹⁶.
- Sizes 1 and `K−1` are not enough from `K=4`: 0.0274235 against 0.0322468 (`K=4`), 0.0334885 against 0.0536405 (`K=8`).
- `groupQuantile`, 300 random instances: `e` exists, violations at most 1.4·10⁻¹⁵ (rounding).
- Coupling step of the proof sketch, 400 random cases: the inside quantile stays between its old value minus `h` and its old value. No violation. The win probability at a fixed gap is nonincreasing in the gap (40 random cases).
- Growth at `Δ/σ=0.25, ε=0.5` (sizes near `K/2`): 0.0536, 0.1334, 0.2131, 0.2831 for `K = 8, 64, 512, 4096`. This agrees with the text "tends to one"; it does not prove it.

## 5. Text

The setting table, the statement paragraphs and the proof sketch agree with the theorems. The words "first" and "new" do not occur. "We did not find" is used. The limits for one release, no composition, real scores and no bound uniform in `K` are present.

**T1 (moderate, prior art).** Appendix B.1 of arXiv 2605.29388v1 shows that both errors of the half-and-half test tend to 0 as the number of candidates grows. So the limit statement is known for this family. Old:

> one as `K` grows, by concentration of the two group maxima. No smaller uniform bound
> holds. A singleton can be insufficient from four candidates onwards. Numerical example

New:

> one as `K` grows, by concentration of the two group maxima. Appendix B.1 of arXiv
> 2605.29388v1 has this argument for two equal halves. So one is the only bound that
> holds for all `K`. A singleton can be insufficient from four candidates onwards.
> Numerical example, not certified in Lean,

**T2 (minor, prior art).** Version 1 has scores `Δ` on one half and `0` on the other half, then the reverse. This is the family of this file with `j = l`, `t = −Δ/σ`. Version 2 (31 May 2026) has other levels, so the "v1" in the file is important. The open problem is in Section VI, "Non-Uses of GDP and Open Problems", of 2503.10945v3 (Section 6 in v2). Old:

> over all pairs. Section VI of arXiv 2503.10945 asks for a closed form for general
> noisy max. Here the Gaussian case with coordinate bounds uses a finite maximum
> over optimizations of one-dimensional integrals. See arXiv 1909.13830 for bounded range

New:

> over all pairs (Appendix B.1). Section VI of arXiv 2503.10945v3 calls a closed form
> trade-off function or privacy profile for general noisy max an open problem. This file
> treats one case, Gaussian noise with coordinate bounds and one release. The value is a
> finite maximum over optimizations of one-dimensional integrals, not a closed form.
> See arXiv 1909.13830 for bounded range

**T3 (minor).** Old: `and exponential mechanisms, and arXiv 1404.5886v1, Theorem 6.1, for conditional` / `monotonicity under log concavity.` New: `and exponential mechanisms, and arXiv 1404.5886v1, Theorem 6.1, for Efron's theorem` / `of 1965 on conditional monotonicity under log concavity.`

**T4 (minor).** After `and `0.053640476` for a group of four.` add: `The Gaussian mechanism on the full score vector gives about `0.123725`. The panel theorem does not contradict arXiv 2608.26324v1, which has a pure bound in another setting.`

## 6. Prior art

HTML and abstract pages only, read through a page tool that answers questions about the text.

| Source | What it has | Status |
|---|---|---|
| 2605.29388v1, App. B.1 | two-level pair, equal halves swapped; errors tend to 0; I saw no exact profile and no claim of optimality | family and limit KNOWN |
| 2503.10945v3, Section VI | general noisy max: open problem | |
| 2402.06137v2, Thm 8 | pure bound, bounded queries | citation correct |
| 2402.06701v1, Thms 3.2, 3.3 | upper bounds | citation correct |
| 2506.12553v2, Thm 2 | winner inherits the guarantee of the vector | citation correct |
| 2608.26324v1, Lemma E.1, (26) | pure bound, bounded rewards | citation correct |
| 1404.5886v1, Thm 6.1 | Efron's theorem | citation correct |
| 1909.13830 | bounded range, optimal composition | citation correct |
| 2509.08804 | numerical verification of given programs over finite domains, noisy max with Gaussian noise included; I saw no formula | not cited; optional |

Searches: arXiv listings for "noisy max", "noisy argmax", "private selection", and Gaussian selection with differential privacy, sorted by date up to December 2026; web searches for the exact profile, the trade-off function, sup-norm sensitivity, Lean, Zenodo and GitHub. No hit for the exact profile.

- Exact profile for every `K` and exact panel profile: **NOT FOUND**.
- Worst family with equal halves and the limit for large `K`: **KNOWN**.
- `K ≤ 3` and the named candidate: **FOLLOWS EASILY** from the one-score theorem.
- Depth: an exact answer for one natural case of a stated open problem, with classical steps. People who account for noisy selection could cite it. The collision risk stays medium, because the worst family is in print.

## 7. Not checked

- The complete proof text line by line (Lean checks it). I read all statements, the definitions and the main reductions.
- The end of Appendix B of 2605.29388 (B.2 to B.4; the page tool stopped before it), Appendix C.3 of 2506.12553, the noisy-max part of 2509.08804, the original paper of 1965.
- PDFs, OpenReview, ePrint and lists of citing works.
- The noise table of the brief (`σ/Δ` for `(1, 10⁻⁵)`); it is not in the file.
- A certified numerical bound, and a full proof of the limit for large `K`.
