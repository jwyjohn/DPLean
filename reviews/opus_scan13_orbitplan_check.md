# Referee check of round 13: orbit theorem and calibration of perfect guesses (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that chose the targets and coordinates this work. The candidates under review came from a search by a different model (gpt-6.3-astra); the Lean proofs were written later by that model. The work belongs to round 15; the title and the file name keep the numbering of round 13. The scouting notes and brief files that the review names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. A short list of the claims is `reviews/claims_scan15.md`; the claim names of the review differ from the theorem names of the final text (section 3.17 of `README.md`). Claims that are not in the final text were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan13_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. Where the review reads the code of a public program, that is the reviewer's reading of the source pages (the program was not run); this repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

Candidates: Sections A and C of `research_notes/DP LLM 训练近期顶会论文调研/scan13_own_open5.md`.
My programs: `scratch/night13/opus_s13_orbitplan/` (`calib_own.py`, `fixed_own.py`, `power_own.py`, `orbit_lp.py`, `more_own.py`, `prior_lp.py`).

**Order of work.** I computed the C1 and C2 counts with my own programs before I opened Sections A and C. I had already seen the ranking table at the top of the note. I read the note before the arXiv pages, so the order "sources first" was not kept. I ran the scout's `calibrate.py` and `check.py` only at the end. No Lean was run.

## Summary

| Candidate | Correct? | Prior art | Depth | Decision |
|:--|:--|:--|:--|:--|
| A, orbit theorem | Correct with the hypotheses below | Method KNOWN, this formulation PARTLY KNOWN | FOLLOWS EASILY | No large orbit file. A short averaging lemma only if a new file uses it |
| C1, joint calibration | Formula, inequality (6) and the count 40 are correct. The planning message is misleading | Inversion NOT FOUND as stated | FOLLOWS EASILY from `joint_audit_upper` | Set aside as a Lean target |
| C2, fixed count | Numbers 23 and 124 are correct, for exchange claims only | Formula is the library's. Inversion NOT FOUND | FOLLOWS EASILY | A short comparison file is worth it (Target 1) |

Two points are not in the note.

1. **C1 has almost no room to succeed.** If the hospital parameter 25 is true, 40 perfect guesses have probability at most 0.0615, whatever the patient parameter is. The hospital test alone rejects from 41 guesses. The saving of 22 candidates belongs to an event that almost never happens.
2. **C2 reverses for an add/remove claim.** For perfect guesses, independent fair bits then have the smallest ceiling among all priors, thus also below the fixed count. This has a short proof (Section C2) and is the best Lean target here.

## A. One finite audit theorem

### Statement, written out

Data: finite nonempty `X` (secrets) and `Y` (reports); a prior `π` on `X`; a success set `W ⊆ X × Y`; finitely many labels `l`, each with a relation `R_l` on `X` and a set `C_l` of pairs of laws on `Y`.
`F` is the set of stochastic matrices `K` with `(K_x, K_x') ∈ C_l` for every `(x,x') ∈ R_l`. The score is `∑_x π_x K_x{y : (x,y) ∈ W}`.

Hypotheses:

* (H1) each `C_l` is closed and convex, and `F` is not empty;
* (H2) a finite group `G` acts on `X`, on `Y` and on the labels;
* (H3) `π(gx) = π(x)` and `(x,y) ∈ W ⇔ (gx,gy) ∈ W`. It is enough that `c(x,y) = π_x 1_W(x,y)` is invariant;
* (H4) `(x,x') ∈ R_l ⇒ (gx,gx') ∈ R_{gl}`, and the push-forward by `g` sends `C_l` into `C_{gl}`;
* (H5) only for arbitrary output spaces: each `C_l` guarantee is stable under post-processing, and a finite report law in `F` is itself an allowed release.

Conclusion: the supremum over all channels is attained at a matrix with `K(gx,gy) = K(x,y)`. It equals the maximum of the finite convex program with one variable per orbit of `X × Y`, one row equation per orbit of `X`, and one membership per orbit of labelled ordered edges.

**Transitivity is not needed.** Transitivity on `X` only reduces the row equations to one. Transitivity on the edges of a label only reduces the memberships to one.
An "at most `r` guesses" rule must be part of `Y` or an additional closed convex invariant constraint. The padding step from "at most `r`" to "exactly `r`" is separate from the theorem.

### Proof check

I re-derived each step.

* `(gK)(x,y) = K(g⁻¹x, g⁻¹y)`. Row `x` of `gK` is the push-forward of row `g⁻¹x` of `K`. By (H4), `gK ∈ F`. By (H3), the score does not change.
* The mean over `G` is in `F` by convexity, has the same score, and is invariant by reindexing.
* `F` is closed in a product of simplices, so it is compact. The score is linear, so the maximum exists.
* Conversely, an orbit vector defines an invariant matrix. Each row and each edge is the transport of a representative.

The remarks on trade-off functions are also correct: subset tests suffice because `1 − f` is concave, and equal orbit pairs can be grouped with multiplicity.
The condition "`T*c − c` has constant rows whose constants sum to zero" is correct for score preservation on all stochastic matrices.

Numerical check: 25 random programs (2 or 3 bits; one-bit guarantee and whole-vector guarantee, both with slack; all thresholds). The full channel program and my orbit program differ by at most `4·10⁻¹⁶`.

### Reductions that are not valid in general

* **Error laws that are monotone in the number of errors.** The note's example (factor 2 for one flip, factor 1 for exactly two flips) is correct: `1/3` against `1/4`. But its relation "exactly two" is artificial.
  With the usual nested relation the reduction also fails. My example has 4 bits, all guessed, one error allowed; pure factor 3 for one changed bit; factor 2 and slack 0.2 for one to three changed bits. The orbit program gives 0.610256. The monotone laws give 0.587879. These are linear program values, not a proof.
* Keeping only one direction of each privacy inequality. L16 needs its pooling step for this.
* A product of optimizers for several blocks, and conditioning on the chosen number of guesses.
* Exchangeability of the patients when the guarantees distinguish them (hospitals of different size). Only permutations that keep the labels are allowed.

### Does it give the library's closed forms?

In all three cases the theorem gives only the first step, the finite program. The closed form needs the same work as before.

| Library result | From the general theorem | What still needs its own proof |
|:--|:--|:--|
| 15.4 `joint_audit_upper`, `joint_audit_attained` | program in `q_0,…,q_r` (mass per error pattern) | `choose_exchange`, `weighted_prefix`, `joint_cut`, `joint_mass`; the pattern `max(x/H,(x−D)/Eⁱ)` and its excess |
| 15.7 `fixedCount_upper`, `fixedCount_attained` | program in the overlap `j` | `cut_ratios`, `overlap_stein`; the tilted law with its conditioning on success |
| L16 `TradeoffAuditExact` | program with **both** directions of each inequality | `pool_step`, `exists_monotone_feasible` (removes the reverse direction), the duality for `f`, and the Stein solution of `OneRun` for one pair |

The theorem also does not give the padding, the measurable fibres or the `Measure.dirac` construction.

### Lean cost and saving

Spans from the current files; the savings are my estimates, not measurements.

| File | Code that averaging could replace | New code it would need | Net |
|:--|:--|:--|:--|
| `OneRun` | `stein_step` (about 120 lines) and part of `audit_upper_exact` | actions of permutations and alphabet permutations, orbits = counts, fibre cardinalities | 0 to 50 |
| `TradeoffAuditExact` | part of `auditLaw_mem_auditRegion` (80), compactness (about 40) | the same | 20 to 60 |
| `JointPatientHospitalAudit` | `toggle`, `hospital_count` (about 95) | translations only | 20 to 50 |
| `JointAuditThreshold` | `reverseBits`, `threshold_inputs`, `threshold_hospital` (about 100) | translations only | 20 to 50 |
| `FixedCountAudit` | `reverse_exchanges`, `exchange_counts`, `sum_exchange_tests` (about 120) | permutations acting on `h`-subsets, orbits = overlap | 0 to 50 |

The double counting in these files already is the averaging, done once for one test function. A full orbit file (the note says 400 to 650 lines, plus 250 to 450 for measures) does not pay for itself.

**A cheaper framework is the repeated plumbing.** `JointAuditThreshold` repeats about 150 lines of `JointPatientHospitalAudit` under new names: padding, the toggle involution, the fibre counts, the update lemma and the Dirac sum. A private copy of the Dirac lemma occurs in five audit files (`OneRun`, `TwoUsersExact`, `TwoSided` and the two joint files). A shared utility file with these lemmas would have saved more than the orbit theorem, with no new mathematics.

### Prior art

* **2007.05975v3, Lemma 7** (opened). For a finite channel whose column maxima are on the diagonal and which satisfies pure Blowfish privacy, the average over any subgroup of the automorphisms of the adjacency graph is again such a channel. The conditional min-entropy under the uniform prior does not change. Diagonal entries are equal on each orbit. Transitivity is not assumed. There is no slack `δ`, one guarantee, and one score.
* **0908.3329v1, Theorem 18** (opened). For a linear program with a symmetry group that permutes coordinates, the barycentre of the orbit of a feasible point is feasible, fixed by the group, and has the same objective value. It is not about privacy. It is the core of candidate A for polyhedral guarantees.
* **2605.02319v2, Theorem 4 and its proof, Theorem 11** (opened). Pure local privacy with an invariant objective: a channel is replaced by its group average, and invariant channels are described by orbit weights. The authors list approximate privacy as open for their method.
* **2606.08681, Lemma 3.3** (opened). Averaging additive noise over random rotations keeps the mean squared error and does not increase the worst-direction `δ`. This is the same argument for `(ε,δ)` privacy with an infinite group.
* **1109.6761v1, Theorems 4.1, 6.1, 6.2** (opened). Pure privacy on distance-regular or VT+ graphs: exact value `1/∑_d n_d e^{−εd}`. The channel is transformed, not described as an average.
* **1212.1186** (search result only). The optimal additive noise is a symmetric staircase density.

Verdict: the method is KNOWN. The version with several approximate guarantees is PARTLY KNOWN and FOLLOWS EASILY. Do not present it as new.

## C1. Joint patient and hospital calibration

### What kind of statement it is

* **Exact:** (5). With `n` patients, `r` guesses, `D = nδ/r`, `H = e^η`, level 5%: the pair is not rejected iff `∑_{i=1}^r C(r,i) max(1/H, (1−20D)e^{−iε}) ≤ 19`. This is `jointPhi` at `x = 0.05` and strict monotonicity. The endpoint `ε_*` is the root of this finite sum. It has no closed form.
* **Inequality for every `r ≥ 1`:** (6), when `M ≥ 0` and `a = 1 − 20D > 0`. I re-derived it. The main step is `F(z_0) = y − R` and `F(tz) ≥ tF(z)` for `t ≥ 1`. 400 random tests with `r ≤ 60` gave no violation.
* **Asymptotic:** the last display. It needs `H ≥ (2^r − 1)/19`, so the hospital budget must grow with `r`. At a fixed hospital budget there is no limit statement.

### Numbers rebuilt with `joint_minimum`

I used `min_k (1 + D A_k)/(1 + A_k + B_k/H)` with `δ = 10⁻⁶` and `n = r`.

| Guesses | joint ceiling at `ε = 3`, `η = 25` | patient ceiling at `ε = 3` | hospital ceiling at `η = 25` |
|:--|:--|:--|:--|
| 39 | 0.07000 | 0.15033 | 0.11581 |
| 40 | 0.04494 | 0.14320 | 0.06146 |
| 41 | 0.02641 | 0.13641 | 0.03171 |
| 62 | 1.6·10⁻⁸ | 0.04917 | 1.6·10⁻⁸ |

So 40 against 62 is correct. The sums in (5) are 13.28520 at 39 and 21.25095 at 40; the hospital part at 40 is 15.26996. The table for `r = 10, 20, 50, 100` is also reproduced.

### Why the planning message is misleading

The third column is an upper bound for the probability of the event when the hospital guarantee is true. The test uses the hospital guarantee as a proved fact, so this bound holds in every run.

* At `η = 25` and 40 guesses, success has probability at most 6.15%, for a test of level 5%.
* At `η = 25` and 62 guesses, perfect success is practically impossible. So 62 is not a real alternative at this hospital budget either.

| `η` | joint count for `ε = 3` | hospital-only count | largest possible success probability at the joint count |
|:--|:--|:--|:--|
| 26 | 42 | 42 | 0.043 (no separate patient claim) |
| 30 | 47 | 48 | 0.071 |
| 36 | 55 | 57 | 0.107 |
| 40 | 59 | 62 | 0.290 |
| 42 | 61 | 65 | 0.430 |
| 44 and more | 62 | 68 and more | 0.736 and more |

A useful chance of success needs `η` near 42 or more. There the hospital guarantee saves at most one candidate. This check is for perfect guesses, target 3 and level 5% only. A plan that allows errors needs `JointAuditThreshold` and a power model.

Verdict: correct, FOLLOWS EASILY, small. The useful content is the warning, and it needs one sentence in the docstring of `JointPatientHospitalAudit.lean`.

## C2. Fixed count with exchange adjacency

### Numbers rebuilt

`δ = 10⁻⁶`, level 5%, perfect guesses, `h = ⌊n/2⌋`. The fixed-count value is `fixedCount_perfect`. The bit value is `auditBound_all` with `K = 2`: `δ + (1−δ)/(1+e^{−ε})^m`.

| Target `ε` | exchange, fixed count | exchange, pairs (candidates) | add/remove, `n` fair bits | add/remove, fixed count after conversion |
|:--|:--|:--|:--|:--|
| 1 | 10 | 20 | 10 | 15 |
| 2 | 15 | 48 | 24 | 36 |
| 3 | **23** | **124** | **62** | **96** |
| 4 | 36 | 332 | 166 | 256 |

The sums at 22 and 23 candidates are 18.62002 and 22.17183, against the threshold 20.00038. The note's table of endpoints, the constant `λ = 5.41155`, the correction `1.62960/r`, and the two general-threshold examples 4.38308 and 4.76495 are reproduced. The proof of (7) is correct.

### Which designs and which adjacency

* Fixed count: 11 of 23 candidates are included, uniformly. The guarantee is for the exchange of any included patient with any excluded patient.
* Pairs: 62 pairs, 124 candidates, one of each pair included by a fair coin (Appendix A of 2305.08846v1). The guarantee is replacement inside a pair.

Both claims are exchange claims, so 23 against 124 is a fair comparison of candidates. In both designs half of the candidates are trained on.

The comparison is **not** 23 against 62. The number 62 is for independent inclusion bits and an add/remove claim. An add/remove guarantee `(ε,δ)` gives exchange `(2ε,(1+e^ε)δ)`, and after this conversion the fixed count needs 96 candidates against 62. The note says that the conversion is only sufficient, but its table does not show the reversal. The library docstring has it for one example with 100 candidates. The earlier report `opus_scan13_fixedaudit_check.md` also has the numerical comparison.

### Clean theorems

Put `S_{n,h}(z) = ∑_t C(h,t) C(n−h,t) z^t`.

**(i) Exchange: the fixed count is never worse than pairs.** For `h ≤ n − h` and `z ≥ 0`, `S_{n,h}(z) ≥ (1+z)^h`, because `C(n−h,t) ≥ 1` for `t ≤ h`. So the fixed-count ceiling is at most the ceiling of `h` independent pairs, for all `ε` and `0 ≤ δ ≤ 1`.

**(ii) Add/remove: the converted fixed count is never better than `n` fair bits.** For `x ≥ 0`, `S_{n,h}(x²) ≤ (1+x)^n`, because `∑ a_t b_t ≤ (∑ a_t)(∑ b_t)` for nonnegative terms, with `a_t = C(h,t)x^t` and `b_t = C(n−h,t)x^t`. Use `x = e^{−ε}`. The larger slack `(1+e^ε)δ` only increases the fixed-count side.

**(iii) Without the conversion.** Statement (ii) is about a bound that need not be attained. A stronger statement holds: *for every prior on the `2^n` membership vectors, the add/remove ceiling for naming the whole vector is at least the ceiling for independent fair bits.*
Proof: with probability `δ` release the true vector; otherwise use randomized response on each bit. This release is `(ε,δ)`-private, and its success probability is `δ + (1−δ)(e^ε/(1+e^ε))^n` for **each** vector, so also for each prior.
Linear programs for `(n,h) = (2,1),(3,1),(4,2)` with `E ∈ {1.5,2,4}` and `δ ∈ {0,0.02}` agree. Example `(4,2)`, `E = 2`, `δ = 0`: bits 0.1975, true fixed-count value 0.4762, converted bound 0.4848.

**(iv) General form.** If the group is transitive on the secrets and keeps the guarantees and the event, then the uniform prior has the smallest ceiling among all priors. Proof: take the invariant optimal channel of candidate A; its success probability is the same for each secret. This is the classical argument for a least favourable prior. It is the one new use that I found for candidate A. Twenty random priors on 3 bits, with 0 or 1 error allowed, agree.

**(v) Growth.** The growth is not the logarithm of a central binomial coefficient. That coefficient is `1/ceiling` at `ε = 0`. The largest certifiable exchange parameter is `log(h(n−h)) − log λ + O(1/h + 1/(n−h))`, the logarithm of the number of exchange neighbours. For `n = 2h` this is `2 log h − 1.69`. For `h` pairs it is about `log h − 1.10`. In candidates: about `4.65 e^{ε/2}` for the fixed count against about `6 e^ε` for pairs.
An elementary version without Bessel functions, with `A = (1−δ)/(α−δ)` and `δ < α < 1`, is
`log(h(n−h)/(A−1)) ≤ ε_* ≤ log(h(n−h)/log A)` before the cut at zero.
It follows from `1 + h(n−h)z ≤ S ≤ exp(h(n−h)z)`. For `n = 100` it gives `4.880 ≤ 6.103 ≤ 6.727`.

Verdict: correct. (i), (ii) and (v) FOLLOW EASILY. Statements (i) to (iv) were NOT FOUND in this search in this form, but each has a proof of a few lines. The importance is practical, not mathematical.

## Use for the audit of a model trained on patient data

These counts assume that **every** guess is correct. They are lower limits for the number of candidates, not a power calculation.

* Claim for exchange of patients (fixed cohort size): use a uniform half split. To be able to reject `ε = 3` at 5%, use at least 23 candidate patients. A pair design needs 124.
* Claim for adding or removing one patient: use independent fair inclusion, at least 62 candidates. Do not use a fixed split with the factor 2 conversion (96).
* Do not plan with the hospital guarantee to save candidates. For perfect guesses it helps only where success is almost excluded.
* Count patients, not records.
* Real attacks make errors. For a plan, use the thresholds `v < r` of `OneRun` and `FixedCountAudit` with an assumed attack accuracy. The earlier fixed-count report found pairs better than the fixed count for weak signals.

## Prior art search

Opened as HTML: 2007.05975v3, 0908.3329v1, 2605.02319v2, 2606.08681 (first part), 1109.6761v1, 2305.08846v1 (with Appendix A), 2011.03396.
2011.03396 shows that for its ratio measure the uniform prior is **not** the minimizer in general. So (iv) must be stated for the success probability, not for a ratio to the prior.

Recent work: the arXiv search pages for one-run auditing and for auditing of differential privacy, newest first, gave for November and December 2026 among others 2612.41523, 2612.15603, 2612.14300, 2612.02551 (titles only). None has a title about fixed counts, designs or symmetrisation. The cs.CR listing pages for November and December were cut by the page tool after about 135 entries each. **So the last eight weeks are only partly covered.** Four general web searches gave no source for the comparison of designs.

## Lean ranking

### Target 1 (recommended): comparison of audit designs

New file, for example `DPLean/Auditing/AuditDesignComparison.lean`, importing `FixedCountAudit`. About 120 to 200 lines.

**T1a.** For `0 < h`, `2h ≤ n`, real `ε`, `0 ≤ δ ≤ 1`:
`splitBound n h h h ε δ ≤ auditBound h h 2 h ε δ`.

**T1b.** For `0 < h < n`, real `ε`, `0 ≤ δ`, `(1+exp ε)δ ≤ 1`:
`auditBound n n 2 n ε δ ≤ splitBound n h h h (2ε) ((1+exp ε)δ)`.

**T1c.** For `0 < h < n`, `0 ≤ δ < α < 1`, `A = (1−δ)/(α−δ)`:
`exp ε ≤ h(n−h)/(A−1) → splitBound n h h h ε δ ≤ α`, and `h(n−h)/log A ≤ exp ε → α ≤ splitBound n h h h ε δ`.

**T1d (optional, the strongest statement).** For `ε, δ ≥ 0`, `δ ≤ 1`, there is a release `M` with `SecretDP ε δ M` and, for **each** `u : ι → Bool`, success probability `auditBound n n 2 n ε δ` for naming `u`. Hence every prior has at least this ceiling.

Proof plan:
1. Rewrite with `fixedCount_perfect` and `auditBound_all`. Show `guessProb ε 2 ^ m = 1/(1+exp(−ε))^m`.
2. T1a: expand `(1+z)^h` with `add_pow`; compare terms with `Nat.choose_pos`.
3. T1b: `exp(−2ε)^t = exp(−ε)^t · exp(−ε)^t`; bound each `b_t` by `∑ b` with `Finset.single_le_sum`; use `add_pow` twice on `range (n+1)`; terms with `t > n−h` vanish by `Nat.choose_eq_zero_of_lt`.
4. Monotonicity: `δ + (1−δ)q` increases in `δ` for `q ≤ 1` and in `q` for `δ ≤ 1`.
5. T1c: the lower bound for `S` keeps `t = 0, 1`. The upper bound uses `C(h,t) ≤ h^t` and `C(m,t) ≤ m^t/t!` (`Nat.choose_le_pow_div`) and the partial sums of `Real.exp` (`Real.sum_le_exp_of_nonneg`; the name exists in the local Mathlib).
6. T1d: weights `w u g = δ 1[g = u] + (1−δ) ∏_i (p or 1−p)`. Privacy is a termwise comparison of one factor. Reuse the Dirac construction of `oneRun_audit_attained`. About 80 to 120 lines more.

**Minimum deliverable:** T1a and T1b, about 60 to 100 lines. They turn a numerical remark in the docstring of `FixedCountAudit` into a theorem for all `n`, `h`, `ε`, `δ`.

### Target 2 (only with a user): averaging lemma

Statement: `G` a finite group acting on finite `X`, `Y`; `F : Set (X → Y → ℝ)` nonempty, compact, convex, closed under `K ↦ fun x y => K (g⁻¹•x) (g⁻¹•y)`; `c (g•x) (g•y) = c x y`. Then there is `K ∈ F` with `K (g•x) (g•y) = K x y` that maximizes `∑ c x y * K x y` over `F`.
Corollary: if `G` is transitive on `X` and `W` is invariant, the uniform prior minimizes the maximal success over all priors (statement iv).

This form has no quotient, no orbit variables, no labels and no measures. The user proves "F is closed under transport" with its own guarantees. Proof: `IsCompact.exists_isMaxOn`, `Convex.sum_mem` with weights `1/|G|`, `Fintype.sum_equiv` for the two reindexings. About 100 to 160 lines, plus about 40 for the corollary.
Write it only when the next file (several hospitals, nested units) needs a program without a closed form. Minimum deliverable: the lemma without the corollary.

### Set aside

* The full orbit-variable theorem of Section A: too expensive for the saving.
* C1, (5) and (6): a remark. One docstring sentence is enough: "with a true hospital parameter 25, forty perfect guesses have probability at most 6.2%".
* (7) and the Bessel asymptotics: T1c gives the growth with elementary tools.

## Not checked

* The remark of the note that the same formulation covers Sections 3.7 to 3.11 of the README.
* The general overlap-threshold error bound: I recomputed two examples and did not re-derive the proof.
* Section B of the note.
* The remaining part of the cs.CR listings, the other listings, OpenReview, ePrint, Zenodo and GitHub.
* Lean line counts are estimates; only two Mathlib names were looked up. Nothing was compiled.
