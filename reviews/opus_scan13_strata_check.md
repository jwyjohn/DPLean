# Referee check of round 13: strata (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that chose the targets and coordinates this work. The candidates under review came from a search by a different model (gpt-6.3-astra); the Lean proofs were written later by that model. The work belongs to round 15; the title and the file name keep the numbering of round 13. The scouting notes and brief files that the review names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. A short list of the claims is `reviews/claims_scan15.md`; the claim names of the review differ from the theorem names of the final text (section 3.17 of `README.md`). Claims that are not in the final text were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan13_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. Where the review reads the code of a public program, that is the reviewer's reading of the source pages (the program was not run); this repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

Object: `scan13_own_open4.md`, Part A, Section 3. Programs (mine): `scratch/night13/opus_s13_strata/`: `lp_channels.py`, `more.py`, `half.py`, `partial.py`, `upper.py`, `pairs.py`.
The source pages were opened before the note. I read them through a page tool that answers questions about the HTML text, not line by line. The scout's `strata.py` was read and run only after my own programs.
All linear programs are in floating point (HiGHS).

## 1. Verdicts

| Claim | Correct? | Prior art (words of the rules) | Depth |
| --- | --- | --- | --- |
| (a1) product formula with capped distances, `δ = 0`, every guess must be correct | Correct, proof correct | PARTLY KNOWN | easy; a direct corollary of the graph argument |
| (a2) "finite rule" for `δ > 0` | Reduction correct; it is only a linear program, no value | FOLLOWS EASILY | routine symmetrization |
| (b) 4.837 %, 5.243 %, 5.054 % | Reproduced | - | - |
| (b') planning table (4 rows) | Reproduced | NOT FOUND | arithmetic |
| (c) choice of hospitals can change the 5 % decision | True, but the note gives no example; examples below | NOT FOUND | arithmetic |
| (d) 20 against 8; 6/101 against 2.634 % | Arithmetic correct; reading (ii), with limits, Section 4 | NOT FOUND for this named sentence; the general effect is in our own library and review | easy |

## 2. Claim (a)

**My derivation, `δ = 0`.** Fix one output column (one signed guess layout) and average over permutations that fix it. Let the successful inputs have mass `u`. An input at site distances `d_j` from success has mass at least `u / ∏ min(E^{d_j}, H)`. With `i` positives absent and `l` negatives present, `d = max(i,l)`. The lower side is possible: if `i > l`, one needs `i-l` unguessed included patients, and there are `h-a+i-l`; if `l > i`, one needs `l-i` unguessed excluded patients, and there are `n-b-h+l-i`. Count inputs, then take the ratio. For attainment use exactly these masses. The normalizer is constant because the group is transitive on inputs. This is also the note's proof. I found no gap.

**All-channel programs, no symmetry.** Four pairs `(E,H)`: (7/5, 29/20), (2,3), (2,∞), (3,2). Sites `(n,h)`: (2,1)², (3,1)², (3,1)+(2,1), (4,2)+(2,1), (4,1)+(3,2), (4,2)², (4,2). Several layouts, and pooled families where the auditor chooses the layout from the output. All 36 values agree with the formula to 10 digits. For (4,2)² with all eight guesses at E = 7/5, H = 29/20 the program gives 0.0483714018 = 41209/851929.

**What is a corollary of `FixedCountAudit.lean`?**
- One hospital, guesses of presence only: it is that file at `δ = 0`. Guesses of absence and the hospital cap are outside that file.
- Several hospitals, patient level, everything recovered, `δ = 0`: a plain product of the single values.
- **Several hospitals, everything recovered, `δ > 0` (not in the note; my result).** The value is not the product of the single values. It is

  `δ + (1-δ) / ∏_j Z_j`, `Z_j = Σ_t C(h_j,t) C(n_j-h_j,t) e^{-εt}`.

  Eight programs agree to 8 digits. Example (4,2)+(2,1), E = 2, δ = 0.05: 0.24487; the product of single values is 0.23391.
  *Upper bound.* Let `x_k` be the probability that hospitals `1..k` are all correct; `x_0 = 1`. Fix the sets of the other hospitals. Restrict to outputs correct in `1..k-1`. This is an exchange-private family of sub-probabilities in hospital `k`, with average mass `x_{k-1}`. The Stein argument is linear in the mass, so `x_k ≤ x_{k-1}/Z_k + δ(1-1/Z_k)`, that is `x_k - δ ≤ (x_{k-1}-δ)/Z_k`. Multiply over `k`.
  *Attained* by `δ·(point mass at the truth) + (1-δ)·(product tilted law)`.
- **A threshold on the total number correct, presence guesses, `δ = 0`, patient level (not in the note).** For fixed site counts `r_j` the value is the tail of the convolution of the tilted overlap laws; for a family of allocations take the largest tail. A new, short argument is needed: after symmetrization the column divided by `E^{ΣJ_j}` decreases in each `J_j`, the success event increases, and the Harris inequality for product laws finishes. 14 programs agree to 8 digits. For `δ > 0` with a threshold in several hospitals I have no closed form.
- **Joint patient `(ε,δ)` and pure hospital, `δ > 0`, several hospitals.** The natural extension of `jointCeil` fails. Example (4,2)+(2,1), E = 2, H = 3, δ = 0.05: program 0.23500, natural root 0.23667. In one other case (two sites (2,1)) the root is below the program. Open.

## 3. Claims (b), (c)

`2401/45796 = 5.2428 %`, `841/16641 = 5.0538 %`, joint `4.8371 %`. The joint gain is at most 0.41 points; E and H were chosen near the 5 % line.

Planning table at E = 2, exact fractions, my program: one slice 8 candidates, 7 guesses, 16/321 (before: 1/12); two sites 12, 9, 16/441 (16/273); three sites 12, 10, 8/169 (32/507); independent 256/6561 (128/2187). All agree.

Examples for (c), E = 2, presence guesses only, patient level: sites (10,5) and (10,2), three names. Allocation (1,2) gives 4.17 % (reject), (2,1) gives 13.3 %, (3,0) gives 20.5 % (accept). Sites (8,4) and (4,2), four names: (4,0) gives 4.98 %, (3,1) gives 11.9 %.
If the auditor may choose the allocation after the release, the largest value is the valid one. The allocation must be fixed first to use a smaller one.

## 4. Claim (d): arXiv 2506.15349v1, Section 2.1

**What the page says (my words).**
- Section 2.1, Algorithm 1 line 4: a random half of the `m` canaries is included. The text says that this partition is "exactly equivalent" to the set design of Mahloujifar et al. at `K = 2`. The sentence is one remark after a change of notation. There is no proof, and no later explanation.
- Algorithm 2: `m/K` sets; one uniform member of each set is included, independently.
- The page does not say how the pairs are formed, and does not define the adjacency (Definition 2.1 says "neighboring datasets").
- Estimates: `ε_or` is the Steinke et al. procedure, `ε_or-fdp` the Mahloujifar et al. procedure, `ε_max` their maximum for each run. No theorem number and no δ are given.
- Experiments: Tables 1 and 2, `m` from 5,000 to 40,000. Reported averages are between 0.055 and 0.503. The number of guesses runs from 10 to the maximum in steps of 10, and the best is reported. The printed procedure is the random half. The page does not state fixed pairs, and does not say how the pair guesses are made. I did not see code.

**Where the bounds are proved.** 2305.08846v1, Theorem 5.2 and Corollary 5.4: uniform independent bits. Section 2 mentions a fixed-size alternative and sends the reader to Appendix A: one example of each pair, independent choices across pairs, replacement privacy, one bit for each pair. 2410.22235v1, Theorem 9: uniform on `[k]^m`. Neither covers a uniform half with `m` scored bits.

**Reading chosen: (ii), with limits.** Exact wording that I propose:

> In arXiv 2506.15349v1, Section 2.1, the statement that a random half split is equivalent to the set design at K = 2 fails as printed for m = 6 canaries, if the half is uniform over all halves and the pairs are fixed and public: 20 equally likely sets against 8. If the pairs are drawn uniformly at random and are not used by the auditor, the two laws of the included set are equal. The independent-bit bound (Corollary 5.4 of arXiv 2305.08846v1) is not proved for the random half with m scored canaries. For m = 6, six guesses, δ = 0 and e^ε = 6/5, a mechanism reaches 6/101 = 5.94 % against the binomial value 2.63 %. Both cited theorems stay valid under their hypotheses. This does not show that a reported number is too large.

The sentence alone is an informal remark (reading (i)). Reading (iii) is not supported: the half and the pair design are not equivalent for a statistic that scores all `m` canaries.

**The scout's example.** Checked: rows sum to one; each ratio is at most 6/5, also for add/remove and for any replacement; 6/101; (6/11)^6 = 0.026336. It is not the worst case. The largest value over all channels on all subsets is 8.372 % for add/remove, and 6.524 % if add/remove and replacement both hold at the same ε.

**Largest excess, all `m = 2h` canaries guessed, all correct, `δ = 0`, at the ε where the binomial value is 5 %.**

| pairs h | nominal ε | true maximum, add/remove at ε | add/remove and replacement at ε | ε where the add/remove ceiling is 5 % |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 0.435 | 15.5 % | 9.2 % | 0 |
| 5 | 1.052 | 17.2 % | 3.8 % (no excess) | 0.610 |
| 10 | 1.823 | 18.6 % | 0.6 % | 1.382 |
| 50 | 3.493 | 20.1 % | below 5 % (value from the one-layer bound; the program was not accurate) | about 3.05 (one-layer bound) |

The shift stays near 0.44 for each `m` in this extreme event; the one-layer bound gives the same shift at `m = 5000` and `10000`. The largest difference in probability on my ε grid is 0.363, 0.375, 0.394 for h = 3, 5, 10.

**Realistic sizes (add/remove).** The one-layer upper bound (`upper.py`) and programs over channels:

| m | guesses (+,-) | correct | nominal ε | true probability there | valid ε |
| ---: | --- | ---: | ---: | --- | --- |
| 300 | 3,3 | 6 | 0.435 | 6.91 % (full symmetric program) | 0.328 |
| 100 | 5,5 | 10 | 1.052 | 10.4 % (full symmetric program) | 0.818 |
| 5000 | 5,5 | 10 | 1.052 | at most 10.7 % | at least 0.813 |
| 5000 | 5,5 | 9 | 0.430 | at most 6.2 % | at least 0.369 |
| 5000 | 10,10 | 15 | 0.178 | at most 5.3 % | at least 0.167 |
| 5000 | 50,50 | 65 | 0.257 | at most 5.2 % | at least 0.253 |
| 5000 | all | 2900 | 0.275 | at most 5.17 % | at least 0.2748 |

So the excess does not vanish for large `m` when few guesses are made and nearly all are correct. It is at most about 0.004 in ε for 100 or more guesses at the moderate accuracies that I tested. With a replacement guarantee at the same ε I saw an excess only at `m = 6` (tested settings, no proof).

**Would a practitioner get an invalid audit?** For add/remove: formally yes; the size of the 5 % test can be 10 % for ten perfect guesses. The reported values of the paper (0.055 to 0.503) are in the range where the shift is small, except possibly where the best number of guesses was 10 or 20. The page does not say which number was best, so I cannot say if a reported number changes. Choosing the best number of guesses without a correction is a separate and probably larger effect; the machine review on pith.science already says it. That review does not mention the half split.

**The serious misuse is another one.** If the pairs are fixed and public, and both members of a pair are scored as two independent bits under an add/remove guarantee, then independent copies of `twoPatient_gap` are invalid at every size. The report tends to `log(2e^ε - 1)`, almost `2ε` for small ε. True ε = 0.25, 2,500 pairs: the median run reports 0.403. True ε = 1: 1.43. The page gives no evidence that this was done. The rule is: one pair, one guess.

**Is (d) more than `twoPatient_gap`?** In principle no: it is the same effect with six candidates. `opus_scan13_fixedaudit_check.md`, Section 4, already has cases at n = 40 and 100. New in (d): the named sentence, and a mechanism that is also private for replacement. arXiv 2507.15836v1, Section 4, says openly that it splits the canaries in half instead of using coins, and uses the Steinke bound. It has the same gap, and the library docstring already names it as a random half design.

**A repair that needs no new experiment.** The half is the independent design conditioned on an event of probability `C(m,m/2)/2^m`. So, for a mechanism private on all inclusion vectors,

`P_half(W ≥ v) ≤ (2^m / C(m,m/2)) · (one-run bound)`.

The factor is about `√(πm/2)`: 12.6, 39.6, 88.6 for m = 100, 1000, 5000. At m = 5000, all guessed, 3000 correct: 0.358 becomes 0.311. With 1000 guesses, 600 correct: 0.298 becomes 0.194. A second repair: after training, draw a random matching between included and excluded canaries, hide the sides, and guess one side for each pair. Given the matching the sides are independent fair bits, so the pair bound holds for replacement privacy.

## 5. Prior art

Read (relevant HTML parts, by the page tool): 2506.15349v1, 2305.08846v1, 2410.22235v1, 1109.6761v1, 2612.14300v1, 2501.13278v1, 2507.15836v1, pith.science page of 2506.15349.
- 1109.6761v1, Theorems 4.1, 6.1, 6.2: pure ε, uniform secret, distance-regular or VT+ graph, tight. Johnson graphs, partial guesses and δ are not treated. For full recovery, (a1) is this argument.
- 2612.14300v1: independent fair coins, Bonferroni over strata. No fixed quotas and no ceiling. The note is right.
- 2501.13278v1: fixed-size secret, no strata, no exact success probability.
- Searches: stratified, blocked or fixed-quota canaries; without replacement; Johnson products; Lean, GitHub and Zenodo. An arXiv listing search for "privacy auditing" gave 20 entries of November and December 2026 on the part that I could read; by title and abstract none has this design. The page was cut. I did not repeat the scan of the full monthly lists.
Status: (a1) PARTLY KNOWN; the `δ > 0` product and the convolution NOT FOUND, but both are short. Collision risk: medium.

## 6. Ranking for Lean

The candidate as written is a corollary plus a remark. **Set aside the note's product formula as a file of its own.** Two small statements are worth more.

**Target 1 (recommended): the correction for a random half.** Add to `FixedCountAudit.lean` or a short new file; 60 to 120 lines.
*Statement.* `ι` finite, `card ι = 2h`, `h ≥ 1`; `M : (ι → Bool) → Measure Ω` probability laws; `SecretDP ε δ M`; `G : Ω → ι → Option Bool` with measurable fibres, `guessCount (G ω) ≤ r` a.s. for each input; `1 ≤ v ≤ r ≤ 2h`. Then

`(Σ_{u : #{i | u i} = h} (M u).real {ω | v ≤ correctGuesses u (G ω)}) / centralBinom h ≤ (4^h / centralBinom h) · auditBound (2h) r 2 v ε δ`, and `4^h / centralBinom h ≤ 2h`.

*Proof.* (1) The balanced sum is at most the sum over all `u` (`sum_le_sum_of_subset_of_nonneg`). (2) The full sum is `4^h · auditPower`. (3) `oneRun_audit_upper` with `κ = Bool`. (4) Divide. (5) Mathlib: `Nat.four_pow_le_two_mul_self_mul_centralBinom`. The number of balanced vectors is `C(2h,h)` (bijection with `powersetCard`).
*Second part.* The six-canary channel: `Finset (Fin 6) → Measure (Finset (Fin 6))` on triples, weight 6/5 on the truth; ratio at most 6/5 for any two inputs; success 6/101; `(6/11)^6 < 1/20 < 6/101`. Avoid a large `decide`: the row sum is `6/5 + 19`.
*Minimum deliverable:* the first inequality and the six-canary numbers.
*Value:* a usable rule for a common design. It is a corollary; say so.

**Target 2 (optional): recovery in several hospitals.** 250 to 400 lines.
*Statement.* Finite `J`; for each `j` a finite `ι_j`, `0 < h_j < n_j`; laws `M S` for `S = (S_j)`, `#S_j = h_j`; `(ε,δ)` for one exchange in one hospital, `ε ≥ 0`, `0 ≤ δ ≤ 1`; `G` with measurable fibres. The average probability of `G = S` is at most `δ + (1-δ)/∏ Z_j`, and this is attained.
*Plan.* (1) A mass version of the single-site bound: for finite sub-probabilities with average mass `m`, `x ≤ m/Z + δ(1-1/Z)`. The Stein step `sum_exchange_tests` can be used again; `split_upper_aux` uses mass one and must be generalized (it is private). (2) Induction over hospitals with `x_k - δ ≤ (x_{k-1}-δ)/Z_k`. (3) Attainment by the mixture. Helpful: `fixedCount_perfect`, `atomicLaw`, `real_sum_dirac`.
*Minimum deliverable:* the upper bound for two hospitals.

**Target 3 (low): convolution tail for `δ = 0`.** Needs Harris for finite product laws; I found no use of it in the library. About 300 lines. Not recommended now.

**Target 4 (set aside):** signed guesses with hospital caps (the note's formula); 400 to 800 lines for a gain of 0.2 to 0.4 points in the example.

## 7. Not checked

- The experiment code of 2506.15349, its true adjacency, and which number of guesses was best.
- No PDF, OpenReview, ePrint, Project Euclid or Google Scholar. No citation lists.
- The attaining value for add/remove at `m = 5000` (only an upper bound there). All effects of `δ > 0` in Section 4.
- In `partial.py` I stopped the run before the last eight cases. A few cases of `upper.py` (nearly all of 100 guesses correct at m = 5000) and the replacement column for h ≥ 20 in `half.py` were numerically unreliable and are not used.
- The case of different `(ε_j, δ_j)` for each hospital with `δ > 0`. No Lean was run.
