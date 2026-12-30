# Referee check of round 13: two trade-offs and nonmonotone error laws (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that chose the targets and coordinates this work. The candidates under review came from a search by a different model (gpt-6.3-astra); the Lean proofs were written later by that model. The work belongs to round 15; the title and the file name keep the numbering of round 13. The scouting notes and brief files that the review names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. A short list of the claims is `reviews/claims_scan15.md`; the claim names of the review differ from the theorem names of the final text (section 3.17 of `README.md`). Claims that are not in the final text were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan13_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. Where the review reads the code of a public program, that is the reviewer's reading of the source pages (the program was not run); this repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

Own folder: `scratch/night13/opus_s13_jointgdp/`. No Lean was run.

**Order of work.** I wrote the reduction of claim 1 (symmetrisation, pairs, weights) by hand before I opened the note. For claim 2 I read the statement and the proof in the same pass, because they stand together in the note. So claim 2 is a line-by-line check, not an independent derivation. All programs are my own. I ran the scout's `nonmonotone.py` only at the end. I did not run `gauss.py` or `curves.py`. The Theorem 9 page was opened after the note.

## 0. Summary

| Claim | Verdict | Prior art | Depth |
|---|---|---|---|
| 1 finite rule | CORRECT | NOT FOUND in this form. The method (orbit average, finite list) is standard: FOLLOWS EASILY | easy to medium |
| 2 root rule for `r = n` | CORRECT for GDP. No failing certificate found, no proof that the checks are automatic. For two `(ε,δ)` guarantees the checks DO fail | NOT FOUND | medium |
| 3 numbers | CORRECT, all rebuilt | - | - |
| 4 obstruction | Both sides CORRECT. **The explanation is wrong: two guarantees are not needed.** One hospital guarantee with slack and `r < n` already breaks the monotone reduction | NOT FOUND | easy once seen, useful |
| 5 abstention | CORRECT | FOLLOWS EASILY from the library | easy |

**The main new point.** The cause is not the pair of guarantees. The cause is a relation that changes more than one bit, together with a guess of only a part of the bits. A small exact example: `n = 4, r = 2`, one hospital guarantee `(ln 3/2, 1/20)`. Monotone laws give at most `11/30`. The law `(37/100, 81/400, 9/40)` gives `37/100`.

## 1. The printed source

arXiv 2410.22235v1, HTML, read through a page tool that reports the content. I did not see the raw page.

- Theorem 9: `M : [k]^m → Θ` is `f`-DP, the input is uniform, at most `c'` guesses, `p_i` is the probability of `i` correct guesses. For each `T ⊆ [c']`: `Σ_T (i/m) p_i ≤ f̄( (1/(k−1)) Σ_T ((c'−i+1)/m) p_{i−1} )`, with `f̄ = 1 − f`.
- Proof in my words: fix one coordinate, bound the branch where it is guessed correctly, average over permutations with concavity, count patterns twice, cancel the common terms.
- **Neither the theorem nor its proof uses a monotone law.** The tool also reports none in Algorithm 3 or Theorem 10. The task text says that Theorem 9 uses the restriction. That is not correct. The monotone step is in the library's sufficiency proof (L16: `exists_monotone_feasible`, `exists_mechanism_of_monotone`). The note says this correctly.
- No group privacy and no second guarantee were reported.
- L16 is not affected. Its relation changes one secret, and there the pooling step is valid.

## 2. Claim 1. Correct

**Hypotheses.** `1 ≤ r ≤ n`; independent fair bits; each lower curve `L` is convex, continuous, nondecreasing, with `L(P) ≤ P` and `L(0) = 0`; the patient relation flips one bit; the hospital relation allows every change of the bits; exactly `r` guesses (at most `r` by padding).

**Derivation.**
1. *Average.* Let `φ` be a test on the averaged channel. Its levels are averages of `(P_w, Q_w)` over bit translations and patient permutations `w`. Each pair has `Q_w ≥ L(P_w)`. Jensen gives `avg Q_w ≥ L(avg P_w)`. Translations and permutations keep both relations and the success event. So the average is valid.
2. *Orbits.* After the average, the probability of (guessed set, error pattern) depends only on the number of errors. The guessed set is uniform.
3. *List.* `d` changed bits meet the guessed set in `j` places with probability `C(d,j)C(n−d,r−j)/C(n,r)`. With `i` errors inside and `u` outside, the pair is `(q_{i+u}, q_{j−i+u})`, with multiplicity `C(j,i)C(r−j,u)`. This is the note's list.
4. *Events.* An event takes a fraction of each list entry. The set `{Q ≥ L(P)}` is convex, so subset sums are enough.
5. *Attainment.* Compact simplex, closed constraints, uniform guessing is feasible.

**Independent test: convex program over ALL channels, no symmetry.**

| `(n,r)`, parameters | all channels | reduced |
|---|---|---|
| (2,2), μ .5, ν .7 | 0.3847931 | 0.3847931 |
| (3,3), .5, .8 | 0.2563092 | 0.2563090 |
| (3,3), .8, 1.0 | 0.3415247 | 0.3415246 |
| (3,1), .6, .7 | 0.6368309 (not converged) | 0.6368307 |
| (3,2), .5, .7 | 0.4126884 (not converged) | 0.4126819 |
| (3,2), pairs `(ln 2,.02)`, `(ln 3,.05)` | 0.4485714 | 0.4485714 |
| (3,3), pairs `(ln 2,.02)`, `(ln 3,.1)` | 0.3009302 | 0.3009302 |
| (4,2), pairs `(ln 2,0)`, `(ln 3/2,.05)` | 0.3703704 | 0.3703704 |

The Gaussian program uses outer cuts, so its values are upper bounds. Two rows stopped at 60 rounds with residual violation `2e-3` and `1e-2`. They only show agreement from above.

## 3. Claim 2. Correct for GDP

**Checked line by line.**
- `F` is the envelope of the supporting lines of slope at most one. `F(a) = a + 1 − 2Φ(μ/2)` beyond the cut.
- Each `p_i` is nondecreasing in `x`, so the mass is strictly increasing. One root.
- `w_l/w_{l−1} = (n−l)/l` decreases, so summation by parts gives `B_j(v) ≥ B_j(p)`.
- `C(n,l) = (n/l) w_{l−1}` gives the mass bound. Equality forces `v = q`.
- The patient constraint holds for `q`: likelihood ratios stay ordered after the floor, and ratio-one entries add nothing for `λ ≥ 1`.
- The complement of all bits is the worst shift: it pairs the largest masses with the smallest.

**Two simplifications (mine).**
- The check for `h` is equivalent to the check for `n−1−h`, by the symmetry `L(a) ≤ b ⇔ L(1−b) ≤ 1−a`. So `h ≤ (n−1)/2` is enough.
- `h = 0` holds by definition of the floor. So nothing remains for `n ≤ 2`, and `⌊(n−1)/2⌋` checks remain in general.

**Are the checks automatic?** Open for GDP.
- 46,059 random settings, `3 ≤ n ≤ 40`, `μ` from .003 to 9: no failure. The smallest relative slack there, 0.0025 at `n = 40, μ = 8.9, ν = 24.7`, is a float error. With 80 digits the slack at that point is 12.3.
- 178 random settings with 80 digits, `n ≤ 30`: no failure, smallest slack `0.044·ν`. In almost all runs the tightest check was `h = 1`.
- **Trap.** A plain float scan at `n = 100` showed "failures" of `−0.25·ν`. They are false. With 60 digits the slack is positive at each of the points that I recomputed. Do not trust float scans with `x` near `1e-30`.

**For other curves the checks fail.** With patient `(ε,0)` and hospital `(η,b)`, `b > 0`, `r = n`, the root is only an upper bound. Smallest failure in my grid: `n = 4, E = 3, H = 4, b = 3/10`. The root is `1161/3670 = 0.31635`. The linear program gives `3/10`. No failure in the grid at `n = 2, 3`. So the bound `joint_approx_upper` is not attained in general. Its docstring says that attainment "is not proved". It can now say more. This example is numerical (linear program), not proved by hand.

So a proof for GDP must use a property of the Gaussian curve.

## 4. Claim 3. All numbers rebuilt (40 digits)

| | joint | patient alone | hospital alone |
|---|---|---|---|
| `n=r=7`, .45, .8 | 0.046938841755 | 0.054228053 | 0.051153520 |
| `n=r=10`, .8, 1.48 | 0.048187290546 | 0.072475643 | 0.051281684 |

Vector for 7: `.04693884, .01678128, .00840977, .00665643, …` as in the note. Masses at `x = .05`: patient .8481, hospital .9702, joint 1.0878. The scout's script also verified its bracket when I ran it.

## 5. Claim 4. Numbers correct, explanation incomplete

**Both sides, with exact rational arithmetic and my own enclosure of `Φ`.**
- Monotone side: `q_1 ≥ .0163885`, `q_1 + 6q_2 ≥ .0599273`, floor `≥ .0069496`, mass `≥ 1.0051241 > 1`. The factor is right: `7q_1 + 21q_2 = 3.5 q_1 + 3.5 (q_1 + 6q_2)`.
- Witness: `q_0 = .0500801054`. The patient gap is .44965. The hospital gaps are at most .8141. All prefixes for `d = 1..12` are certified.
- Optimum without the restriction: .0501648. With it: .0498073.

**What it says.** An auditor who computes the ceiling only over monotone laws gets .0498 and would reject at 5%. A channel with both guarantees reaches .05008. So that calculation is not a valid test.

**What it does not say.** No printed theorem fails. L16 stays correct. For `r = n` the root rule covers all laws, and its optimum is monotone when the checks hold.

**The missing point: one guarantee is enough.** Drop the patient guarantee and keep the hospital one.

| hospital only, `r < n` | all laws | monotone laws |
|---|---|---|
| `n=4, r=2, ν=.5` | .383101 | .376691 |
| `n=6, r=3, ν=.8` | .315653 | .311673 |
| `n=12, r=7, ν=.815` | .052762 | .052685 |
| `n=12, r=7, ν=.788` | **.0500234** | **.0499527** |

(These are numerical.) The last row crosses 5% with a single trade-off function. So "valid with one trade-off function, not valid with two" is misleading. The correct sentence: "valid when neighbours differ in one secret; not valid when neighbours differ in several secrets and only some are guessed". The hospital guarantee must have slack (GDP, or `b > 0`). With pure hospital privacy the library's attaining law is monotone.

**Why.** A change of `d < n` bits meets the random guessed set in a random number of places. These shifts, not only the full reversal, then limit `q_0`. Extra mass on patterns with many errors relaxes the full reversal.

### Exact rational versions, much cheaper than the Gaussian one

**Example A (smallest found).** `n = 4, r = 2`, hospital `(ln 3/2, 1/20)`. The pure patient guarantee `ln 2` also holds.
- Witness `q = (37/100, 81/400, 9/40)`. Sum: `.37 + .405 + .225 = 1`.
- Hospital excess for `d = 1..4`: `53/1600, 119/2400, 79/1600, 13/400`. All are below `1/20`. I checked this by enumeration of all outputs.
- Patient: `q_0/q_1 = 148/81 < 2`, `q_2/q_1 = 10/9`. So the excess at `E = 2` is zero.
- Monotone bound in one line: `d = 4` gives `q_0 ≤ (3/2)q_2 + 1/20`. With `q_1 ≥ q_2`: `1 ≥ q_0 + 3q_2 ≥ q_0 + 2(q_0 − 1/20)`, so `q_0 ≤ 11/30 < 37/100`.
- The optimum over all laws is `10/27` (linear program), reached by `(10/27, 82/405, 91/405)`.
- `11/30` is also `jointCeil 2 (ln 2) (ln 3/2) 0 (1/20)`. So **the formula in `joint_approx_upper` is false as an upper bound for `r < n`.** Its hypothesis `r = n` is necessary.

**Example B (both guarantees active).** `n = 5, r = 3`, patient `(ln 3, 0)`, hospital `(ln 5, 1/10)`.
- Witness `(11/28, 11/84, 19/420, 11/140)`. Hospital excess `0, 1/20, 1/10, 1/10, 0`, exact.
- Monotone bound: `q_1 ≥ q_0/3`, `q_1, q_2 ≥ q_3 ≥ (q_0 − 1/10)/5`, so `2q_0 + 4(q_0 − 1/10)/5 ≤ 1`, so `q_0 ≤ 27/70 < 11/28`.
- Patient alone `27/64`. Hospital alone .4778 (linear program).

**Example C (crosses 5%, both active).** `n = 10, r = 6`, patient `(ln 7/4, 0)`, hospital `(ln 3, 1/100)`.
- Witness, over `80000`: `(4004, 2288, 1308, 841, 1276, 892, 1336)`. Success `.05005`. Largest hospital excess `.0099726 ≤ 1/100`. Neighbouring entries have ratio at most `7/4`. All exact.
- Monotone laws: at most `931/19050 = .048871`, the root with `b = 1/100`, `D = 0`.
- Patient alone .06641, hospital alone .05510.
- At `n = 12` the optimum is .050355.

## 6. Claim 5. Correct

**Hypotheses.** `ε, η, δ ≥ 0`, pure hospital privacy, `S` fixed in advance, `π` is the law of the count averaged over the uniform input.

- *Upper bound.* Average as in Section 2. The count is unchanged by the group, so its law becomes independent of the input. The patient excess is a sum over disjoint counts, so `Σ π_j d_j ≤ δ`. Pure hospital ratios hold inside each count. Apply the library root for each count with `D = n d_j/j`.
- *Attainment.* Draw the count, then use the library's channel. Excess adds. Counts outside `S` guess at random.
- *Test.* Linear program over all channels with abstention, 24 random cases, `n = 2, 3`: largest difference `3e-16`.
- *Example.* Always reporting: `1603/32840 = .0488124`. Reporting 1%: `15/262 = .0572519`. With rare reporting the value tends to the hospital cap `10/137 = .0729927`. Half of the time gives only `.0489038`; 10% gives `.0496346`.

**Limits.** The conditional value uses the known reporting probability. The unconditional chance to pass is only `.01 × .0573`. The lesson "conditioning on a rare report costs `δ/π`" is standard.

## 7. Prior art

Read (HTML, through the page tool): 2410.22235v1; 2612.15603v1 (one pair of laws, adjacency in one record; its last part was not read); 2509.08704v1 (one unit, fixed `r`; last part not read); 2007.05975 (pure Blowfish on general graphs, one `ε`, no `δ`). From the search report only: 1109.6761 (pure, graph distance), 2605.14591, 2602.06518, 2606.12733.

- Claims 1, 2, 4: NOT FOUND. Closest: 1109.6761 and 2007.05975 for graph symmetry with pure privacy, 2410.22235 for one curve.
- Claim 5: FOLLOWS EASILY.
- **Limits of this search.** For the last eight weeks I looked only at a part of one recent cs.CR listing and at keyword searches. Titles there that I did not open: 2612.41523 (shared noise in privacy audits of language models), 2612.45690 (machine-checked lower bounds for private aggregation). They should be opened before any "new" claim. stat.ML, cs.LG, Zenodo, GitHub and pith.science were not searched.

## 8. Depth and use in practice

Depth: a small exact answer with a useful warning. Not a deep theorem. "Importance high" in the note is too strong. I say medium for the obstruction and low to medium for the rest.

**When are there two Gaussian guarantees?**
- A hospital guarantee `ν` gives the patient guarantee `ν` at once. The reverse needs group privacy, `ν = nμ`.
- *Realistic case:* one release with noise `σ`, each patient clipped to `c`, the whole hospital update clipped to `C < nc`. Then `μ = c/σ` and `ν = C/σ`. The example 7 has `C/c = 1.78`.
- *Second case:* noise at patient level inside the hospital and more noise at the server.
- In both cases the two numbers usually come from the same accountant and the same code. A rejection then concerns the pair. It bounds `μ` only if `ν` is trusted for a separate reason.
- The gain is large only near the point where the hospital test alone rejects. Here that is `ν` near .8 to 1.5, which is strong hospital privacy. Federated training with few hospitals often has a much larger `ν`, and then the joint test adds almost nothing. (This last sentence is judgement, not a measurement.)

The practical message is the warning: if the audited unit is a group and the auditor may abstain, do not optimise over monotone laws only.

## 9. Lean ranking

### Target 1. The rational obstruction. Recommended

**Definitions.** As in `JointPatientHospitalAudit.lean`, plus
`HospitalApproxDP η b M := ∀ u v S, MeasurableSet S → (M u).real S ≤ exp η * (M v).real S + b`.
Pattern channel for `q`: `w u g = if guessCount g = r then q #(errors u g) / C(n,r) else 0`.

**Statements.**
- (T1) For `ι = Fin 4` there is a release `M` with probability laws, `SecretDP (log 2) 0 M`, `HospitalApproxDP (log (3/2)) (1/20) M`, exactly 2 guesses almost surely, and `auditPower M id 2 = 37/100`.
- (T2) For every `q` with `0 ≤ q`, `q_0 + 2q_1 + q_2 = 1`, `q_2 ≤ q_1`, whose pattern channel satisfies `HospitalApproxDP (log (3/2)) (1/20)`: `q_0 ≤ 11/30`.
- (T3) `jointCeil 2 (log 2) (log (3/2)) 0 (1/20) = 11/30`. So the bound of `joint_approx_upper` does not extend to `r < n`.

**Plan.**
1. Integer weights: `q·400 = (148, 81, 90)`, divide by `6·400`.
2. Hospital: for each `u, v`, `Σ_g max(0, 2w_u(g) − 3w_v(g)) ≤ 2·120` in units of `1/2400`. Translate to `u = 0`, then 16 vectors `v` and 24 outputs. `decide +kernel` on integers, or the orbit sums of Section 5.
3. An event sum is at most the sum of positive parts.
4. Patient: pointwise ratio at most 2.
5. T2: test the hospital inequality on the event "both guesses correct" at `u`, with all four bits flipped. Then `linarith`.
6. T3: `jointCeil_spec`, uniqueness, `norm_num`, as in `joint_seven`.

**Lemmas that help.** `joint_dirac`, `joint_average`, `sum_joint_guesses`, `joint_fiber`, `updated_errors` (all private: import them by `open private`), `jointCeil_spec`, `jointCeil_unique`.
**Size (estimate):** 200 to 350 lines. **Minimum deliverable:** T1 and T3. T2 is short and gives the title "monotone laws are not enough".

*Optional.* Example B (both active), or Example C (5%). For C use the orbit sums, not enumeration. About 150 more lines.

### Target 2. Abstention formula

**Statement.** Under the hypotheses of `joint_audit_upper`, with a fixed set `S` of positive counts and `π_j` the average probability of exactly `j` guesses: there are `d_j ∈ [0,1]` with `Σ_{j∈S} π_j d_j ≤ δ` and
`P[count in S and all guesses correct] ≤ Σ_{j∈S} π_j · jointCeil j ε η (n d_j/j) 0`. Each such choice is attained.

**Plan.** (1) Define `d_j` as the averaged patient excess on outputs with count `j`, divided by `π_j`; the case `π_j = 0` is separate. (2) Excess adds over counts. (3) Repeat the mass bound per count. The public theorem `joint_audit_upper` does not apply directly to a conditional law, because the count can depend on the input before the average. The averaged version of the private lemmas is needed. (4) For attainment, mix the channels of `joint_weights`.
**Size (estimate):** 350 to 550 lines. **Minimum deliverable:** the upper bound with one count `r` and reporting probability `π`: conditional success at most `jointCeil r ε η (nδ/(rπ)) 0`, and the number `15/262`.

### Target 3. The finite rule for two curves (upper bound and attainment)

State it for finite output and curves given as families `(ε, d ε)` (`CurveDP`), not with `Φ`. For each `d` and each `ε` in the family: `Σ_list w·max(0, q_{i+u} − e^ε q_{j−i+u}) ≤ d(ε)`. `auditLaw_mem_auditRegion` covers only `d = 1`; the general shift needs a new orbit count.
**Size (estimate):** 500 to 800 lines. Lower value than Target 1.

### Target 4. The root rule for GDP. Not recommended now

It needs the tangent continuation, monotone increments and `n`-dependent checks that nobody has proved to be automatic. The honest theorem is "upper bound by the root", 400 to 700 lines. `indist_gdp_iff_test` gives the test form.

**Certificates.** Exact rational checks (Examples A, B, C) are realistic. Numeric bounds on `Φ` are expensive: the Gaussian obstruction needs many two-sided enclosures over 12 distances with margins near `1e-3` in the probit. I do not recommend it.

## 10. Not checked

- No proof that the GDP certificate is automatic; no counterexample.
- The optima of the linear programs (`10/27`, `3/10`, .0501648 and the "hospital only" table) are numerical. The witnesses A, B, C and the monotone bounds of A and B are exact.
- The monotone bound of Example C uses the root formula; I matched it with the linear program and did not write the proof out.
- `gauss.py` and `curves.py` were read in part and not run.
- Prior art limits: see Section 7.
