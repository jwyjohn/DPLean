# Independent audit of a Lean file, round 13, part p5_majority (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The files in `scratch/` (including the reviewer's own check files), the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict | Problems |
|---|---|---|
| `DPLean/Sampling/ConcentrationGateMean.lean` | **PASS WITH TEXT FIXES** | No statement problem. Moderate: T1, T2, T3. Minor: T4 to T8. |

The Lean model agrees with the printed Algorithm 2 (T = 1, d = 1) line by line. The printed privacy inequality fails at the parameters of `gate450`, reading R1.
My exact values and my simulation agree with this.

## 1. Compile, axioms, non-vacuity
- The single-file check prints nothing. No `sorry`, `axiom`, `native_decide`, `admit`.
- `#print axioms` for 14 main theorems: only `propext`, `Classical.choice`, `Quot.sound`.
- My test file `scratch/night13/audit_p5_majority/Test.lean` compiles. It proves:
  - `gatePrivate` is equivalent to: for all `x x'` that agree outside one index and all measurable `S`, `M(x')(S) <= ofReal(e^eps) M(x)(S) + ofReal(delta)`. The pair is ordered, but the relation is symmetric, so both directions are included. This is Definition 2.1 of the source.
  - The predicate is not always false: it holds at `delta = 1` (n = 450, and n = 5 for all `tau > 0`, so the premise of `gate_necessary` can hold).
  - `not gatePrivate 450 8 16 (1/2) (1/1000000) (1/1000)`: `gate450` refutes the predicate at the stated radius.
  - `gate_R1` and `gate_R1_prime` at `eps = 1/2`, `delta = 10^-6`.
  - The group sizes 226 and 224.
- `n/2`, `2n/3`, `4n/5`, `n/6` are real divisions. The only natural-number division is `n/2 + 1`, the group size; this is the intended floor. No natural subtraction. The mean divides by zero only for the empty set; Lean gives 0, which is the printed value.

## 2. Fidelity (HTML of v1; my record was made before I read the earlier referee report)

| Item | Printed | Lean | Agree |
|---|---|---|---|
| Score | `(1/n) sum_{Z,Z'} 1(dist <= tau)`, self pairs included | `gateScore` | yes |
| Threshold draw | `Delta - Lap(2/eps0)` | `4n/5 - U` | yes |
| Query draw | `q + Lap(4/eps0)` | `score + V` | yes |
| Test | bottom if `q + nu < threshold`; a tie passes | pass if `threshold <= score + V` | yes |
| Call | `AboveThreshold(s, eps/2, 4n/5)`, so scales `4/eps`, `8/eps` | R1 | yes |
| Count | `f_j`, radius `2 tau`, `<=`, self included | `gateCount (2 tau)` | yes |
| Keep rate | 0 if `f < n/2`; 1 if `f >= 2n/3`; else `(f-n/2)/(n/6)` | `filterRate` | yes |
| Mean | divisor `abs(S)`; 0 if empty | `gateMean` | yes |
| Noise | added after the mean, also for the empty set | `gateOutput` | yes |
| Variance | `8 tau^2 T log(e^eps T/delta) log(e^{eps/2}/delta)/(n^2 eps^2) I_d` | `gateSigma_sq`, T = 1 | yes; d = 1 is an exact special case |
| Halt | output 0, no noise | 0 | yes |

Choices that the source does not fix, and their effect:

| Choice | Does the failure depend on it? |
|---|---|
| Independent coins (not stated in Algorithm 2; Lemma 3.4 uses `Ber(p)`, its proof uses independent coordinates) | The proof uses it (product measure). It is the natural reading. |
| Laplace scales R1 or R1' | **Yes.** R1 with `gamma = delta` fails. For R1' with `gamma = delta` this family gives no violation (last bad n is 356; the condition needs 443). R1' with `gamma = 1/2` fails. |
| `gamma` | Partly. The source gives no range. At `eps = 1/2`, `delta = 10^-6` the family breaks the inequality for each n from 3 to 701 and even n to 712. A `gamma` so small that n > 712 removes the example. |
| Halt prints "bottom" and not 0 | No. The event `output > 1/4` excludes both. |
| Empty mean without noise | No. Both noise tails at 1/4 are below 10^-400. |
| Tie in the test; `<` or `<=` at n/2 | No. A tie has probability 0; the rate is 0 at n/2 in both forms. |
| `tau` is a free public input | Needed: the noise must be small against the distance 1. Equivalent: fix `tau` and scale the user values, if they are not bounded. |
| Natural logarithm | No at this target. With base 2 the condition gives n >= 638, still below 712. |

`gamma = delta` is allowed and fair. A smaller `gamma` helps the theorem. The appendix of the source once sets `gamma = delta/(2 T e^{2 eps})`; with this value n = 470 and the gap is 9.45e-5, still 94 delta.

## 3. The theorems in plain words
- `gate450`: at n = 450, eps = 1/2, delta = gamma = 10^-6, tau = 1/1000, scales 8 and 16, the printed count condition holds, the data differ in exactly one user, and `P_x(E) > e^{1/2} P_x'(E) + delta` with E = (output > 1/4). All hypotheses of the printed theorem hold (0 < 1/2 < 10, 0 < 10^-6 < 1). No hypothesis remains.
- `gate_small_radius`, `gate_printed_noise`: for n >= 3 and `delta < A = (3/16) exp(-3n/(10 bq))` there is a radius at which DP fails.
- `gate_R1`: for each eps in (0,10) and each delta in (0,1/200] there is **one** n >= 3 that satisfies the printed condition with `gamma = delta`, and **one** tau > 0, at which DP fails. It does not say that DP fails for every admissible n (false for this family when n is large), nor for every tau.
- `gate_R1_prime`: the same form with scales `2/eps`, `4/eps`, `gamma = 1/2`, `delta <= 1/10000`.
- `gate_necessary`: if R1 is private for every tau > 0 (n >= 3), then `n >= (80/(3 eps)) log(3/(16 delta))`. For `delta >= 3/16` it says nothing.
- `gate_prop36`: under `n >= 40 log(4/delta)/eps` the number A is below delta. It is a statement about the lower bound A only. It is not a proof that Proposition 3.6 holds, and not even a bound on the true gap of this family.
- `gate_R1_prime_equal`: the same kind of statement for R1' and `gamma = delta`.

Brief: all items 1 to 6 are done, with the full range `delta <= 1/200`. Nothing is weaker than the brief.

## 4. Numbers (own programs `exact.py`, `mc.py` in `scratch/night13/audit_p5_majority/`)

| n = 450 | Exact (40 digits) | Monte Carlo of the whole algorithm | Lean |
|---|---|---|---|
| Test passes, x | 1.44426e-4 (closed form = quadrature) | 1.44493e-4 | |
| Some user kept, x | 0.951858 | | >= 3/4 |
| P_x(E) | 1.374733e-4 | 1.37532e-4, standard error 3.7e-7 (10^9 runs) | >= 3.7e-5 |
| P_x'(E) | 1.3e-426535 | 0 in 2*10^8 runs | <= 5.3e-7 |
| Gap | 1.374733e-4 = 137 delta | | > 3.6e-5 |
| sigma^2 | 3.18191e-8 | | <= 3.3e-8 |

The earlier values 1.4443e-4 and 1.3747e-4 are right. n = 449: test 1.47129e-4, gap 1.14574e-4.
The count condition gives 442.096; Proposition 3.6 gives 1216.14, so 1217. `gate_necessary` gives 647.5.
Grid (10 values of eps in [0.001, 9.999]; delta down to 10^-20) at the n of the proof: A/delta >= 1.28 for R1 (delta <= 0.005), >= 2.34 for R1' (delta <= 10^-4). So both ranges are consistent.
At n = 1217 and 1218 the gap of this family is 6.4e-11 and 7.7e-11.

## 5. Text problems

**T1 (moderate). The conference version is not mentioned.** The audit brief requires it. One later paper cites the privacy statement of the conference version as "Lemma 3.6", while v1 has "Proposition 3.6"; so the two texts can differ.
Old: `The arXiv history listed only v1. Algorithm 2 and Lemma B.2 of arXiv 2611.28460v1`
New: `The arXiv history listed only v1 on 29 December 2026. We did not read the conference version, and we make no statement about it. Algorithm 2 and Lemma B.2 of arXiv 2611.28460v1`

**T2 (moderate). Prior art omits the earlier versions with larger constants.** arXiv 2410.18391v1 has the same filter with larger constants in 2024: Algorithm 1 has `100 log(20 n m e^eps/delta)/eps` groups and one draw Lap(20/eps), and its proof states score sensitivity at most 2; its Algorithm 3 uses scales 8/eps and 16/eps with a count constant 500. arXiv 2406.14322v1, Algorithm 3, repeats the test and filter with the 2311.03797 constants.
Old: `The same sub-routine occurs in Algorithm 2 of arXiv 2502.17515v1.\nThis file does not model that algorithm.`
New: `Algorithm 1 of arXiv 2410.18391v1 uses the same filter for groups of users, with a larger group count and a Laplace draw at scale 20/ε. We found no comment on the count of Theorem 3.2 in these papers. The same test and filter occur in Algorithm 3 of arXiv 2406.14322v1 and Algorithm 2 of arXiv 2502.17515v1, with a different noise formula. This file does not model those algorithms.`

**T3 (moderate). `gate_prop36` and the scope need a plain limit.** A reader can take "gives A < δ" as support for, or as a test of, Proposition 3.6.
Old: `The numerical count for Proposition 3.6 is at least 1217 users at the parameters of `gate450`.`
New: `Here A is only the lower bound of this family. These two theorems do not prove privacy, and they do not prove Proposition 3.6. They show that this lower bound gives no violation there. At the parameters of `gate450` Proposition 3.6 needs at least 1217 users (numerical).`

**T4 (minor). Headline.** "these parameters and this reading" stands before any parameter, and the file has two readings.
Old: `For Theorem 3.2 of arXiv 2311.03797v1, the inequality as printed fails for these\nparameters and this reading. The interpretation of the source is not in Lean.`
New: `For Theorem 3.2 of arXiv 2311.03797v1, the privacy inequality as printed fails for the parameters of `gate450` and the reading R1 below (T = 1, one real value for each user, γ = δ). This is a statement about the printed user count. It is not a statement about the other results of that paper. The interpretation of the source is not in Lean.`

**T5 (minor). `gate_R1` and `gate_R1_prime`: one n.**
Old: `Each gives n ≥ 3 with n ≥ (8 log(1/γ) + 8 log(1/δ))/ε and a radius τ > 0\n  at which DP fails.`
New: `For each such ε and δ, each gives one n ≥ 3 with n ≥ (8 log(1/γ) + 8 log(1/δ))/ε and one radius τ > 0 at which DP fails. They do not cover every n above the count.`

**T6 (minor). R1' is a second reading, and `γ` has no printed range.**
Old: `R1' uses the scales in the text after Lemma 3.4. The privacy statement covers\nall inputs. We chose the parameters for this test independently of experiments.`
New: `R1' uses the scales 2/ε and 4/ε in the text after Lemma 3.4, which writes them for Algorithm 1. Under R1' with γ = δ this family gives no violation. The source gives no range for γ. The privacy statement covers all inputs; concentration is an assumption of the utility part only. The coins are independent, as in the proof of Lemma 3.4. The parameters are our choice and are not from an experiment of that paper.`

**T7 (minor). 2611.28460v1.** The sentence is right (count `1000 log(16/δ)/ε`, one draw Lap(20/ε)). Two differences are missing: larger Gaussian noise, and output 0 without noise for an empty set.
Old: `use the same filter with a larger public user count and a single Laplace draw at\na larger scale.`
New: `use the same filter with a larger public user count, a single Laplace draw at a larger scale and a larger Gaussian noise. An empty set gives 0 there.`

**T8 (minor, optional).** `gate450` does not state `¬ gatePrivate 450 8 16 (1/2) (1/1000000) (1/1000)`. A short corollary would connect the instance to the DP predicate; a proof is in my `Test.lean`.

Other sentences: checked against the theorems; no other overstatement. No sentence says that the paper or its main results are wrong.

## 6. Versions and prior art
- arXiv 2311.03797: the abs page lists only v1 (7 November 2023); v2 gives 404. arXiv 2611.28460 and 2502.17515: only v1.
- The proceedings abstract page has no correction link. The thesis record page of one author has no note on this chapter.
- Read or searched in HTML: 2410.18391v1, 2406.14322v1, 2502.08889v1, 2611.28460v1, 2502.17515v1. None says that the count of Theorem 3.2 is too small. 2611.28460v1 says that its lemma makes the calibration for its own constants explicit.
- Web and repository searches: nothing. The citation list service refused my requests (rate limit), so I have no complete list of citing papers.

**Status.** The explicit violation: NOT FOUND. The necessary count: NOT FOUND. Versions with larger constants: KNOWN. The failure of the proof step is easy to see (the proof needs the constant 40, the theorem prints 8 + 8), so the violation FOLLOWS EASILY for a reader who looks for it.
**Depth.** A remark with a small explicit example about one printed constant. Proposition 3.6 has a condition of the same order, so the rates of the paper are not affected by this example. Do not present it as more.

## 7. The earlier referee report
I agree with its algorithm record, its numbers (449, 712, 701, 356, 1217) and its verdict on part (a). Differences:
- It calls `gamma = delta` the most favourable natural choice for the theorem. The appendix of the source uses a smaller value in one place (Section 2 above). The example survives.
- It lists 2410.18391v1 as a version with larger constants. The Lean docstring lost this source (T2).
- Its remark that the score has sensitivity up to `2(n-1)/n`, not 1, is right. This is one more reason to make no positive statement about Proposition 3.6.

## 8. Not checked
The conference PDF and the thesis PDF; the public review forum; a full list of citing papers; Proposition 3.6 for all inputs; the utility statements; T > 1; part (b) of the referee report (training); the line-by-line Lean proofs (the kernel checks them).
