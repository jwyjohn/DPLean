# Audit of MonotoneLawObstruction.lean (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The work belongs to round 15; the title and the file name keep the numbering of round 13. The files in `scratch/` (including the reviewer's own check files), the brief, the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

**Verdict: PASS WITH TEXT FIXES.** No false, vacuous or mis-stated theorem was found. No statement must change.

| Severity | Problem |
| :--- | :--- |
| Moderate | The scope text names "only some are guessed" as part of the cause. Guessing every secret does not remove the problem. There is an exact example with `n = r = 4` and both guarantees (question 6). |
| Minor | The prior-work sentence has no search date. |
| Minor | The purpose of `report_upper` (an auditor who abstains on most runs) is not explained, nor that `ρ` must be known. |
| Minor | "Changes the decision at five percent" does not say which decision, or in which direction. |
| Minor | `10/27` is given without its conditions. The Gaussian table does not say that its columns are `μ`. |
| Minor | The text does not say that the two monotone theorems are upper bounds only. |
| Minor | "The library's Theorem 15.4" is a number from another document, not a Lean name. |

Reading order: I read the Lean file, then the two library files, and then the brief, which contains the referee report. My programs were written after that. They are my own, but I had seen the referee's numbers.

## Answers

**1. Compilation and axioms.** The file compiles alone, exit code 0, empty output. The module has no compiled `.olean`, and `lake build` was not allowed. So I could not import it. I appended `#print axioms` to a copy instead. All nine public theorems (`four_witness`, `four_root`, `partial_exceeds_root`, `four_nonmonotone`, `four_monotone_bound`, `ten_witness`, `ten_monotone_bound`, `report_upper`, `report_seven`) use only `propext`, `Classical.choice`, `Quot.sound`. There is no `sorry`, `axiom`, `admit` or `native_decide`.

**2. `HospitalApproxDP`.** It is the same formula as hypothesis `hh` of `joint_approx_upper`: all ordered pairs `u, v`, all measurable events, slack `b` on the right. It is neither weaker nor stronger. Both directions are covered because all ordered pairs are covered. In Lean I checked that `HospitalApproxDP η 0 M ↔ HospitalSecretDP η M`. The definition does not ask for probability laws; the witnesses prove that separately. The meaning in the docstring is right.

**3. `patternChannel n r q`.** On secret vector `u`, a guess vector with exactly `r` guesses, of which `i` are wrong, has probability `q i / C(n,r)`. Every other guess vector has probability zero. So the guessed set is uniform, and each fixed pattern of `i` errors has conditional probability `q i`.
- For `r ≤ n` and `q 0, ..., q r ≥ 0`, the total mass is `∑ C(r,i) q i`. So it is a probability law exactly when this sum is 1. The Lean lemma proves the direction that is needed.
- A negative `q i` is cut to zero by `ENNReal.ofReal`. For `r > n` the measure is zero. No theorem uses these cases.
- `auditPower (patternChannel n r q) id r = q 0` is right for `r ≤ n` and nonnegative entries, also without normalisation. "Exactly `r` guesses almost surely" is right.

**4. `four_witness`: correct.** I enumerated all 16 secret vectors, all 256 ordered pairs and all 81 guess vectors with exact fractions.
- Mass 1. Success `37/100` for every secret vector.
- Largest likelihood ratio of neighbours: `148/81 < 2`, at every output point.
- Hospital excess (sum of positive parts at factor `3/2`) for distance 1, 2, 3, 4: `53/1600, 119/2400, 79/1600, 13/400`. All are below `1/20`.

**5. `four_root`, `partial_exceeds_root`: correct.** My exact root of the library's equation is `11/30`. The witness satisfies every other hypothesis of `joint_approx_upper`: `ε, δ, b ≥ 0`, probability laws, both guarantees, measurable guess fibres (discrete space), `n ≥ 1`. Only the success count 2 differs from the number of patients 4. With `δ = 0` the term `D` is 0 for `nδ/r` and for `δ`, so the choice of the extended formula does not matter. So the formula is false as an upper bound for `r < n` in general. This concerns the library's own formula. The docstring says so, and says that no printed theorem is challenged.

**6. Monotone bounds: correct.** The hypotheses are the right formalisation: per-pattern probabilities that decrease weakly with the error count. `four_monotone_bound` asks only for `q 2 ≤ q 1`, which is weaker, so the theorem is stronger. I solved each linear program, then checked an exact primal point and an exact dual certificate.

| Case | Monotone maximum | Maximum over all pattern laws |
| :--- | :--- | :--- |
| `n=4, r=2`, both guarantees | `11/30` | `10/27` |
| `n=4, r=2`, hospital alone | `11/30` | `10/27` |
| `n=10, r=6`, both guarantees | `931/19050` = 0.0488714 | `43022/859125` = 0.0500765 |

- `11/30 < 37/100 < 10/27`. `931/19050 < 1/20 < 1001/20000 < 43022/859125`.
- Both monotone maxima are attained: `(11/30, 19/90, 19/90)`, and for ten patients `q_i = max((x-1/100)/3, x (4/7)^i)` with `x = 931/19050`. The Lean theorems are upper bounds only. The docstring does not claim attainment, but it does not say this openly.
- The bound for four patients is right without the patient guarantee. The docstring says that.

**The moderate problem.** The text says that the reduction can fail when several secrets differ, "only some are guessed" and there is slack. This is a true "can" statement. But a reader will conclude that the reduction is safe when all secrets are guessed. It is not:
- `n = r = 4`, `exp ε = 4`, `δ = 0`, `exp η = 5/4`, `b = 2/5`. The monotone maximum is `71/230` = 0.30870. The maximum over all pattern laws is `6/19` = 0.31579, at `(300,75,29,29,60)/950`. Both values have exact primal and dual certificates.
- Full enumeration confirms both guarantees; the largest hospital excess is exactly `2/5`. I also proved the witness half in Lean in my own folder with the file's private lemma `certify_pattern`. The monotone maximum `71/230` is not in Lean.
- The bound of `joint_approx_upper` is `528/1295` = 0.40772 there. So that theorem is not affected.
- Grid with 175 settings for each `n = r`: gaps in 0, 0, 38, 74 settings for `n = 2, 3, 4, 5`. With the hospital guarantee alone and `n = r` I saw no gap (35 settings for each `n`). So partial guessing seems to matter for the hospital-only case.
- 250 random settings with `r < n` and zero slack: no gap. This agrees with the text about pure hospital privacy.

**7. `ten_witness`: correct.** By translation of bits it is enough to fix `u = 0`. I then used all 1024 vectors `v` and all `210 · 64 = 13440` guess vectors with exactly six guesses, in integers.
- Mass `80000/80000`. Largest neighbour ratio exactly `7/4`, both directions, every output.
- Hospital excess for distance 1 to 10: `0, 1/3000, 1721/480000, 401/52500, 8377/840000, 5231/525000, 21997/2400000, 719/75000, 249/25000, 0`. The largest is `8377/840000` = 0.0099726, below `1/100`.
- Success `1001/20000`.
- The practical reading is right. A test that rejects when all six guesses are correct, with a level computed over monotone laws, claims 0.04887. A release with both guarantees is rejected with probability 0.05005. The present text is too short to say this. That slack and fewer guesses than candidates are present here is only said later. A replacement is given.
- The effect is small: 0.005 percentage points above five percent for the witness.

**8. `report_upper`, `report_seven`: correct.** `reportChance` is the probability, averaged over the uniform secret vector, that the auditor makes **exactly `r`** guesses. It is not "at least one guess". With at most `r` guesses, a run with 1 to `r-1` guesses counts as no report. The docstring says "A report is exactly `r` guesses".
- Linear program over all channels, no symmetry: `n = 1, 2, 3` with every `r ≤ n` and four parameter sets, `n = 4` with every `r` and two sets, `ρ` in `1, 1/2, 1/10, 1/50`. In total 128 cases. The bound is never violated.
- It is attained in all 128 cases (largest difference `2.3e-15`). Reason: with probability `ρ` use the channel of `joint_audit_attained` with slack `δ/ρ`, otherwise make no report. This needs `η ≥ 0`. The docstring correctly says that attainment is not proved.
- The exact root is `15/262` = 0.0572519. With a report in every run it is `1603/32840` = 0.0488124.
- The docstring does not say what the theorem is for. It also does not say that `ρ` is a known input, not an estimate from the one run. A replacement is given.

**9. Vacuity and edge cases.**
- `four_monotone_bound`, `ten_monotone_bound`: the hypotheses hold for the attaining laws in question 6. Not vacuous.
- `four_witness`, `ten_witness`, `partial_exceeds_root`, `four_root`, `report_seven`, `four_nonmonotone`: concrete, no hypotheses.
- `report_upper`: `r = 0`, `n = 0` and `ρ = 0` are excluded by hypotheses. `ρ ≤ 1` follows from the definition. For `η < 0` the hypotheses cannot hold for probability laws; the imported file says this. If `nδ/(rρ) ≥ 1` (for example `δ ≥ 1`), the patient guarantee gives nothing and only the hospital value `ρ H/(H+2^r-1)` is left. This is correct and not misleading.
- `HospitalApproxDP` with `b ≥ 1` holds for all probability laws (checked in Lean). No theorem uses such a `b`.

**10. Docstrings.** Sentences not listed here are proved, or stand under a "not in Lean" heading.
- Table, normalisation, "Results": supported by the theorems. "Changes the decision" is unclear.
- "Proof": each step agrees with the Lean proof and with my programs.
- "We did not find this separation in the work we searched": no date. Fixed.
- arXiv 2410.22235v1, Theorem 9: the page agrees with the docstring (at most `c'` guesses, an inequality for each subset of counts, permutation average, double counting). No monotone error law was reported. The page does not state the neighbour relation for secret vectors; the proof changes one coordinate. "On the one-coordinate reading" is right but hard to understand.
- arXiv 1109.6761 and 2007.05975: both abstracts name graph symmetry. The docstring claims no more.
- "Only some are guessed": see question 6.
- Numerical section: all confirmed. `10/27`; root `1161/3670` and optimum `3/10`. The Gaussian rows, by my own cutting-plane program, are 0.3831009 / 0.3766907, 0.3156525 / 0.3116735, 0.0527624 / 0.0526854, 0.0500234 / 0.0499527, 0.0501648 / 0.0498073.
- No sentence says that a paper is wrong. The words "first" and "novel" are not used as claims.
- Docstrings of `HospitalApproxDP`, `patternChannel`, `fourLaw`, `tenLaw`, `reportChance`, `four_monotone_bound`, `report_upper`: correct.

**11. Prior art (search of 30 December 2026).** Pages were read through a tool that reports the content.

| Statement | Status |
| :--- | :--- |
| Failure of the monotone restriction for a group guarantee with slack | NOT FOUND |
| Formula of `joint_approx_upper` fails for `r < n` | NOT FOUND (a remark on the library's own formula) |
| Reporting bound with `δ/ρ` | FOLLOWS EASILY from `joint_audit_upper` and conditioning |
| Abstention on single guesses in one-run audits | KNOWN (2410.22235v1 Theorem 9; 2503.07199v3 Theorems 5.1 to 5.3) |
| Permutation averaging, graph symmetry | KNOWN (2410.22235v1; 1109.6761; 2007.05975) |

- HTML text read: 2410.22235v1; 2503.07199v3 and 2509.08704 (for both, the last part was not read). None reports group privacy or a monotone or exchangeable error law.
- Abstract only: 1109.6761, 2007.05975, 2605.27292, 2606.12733, 2612.14300, 2612.15603, 2612.41523, 2612.45690. None describes this separation. 2612.15603 concerns monotone likelihood ratios of a score, which is a different question.
- Listings: arXiv searches for one-run auditing, differential privacy auditing (part of the page) and audit abstention; about half of the recent cs.CR listing. General web searches gave no match.

**12. Importance.** People who compute one-run audit ceilings by a program, for a unit larger than one secret, can use this. It warns them not to reduce the search to monotone error laws. Someone who extends `joint_approx_upper` also needs it. "A small exact answer with a useful warning" is the right level. It is not more: the gaps are small (0.0033 for the four-patient witness, 0.0012 for the ten-patient witness), the parameters are chosen, and no printed method is known to make this mistake. The correction in question 6 makes the warning somewhat wider. The reporting theorem is an easy corollary with a practical lesson.

## Replacements

I applied all six replacements to a copy. The copy compiles with exit code 0 and empty output. A script confirmed that each old text occurs exactly once and that nothing after the module docstring changes.

Old text:
```text
  by `931/19050 < 1/20`. Restricting the audit to monotone laws changes the
  decision at five percent.
```
New text:
```text
  by `931/19050 < 1/20`. Suppose that an audit rejects when all six guesses are
  correct and takes its error level from the monotone bound. It then claims a level
  below five percent, but the release of `ten_witness` satisfies both guarantees and
  is rejected with probability `1001/20000`. This example uses six guesses for ten
  patients and a hospital guarantee with slack.
```

Old text:
```text
  `η = log 10`, `δ = 1/100000`, `ρ = 1/100`, `report_seven` gives the root `15/262`.
```
New text:
```text
  `η = log 10`, `δ = 1/100000`, `ρ = 1/100`, `report_seven` gives the root `15/262`.
  This theorem is for an auditor who often makes no report. After division by `ρ` the
  bound concerns the chance that all guesses are right given a report. The auditor
  must know `ρ`. Not in Lean: with a report in every run the same root is
  `1603/32840 < 1/20`, and `15/262 > 1/20`. So a ceiling for an auditor who always
  reports is not valid given a rare report.
```

Old text:
```text
We did not find this separation in the work we searched. Theorem 9 of
arXiv 2410.22235v1, *Auditing f-Differential Privacy in One Run*, bounds the
count law for bounded guesses. On the one-coordinate reading, its proof
uses permutation averaging and counting. We found no monotone error law in it.
Graph symmetry also appears in arXiv 1109.6761 and arXiv 2007.05975.
The examples here are mathematical choices. No printed theorem is challenged.
```
New text:
```text
In the search of 30 December 2026 we did not find this separation. Theorem 9 of
arXiv 2410.22235v1, *Auditing f-Differential Privacy in One Run*, bounds the
count law for bounded guesses. We read its neighbours as secret vectors that differ
in one coordinate. Its proof uses permutation averaging and counting. We found no
monotone error law in it. Abstention on single guesses is part of that theorem and
of arXiv 2503.07199. The step from `δ` to `δ/ρ` in `report_upper` is the usual cost
of conditioning. Graph symmetry also appears in arXiv 1109.6761 and arXiv 2007.05975.
The examples here are mathematical choices. No printed theorem is challenged.
```

Old text:
```text
`exists_mechanism_of_monotone`). It can fail when neighbours differ in several
secrets, only some are guessed and group privacy has slack. In this setting
a search over monotone laws alone can give an invalid audit ceiling.
With pure hospital privacy the attaining law of `joint_audit_attained` is monotone.
The library's Theorem 15.4 is unaffected. We do not prove attainment for the
reporting bound or determine the unrestricted optima in the two examples.
```
New text:
```text
`exists_mechanism_of_monotone`). It can fail when neighbours differ in several
secrets and group privacy has slack. In this setting a search over monotone laws
alone can give an invalid audit ceiling. The examples in Lean guess only some of
the secrets. Guessing every secret does not remove the problem. Exact arithmetic
outside Lean gives a case with `n = r = 4`, `exp ε = 4`, `δ = 0`, `exp η = 5/4`,
`b = 2/5`. Monotone laws reach at most `71/230`, and the law
`(300,75,29,29,60)/950` reaches `6/19`. The bound of `joint_approx_upper` holds there.
With pure hospital privacy the attaining law of `joint_audit_attained` is monotone,
so `joint_audit_upper` and `joint_audit_attained` are unaffected. We do not prove
attainment for the reporting bound. The theorems also do not say that the two
monotone bounds are attained, and they do not give the unrestricted optima.
```

Old text:
```text
The numerical optimum for four patients and two guesses is `10/27`.
```
New text:
```text
Under the guarantees of `four_witness` the optimum over all pattern laws is `10/27`.
Under those of `ten_witness` it is `43022/859125`, about `0.050077`. The bounds
`11/30` and `931/19050` are attained by monotone laws.
```

Old text:
```text
The following numerical Gaussian results compare unrestricted and monotone
pattern laws. An empty patient column means hospital privacy alone.
```
New text:
```text
The following numerical results compare unrestricted and monotone pattern laws
under Gaussian differential privacy. The patient and hospital columns give the
Gaussian parameter `μ` of each guarantee. An empty patient column means hospital
privacy alone.
```

## Not checked

- The monotone maximum `71/230` for `n = r = 4` and the optima `10/27` and `43022/859125` are exact computations outside Lean.
- The Gaussian values are floating-point results, not certified enclosures.
- `report_upper` was tested by linear programs only up to `n = 4`. Attainment was not proved in Lean.
- No example with `n = r` that crosses five percent was searched for.
- The statement that abstention goes back to arXiv 2305.08846 was seen only in search results and in other papers. The replacement text does not use it.
- The ends of arXiv 2503.07199v3 and 2509.08704, version 4 of 2503.07199, half of the recent cs.CR listing, and stat.ML and cs.LG listings were not read. The HTML page of 2606.12733 was not available, and only its abstract was read.
- OpenReview, ePrint, Google Scholar and Project Euclid: not checked.
- `lake build` was not run, so the import of this module by other files was not tested.
