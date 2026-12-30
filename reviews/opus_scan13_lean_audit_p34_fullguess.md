# Audit of the full-guess extension of MonotoneLawObstruction.lean (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The work belongs to round 15; the title and the file name keep the numbering of round 13. The files in `scratch/` (including the reviewer's own check files), the brief, the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

**Verdict: PASS WITH TEXT FIXES.** No false, vacuous or mis-stated theorem was found. No statement or proof must change.

| Severity | Problem |
| :--- | :--- |
| Minor | "The theorems also do not say that the two monotone bounds are attained" is now incomplete. The file has three monotone bounds, and one of them is proved to be attained. |
| Minor | "For full guessing, `full_monotone_attained` proves attainment in Lean" is too general. It is one example with fixed parameters. |
| Minor | "The proof compares the all-zero and all-one inputs ..." leaves out the patient step, which is necessary. |
| Minor (incomplete, not wrong) | The numerical section gives the optimum over all pattern laws for the two older examples, but not for the new one. |

## Answers

**1. Diff.** My diff has 121 added and 5 removed lines. It agrees with `added.diff`.
- The five removed lines are all in the module docstring, in the scope paragraph: the line "alone can give an invalid audit ceiling. The examples in Lean guess only some of" and the next four lines, to "The bound of `joint_approx_upper` holds there."
- The additions are: the bullet in "## Results"; the new scope sentences; one block of declarations between `ten_monotone_bound` and the section on reporting.
- A script removed that block. The rest of the code, from the end of the module docstring, is then identical to the old file, character for character. So no declaration was changed, renamed or deleted. Nothing else changed.

**2. Compilation and axioms.** Exit code 0, empty output. `fullLaw`, `full_witness`, `full_nonmonotone`, `full_monotone_bound`, `full_root` and `full_monotone_attained` use only `propext`, `Classical.choice`, `Quot.sound`. There is no `sorry`, `axiom`, `admit` or `native_decide`. The extension uses `decide +kernel` seven times: three times in `full_witness`, four times in `full_monotone_attained`. This is acceptable.

**3. `full_witness`: correct.** Exact fractions, all 16 inputs, all 256 ordered pairs, all 16 complete guess vectors (every other output has probability zero).
- Mass 1. Success `6/19` for every input.
- Largest ratio for neighbours: exactly 4.
- Hospital excess (sum of positive parts at factor `5/4`) for distance 0 to 4: `0, 277/760, 73/190, 2/5, 2/5`. The largest is exactly `2/5`. For one pair at each distance I also took the maximum over all `2^16` events; it is the same.

**4. `full_monotone_bound`: correct, and the constant is best possible.**
- The hypotheses are the right formalisation. `AntitoneOn q (Set.Iic 4)` is `q 0 ≥ q 1 ≥ ... ≥ q 4`. Values of `q` above 4 do not matter. Nonnegativity is needed as a hypothesis because the channel cuts negative entries to zero.
- My linear program uses all patient inequalities (both directions) and the hospital inequality of every union of error-count classes at every distance 1 to 4. For a pattern channel these are equivalent to the two guarantees. An exact primal point and an exact dual certificate both give `71/230`.
- My solver found the same certificate as the prover: `25/138`, `22/69`, `1/2`, `25/23`, `5/23`. The combination gives exactly `q 0 ≤ 71/230`: the coefficients of `q 1` to `q 4` cancel to zero, so there are no remaining terms. Nonnegativity is not used in the combination itself. It is used only to extract the inequalities from the channel.
- The hospital inequality is implied. For the all-zero input the event "at most one guess is a one" has probability `q 0 + 4 q 1`. For the all-one input it means at least three errors, so it has probability `q 4 + 4 q 3`.
- The patient guarantee is needed. With the hospital guarantee alone the monotone maximum is `29/65` = 0.44615, at `(145,12,12,12,12)/325`. So the bound is false without it. With the patient guarantee alone the maximum is `256/625` = 0.4096. So both guarantees are needed.
- The docstring says "Under both guarantees". This is right. Its proof sentence names only the hospital step; see the replacements.

**5. `full_monotone_attained`: correct.** `(284,71,32,32,32)/920` has mass 1, is monotone, and has `q 0 = 71/230`. Largest neighbour ratio: exactly 4. Hospital excess for distance 0 to 4: `0, 1153/3680, 153/460, 2/5, 2/5`.

**6. `full_root`: correct.** The library's equation is `x + ∑_{i=1}^4 C(4,i) max(0, (x-2/5)/(5/4), x/4^i) = 1`. At `x = 528/1295` the left side is exactly 1. The patient term is active for `i = 1, 2, 3`, the hospital term for `i = 4`. The root is unique. `6/19 = 0.31579 ≤ 528/1295 = 0.40772`.
- The docstring says that the example satisfies the bound of `joint_approx_upper`. This is right. In my copy, `joint_approx_upper` applied to the release of `full_witness` also gives `fullLaw 0 ≤ jointCeil ...` in Lean.
- The text keeps the two things apart: the restriction to monotone laws fails, the formula holds. It does not say that `528/1295` is attained. Over all pattern laws it is not attained, by question 7.

**7. Optimum over all pattern laws: exactly `6/19`.** It is attained by `fullLaw`. Exact dual certificate: normalisation `10/57`; `q 0 ≤ 4 q 1` with `9/19`; distance 3 with error-count pairs `(0,3),(1,2)`, multiplier `4/19`; distance 3 with `(0,3),(1,2),(1,4)`, multiplier `4/57`; distance 4 with `(0,4),(1,3)`, multiplier `4/57`. This agrees with the earlier audit. The docstring does not claim it, neither as a theorem nor as a numerical fact. It should be in the numerical section, as for the other two examples.

**8. Docstring, sentence by sentence.**

New bullet in "## Results":
- Parameters, weights, `6/19`: `full_witness`, `fullLaw`. Proved.
- "the last weight exceeds the preceding one and `71/230 < 6/19`": `full_nonmonotone`. Proved.
- "Under both guarantees ... every monotone pattern law": `full_monotone_bound`. Proved.
- "The proof compares ...": true but incomplete (patient step). Replacement 1.
- "the monotone law `(284,71,32,32,32)/920` reaches `71/230`": proved. The statement is existential; the law itself is in the proof.
- `528/1295` and `fullLaw 0 ≤ 528/1295`: `full_root`. Proved.

New sentences in the scope section:
- "For four patients, ... prove this in Lean even when the auditor guesses every secret": right. "This" is the statement that a search over monotone laws can give an invalid ceiling.
- "The example satisfies the bound of `joint_approx_upper` by `full_root`": right.
- "For full guessing, ... proves attainment": too general. Replacement 2.
- "For the two partial guessing examples ... remains numerical": right. The values are exact computations outside Lean, so I write "is not in Lean".

Older sentences:
- "The theorems also do not say that the two monotone bounds are attained": now incomplete. Replacement 3.
- "they do not give the unrestricted optima": still true, also for the new example. Replacement 3 says this clearly.
- No sentence still says that the full-guess example is outside Lean.
- "## Numerical comparisons": nothing wrong. The optimum `6/19` is missing. Replacement 4.
- "## Proof": still right. The step used only by the new bound is described in the bullet.

**9. Vacuity and edge cases.**
- `full_monotone_bound` is not vacuous. In Lean I took the law of `full_monotone_attained` and applied the bound to it. All hypotheses hold together, with equality.
- Without monotonicity the bound is false: `fullLaw` satisfies every other hypothesis. In Lean I checked that `fullLaw` is not antitone on `0..4`.
- The other theorems have no hypotheses. There is no division by zero and no natural subtraction in the statements. `4 ≤ 4` holds, so the selected set is always the full set, and `C(4,4) = 1`.
- `jointCeil` is defined by an inverse function. `full_root` uses the uniqueness theorem and the specification theorem with `D = 0`, `b = 2/5 ≥ 0`. So the value is the real root, not a junk value.

**Comparison with the brief.** All five targets are proved, also the optional one. The bound is as asked. No difference in meaning was found.

**Prior art.** Two short web searches on 30 December 2026 gave no precedent for this example: NOT FOUND. Only result lists were read. It is a small exact example, a remark that makes the existing warning wider.

## Replacements

All four replacements were applied to a copy. Each old text occurs exactly once (checked by a script). Only the module docstring changes. The copy compiles with exit code 0 and empty output.

Old text:
```text
  `q 0 ≤ 71/230` for every monotone pattern law. The proof compares the all-zero
  and all-one inputs on the event that at most one guess is a one.
```
New text:
```text
  `q 0 ≤ 71/230` for every monotone pattern law. The proof uses `q 0 ≤ 4 * q 1` from
  patient privacy. For hospital privacy it compares the all-zero and all-one inputs
  on the event that at most one guess is a one.
```

Old text:
```text
`joint_approx_upper` by `full_root`. For full guessing, `full_monotone_attained`
proves attainment in Lean. For the two partial guessing examples, attainment
of the monotone bounds remains numerical.
```
New text:
```text
`joint_approx_upper` by `full_root`. For this example `full_monotone_attained`
proves in Lean that the monotone bound is attained. For the two examples with
partial guessing, attainment of the monotone bounds is not in Lean.
```

Old text:
```text
attainment for the reporting bound. The theorems also do not say that the two
monotone bounds are attained, and they do not give the unrestricted optima.
```
New text:
```text
attainment for the reporting bound. The theorems do not give the optimum over all
pattern laws for any of the three examples. For the full guessing example they give
only that this optimum is at least `6/19`.
```

Old text:
```text
`11/30` and `931/19050` are attained by monotone laws.
```
New text:
```text
`11/30` and `931/19050` are attained by monotone laws. Under the guarantees of
`full_witness` the optimum over all pattern laws is `6/19`, attained by `fullLaw`.
With the hospital guarantee alone, monotone laws reach `29/65`. So the bound
`71/230` needs the patient guarantee.
```

## Not checked

- The part of the file that existed before the extension was not audited again, as asked. The older numbers in the docstring were not recomputed.
- The optimum `6/19` over all pattern laws and the maximum `29/65` are exact computations outside Lean.
- I did not compute the optimum over all mechanisms, only over pattern laws.
- The full enumeration of all events was done for one pair at each distance. For the other pairs I used the sum of positive parts, which is the exact maximum.
- The compiled module (`.olean`) and the import by other files were not tested. No library build was run.
- The papers named in the docstring were not read again. No paper was opened in the new search.
