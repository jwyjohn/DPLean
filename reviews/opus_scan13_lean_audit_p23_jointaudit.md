# Independent audit of a Lean file, round 13, part p23_jointaudit (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The work belongs to round 15; the title and the file name keep the numbering of round 13. The files in `scratch/` (including the reviewer's own check files), the brief, the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict | Problems |
|---|---|---|
| `DPLean/Auditing/JointPatientHospitalAudit.lean` (1032 lines) | **PASS WITH TEXT FIXES** | No serious or moderate problem. Three minor text problems: T1 line 71, T2 line 32, T3 line 18. |

Depth, in the words of the rules: **a small exact answer**. Not a remark, and not a result that people in the field would cite widely.

## 1. Compile, axioms, words

- The single-file check prints nothing (exit code 0).
- `#print axioms` for all nine public theorems: only `propext`, `Classical.choice`, `Quot.sound`.
- No `sorry`, `axiom`, `native_decide`, `admit`. No "first", "new", "novel", no product name, no scratch path in the file.

## 2. Definitions

- `HospitalSecretDP η M`: for EVERY pair `u, v` of bit vectors and every measurable `S`, `M_u(S) ≤ e^η M_v(S)`. Both orders are included. It is pure. For probability laws `S = Ω` gives `η ≥ 0` (Lean example). So `joint_audit_upper` does not need `0 ≤ η` as a hypothesis: `hh` implies it.
- `auditPower M G r` (library): the average over all `2^n` bit vectors of `P[at least r correct guesses]`. With at most `r` guesses this means: exactly `r` guesses, all correct. Fewer guesses, or zero guesses, count as a failure when `r ≥ 1` (two Lean examples).
- `jointPhi r ε η D b x = x + Σ_(i=1)^r C(r,i)·max(0, (x−b)/e^η, (x−D)/e^(iε))`. The Lean index is shifted by one. The fifth parameter is the slack `b`. For `b = 0` and `x ≥ 0` the zero is redundant, and the equation is the one in the task.
- `jointCeil` is `Function.invFun (jointPhi …) 1`. A junk value would appear only if there were no root. That never happens: `jointPhi` is continuous and strictly increasing, it is at most 1 at `min(1, D, b)` and at least 1 at `x = 1`. I proved in Lean that `jointCeil` satisfies the equation for every natural `r` and all real `ε, η, D, b`. `D, b ≥ 0` is needed only for the place of the root in `[0, 1]`. The uniqueness theorem covers every use in the file.

## 3. Main theorems

**`joint_audit_upper`.** Hypotheses: `ε, δ ≥ 0`; `M_u` probability laws on any measurable space; `SecretDP ε δ M`; `HospitalSecretDP η M`; each guess vector has a measurable preimage; for each input at most `r` guesses almost surely; `1 ≤ r ≤ n`. Conclusion: `auditPower M G r ≤ jointCeil r ε η (nδ/r) 0`. Not vacuous (Section 4).

**`joint_audit_attained`.** For `ε, η, δ ≥ 0`, `1 ≤ r ≤ n`: there are probability laws on `ι → Option Bool` with the discrete σ-algebra `⊤`, with `SecretDP ε δ` for the SAME `δ` (not `nδ/r`), with `HospitalSecretDP η`, with exactly `r` guesses almost surely, and `auditPower M id r = jointCeil r ε η (nδ/r) 0`. The functional is the same `auditPower`. I put both theorems together in Lean as an `IsGreatest` statement for `n = 3, r = 2`. So the value is a maximum.

**`joint_comparison`.** For `r ≥ 1`, `ε, D ≥ 0`, real `η`, `p = min(1, D+(1−D)(E/(1+E))^r)`, `h = H/(H+2^r−1)`: `c = p` iff `E^r p ≤ H(p−D)`; `c = h` iff `H(h−D) ≤ E h`; `c < min(p,h)` iff both conditions fail. The third part is exactly the negation of "first or second". For `D ≥ 1` the first condition is false and `c < 1 = p`. Both equalities can hold at once.

**`joint_minimum`.** For any `r`, `ε, D ≥ 0`, real `η`: `jointCeil r ε η D 0` is the least element of the values `(1+D·A_k)/(1+A_k+B_k/H)`, `0 ≤ k ≤ r`. The range is right for `r = 0` (value 1).

**`joint_patient_formula`.** `auditBound n r 2 r ε δ = D+(1−D)(E/(1+E))^r` for `r ≥ 1`. No cap in the theorem; the docstring adds the cap openly.

**`joint_seven`.** As in the docstring. `7·δ/7` is written out, so `D = δ`.

**`joint_approx_upper`.** Hypothesis `hh`: for ALL `u, v` and measurable `S`, `M_u(S) ≤ e^η M_v(S) + b`. This is the approximate guarantee in both directions. `r = n ≥ 1`, `ε, δ, b ≥ 0`. Upper bound only. Both the module docstring and the theorem docstring say that attainment is not proved.

## 4. Lean examples (all accepted)

`IsGreatest` for `n=3, r=2, E=2, H=5, δ=1/50`; its value `83/180`; a mechanism for 7 patients with power exactly `160021/3284000`; `η ≥ 0` from the guarantee; zero power without guesses; no success with fewer than `r` guesses; `joint_approx_upper` for a constant law with `b = 1/1000`; the root equation for all real `D, b`.

## 5. My numbers

- Linear program over ALL channels, outputs = all guess vectors with AT MOST `r` guesses, no symmetry, no formula of the file inside. Floating point (HiGHS), not rational. `(n,r)` = (1,1), (2,1), (2,2), (3,1), (3,2), (3,3), (4,2), 11 settings each (77 cases; also `δ = 0`, `H < E`, `η = 0`, `ε = 0`, `D > 1`). Largest difference from the root: `1.7e-14`. For the pure case, with `n = 2`, the version with one event constraint for each pair of inputs gives the same.
- Approximate hospital guarantee, `n = r ≤ 3`, 105 random cases: the bound was never exceeded, and it was attained in all 105 cases (largest gap `2.5e-11`). This is numerical evidence for attainment, not a proof. The file is right to claim only the upper bound.
- Exact fractions, 40000 random parameters (`D ≥ 1`, `η = 0`, `η < 0`, `ε = 0`, `r = 1` included): the closed form satisfies the root equation, and the three equivalences have 0 mismatches (7265 with `c = p`, 33496 with `c = h`, 2975 with both, 2214 strict, 13309 with `D ≥ 1`).
- Exact fractions, `n ≤ 4`, all `r ≤ n`: the mechanism of the docstring has both guarantees and the stated power for every input.
- `joint_seven`: `160021/3284000 = 0.0487275`, minimum at the cut `k = 3`; `p = 0.0585371`; `h = 10/137 = 0.0729927`.
- `C(r,j+s) ≤ C(r−1,j)·C(r,s)`: no failure for `1 ≤ r < 25`, `s ≥ 1`. For `s = 0` it fails, so the words "for positive `s`" are necessary, and they are there.
- `δ = 0`: `1/Σ C(r,i) exp(−min(iε,η))` agrees with the root for 3 parameter sets.
- Numerical paragraph, smallest `ε` that is not rejected at 5 per cent (`δ = 0`):

| n, errors | boundary for `η` | patients only | +0.1 | +0.5 | +1 | +2 | +4 |
|---|---|---|---|---|---|---|---|
| 10, 1 | 1.578 | 0.430 | 0.715 | 0.480 | 0.446 | 0.430 | 0.430 |
| 20, 3 | 3.709 | 0.647 | 1.224 | 0.807 | 0.726 | 0.665 | 0.648 |
| 30, 5 | 5.780 | 0.759 | 1.439 | 0.975 | 0.875 | 0.797 | 0.764 |
| 50, 12 | 5.841 | 0.577 | 1.149 | 0.762 | 0.682 | 0.612 | 0.582 |

The first three rows: symmetric linear program, and a one-parameter family of laws as a second method (they agree to 0.001). The last row: only the family, because the linear program failed numerically at `n = 50`. I did not prove that the family is optimal.

## 6. Module docstring, sentence by sentence

| Part | Result |
|---|---|
| Opening, table of choices | Agrees with the definitions. Uniform independent bits, one bit for each patient, `r` fixed in advance, pure `η` for any replacement: all stated. T3. |
| Auditor's own randomness | Marked "Not in Lean". Correct. |
| `jointCeil_unique`, `jointCeil_spec`, `joint_audit_upper`, `joint_audit_attained` | Agree. T2. |
| `joint_minimum`, `joint_patient_formula`, `joint_comparison`, `joint_seven`, `joint_approx_upper` | Agree, with every range. |
| Proof | Each step agrees with the lemmas. The false pointwise bound is not used and not claimed. |
| Interpretation | The pair of guarantees, the independent proof of `η`, and group privacy are all stated. `H = E^n ≥ E^r` and "joint value equals `p`" for `δ = 0` are correct. |
| Numerical paragraph | True for my numbers, but vague. T1. |
| Prior work | Agrees with the pages that I read. The general threshold is called open in this library. |

## 7. Text fixes

### T1 (minor). The numerical paragraph does not say that every patient is guessed, that the correct-guess threshold is `r` minus the allowed errors, or how large "large" and "small" are. "After `2` more units" can be read as 2 or as 2.5 units from the boundary.

Old text:
```text
Numerical, not in Lean. At five percent with pure guarantees, for
`(patients, errors allowed)` equal to `(10,1), (20,3), (30,5), (50,12)`,
the gain in the rejection threshold for `ε` was large only within about
`0.5` of the hospital rejection boundary for `η`. It was small after `2`
more units. These comparisons concern those examples only.
```
New text:
```text
Numerical, not in Lean. Every patient is guessed and some errors are allowed,
so these cases are outside the theorems of this file. At five percent with pure
guarantees, for `(patients, errors allowed)` equal to
`(10,1), (20,3), (30,5), (50,12)`, we compared the smallest `ε` that is not
rejected with and without the hospital guarantee. At `0.1` above the hospital
rejection boundary for `η` the gain in `ε` was between `0.28` and `0.68`.
At `0.5` above it the gain was between `0.05` and `0.22`. At `2` above it the
gain was below `0.04`. These comparisons concern those examples only.
```

### T2 (minor). "Any real `η`" is true, but for negative `η` the statement is empty. The reader should know it.

Old text:
```text
  output space, and the two guarantees and auditor above.
```
New text:
```text
  output space, and the two guarantees and auditor above. For probability laws
  the pure hospital guarantee already forces `η ≥ 0` (take the whole space).
```

### T3 (minor). The title says "all guesses correct". The event is "`r` correct guesses". An auditor that makes fewer guesses, all of them correct, fails.

Old text:
```text
Success requires `r` correct guesses. |
```
New text:
```text
Success requires `r` correct guesses. Fewer than `r` guesses count as a failure, also if all of them are correct. |
```

The three fixes together were applied to a copy in my scratch folder, and the copy compiles with no output.

## 8. Brief and file

All targets of the brief are in the file, also attainment for `r < n`. More than the brief: explicit `b`, real `η` in several statements, `joint_patient_formula`. Nothing is weaker than the brief.

## 9. Prior art (my own search, HTML pages only)

| Part | Status | Source |
|---|---|---|
| `δ = 0`, both guarantees | KNOWN in essence | arXiv 1109.6761, Theorem 4.1: `1/Σ_d n_d e^(−εd)` for a graph distance, tight. The hypotheses there are a distance-regular or VT+ graph. The step to the distance `min(iε, η)` is an adaptation, as the docstring says. |
| Patient guarantee only | KNOWN (library); the inequalities are arXiv 2410.22235v1, Theorem 9 | One unit, no optimality claim, no group guarantee. |
| Hospital guarantee only | KNOWN | Standard. |
| `joint_comparison`, `joint_minimum` | FOLLOWS EASILY from the root equation | - |
| `δ > 0`, both guarantees | NOT FOUND | Also looked at: 2503.07199v3 and 2603.12142 (first 100000 characters of each), 2402.12861 (abstract), and search results for 2509.08704 and 2606.12733. None showed two guarantees at once. |

No source has to be added to the file.

## 10. Not checked

- The pages were read through a tool that summarises. arXiv 2305.08846 was not opened; I know it only from search results and from the other papers.
- The linear programs are floating point, and only for `n ≤ 4` (`n = 4` only with `r = 2`). Larger sizes rest on the Lean proof.
- No proof of attainment for the approximate hospital guarantee.
- OpenReview, Google Scholar and PDF-only sources.
