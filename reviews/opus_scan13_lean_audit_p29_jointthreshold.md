# Independent audit of a Lean file, round 13, part p29_jointthreshold (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The work belongs to round 15; the title and the file name keep the numbering of round 13. The files in `scratch/` (including the reviewer's own check files), the brief, the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict | Problems |
|---|---|---|
| `DPLean/Auditing/JointAuditThreshold.lean` | PASS WITH TEXT FIXES | No statement problem. Four minor text points (Section 10) |

The file (1132 lines, SHA-1 `4f454822...`) compiles with exit status 0 and no output. It contains no `sorry`, `admit`, `axiom` or `native_decide`.
Working folder: `scratch/night13/audit_p29_jointthreshold/` (`lpfull.py`, `aux.py`, `aux2.py`, `Test.lean`, `TestAll.lean`, logs, fixed copy).

Notation: `E = exp ε`, `H = exp η`, `D = nδ/r`, `w_i = C(r,i)`, `e_t = C(r-1,t)`.

## 1. The meaning of "pass"

`auditPower M G v` is the average over all `u` of `(M u){ω | v ≤ correctGuesses u (G ω)}`. `correctGuesses` counts the indices with `g i = some (u i)`.
- So passing means at least `r - t` CORRECT guesses. An abstention is not a correct guess.
- An auditor who always makes fewer than `r - t` guesses has power 0. I proved this as a Lean `example`.
- The docstring says exactly this ("even with fewer than `r` guesses"). It also says that "at most `t` errors" is the same event only with exactly `r` guesses. Correct.
- `r - t` is a natural subtraction. Each audit theorem has `t < r`, so it is the true difference and at least 1.

## 2. The value

- Domain: `1/(2^r H) ≤ a ≤ 1/2^r`, `a ≤ c ≤ H a`.
- `b = E c + D/e_t`.
- `F = Σ_{i≤t} w_i min(H a, E^{t-i} b)`, `G = Σ_{t<i≤r} w_i max(a, c/E^{i-t-1})`.
- `score = min(F, 1 - G)`. `jointThresholdValue` is the `sSup` of the score over the domain.

`threshold_isGreatest` proves that the supremum is a maximum, for all natural `r, t`, all real `ε, D`, and `η ≥ 0`. The proof gives a nonempty compact domain and a continuous score.
The `sSup` is therefore not a junk value when `η ≥ 0`. For `η < 0` the domain is empty and `sSup ∅ = 0`; no theorem on the value uses that case.

- `r = 0`: the domain is `1/H ≤ a ≤ 1`, and `r - 1 = 0`. The theorem is true but has no audit meaning. The audit theorems exclude it by `t < r`.
- `e_t > 0` for `t < r`. For `t ≥ r`, `r ≥ 1`, `e_t = 0` and Lean reads `D/0` as 0. Only `threshold_isGreatest` allows this case, and it remains true.
- `E^{...}` is positive, so the other divisions are safe.

## 3. `joint_threshold_upper`

Hypotheses: `ε, η, δ ≥ 0`; `M u` probability laws on any measurable space; `SecretDP ε δ M`; `HospitalSecretDP η M`; measurable fibres of `G`; at most `r` guesses almost surely for each input; `t < r ≤ n`.
Conclusion: the power is at most the score of some pair in the domain, hence at most the named value.
- `η ≥ 0` is not a real restriction. For probability laws the hospital guarantee forces it (take the whole space).
- Not vacuous. In `Test.lean` a mechanism on `Fin 4` with `ε = log 2`, `η = log 5`, `δ = 1/50`, `r = 4`, `t = 1` satisfies all hypotheses and has power exactly `1609/2850`. The theorem is applied to it, and the bound is met with equality.

## 4. Attainment and the normalisation

`thresholdPowers ι r t ε η δ` is the set of powers of all mechanisms with output type `ι → Option Bool` (discrete, finite), the identity auditor, both guarantees with the SAME `ε, η, δ`, and EXACTLY `r` guesses almost surely.
This class is smaller than the class of `joint_threshold_upper`. That makes attainment stronger. The upper bound covers the large class, so the maximum is the same for both. The docstring describes the class correctly.

The attaining mechanism (`threshold_weights`): weight `q(errors)/C(n,r)` on each guess vector with `r` guesses.
- Row sums are 1 (`threshold_average`).
- Hospital: `q_i ≤ H q_j` for all `i, j`, pointwise, hence for all events.
- Patient: the excess is at most `D/e_t` for each pattern. It occurs only for patterns with the changed patient guessed correctly and exactly `t` errors. `threshold_excess` proves that the total is exactly `δ`, not a larger number.
- All sets are measurable in the discrete space.

**The gap of the note and how the file closes it.** The note raised `c` to `H a` and claimed total mass at least 1. That is false. The file does not move `c`. It fixes the shape `p` and uses the clipped law `q_i = max(l, min(h, p_i))` (`threshold_normalize`):
- total of `p` at most 1: keep `h = H a`, raise the floor `l` from `a` to `H a`. The end total is `2^r H a ≥ 1`, by the lower limit of the domain.
- total at least 1: keep `l = a`, lower the cap `h` from `H a` to `a`. The end total is `2^r a ≤ 1`, by the upper limit of the domain.

The intermediate value theorem gives total 1. `threshold_clip` proves that clipping preserves each edge inequality `x ≤ E y + z`. In the first case the passing mass does not fall, so it is at least `F`. In the second case the failing mass does not rise, so the passing mass is at least `1 - G`. This is the referee's repair, applied directly to `p`. It is complete.

Exact rational test of this construction (all inputs, all single flips, all pairs): 1500 random cases with `n ≤ 4`, 350 in the floor branch. Row sums, hospital ratios, hockey-stick excess `≤ δ` and power `≥` score held in every case.
For the referee's counterexample to the note (`r = 3, t = 0, E = 2, H = 4, a = 1/32, c = H a, δ = 0`) the file's construction gives the uniform law, total 1.

## 5. `threshold_four`

- `1609/2850`: the joint value. The formula and the full linear program both give 0.5645614035.
- `min 1 (auditBound 4 4 2 3 (log 2) (1/50)) = 137/225`: the PATIENT guarantee alone, with `m = r = 4`, two values for each secret, `v = 3`. It is the exact capped value of `oneRun_audit_upper` and `oneRun_audit_attained`.
- `jointThresholdValue 4 1 (log 5) (log 5) (1/50) = 25/36`: the HOSPITAL guarantee alone.

The third expression is the exact hospital value, not only an upper bound for it. A pure `η` hospital guarantee implies the patient inequality with `ε = η` and any `δ ≥ 0` (`hospital_implies_patient`). At `ε = η` the patient hypothesis is therefore redundant, and the class is the class of the hospital guarantee alone. I proved this equivalence of classes as a Lean `example`. The value does not depend on `δ`; keeping the same `D` is harmless.
Second method: `H s/(H s + 2^r - s)` with `s = Σ_{i≤t} C(r,i)` gives `25/36`. It agreed with the formula at `ε = η` in 600 random cases (`3e-16`).
The docstring says "the hospital value ... uses `E = H`". This is correct but short; see fix 1.

## 6. `joint_threshold_zero` and `joint_threshold_mono`

- `joint_threshold_zero`: for `r ≥ 1`, `ε, η, D ≥ 0`, the value at `t = 0` is `jointCeil r ε η D 0`. The root by bisection agreed in 400 random cases (`2e-16`).
- `joint_threshold_mono`: monotone in `ε` on `[0, ∞)`. The docstring claims only this.
- Monotonicity in `η` and in `D` (so in `δ`) is also true, by the same nesting argument. I proved both as a Lean `example` from the public theorems. The docstring does not claim it, which is correct.

## 7. Own linear program

All channels from `{0,1}^n` to all guess vectors with at most `r` guesses, no symmetry. Reduction to guess vectors is post-processing and changes neither guarantee.
Events are exact: slack variables `s ≥ K(u,g) - E K(u',g)`, `s ≥ 0`, `Σ_g s ≤ δ` for each input and each single flip. Hospital: one variable `m_g` with `m_g ≤ K(u,g) ≤ H m_g` for all `u`, which is equivalent to all pairs.

| n | (r,t) | cases | largest difference |
|---|---|---|---|
| 1 | all | 140 | 1.1e-16 |
| 2 | all | 420 | 2.2e-15 |
| 3 | all | 840 | 1.7e-14 |
| 4 | all | 80 | 8.7e-15 |

For `n ≤ 3`: `E ∈ {1, 1.5, 2, 4}`, `H ∈ {1, 1.01, 1.7, 3, 5, E^n, 10^4}`, `δ ∈ {0, .003, .02, .15, .6}`. For `n = 4`: 8 settings for each `(r,t)`. Nothing was reduced.

`H ≥ E^n`: the hospital guarantee is inactive when `δ = 0` (joint value equals the patient value, `2e-16`, 500 cases). For `δ > 0` it can still bind, because patient slack permits zero probabilities. At `H = E^n` the joint value was up to 0.78 below the patient value. The file makes no contrary claim.

## 8. Docstring

- Audit choices, results, proof sketch: each sentence agrees with a theorem or lemma. The binomial inequality is `threshold_cross`.
- "Largest" and "maximum" have both directions in Lean.
- Smallest unrejected `ε`: marked "Numerical, not in Lean". My values: patient alone 0.42985; hospital boundary 1.57834; joint 0.71549, 0.47951, 0.44600, 0.43003. All printed digits are correct. The text does not say that `δ = 0` in this paragraph except by "pure"; see fix 2.
- Hospital slack: the text says that it is not covered. Correct.
- Limits: the pair of guarantees, no evidence from group privacy, threshold fixed in advance: all present.
- The sentence on the auditor's own randomness is in the earlier file but not here; see fix 3.

## 9. Prior art

Status: PARTLY KNOWN for the parts, NOT FOUND for the joint threshold value. I agree with the file.
- arXiv 2410.22235v1, Theorem 9: at most `c'` guesses, uniform independent secrets, one `f`-DP guarantee. No second guarantee. The citation is correct.
- arXiv 2305.08846, Corollary 5.4: tail bound with abstentions, one guarantee.
- arXiv 1109.6761v1, Theorem 4.1: pure privacy, whole secret, graph distance, tight construction. The citation is correct.
- arXiv 2509.08704v1, Theorem 3: bounds the probability of at most `u` errors among the released guesses, for independent uniform bits and one `f`-DP guarantee. It is the closest threshold statement that the paragraph does not name; see fix 4.
- arXiv 2612.28090v1 (17 December 2026): optimal pure local channels for testing among several hypotheses. One guarantee, no bit vectors. Not needed in the paragraph.
- arXiv 2612.14300 (abstract): several strata in one run, not two guarantees on one release.
- arXiv listing queries (audit, one run, group privacy, guessing, reconstruction), all entries since 1 November 2026: no joint result.

Depth: a small exact answer. The new part beyond the one-guarantee inequality is the exchange argument with the binomial ratios and the clipping step. The pure case with `t = 0` follows from a known argument.

## Axioms

`threshold_isGreatest`, `threshold_four`, `joint_threshold_upper`, `hospital_implies_patient`, `joint_threshold_realize`, `joint_threshold_attained`, `joint_threshold_zero`, `joint_threshold_mono`: each depends only on `propext`, `Classical.choice`, `Quot.sound`.

Brief: all five targets are proved, with the stated hypotheses. `thresholdPowers` is not in the brief by name; it is a correct way to state the maximum.

## 10. Text fixes (all minor)

Fix 1. Say why `E = H` is the exact hospital value.

Old text:
```text
  inequality with `ε = η` from the pure hospital guarantee.
```
New text:
```text
  inequality with `ε = η` from the pure hospital guarantee. The patient
  guarantee is then redundant, so `25/36` is the exact value for the hospital
  guarantee alone, for any `δ ≥ 0`.
```

Fix 2. Say that the numerical example has `δ = 0`.

Old text:
```text
At five percent with `n = r = 10` and `t = 1`, the patient test alone gives
```
New text:
```text
At five percent with `δ = 0`, `n = r = 10` and `t = 1`, the patient test alone gives
```

Fix 3. Repeat the condition on the auditor's randomness from the earlier file.

Old text:
```text
The results do not cover hospital slack or a threshold selected after observation.
```
New text:
```text
A randomized auditor uses coins independent of the mechanism and the secrets.
These coins form part of the observed release with both guarantees.
The results do not cover hospital slack or a threshold selected after observation.
```

Fix 4. Name the closest threshold bound for one guarantee.

Old text:
```text
Theorem 9. The graph distance argument in arXiv 1109.6761, Theorem 4.1,
```
New text:
```text
Theorem 9. For one guarantee, arXiv 2509.08704v1, Theorem 3, bounds the
probability of at most a fixed number of errors among the released guesses.
The graph distance argument in arXiv 1109.6761, Theorem 4.1,
```

Each old text occurs exactly once. A scratch copy with all four replacements compiles with exit status 0 and no output.

## 11. Not checked

- The web pages were read through a tool that summarises, and only the first 100000 characters of the long ones. No PDF was opened.
- OpenReview, Google Scholar and ePrint were not searched. A search cannot exclude an unindexed note.
- The full program was not run for `n ≥ 5`. Larger `r` rests on the Lean proof.
- The library lemmas imported from the three earlier files were read as statements only. I did not audit their proofs; Lean checks them.
