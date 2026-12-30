# Independent audit of a Lean file, round 13, part p30_recpatient (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The work belongs to round 15; the title and the file name keep the numbering of round 13. The files in `scratch/` (including the reviewer's own check files), the brief, the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict | Problems |
| :--- | :--- | :--- |
| `DPLean/Auditing/RecordPatientAudit.lean` | **PASS WITH TEXT FIXES** | No statement problem. Six text problems: one moderate (T1), five minor (T2 to T6). |

| No. | Line | Severity | Problem |
| :--- | :--- | :--- | :--- |
| T1 | 86-87 | moderate | The sentence on Hybrid-PDP does not say that this paper requires pure record AND user guarantees at the same time. This is the pair of this file. |
| T2 | 28-29 | minor | The text does not say what `h^6` means for the 5% test. |
| T3 | 72 | minor | The record-only number for six patients is known numerically (about 5.04%) and is missing. |
| T4 | 77-80 | minor | "rose by" does not name the comparison (the patient-only test, all guesses correct). |
| T5 | 88-89 | minor | The depth of the cut bound (a few lines) is not stated. |
| T6 | 498, 629 | minor | Two short docstrings say less than the definition and the theorem: `jointPowers` does not name the two guarantees, `ceiling_iff` names only one direction. |

The file compiles with no output. All 15 public theorems use only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `axiom`, `native_decide` or `admit`.

Notation: `n = card ι`, `E = exp ε`, `H = exp η`, `h = H/(1+H)`, `D = copyScale k E`, `c = copyAccuracy k E = 1 - 1/D`.

## 1. Definitions

* `RecordSecretDP ε M`: for every slot pattern `x`, slot `(i,j)` and measurable `S`, `M x S ≤ E · M (x with slot (i,j) flipped) S`. The flip is a negation and `x` is arbitrary, so both directions are included.
* `UserSecretDP η M`: for every `x`, patient `i`, ANY block `a : Fin k → Bool` and measurable `S`, `M x S ≤ H · M (x with block i := a) S`. Partial blocks are included on both sides. This is guarantee (P) of the brief.
* `blockPower M G = 2^{-n} Σ_u M(all slots of patient i equal u_i){G = u}` (`blockPower_eq`). The factor is one over the number of bit vectors.
* `copyScale k E`: `2 E^m` for `k = 2m`, `(1+E) E^m` for `k = 2m+1`. So `c` is the referee's `c_k(E)` and `D - 1` is `L_k`. I proved the two formulas for `c` as Lean examples for `E > 0`.
* `jointPowers ι k ε η`: all values `blockPower N id`, where `N x` are probability laws on the discrete space of guess vectors with BOTH guarantees on the full cube.
* `recordTwo E = min(E(2E-1)/(2(E²+1)), 1 - 3/(4E))`. `pairValue ε η = min(h², h(1 - 1/(2E)), recordTwo E)`.

Zero slots (`k = 0`). There is one input. The record guarantee is empty. `D = 2`, `c = 1/2`, and the cut is `h^{n-1}/2`. The true power is at most `2^{-n}`, and the patient guarantee gives `h ≥ 1/2`, so the cut is true.
The attainment theorems require `k ≥ 1`. The docstring says "any natural `k`" for the cut only. This is correct and not misleading.

The definitions of the guarantees do not ask for probability laws. The theorems ask for them.

## 2. `record_patient_cut`

Hypotheses: `n ≥ 1`; every `M x` is a probability law; each guess fibre is measurable; both guarantees. Conclusion: `blockPower M G ≤ h^{n-1} c`. The parameters are arbitrary reals.

* For `n, k ≥ 1` and `ε < 0` no family of probability laws has the record guarantee (take the whole space). The theorem is vacuous there. The same holds for `η < 0` and `n ≥ 1`, also for `k = 0`. I proved both facts as Lean examples.
* For `k = 0` and `ε < 0` the record guarantee is empty and `c = 1/2` does not depend on `ε`. The statement is true.
* Non-vacuity in Lean: the constant mechanism with `n = 2, k = 3`; the set `jointPowers (Fin 2) 2 (log 2) (log 3)` has the attained greatest element `(3/4)²`, which is an equality case of the cut.
* `endpoint_cut` uses the patient guarantee only between full and empty blocks on audit inputs. The docstring sentence is correct. The record guarantee is still needed on the partial blocks of one patient.

## 3. `ceiling_iff`

Statement: for `n, k ≥ 1` and `ε, η ≥ 0`, `h^n` is the greatest element of `jointPowers` iff `H ≤ D - 1`.

`jointPowers` is formally a smaller class: the output is the guess vector and the guesser is the identity. No generality is lost. `blockPower_mem` puts the power of every audit (any measurable space in any universe, any guesser with measurable fibres) in this set, by post-processing.
`patient_upper` and `record_patient_cut` also hold directly for every such space. So the iff is a statement about all mechanisms.

The construction, by hand. A bit with `t` matching slots has probability `s_t = min(E^t/(1+H), 1/2)` for `2t ≤ k`, and `1 - s_{k-t}` otherwise.
* `k = 2`: `s = (1/(1+H), 1/2, H/(1+H))`. The middle is `1/2` because `E/(1+H) ≥ 1/2` iff `H ≤ 2E - 1`. The ratios are `(1+H)/2 ≤ E` and `2H/(1+H) ≤ (1+H)/2 ≤ E`.
* `k = 3`: `s = (1/(1+H), a, 1-a, H/(1+H))` with `a = min(E/(1+H), 1/2)`. The central ratio `(1-a)/a ≤ E` needs `a ≥ 1/(1+E)`, which is `H ≤ E² + E - 1 = D - 1`. The first ratio is at most `E`. The last one is `H/((1+H)(1-a))`; from `a ≤ E/(1+H)`, `a ≤ 1/2` and `E ≥ 1` it is at most `E`.
* The extreme ratio over all blocks is `H`. One slot changes `t` by one. So both guarantees hold on the full cube with the same `E`, partial blocks included.

I checked all these constraints with exact fractions for `k = 1..8`, 1232 parameter sets. No failure. Example `E = 2`: `k = 2, H = 3` gives `1/4, 1/2, 3/4`; `k = 3, H = 5` gives `1/6, 1/3, 2/3, 5/6`.

At `H = D - 1` the value for `n = 1` is `c`. So the file also attains the one-patient constant.

## 4. `pair_greatest` and `pair_strict`

* `pair_greatest`: for `ε, η ≥ 0`, `pairValue ε η` is the greatest joint power for two patients with two slots. Both directions are proved.
* `pair_strict`: for `ε ≥ 0` and any real `η`, `pairValue` is below `min(h², recordTwo E)` iff `2E-1 < H < min(E², 4E-3)`.
  For `η < 0`: `H < 1 ≤ 2E - 1` and `h < 1/2 ≤ c`. So the value is `min(h², recordTwo E)` and both sides of the iff are false. The statement is true. It compares formulas only, and the docstring says so.
* `Bool` as the type of two patients is a two-element type without extra structure. The choice is harmless.
* The witness: exact fractions on the full cube at 126 pairs (`1 ≤ E ≤ 7`), all rows and all inequalities. No failure. The formula iff: 19866 pairs in exact fractions, `H < 1` included. No failure.
* In Lean: `E = 2, H = 7/2` satisfies the strict inequality.

## 5. `six_patients`

Exact fractions: `(31/51)^5 · 3/5 = 28629151/575042085 = 0.0497862`; this is below `1/20`; `(31/51)^6 = 887503681/17596287801 = 0.0504370` is above `1/20`.

The third conjunct is a statement about the number `h^6` only. The meaning comes from two other theorems: `patient_upper` (it is a ceiling under the patient guarantee alone) and `patient_block_attained` at `η = log(31/20)` (a mechanism with patient factor `31/20` attains it; its record factor is also `31/20`, not `5/4`).
Lean examples in my folder check that such a mechanism exists with power above `1/20`, and that every audit with `E = 5/4, H = 31/20` has power below `1/20`.

The sentence "only the joint test rejects at 5%" is NOT in the docstring. The docstring says that the record-only power is not computed. This is correct.
The record-only number needs a linear program. My own histogram program gives `0.0503535`, equal to the referee's `125000/2482447` to all printed digits. My joint value is `0.0496167`, as the referee has it. Both are numerical and not in Lean.

## 6. Own linear program

All channels on the full cube, `2^{nk}` inputs, `2^n` outputs, no symmetry. Eight values of `E` from 1 to 5. For each, values of `H` below, at and above `D - 1`, up to `1.1 E^k`.

| `(n,k)` | pairs | with `H ≤ D-1` | largest (value - upper bound) | mismatches of the iff | largest difference from the closed form |
| :--- | :--- | :--- | :--- | :--- | :--- |
| (1,2) | 54 | 22 | 3.4e-16 | 0 | 3.4e-16 (`min(h,c)`) |
| (1,3) | 54 | 22 | 4.5e-16 | 0 | 4.5e-16 (`min(h,c)`) |
| (2,2) | 54 | 22 | 1.2e-16 | 0 | 7.8e-16 (`pairValue`, `recordTwo`, `h²`) |
| (2,3) | 54 | 22 | 1.2e-16 | 0 | no closed form claimed |

"Upper bound" is `min(h^n, h^{n-1} c)`. No violation. The strict interval agreed in all 54 pairs for `(2,2)`; 13 of them are inside.

The gains (own histogram program, record parameter `1e-4` above its boundary): 0.0086, 0.0259, 0.0397 for 6, 8, 10 patients. This agrees with 0.009, 0.026, 0.040.

## 7. Docstring and sources

Each sentence agrees with the theorems, except for the text problems above. It says that both guarantees are pure, that the gain is small (marked numerical), and that a rejection concerns the pair. The proof sketch agrees with the proof.

Sources, read as HTML:
* **arXiv 2608.27782v1, Lemma 4.4. KNOWN for one patient.** The largest advantage of a bounded score between data sets at `k` replace-one steps under pure `ε`-DP is `1 - e^{-kε/2}` for even `k` and `1 - 2e^{-(k-1)ε/2}/(e^ε+1)` for odd `k`. It is attained by a mechanism on the copy count. With accuracy `(1 + advantage)/2` this is `c`.
* **arXiv 1905.02383, Theorem 2.14. KNOWN.** An `f`-DP mechanism has the trade-off function `1 - (1-f)^{∘k}` for groups of size `k`. The text after the theorem says that this cannot be improved in general.
* **arXiv 2611.40750v1 (Hybrid-PDP), Definition 4.** It requires two pure guarantees at the same time: a factor `e^{budget of the record}` for adding or removing one record, and `e^{budget of the user}` for adding or removing any subset of one user's records. It gives truncation mechanisms for count, sum and maximum queries.
  I found no audit, no guessing bound and no trade-off bound there; the word "audit" does not occur in the page text that I searched.
  The guarantee is not literally `UserSecretDP`: a replacement of one partial block by an incomparable one is not one step. But full to empty is one step. So, with the largest budgets as `ε` and `η`, it satisfies the hypotheses of `endpoint_cut`, and the cut applies. The present sentence ("simultaneous personal budgets") hides this.
* arXiv 2310.20486v1, Theorem 1 (optimal extension of a binary mechanism from a boundary set of a graph) and arXiv 2305.08846, Corollary 5.4 (one unit, abstentions allowed, approximate guarantee) are described correctly.

New search: web search, and the arXiv interface with ten keyword queries for 1 November to 31 December 2026 (115 different titles; I read all titles and nine abstracts). Nearest: 2612.15603 (auditing `f`-DP, one unit), 2612.14300 (one-run audit by subgroup), 2612.15990 (record grouping and reconstruction), 2609.13499 (user-level audit).
None has two guarantees in one audit. **The joint statement for two or more patients: NOT FOUND.** The cut bound FOLLOWS EASILY from the two known steps. Keyword queries can miss a paper.

Depth: a small exact answer. The cut bound is a few lines.

Against the brief: all five targets are proved. The file proves more than the brief at three points: any real parameters in the upper bounds, `endpoint_cut` as a theorem, and attainment of the record-only value for two patients.

## 8. Text fixes

T1.

Old text:
```text
appears in arXiv 2305.08846, Corollary 5.4. Hybrid-PDP (arXiv 2611.40750v1)
studies simultaneous personal budgets. In the search of 30 December 2026
```
New text:
```text
appears in arXiv 2305.08846, Corollary 5.4. Hybrid-PDP (arXiv 2611.40750v1,
Definition 4) requires pure record and user guarantees at the same time, with a
budget for each record and each user. Its user neighbors add or remove any subset
of one user's records. With the largest budgets as `ε` and `η` this gives the
hypotheses of `endpoint_cut`. We found mechanisms there, but no audit or
guessing bound. In the search of 30 December 2026
```

T2.

Old text:
```text
as the cut for `n = 6, k = 2, E = 5/4, H = 31/20`.
```
New text:
```text
as the cut for `n = 6, k = 2, E = 5/4, H = 31/20`. So six correct guesses reject
the pair at level 5%. They do not reject the patient guarantee alone, because
`patient_block_attained` attains `h^6` with patient factor `H`.
```

T3.

Old text:
```text
The six-patient comparison does not compute the record-only power.
```
New text:
```text
The six-patient comparison does not compute the record-only power. Numerical,
not in Lean: a linear program gives about 0.05035 for it, also above 5%.
```

T4.

Old text:
```text
boundary, the smallest patient parameter retained at 5% rose by about
0.009, 0.026 and 0.040.
```
New text:
```text
boundary and all guesses correct, the smallest patient parameter retained at 5%
is larger than in the test of patient privacy alone by about 0.009, 0.026 and 0.040.
```

T5.

Old text:
```text
we did not find the joint result for two or more patients. The criterion
for attaining the patient ceiling gives a small exact answer.
```
New text:
```text
we did not find the joint result for two or more patients. The cut follows in
a few lines from the two single bounds. The criterion for attaining the patient
ceiling is a small exact answer.
```

T6.

Old text:
```text
/-- Attainable probabilities with discrete guess vectors as outputs. -/
```
New text:
```text
/-- Success probabilities of the mechanisms with both guarantees that release a guess vector. -/
```

Old text:
```text
/-- A product of channels attains the patient ceiling throughout the stated range. -/
```
New text:
```text
/-- The patient ceiling is the greatest joint power exactly in the stated range. -/
```

Check: each of the seven old texts occurs exactly once. A scratch copy with all replacements compiles with no output.

## 9. Not checked

Approximate guarantees, abstentions and allowed errors. The joint optimum for general counts above the threshold. The referee's exact fractions for the linear programs beyond floating-point agreement. The last part of the HTML page of arXiv 2608.27782v1 and later parts of 2305.08846 and 2310.20486. Papers that exist only as PDF. arXiv listings beyond the keyword queries.
