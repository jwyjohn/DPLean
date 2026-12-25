# Independent audit of the Lean files, round 12, part a7 (Claude Opus 5.6, 25 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper or reads the code of a public program, the comparison is the reviewer's reading; a person should compare it with the source before any outside use. This repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict |
|---|---|
| `DPLean/Noise/ExpertCapacity.lean` | **PASS WITH TEXT FIXES** (0 serious, 2 moderate, 4 minor). No statement problem. |

Audited version: MD5 `4d223dd63656e4c93aec5a14bbf6b3f1`. Items are found by the quoted text.

## Problems and replacement text

**P1, moderate, section "Limits", first bullet.** Text: "With few experts it is only an upper bound." This is false as a general sentence. With one expert, `k = T = M = n = 1`,
the bound `3 C` is attained; this is `abs_oneExpert_change` of the same file. With three experts, `k = T = 1`, `M = 2`, `n = 4`, my search attains `9 C`; the theorem needs four.
Replace the first two sentences of the bullet by:
> The value of `isGreatest_change` is proved only for enough experts. With fewer experts the theorem gives only the upper bound, and the largest change can be smaller.

The numerical sentence after it is correct. Keep it.

**P2, moderate, "Rule for a practitioner" and the sentence on the public implementation in the introduction.** Text: "Count the capacity for each record, or use no capacity. Then the capacity does not couple the records."
This is not true if the capacity for each record is computed from the padded length of the batch, or if padding places take capacity before real tokens. Then the longest record of the batch changes the others.
`norm_perRecordSum_insert_sub_le` excludes this: `route`, `key` and `cap` are the same for both batches. Replace by:
> Count the capacity for each record, or use no capacity. The capacity must be a public constant or a function of the own record, not of the padded length of the batch. Padding must not take places
> before real tokens. Then the capacity does not couple the records.

In the introduction, replace "Then one added record changes the sum by at most `C`." by:
> If a record is one sequence and there is no other coupling, one added record then changes the sum by at most `C`.

**P3, minor, "The results", bullet `isGreatest_change_oneLayer`, and its docstring.** "at least `2 k` experts": the theorem is for `N k` experts with `N ≥ 2`, so only for multiples of `k`. Replace by "one layer and `N k` experts with `N ≥ 2`".

**P4, minor, docstring of `isGreatest_change`.** The section on the model and the limits say plainly that routers and gradients are free. The docstring of the theorem does not. Add at the end:
> The routers and the gradients are free functions. In the example an affected record has opposite gradients in the two batches. The theorem does not say that a trained network does this.

**P5, minor, "Earlier work".** The dependence through a balancing loss is also known. Add:
> * The dependence between examples through a load-balancing loss: KNOWN (arXiv 2512.03238, Section 7.3).

**P6, minor, "Limits", third bullet.** "A typical step can move the sum much less." is not a theorem. Add "(not in Lean)".

## 1. Compile and axioms
A copy of the file with 20 `#print axioms` lines gave no error and no warning. Only `propext`, `Classical.choice`, `Quot.sound` appear. No `sorry`, `axiom`, `native_decide`, `admit`.

## 2. The model
- `route` and `key` depend on the layer, the own record, the slot and the own earlier served bits. `cap` depends on the layer and the expert. The docstring says this.
- `Served` counts requests with a strictly smaller key at the same expert. With different keys this is "the first `κ` requests". `requests` counts over the whole batch.
- `hist` uses the served bits of the earlier layers. `clippedSum` uses `grad r (own history)`. The hypothesis "function of the own record and of its own served bits" is in the table and in the docstring.
- `affected` compares histories, not routes. An unaffected record has the same routes and the same gradient. This is correct.
- The model is honest for a deterministic step with fixed parameters. It is free: arbitrary routers and gradients. So "attained" is about the model class. The file says that no trained network is shown.
- No junk value is used. `M = 0` gives `C`. `clip` at the zero vector is `0`.

## 3. Statements and numerical tests (my own programs)
| Test | Result |
|---|---|
| window lemma, 200 000 random cases | 0 violations, also for the stronger bound `max(\|X\|, \|X'\|)` |
| layer step, recursion, added record, replaced record; 60 000 random nets, `M ≤ 3`, `k, T ≤ 2`, up to 7 experts, 1 to 14 old records, three kinds of keys, empty slots | 0 violations; random gradients in dimension 2 also stay below the bound |
| example of `isGreatest_change`, built again from the proof text with `N = (2kT+1)^(M-1) + 1`; `k, T, M ≤ 3` | 562 cases, all equal to `min(2n+1, (2kT+1)^M)` |
| one layer, `k = T = 1`, two old records, 1 to 3 experts | `3 C` |
| two layers, `n = 4`, all routings, position order, all places of the new record, all capacities 0 to 5 | 2 experts `7 C`; 3 experts `9 C`; 4 experts `9 C` |
| the same with a free order in layer 2 | 2 experts `7 C`; 3 experts `9 C` |
| `isGreatest_balance`, search over load vectors, `n` = 1, 2, 3, 5, 20, 1000 | equal to the formula; 2.411802 for `n = 1000` |
| 20 000 random sets of full matrices and loads | at most 0.982 of the formula; the explicit example gives equality |
| the two inequalities of the proof sketch for the balance term, 100 000 cases | 0 violations |
| loader, 1 000 506 exhaustive cases and 200 000 random cases, records followed by name | 0 violations; the bound is attained for `W = jℓ ≥ L` in the tested range |

- The set of `isGreatest_change` contains all models with this key type, exactly `k` different experts for each token, one common capacity, and any gradient. The upper bound holds for each key type. The number of experts is `N k`.
- The loader takes a prefix of the old records. So the difference of the counts is the number of old records that are pushed out.
- `norm_ownState_insert_sub_le` covers a capacity that is a function of the own record. `norm_perRecordSum_insert_sub_le` covers one capacity table for all records.
- No hypothesis is equivalent to a conclusion. All hypotheses are satisfiable; the examples show it.

## 4. Papers and programs (HTML pages)
- **2402.05526v1**: fixed capacity for each expert, position order, all first choices before second choices, one input changes another input. No privacy theorem, no bound on the number of affected inputs. The file agrees.
- **2410.22884v1**: expert-choice routing, leak of a prompt through dropped tokens, ties by position. No bound on the number of affected inputs. The file agrees.
- **2512.03238v2** (9 July 2026; also seen in v1), Section 7.3: names balancing losses, capped routing and BatchNorm as dependences between examples, and prefers uncapped routing. No number. The file agrees.
- Two public programs, read as source text on 25 December 2026: one counts for each sequence with a constant from the configuration; one counts for each group of tokens and computes the capacity from the group size. The file agrees.
- The file says that no printed privacy statement fails. It names no program.

## 5. Search
Two web queries gave no source for the formula `C min(2n+1, (2kT+1)^M)` or for the balance value. A recent paper on hiding routes (arXiv 2612.10721, abstract only) is about inference and not about capacity.

## 6. Not checked
- The first two papers were read through a tool that extracts text. Only Section 7.3 of 2512.03238v2 was read directly.
- `M ≥ 3` with few experts was not searched exhaustively. No trained network was run.
- No citation graph was searched.
