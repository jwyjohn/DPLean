# Independent audit of a Lean file, round 13, part p31_halfsplit (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The work belongs to round 15; the title and the file name keep the numbering of round 13. The files in `scratch/` (including the reviewer's own check files), the brief, the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict | Problems |
| --- | --- | --- |
| `DPLean/Auditing/RandomHalfAudit.lean` | PASS WITH TEXT FIXES | No statement problem. Moderate, lines 69-76: the text does not say that an add/remove claim needs the exchange parameters `(2ε, (1+e^ε)δ)` in `matched_upper`. Minor, line 73: the steps of the paired audit after training are not stated, and the text does not say that the corrected bound can exceed 1. Minor, lines 78-85: the stratified audit 2612.14300v1, the search date and the depth are missing. |

The file compiles with no output. The copy with both fixes compiles with no output. Each old text occurs once.

## Text fixes

### Fix 1 (moderate: the conversion for add/remove claims; minor: the protocol and the size of the bound)

Old text:
```text
Both corrections use the same release. No sharpness claim is made for either
correction or the six candidate channel. The exact ceiling for presence guesses
under exchange privacy is in `FixedCountAudit.lean`. The hospital formula concerns
```
New text:
```text
The factor multiplies a probability, so the corrected bound can exceed 1.
Neither correction needs a new training run. For the paired audit, draw the
bijection after training with fresh randomness that does not use the release.
Give the auditor the unordered pairs and hide the sides. Score at most one guess
for each pair. An exchange is one removal and one addition. Thus add/remove
(ε, δ) privacy on subsets of every size gives exchange privacy with parameters
`(2ε, (1+exp(ε))δ)`. For an add/remove claim use these parameters in
`matched_upper`. At δ = 0 this halves the certified value of ε.
No sharpness claim is made for either
correction or the six candidate channel. The exact ceiling for presence guesses
under exchange privacy is in `FixedCountAudit.lean`. The hospital formula concerns
```

### Fix 2 (minor: prior art, search date, depth)

Old text:
```text
subset retrieval. We did not find the conditioning correction, the six candidate
example, the pairing repair after training or the product formula at positive δ.
```
New text:
```text
subset retrieval. The stratified audit of arXiv 2612.14300v1 uses independent bits.
In the search of 30 December 2026 we did not find the conditioning correction, the
six candidate example, the pairing repair after training or the product formula at
positive δ. The first is a corollary, and the others have short proofs.
```

## 1. The conditioning correction

**`halfPower h M G v`.** It is the sum, over inclusion vectors `u` with exactly `h` true values, of `M u {at least v indices i with G(ω)_i = some (u_i)}`, divided by `C(2h,h)`. "In" and "out" guesses both count. It is the average that the question describes when there are `2h` candidates (`card_balanced`). The definition alone does not require this count; `half_upper` does.

**`half_upper`.** Hypotheses: `2h` candidates, `h ≥ 1`, probability laws on all `2^(2h)` vectors, `SecretDP ε δ` on all vectors, measurable fibres of `G`, at most `r` guesses almost surely for every input, `1 ≤ v ≤ r ≤ 2h`. Conclusion: `halfPower ≤ 4^h/C(2h,h) · auditBound(2h,r,2,v,ε,δ)`. The hypothesis `h ≥ 1` is not used in the proof; it follows from the others. Signs of `ε, δ` are not needed. A Lean example applies the theorem to the six-candidate channel, so it is not vacuous.

**My numbers at ε = 1, δ = 1e-5** (40 digits). `v` is the least count for which the corrected bound is at most 5 %. "Certified" is the `ε` where the bound equals 5 %.

| h | r | v | independent bound | corrected bound | certified ε, independent | certified ε, corrected |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 50 | 20 | 20 | 0.00195 | 0.0245 | 1.822 | 1.142 |
| 50 | 100 | 85 | 0.00351 | 0.0440 | 1.257 | 1.010 |
| 500 | 200 | 166 | 0.00080 | 0.0318 | 1.267 | 1.025 |
| 500 | 1000 | 774 | 0.00111 | 0.0439 | 1.105 | 1.003 |
| 2500 | 1000 | 779 | 0.00055 | 0.0485 | 1.132 | 1.001 |
| 2500 | 5000 | 3760 | 0.00052 | 0.0465 | 1.055 | 1.001 |

The corrected bound is therefore non-trivial. It is above 1 at thresholds where the independent bound is just below 5 %: 0.55, 1.84 and 4.23 for `h` = 50, 500, 2500 with all candidates guessed (`v` = 81, 755, 3708). The certified `ε` at these thresholds falls from 1.014, 1.003, 1.001 to 0.783, 0.903, 0.947.

**Against the exact fixed-count ceiling.** Presence guesses only. The add/remove guarantee is converted to exchange `(2ε, (1+e^ε)δ)`.

| h | r | v | corrected at ε = 1 | converted exact ceiling at ε = 1 | certified, corrected | certified, converted exact |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 50 | 10 | 10 | 0.549 | 0.226 | 0.298 | 0.600 |
| 50 | 50 | 45 | 0.0393 | 0.000112 | 1.028 | 1.563 |
| 500 | 100 | 87 | 0.0330 | 0.489 | 1.036 | 0.771 |
| 500 | 500 | 396 | 0.0423 | 0.000124 | 1.006 | 1.202 |
| 2500 | 500 | 401 | 0.0445 | 1 (cap) | 1.009 | 0.668 |
| 2500 | 2500 | 1902 | 0.0485 | 0.000232 | 1.001 | 1.101 |

Neither method is always better. With `r = h` the factor is larger by a factor of about 200 to 350 in probability, and by 0.1 to 0.5 in `ε`. With `r = h/5` and `h ≥ 500` the conditioning correction is better, because the conversion doubles `ε`. The converted ceiling is exact for the exchange guarantee, not for add/remove.

**All-channel programs (δ = 0 or 0.05, h = 1, 2, 3, all candidates guessed).** No violation. In one case the factor is nearly reached: `h = 3`, `e^ε = 6/5`, `v = 6` gives 0.083721, the corrected bound is 0.084276, the independent bound is 0.026336. For small `v` the corrected bound is above 1.

**`half_factor_sqrt`, `half_factor_linear`.** Both hold numerically for each `h` from 1 to 10000. Equality holds at `h = 1`. The ratio to `2√h` tends to `√π/2 = 0.8862`. Values: 12.5645, 39.6432, 88.6271 for `h` = 50, 500, 2500; `√(πh)` gives 12.5331, 39.6333, 88.6227. The docstring numbers are right.

## 2. The six-candidate channel

Inputs are all 64 Boolean vectors on `Fin 6`. Outputs are the 20 balanced vectors. For a balanced input the true vector has mass 6/101 and each other one 5/101. For any other input the law is uniform (1/20).

- Before normalisation the row sums are `6/5 + 19 = 101/5` (balanced) and 20 (others). In Lean the weights are already divided, and each row sums to 1. My exact enumeration agrees.
- The largest ratio over all outputs and all 64 × 64 input pairs is exactly 6/5. Thus `SecretDP (log(6/5)) 0` holds on all inputs. The third conjunct is the stronger statement for any two inputs and every event.
- All six guesses are made (three "in", three "out"). At least six are correct exactly when the output equals the input. `halfPower 3 M tripleGuess 6 = 6/101` is this probability under the uniform half.
- `auditBound 6 6 2 6 (log(6/5)) 0 = (6/11)^6 = 0.0263361`. It is the exact independent-bit maximum for six correct of six guesses (`auditBound_all`, `oneRun_audit_attained`). There is no normalisation mistake: with independent fair bits the same channel succeeds with probability 15/808 = 0.0186, below the bound.

The channel is not the worst case (add/remove maximum 8.372 %, my program). The docstring makes no sharpness claim. This is correct.

## 3. The matching repair

- `Pairing ι`: maps `p` with `p(p(i)) = i` and `p(i) ≠ i`, that is, perfect matchings.
- `pairLabels p`: from each pair, the endpoint that is earlier in a fixed enumeration.
- `sideBits p S`: for each label, whether it is in `S`.
- `chosenHalf p b`: from each pair, the label if the bit is true, otherwise its partner.
- `pairedMean h F`: the average of `F(matching, S)` over all `h`-sets `S` and all bijections from `S` to its complement, with the direction forgotten.
- `pairedPower h M G v`: this average of the probability under `M S` of at least `v` correct side guesses by `G p`.

**`pairing_law`.** Yes. It equates the expectation of every real function of (matching, side bits) in the two experiments. On a finite space this is equality of joint laws. My enumeration for `h` = 1, 2, 3 finds 1, 3, 15 matchings and 2, 12, 120 atoms, each reached once.

**`matched_upper`.** The conclusion is the independent-bit bound with `h` secrets and the same exchange `(ε, δ)`. Changing one bit is exactly one exchange in one pair (`pair_private`).
- `hε` and `hδ` are not essential. My Lean example proves that `δ ≥ 0`, and the inequality for an unchanged bit, follow from `ExchangeDP` and the probability laws when one exchange exists. This is always so here, because `h ≥ 1`. They are harmless.
- `G` depends on `p` and `ω`. Its type gives no access to the sides. This is the correct information pattern. `M S` does not depend on `p`, so the matching is drawn independently of the release given `S`.
- A Lean example instantiates the theorem for `h = 3`. All-channel programs for `h = 2`, all guess rules that depend on `p`, `r` = 1, 2: the bound is reached for `r = 1`; for `r = v = 2`, `e^ε = 3`, δ = 0 the maximum is 0.4773 and the bound 0.5625. No violation.
- Text: the docstring does not state the protocol or the conversion for add/remove. Fix 1 adds both.

## 4. Several hospitals

- `Quota`: `n, h` with `0 < h < n`. `Roster q`: one subset of `Fin n_j` for each hospital. `rosters q`: rosters with `h_j` patients at each hospital `j`.
- `QuotaDP`: for each valid roster, each hospital, and each exchange inside this hospital, the `(ε, δ)` inequality for every measurable event. The other hospitals are fixed. The pair `(ε, δ)` is the same for all hospitals.
- `recoveryPower`: the average over valid rosters of the probability that every set is recovered.
- `quotaBound = δ + (1-δ)/∏ Z_j`, `Z_j = Σ_{t=0}^{h_j} C(h_j,t) C(n_j-h_j,t) e^{-εt}`. This is the referee's formula.

**My linear programs.** Over all channels, without symmetry: 124 programs. Sites: all pairs from (2,1), (3,1), (4,2), and three sites (2,1). `e^ε` in {1, 1.5, 2, 4}, δ in {0, 0.01, 0.05, 0.3, 1}; for (4,2)+(4,2) only four settings. The largest difference is 5e-16. Example (4,2)+(2,1), `e^ε = 2`, δ = 0.05: 0.244872.

**Edges.** At `δ = 1` the bound is 1, and a full reveal reaches it. For `δ > 1` the upper bound is still true, but it is at least 1. For an empty family of hospitals both sides are 1. The docstring range for "maximum" (`ε ≥ 0`, `0 ≤ δ ≤ 1`) agrees with the two theorems.

## 5. The docstring and the papers

**Wording.** A program compared the paragraph on 2506.15349v1 with the referee's paragraph, with line breaks removed. They are identical word by word, including the last two sentences. No replacement is needed. The preceding text gives the place (no theorem number) and says that the percentages are numerical.

**Pages, in my words** (read through a page tool that answers questions about the HTML).
- 2506.15349v1: Algorithm 1 includes a random half of exactly `m/2` canaries. Section 2.1 calls the partition "exactly equivalent" to the set design of Mahloujifar et al. at `K = 2`. Algorithm 2 takes one uniform member from each set. The neighbouring relation is not made explicit. The estimates come from the Steinke et al. and Mahloujifar et al. procedures and their maximum; no theorem number is given.
- 2507.15836v1: Section 2.1.2 describes probability 1/2 in the text, while the algorithm splits into two equal sets. Section 4 says that the canaries are split in half instead of sampled with probability 1/2. The bound is its Theorem 1, from Steinke et al., for uniform independent signs. The page does not discuss the difference. The docstring only says that this work uses a half split. This is right.
- 2305.08846v1, Appendix A: fixed pairs before training, one fair bit for each pair, replacement privacy, and the conversion `(2ε, (1+e^ε)δ)`. The docstring is right.
- 2410.22235v1, Theorem 9: uniform product secret, sets fixed before training. The docstring is right.
- 1109.6761v1, Theorems 6.1 and 6.2: pure privacy, uniform prior, distance-regular or VT+ graphs, tight. The docstring is right.
- 2501.13278v1, Theorem 1: subset retrieval with fixed size; bounds on δ. The docstring is right.

**Required points.**

| Point | In the docstring? |
| --- | --- |
| Target (i) is a corollary by conditioning | Yes |
| Factor about `√(πh)`, marked numerical | Yes |
| Exact exchange ceiling is in `FixedCountAudit.lean` | Yes |
| The repair halves the certified parameter for add/remove | No. Fix 1. At δ = 0 it is exactly half; for δ > 0 the δ changes too |
| Numbers not in Lean are marked | Yes |

Each other sentence on a theorem agrees with the Lean statement.

## 6. Prior art

I searched the web and the arXiv search pages for half splits, fixed size, conditioning factors, matching after training, stratified and blocked designs, and exact recovery of subsets. I read the parts of two arXiv search listings that cover November and December 2026, by title and abstract.

| Part | Status | Depth |
| --- | --- | --- |
| Conditioning correction | FOLLOWS EASILY; statement NOT FOUND | corollary, a remark |
| Six-candidate example | NOT FOUND; the general effect is in `twoPatient_gap` | small example |
| Matching after training | PARTLY KNOWN (fixed pairs before training: Appendix A of 2305.08846v1); the later matching NOT FOUND | short, useful in practice |
| Several hospitals, δ = 0 | PARTLY KNOWN (graph argument of 1109.6761v1) | easy |
| Several hospitals, δ > 0 | NOT FOUND | small exact answer, short proof |

Near works: 2612.14300v1 (stratified audit, independent fair coins, Bonferroni; no quota and no recovery formula), 2605.27292, 2501.17750 and 2509.08704 (independent coins), 2612.15603 and 2610.27021 (abstracts only; no such design is mentioned).

## 7. Lean checks

The single-file check gives no output. There is no `sorry`, `axiom`, `native_decide` or `admit`. All 15 public theorems use only `propext`, `Classical.choice`, `Quot.sound`. The test file `AxiomsTest.lean` in the audit folder also has the three examples named above.

Against the brief: all four targets are complete. The file proves more than the minimum: the bound `2√h`, `matched_upper`, and the hospital value for any finite family with attainment.

## 8. Not checked

- Experiment code of the two papers with a half split. PDFs, OpenReview, ePrint, Google Scholar and citation lists.
- Full text of 2610.27021 (no HTML page) and 2612.15603. The last parts of the long pages 2605.27292, 2509.08704 and 2501.17750.
- The full monthly arXiv lists. The search pages were cut by the tool after the entries of November.
- Linear programs are in floating point. `half_upper` with abstentions, and `matched_upper` for `h ≥ 3`, were not tested by a program.
- The referee's table of realistic excess sizes was not repeated.
