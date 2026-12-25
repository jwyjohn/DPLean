# Independent audit of the Lean files, round 11, part e7 (Claude Opus 5.6, 25 December 2026)

> Note for this repository: this is the text of the review; in some reports a remark about local working files is shortened. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

Scripts and logs of this audit: `scratch/night11/audit_e7/`. No project file was changed. No `lake build`, no PDF, no git write.

## 0. Verdict

| File | Verdict | Problems |
|---|---|---|
| `DPLean/Correlated/ErrorFeedbackRelease.lean` | **PASS WITH TEXT FIXES** | No statement problem. 3 moderate text problems (M1 to M3), 7 minor (m1 to m7) |

The negative claim holds. The Lean statements model Algorithm 2 and Theorem 3.7 as printed in 2311.14632v2. No hypothesis of the printed theorem excludes the example.
No version after v2 exists (the v3 address gives 404).

| No. | Lines | Severity | Problem |
|---|---|---|---|
| M1 | 19-21 | moderate | "For a raw excess h ≤ 1/4 we know no violation" is out of date. A two-sided version of the example gives δ(8) = 0.012 at h = 1/4 (numerical) |
| M2 | 71-74, 95-96 | moderate | The file does not say that the printed proof uses conditions (Lemma A.10) that the GPT-2 example does not satisfy. It also does not say that the family with B = T satisfies them. This is the strongest defence of the paper, and the file has the answer to it |
| M3 | 97 | moderate | "For its experiments the paper prints a separate noise formula (Appendix C.4)" is not in the paper. C.4 gives it for an automatic version. The paper does not say which noise the experiments used |
| m1 | 9 | minor | The formula for G' is not in Theorem 3.7 or in Theorem 3.6 of v2. It is in Appendix A |
| m2 | 13-16 | minor | The text does not say directly that the example is constructed for this purpose |
| m3 | 14, 94 | minor | The limit "nothing about the last model alone" is honest, but a simple numerical fact is missing: with a large last step size the last model alone is enough |
| m4 | 18 | minor | "What stays valid: Theorem 3.6" sounds like a check of Theorem 3.6. The file did not check it |
| m5 | 44-45 | minor | "not (8, δ')-close for each δ' < 11/100" has two meanings |
| m6 | 83 | minor | C₁ = C₂ = 1 is in the table of choices, but without the relation to the paper |
| m7 | 101-105 | minor | The list of searched pages can be longer. The OpenReview page has a bot check |

## 1. Replacement texts

**M1, lines 19-21** (from "For a raw excess"):
> The example of this file gives no violation for a raw excess `h ≤ 1/4` at these parameters (numerical: for `h = 1/4` the exact formula for the last step gives `δ(8) = 1.7 · 10⁻⁸`). This is a limit of the example, and not a guarantee. If the special record has the raw gradient `2 - h` in one data set and `2 + h` in the other, then the stored shift is `2 k h/B`, and the same formula gives `δ(8) = 0.012` for `h = 1/4` (numerical, not in Lean).

**M2, new text after line 74**:
> The printed proof also uses a lemma on the subsampled Gaussian mechanism (Lemma A.10) with conditions on the noise and on the Rényi order. For the clipped gradients it asks for `σ₁ > 8 C₁/B` (printed with the symbol `σ`). The same condition for the error term is `σ₁ > 8 G'/B`. The theorem does not state these conditions. The GPT-2 example with `h = 10` satisfies the first one, but not the second one (`σ₁ = 0.018`, `8 G'/B = 0.088`). The family of `eventually_not_private` satisfies all of them for large `T` and each fixed order, because `σ₁ B` grows as `√T` (by hand, not in Lean). So these conditions do not repair the theorem. Example: for `T = B = 2000`, `N = 10000`, `ε = 2`, `δ = 10⁻⁵`, `h = 1`, the values are `σ₁ = 0.129` and `8 G'/B = 0.008`, and the exact formula for the last step gives `δ(2) = 0.16` (numerical).

**M3, line 97**:
> * Appendix C.4 of the paper prints another noise value, `σ₁ = √(96 T log(1/δ)) C/(N ε)`, for an automatic version with `C₁ = C₂ = C`. The paper does not say which value its experiments use. This file is about Theorem 3.7 only.

**m1, line 9**: after "`G' = max {0, G + σ - C₁}`" add
> (the theorem refers to Theorem 3.6 for `G'`; the formula is in Appendix A)

**m2, line 13**: replace "but the losses are our own example, and not a language model" by
> but the losses are a constructed worst case, and not a language model

**m3, line 94**:
> * The file has no statement for the last model alone. (Numerical, not in Lean: if the last step size is `100`, which the theorem permits, then the last model alone shows almost the same divergence.) The file has no statement about normalisation in the place of clipping.

**m4, line 18**: replace "What stays valid: the convergence theorem of the paper (Theorem 3.6) is not concerned." by
> What this file does not touch: the convergence theorem of the paper (Theorem 3.6).

**m5, lines 44-45**: replace the second sentence by
> So there is no `δ' < 11/100` for which they are `(8, δ')`-close.

**m6, line 83**:
> | Dimension one, `C₁ = C₂ = 1`, `C = B C₂` | Our choice, PERMITTED. The GPT-2 experiments also use `C₁ = C₂ = 1`. The noise is the same for each `C ≥ B C₂`, because the minimum is `G'²`. Theorem 3.6 asks for `C₂ ≥ 3 C₁ + σ/B`, but Theorem 3.7 does not. (Numerical: `C₂ = 3.01` with ordinary gradients `4.01` gives `δ(8) = 0.54`.) |

**m7, line 104**: add
> 2511.08841, 2601.15061 and 2610.32175

and, in line 105, "The OpenReview page has a bot check, so it was not read."

## 2. Compile and axioms

- The file compiles with no output (copy with `#print axioms`, 23 s). 15 main theorems: only `propext`, `Classical.choice`, `Quot.sound`.
- No `sorry`, `axiom`, `native_decide`, `admit`. No scratch names, local paths or "new/novel" in the text.
- SHA-256 of the audited file: `a1656e38270732e73a9643e367b3e2eed9fb581f7f3d609310030561efd73fad`.

## 3. Question (a): word-by-word comparison with v2 (HTML)

| Item | Paper, v2 | Lean | Result |
|---|---|---|---|
| Order | line 5: v from x^t, e^t; line 6: x^{t+1}; line 7: e^{t+1} with the gradients at x^t | `efStep` uses the old state in all three | equal |
| Divisor | 1/B for the clipped sum and for the raw sum | `(1/B)` in both | equal |
| Noise | only in x; not in e | `w` only in `x` | equal |
| Start | e⁰ = 0 | `⟨x₀, 0⟩` | equal |
| Clip | min{1, C/‖v‖}·v | `clip` (value 0 at 0) | equal |
| Noise formula | σ₁² ≥ 32·T·G̃·log(1/δ)/(N²ε²), G̃ = C₁² + 2·min{C², G'²} | `printedVar 32`, `sensitivityTerm` | equal |
| G' | "defined in Theorem 3.6"; v2 has it in Appendix A.1 and in Lemma A.6: max{0, G+σ−C₁} | `rawResidual` | equal, see m1 |
| Thresholds | 0 < C₁ ≤ C₂ ≤ C/B, B/N ≤ 1/5 | same | equal |
| T, ε, δ, step sizes | no condition | T > 0, ε > 0, 0 < δ < 1, η > 0 | Lean asks for more, so its negation is stronger |
| Assumption 3.4 | variance ≤ σ²/N; the text derives ‖∇f − g_i‖ ≤ σ for each i | `variance_le` with σ²/N; `dev_le` | equal |
| Assumption 3.5 | G = sup ‖∇f‖ of the average gradient; no bound on single gradients | `grad_le` on `meanGrad` | equal |
| Neighbours | Definition 2.1: differ in one sample. Proof: one sample is added | replacement | the definition; the proof differs (see Section 4) |
| Sampling | "Randomly draw minibatch", size B. Proof: each element independently with p = B/N | uniform sets of size B | the text; the proof differs (see Section 4) |
| Observer | proof: 𝓗^t = {x⁰, …, x^t}. Section 3.2: the sequence x^t is released, e^t is not | `transcript` = x⁰, …, x^T | equal |

**Is a hypothesis missing in `PrintedGuarantee`? No.** Searched for: a relation of ε to T·B²/N² (it is in Theorem 2.3 for clipped SGD, not in 3.7), a bound on raw gradients (the paper says that the bounds can be arbitrarily large), a bound on e, a lower limit for T, C₂ ≥ 3C₁ + σ/B (only in Theorem 3.6 and Corollary 3.8). None is in Theorem 3.7 or in its appendix copy, Theorem A.3.
**Only in the proof:** the conditions of Lemma A.10. See M2. The paper prints the noise condition with the symbol σ and only for the clipped gradients. The condition 8G'/B for the error term is my reading: the same lemma with the sensitivity 2G'/B.
In v1 the same theorem has the number 3.8 and the same formula.

The instance is exact: G = 2 + h/N is the largest average gradient of the two data sets. σ = h is a little larger than the smallest permitted σ, h√(1−1/N). So the example gets slightly more noise than the theorem asks for.
Junk values: N = 0 makes B/N = 0, but then no neighbours exist. No false positive.

## 4. Question (b): readings

| Reading | Result (numbers from my scripts) |
|---|---|
| As printed, all iterates, fixed batch size, GPT-2, h = 10 | fails: δ(8) = 0.685; Lean: ≥ 0.11 |
| Last model alone, step sizes free | fails with last step size 100: gap 0.679 for one event |
| Last model alone, constant step size | not tested |
| All iterates, constant step size 1 | fails: gap 0.549 for one event |
| One record added in place of replaced, fixed batch size | fails: gap 0.678 |
| C₂ = 3.01 ≥ 3C₁ + σ/B | fails: δ(8) = 0.54 |
| Strict Poisson, all iterates | fails for h = 100 (≥ 1.4e-5) and h = 150 (≥ 1.3e-3). My test finds nothing for h = 50. This agrees with "about 100 C₁" in line 93 |
| C.4 formula, C = 1 | noise 0.0020 in place of 0.0184. Smaller, so the same example fails more |
| Raw gradients with norm ≤ C₁ | the error state is 0. For one replacement example (−C₁ against +C₁) the printed noise at the GPT-2 parameters is sufficient, with a large margin |
| Theorem plus the conditions of Lemma A.10 for both terms | the GPT-2 example is excluded, but the family with B = T is not (M2) |

I found no reading that makes the theorem right for all its parameters. The wording "the inequality as printed fails for these parameters" is supported. N, B, T, ε, δ, C₁, C₂, C are named exactly. The value h = 10 is missing in lines 10-11; add "and the raw excess `h = 10`".

Side remark, not needed for the file: the printed conversion also loses a constant. The proof gets the RDP bound αε²/(2L) with L = log(1/δ). Then αε²/(2L) + L/(α−1) is larger than √2·ε for each α.

## 5. Question (c): the model, tested by simulation

`sim.py`: Algorithm 2 with explicit data, explicit batches without replacement and per-record gradients.

- GPT-2 parameters, h = 10, 6 literal runs for each data set: v^t = 2 for 1 ≤ t ≤ T−2 in both worlds (difference 0). The last shift is min(K·h/B, 1) up to 3e-15. e^{T−1} = K·h/B.
- 400,000 runs with the same law (all ordinary records are equal, so only the participation is random): event probability 0.6980 ± 0.0007 (exact mixture 0.6992). Gap at ε = 8: 0.677 ≥ 0.11.
- Small cases (N = 20, B = 4, T = 8) and (N = 12, B = 3, T = 4): 4000 literal runs each, no violation of the shift formula on good paths. The event gaps 0.788 and 0.557 are above the lower bounds 0.722 and 0.484 of `hockeyStick_release_ge`.
- All printed numbers are reproduced: 1.7e-8, 2.6e-3, 0.109, 0.685; control 2.2e-12; σ₁² ≤ 3.396e-4. P(K ≥ 8) = 0.781 (Lean: ≥ 0.476).
- `rate`, `batchLaw`, `map_participations`: correct. `hockeyStick ε P Q` and `Indist` have opposite argument orders; the file uses them correctly.

**The new variant behind M1.** Store phase: ordinary raw gradient 2 + h/B; special record 2 + h/B ± h. Release phase: all raw gradients are 1. G = 2 + h/B + h/N, σ = h. The error state stays ≥ 1 in both worlds, because K_t ≤ t. The last shift is 2Kh/B. Literal runs confirm this.

| h | largest raw gradient | σ₁ | δ(8) |
|---|---|---|---|
| 0.15 | 2.15 | 0.00226 | 1.5e-5 |
| 0.20 | 2.20 | 0.00233 | 1.3e-3 |
| 0.25 | 2.25 | 0.00240 | 0.012 |
| 0.50 | 2.50 | 0.00277 | 0.30 |

So at the GPT-2 parameters a raw gradient of about 2.15·C₁ is enough.

## 6. Question (d): is the example realistic?

- The text says that the losses are "our own example, and not a language model", gives the limit 12·C₁ (that is 2 + h, not 10), and says "nothing about a trained model". This is sufficient. "Constructed worst case" is clearer (m2).
- The step size 1 in step T−3 looks artificial. It is marked as permitted. A constant step size also works (Section 4).
- C₁ = C₂ = 1 is in the table of modelling choices (m6).
- The GPT-2 runs of the paper use an AdamW variant, not Algorithm 2. The limit in line 98 covers this.

## 7. Question (e): earlier work

**NOT FOUND.** Searches on 25 December 2026: arXiv listing (DiceSGD; error feedback with differential privacy; clipping bias with differential privacy, 12 results up to November 2026), seven web searches, the README and the issue list of the public code (titles only).
Pages searched for remarks on this algorithm: 2511.08841, 2610.32175, 2601.15061, 2404.10995, 2502.13482, 2502.11682, 2305.18929, 2609.27658, 2502.17772.
- 2511.08841 and 2610.32175 say that the method needs more noise. They do not question the analysis.
- 2404.10995 and 2601.15061 use the method and refer to the paper for privacy.
- The README has an open task: update the calculation of the noise multipliers. It gives no reason.

Not read: OpenReview (the page shows a bot check; I stopped there), the ICLR version (PDF only), Google Scholar. A reviewer may have asked about this point.

## 8. Question (f): `eventually_not_private`

Clear and correct: for each c, ε > 0 and δ, δ' in (0, 1), for all large T, with B = T, N = 5T, h = 1, the transcripts are not (ε, δ')-close. `eventually_hockeyStick_ge` gives a divergence of at least r for each r < 1. `not_printedGuarantee_const` is exactly "no constant c > 0 in the place of 32".
Facts for the reader: B/N = 1/5 is the largest permitted rate; T(B/N)² = T/25 grows; raw gradients are at most 3. Check of one member (T = B = 2000, ε = 2, δ = 1e-5): exact 0.161, simulation 0.160.

## 9. Not checked

- The claim about the noise formula in the public code (line 98): I did not find the file at the addresses that I tried. The referee report says that it was read.
- The Poisson result only for one test statistic. The last model alone with a constant step size. Normalisation in place of clipping.
- The variants in Sections 4 and 5 are numerical. They are not in Lean.

## Summary

Verdict: PASS WITH TEXT FIXES. The Lean statements are faithful to Algorithm 2 and Theorem 3.7 of v2 (the latest version). `PrintedGuarantee` contains every hypothesis of the printed theorem, and asks for a little more. The negation is proved with standard axioms only. My literal simulation agrees with the shift formula and with all printed numbers.
The failure also holds for an added record, a constant step size, C₂ ≥ 3C₁ + σ/B, and the last model alone with a large last step size (numerical).
Moderate text problems: (M1) "no violation known for h ≤ 1/4" is out of date: a two-sided example gives δ(8) = 0.012 at h = 1/4. (M2) The proof uses conditions of Lemma A.10 that the theorem does not state. The GPT-2 example does not satisfy the one for the error term. The family with B = T satisfies all for large T, so the conditions do not repair the theorem. The file must say this. (M3) The paper does not say that Appendix C.4 is the noise of its experiments.
Earlier work: not found. OpenReview was not readable (bot check).
