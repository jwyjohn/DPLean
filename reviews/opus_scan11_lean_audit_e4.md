# Independent audit of the Lean files, round 11, part e4 (Claude Opus 5.6, 25 December 2026)

> Note for this repository: this is the text of the review; in some reports a remark about local working files is shortened. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict | Serious | Moderate | Minor |
|---|---|---|---|---|
| `DPLean/Noise/LogitLossSensitivity.lean` (sha1 6c95e4f7) | **PASS WITH TEXT FIXES** | 0 | 4 | 7 |

No theorem statement must change. All problems are in the docstrings.

| No. | Line | Severity | Problem |
|---|---|---|---|
| M1 | 129-139 | moderate | Prior art. The noise formula **with** the factor `b` is printed in the source that Dp-CLIP cites for its proof (arXiv 2206.13033, Lemma 3.1). The file does not name it. |
| M2 | 14-22, 102-107 | moderate | Algorithm 1 of Logit-DP (line 2) does not use the constant of Lemma 4.5. It uses `(G₁ + G₂ + n L) B`, not `(G₁ + G₂ + (n-1) L) B`. The file does not say this. The result still holds for this larger constant. |
| M3 | 20-21, 126-127 | moderate | "In the model with free logits" is too weak and not complete. The gradients are free too. And the printed bound is also exceeded by real cosine similarities of unit embeddings. |
| M4 | 24-27, 100-113 | moderate | Order of the quantifiers. Version 2 prints "Choose b < n/10. There exists universal constants". A reader can let the constants depend on `b`; then the statement is right for one step. The file must name this reading. |
| m1 | 16-17 | minor | Lemma 4.5 prints the constant without `B`. The factor `B` comes from Theorem 4.2. |
| m2 | 110, 944-945 | minor | The file does not say that `κ = 1` is the printed loss (2). |
| m3 | 112, 115, 1093-1095 | minor | `PrintedOneStep` is not in each detail a restriction: the two encoders share one parameter, and both can read the full record. The example does not use this. |
| m4 | 135-137 | minor | The sensitivity `2 c` of a batch gradient with one clip is older than the two cited sources. |
| m5 | 34-35 | minor | The paper also says that Proposition 3.1 "provides a guidance" for the parameters. |
| m6 | 1143, 1157 | minor | "The printed statement ... is false"; "for the printed statement" without "for one step". |
| m7 | 124-130 | minor | Two useful remarks are missing: `δ = 1/100` is not the reason of the failure; Theorem 5.4 uses the same noise formula. |

## Replacement texts

**M1, lines 135-139.** Replace the second and the third item by:

> * Part B, a report that the factor `b` is missing in Proposition 3.1: NOT FOUND in the inspected sources. The formula with the factor `b`: KNOWN.
>   Lemma 3.1 of arXiv 2206.13033 prints `σ ≥ c₂ b √(T log (1/δ)) / (n ε)` for `T` steps, for `b < n / 10` and `ε < c₁ b² T / n²`. Its proof is for
>   the Gaussian mechanism with batches without replacement. The proof of Proposition C.3 of Dp-CLIP refers to this lemma. That a larger batch cannot
>   raise the signal of a batch gradient that is clipped once: PARTLY KNOWN (arXiv 2604.26467, version 2). The sensitivity `2 c` of such a batch
>   gradient: KNOWN (arXiv 2212.05796; the proof of Proposition C.3 of Dp-CLIP; arXiv 2604.26467; arXiv 2612.19012).
> * The amplification theorem for replacement (`Indist.mix_amplify_replace_same` of the library) and the classical Gaussian calibration
>   (`noisyEmbedding_classical` of the library): KNOWN. `dpClipOne_dp` is a version of the known formula with an explicit constant for `T = 1`. It
>   FOLLOWS EASILY from them.

**M1, lines 129-130.** Replace "The general statement for `T` steps with the additional factor `b` is not in Lean." by:

> The statement for `T` steps with the additional factor `b` is not in Lean. It is in arXiv 2206.13033, Lemma 3.1, for a sensitivity of `1`.

**M2.** Add after line 22:

> Algorithm 1 of the paper uses the constant `(G₁ + G₂ + n L) B`, with `n L` in the place of `(n - 1) L`. With the values from the proof of Lemma 4.5 this
> is `printedSens n 1 B + B * pMax n 1`. This is also less than `removeSens n 1 B` for each `n ≥ 2` (not in Lean). The constant is sufficient if `G₁`, `G₂`
> and `L` are the largest values, each one for itself: `2 (1 - pMin)`, `(n - 1) pMax` and `pMax`.

The inequality compiles. It is the last `example` in my file `Axioms.lean`. So it can also become a theorem; then delete "(not in Lean)".

**M3, lines 20-21.** Replace the first sentence of *Result* by:

> *Result.* The inequality as printed fails for these parameters: each `n ≥ 2` and each `B > 0`, in the model with free logits in `[-1/τ, 1/τ]` and free
> gradients of norm at most `B` (`exists_printedSens_lt`). It also fails for cosine similarities of unit embeddings (see the limits; not in Lean).

**M3, lines 126-127.** Replace by:

> * Part A: the values are attained with free logits and free gradients. The gradient of a smooth cosine similarity is zero at the similarities
>   `1` and `-1`. So for such a similarity the values are least upper bounds and are not attained (not in Lean). Unit embeddings in the plane that turn
>   fast in one parameter come as near to the values as we want. So the printed bound is also exceeded for cosine similarities, for each `n ≥ 2`
>   (not in Lean).
> * Part A, the reading with a valid printed bound: each row has the same similarity vector, so `p r r = p i r`. The proof of Lemma 4.5 uses one
>   vector for all rows.

**M4.** Add after line 113 (or as a table row "B: constants"):

> | B: constants | version 1: the constants come before `b`; version 2: "Choose `b < n/10`. There exists universal constants" | the constants come first and do not depend on `n`, `b`, `ε`, `δ` |

and after the table:

> If the constants can depend on `b`, then the printed statement holds for one step (`dpClipOne_dp`). The printed scale is also of the correct order if the
> noise is added to the mean of `b` separately clipped gradients. Algorithm 1 does not do this.

**m1, line 17.** "It prints the bound `2 B (...)`" -> "It prints the constant `2 (1 + (n - 2) e² / (e² + n - 1))`, and Theorem 4.2 multiplies it by `B`."

**m2, line 945.** "For example, `κ = 1/2` gives the mean of the two directions." -> "The factor `κ = 1` gives the loss (2) of arXiv 2306.08173v2. The factor `κ = 1/2` gives the mean of the two directions." Line 110: "`clipLoss`; `κ = 1` is the printed loss, and each `κ > 0` is allowed".

**m3, line 115.** "Each restriction in Part B makes the printed claim weaker. So ..." -> "Each restriction in Part B makes the printed claim weaker. In `PrintedOneStep` the two encoders have the same parameter, and each encoder can read the full record. The example does not need this: the text encoder is constant, and only the image encoder has the parameter. So the failure of the restricted claim is also a failure of the printed claim." Line 1094: "This is a special case of the printed statement." -> "The example of `dpClipOne_not_dp` is a special case of the printed statement."

**m5, lines 34-35.** "The privacy budgets in the experiments ... and not from Proposition 3.1." -> "The paper says that Proposition 3.1 gives a guidance for the parameters and that the privacy accounting uses an RDP accountant. This file says nothing about these budgets."

**m6, line 1143.** "**The printed statement for one step is false for each pair of constants.**" -> "**The statement `PrintedOneStep` does not hold, for each pair of constants.**" Line 1157: "There are no universal constants for the printed statement." -> "There are no universal constants for the printed statement with `T = 1`."

**m7.** Add to the limits:

> * Part B: the value `δ = 1/100` is not the reason of the failure. For `δ = 1/(2n)`, the value in the experiments of the paper, the printed `σ` also goes to `0`
>   for `b → ∞` (not in Lean). Theorem 5.4 of the paper uses the same formula for `σ` with `b = ⌈ν n⌉`. This file has no statement about it.

## 1. Compile and axioms

- `lake env lean` prints nothing (exit 0). No `sorry`, `axiom`, `native_decide`, `admit`, `set_option`.
- `scratch/night11/audit_e4/Axioms.lean`: all 38 public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
- Four more Lean checks compile there: `printedSens 2 1 B = 2 B`; `clipLoss 1` is exactly formula (2) of the paper; the hypotheses of `dpClipOne_dp` are satisfiable; the inequality of M2.

## 2. Question (a): Logit-DP (arXiv 2310.03104v2, read in HTML: Sections 2, 4, Appendix A, B)

| Item | Paper | Lean | Result |
|---|---|---|---|
| Constant | Lemma 4.5, (6): `2(1 + (n-2)e²/(e²+(n-1)))`; Theorem 4.2 multiplies by `B` | `printedSens n 1 B` | the same |
| Batch sizes | `X` has `n` records, `X°` has `n-1` (Section 2.3, proof of Theorem 4.2) | `S`, `S.erase r`, `n = S.card` | the same |
| Loss | `-log(e^{Z_i}/Σ e^{Z_j})`, sum over rows, no temperature, one direction | `rowLoss`, `batchGrad` | the same |
| Clipping | `Clip_B(∇Z^{ij})`, `B` = L2 norm, each pair (Corollary 4.3) | `‖g i j‖ ≤ B`; `clip` in `norm_clippedGrad_sub_le` | the same |
| Similarities | cosine, `\|z\| ≤ 1` | `\|z\| ≤ 1/τ`, `τ = 1` | the same range |
| Noise | `C = (G₁+G₂+nL)B` in Algorithm 1 | not in the file | see M2 |

**Is the claim fair? Yes.**

1. *Adjacency.* The paper is explicit: `n` against `n-1`. The formula with `n+1` in place of `n` does not help either: at `n = 16` it gives 11.48, and the exact value is 11.88.
2. *Range of the cosine.* The proof uses `z_n = 1` and `z_k = -1`. So the paper itself uses the full range `[-1,1]`.
3. *The source of the difference.* The proof writes one `p_n` for `G₁` (row `n`) and for `G₂`, `L` (the other rows). The term `2(1-p_n)` falls in `p_n` and the others grow. For different rows, `p_nn = β` and `p_in = a` are possible together. The difference `2B(a - β)` is this and only this.
4. *Reading with a valid bound:* the same similarity vector in each row.
5. *Constants of Theorem 4.2, each one maximal for itself:* `2(1-β)`, `(n-1)a`, `a`. Their sum is `removeSens / B`. So Theorem 4.2 is valid. Only the combined constant (6) is too small.

**Real cosine similarity.** The claim is not only for the abstract model. Take one shared encoder `Φ_w(α, s) = exp(i(α + s w))` in the plane, one parameter `w`, and `w = 0`. Let `h > 0` be small and `V` large. For `i, j ≠ r`: `x_i = (0, 0)`, `x'_j = (π - h, V)`. For the record `r`: `x_r = (π, 0)`, `x'_r = (2h, -V)`.
- Similarities: `cos h` or `cos 2h` where the example of the file has `1`, and `-cos h` or `-cos 2h` where it has `-1`.
- The derivative of each similarity has the sign of `cornerSign`, and its size is at least `V sin h`. For `V ≥ B / sin h` each clipped gradient is exactly `± B`.
- For `h → 0` the change goes to `removeSens`. This is more than the printed value. So the printed bound is exceeded for each `n ≥ 2`. (Proof by hand; numerical check in `cos_real.py`.)

| `n` (`h = 0.001`, `B = 1`) | printed | Algorithm 1, line 2 | cosine model | `removeSens` |
|---|---|---|---|---|
| 2 | 2.0000 | 2.8808 | 3.5232 | 3.5232 |
| 16 | 11.2408 | 11.5709 | 11.8830 | 11.8830 |
| 300 | 16.3735 | 16.3976 | 16.4208 | 16.4208 |

The docstring says "least upper bounds" (line 127). This is correct. But it does not say the consequence for the printed bound. See M3.

All numbers in the table of the file and the two numbers for `τ = 0.1` are correct (recomputed). The statements for `n = 1` are harmless: both sides are `0`.

## 3. Question (b): Dp-CLIP (arXiv 2306.08173v2, read in HTML: Sections 2, 3, 4.1, Theorem 5.4, C.2, C.17; and version 1, Lemma 3.1 and B.1)

| Item | Paper | Lean | Result |
|---|---|---|---|
| Noise | `σ ≥ C_σ √(T log(1/δ))/(n ε)`, noise `σ c N(0,I)` | `dpClipSigma`, `σ * c` | the same |
| Range | `ε ≤ C_ε b² T/n²`, `δ > 0`, `b < n/10` | the same, and `δ < 1` | weaker claim |
| Clipping | the mini-batch gradient, once | `clip c (G S)` | the same |
| Batch | "uniformly sample B of size b from [n]"; `B ⊂ [n]`; Lemma E.3: without replacement | `powersetCard b` | the same |
| Neighbours | "differ in one arbitrary person's data"; the proof replaces one pair | `RecRel.replace`, `n` fixed | the same |
| Output | `θ^(T)` | `θ₀ - η y`, `T = 1` | the same for `T = 1` |

**Numbers.** `n = 11 b`: `b < n/10` is true. `C_ε b²/(11b)² = C_ε/121`: the largest printed `ε`. `δ = 1/100 > 0`. `σ` is the smallest printed value. All hypotheses are true.

**Quantifiers.** In Lean the constants come first, then `b₀`, then all `b ≥ b₀`, `κ, τ, c, θ₀, η`. Version 1 of the paper has the same order: "There exists universal constants ... such that for b < n/10". Version 2 has "Choose b < n/10. There exists universal constants". The word "universal" and version 1 support the reading of the file. But the file must name the other reading (M4).

**Is the missing factor real? Yes, for the printed Algorithm 1.** With `n = 11 b` the printed `σ` is `11 C_σ √(log 100)/(C_ε b)`. It goes to `0`, but the sensitivity stays `2 c`.
- The proof of Proposition C.3 finds `2 c` and then refers to Lemma 3.1 of Yang et al. (arXiv 2206.13033). I opened this lemma (HTML at ar5iv). **It prints `σ ≥ c₂ B √(T log(1/δ))/(N ε)`, with the batch size `B`.** Its proof is for the Gaussian mechanism with `ε(α) = α/(2σ²)` and has `γ = B/N` in the formula. So the source of the paper has the factor.
- Readings with a correct printed scale: the noise is for a mean of `b` separately clipped gradients; `b` is bounded; the constants depend on `b`.
- The failure does not come from the adjacency. For the removal of the record (the neighbour has gradient `0` in each batch) the same test works.
- It does not come from `δ` or from `T = 1`. For general `T` at the largest `ε`, `σ = 11 C_σ √(log(1/δ))/(C_ε b √T)`, also `→ 0`.

Numerical integration (`dpclip_num.py`), `C_ε = C_σ = 1`, `n = 11 b`:

| `b` | `δ` | printed `σ` | true `δ`, replacement | true `δ`, removal |
|---|---|---|---|---|
| 64 | 1/100 | 0.369 | 0.087 | 0.074 |
| 64 | 1/(2n) | 0.463 | 0.085 | 0.064 |
| 1024 | 1/(2n) | 0.034 | 0.091 | 0.091 |

## 4. Question (c): is the example legal? Yes

- `clipLoss 1` is formula (2): the mean of the row losses plus the mean of the column losses. Compiled. The result is for each `κ > 0`, so `κ = 1` is included.
- `turnImage`, `fixedText` have norm 1 and are differentiable (proved in the file). So the inner product is the cosine similarity. There is no division by a zero norm.
- `turnImage (some v)` is `exp(i(π/2 + v(θ-θ₀)))`, and `none` is `exp(0)`. With records `(α, v) ∈ ℝ²` this is one smooth encoder. A linear encoder with a cosine similarity gives the same gradient at `θ₀`: `none = (1,0,0)`, `some v = (0,1,-v)`, `f_θ(p,q,s) = (p + (θ-θ₀)s, q)`. So the example is not artificial in this sense. The type `Option ℝ` is only a name for two kinds of records.
- I computed the gradient by hand: `κ v/(bτ) · (1 - b/(1+(b-1)e^{1/τ}))`. This is `v * turnGain`. It is positive for `b ≥ 2`. The theorem takes `max b₀ 2`.
- Junk values. `deriv` is the true derivative in the example and in `PrintedOneStep` (all maps are differentiable, the softmax sum is positive). `τ = 0` is excluded in the failure. `clip c 0 = 0`. The clip is exact at the norm `c`.
- In `dpClipOne_dp` the encoders are arbitrary. For a map that is not differentiable, `deriv` is `0`. This does no harm: `batchClipStep_indist` holds for each `G`.
- Weak point, only in the text: m3.

## 5. Question (d): `dpClipOne_dp`

- Range: `ε ≤ 20 b²·1/n²`. This is the printed shape with `C_ε = 20` and `T = 1`. The file has `10 b ≤ n`, the paper has `b < n/10`. This is weaker, so the theorem covers the printed case.
- The proof needs only `ε ≤ 2 b/n` (`batchClipStep_indist`). From `b/n ≤ 1/10` follows `20 b²/n² ≤ 2 b/n`. Correct.
- Constant, by hand: `ε₀ = ε n/(2b) ≤ 1`, `δ₀ = δ n/b`, sensitivity `2c`. The classical scale is `2c √(2 log(1.25/δ₀))/ε₀ = 4√2 c (b/n) √(log(1.25 b/(nδ)))/ε`, and this is at most `4√2 b c √(log(1/δ))/(n ε)`. Correct.
- Amplification: `log(1 + q(e^{ε₀} - 1)) ≤ 2 q ε₀ = ε` and `q δ₀ = δ`. Correct for replacement and batches without replacement.
- Numerical check: true `δ` at most `1.1e-10` for `δ = 0.01` (three sampling rates). So the constant is far from optimal. The docstring does not say that it is optimal.

## 6. Question (e): earlier sources

| Source | Content | Consequence |
|---|---|---|
| **2206.13033, Lemma 3.1 (27 June 2022)** | formula with the factor `b`, `T` steps, same conditions | must be cited (M1). The referee report does not have it. |
| **2212.05796 (12 Dec 2022, v3 25 July 2023)** | batch clipping; sensitivity `2C`; noise `N(0,(2Cσ)² I)` | must be cited (m4) |
| 2306.08173, proof of C.3 | sensitivity `2c` | cite (m4) |
| 2604.26467v2 | `2C`; a larger batch cannot raise the signal; nothing on Proposition 3.1 | the line in the file is correct |
| 2612.19012 | `2C`; its version of Dp-CLIP adds the noise `2Cσ` "in place of Cσ" | this is about a factor 2, not about `b`. It lists `2C` for its own group version of Logit-DP and does not discuss Lemma 4.5 (keyword search) |

- A report of the missing `b`: NOT FOUND. arXiv has versions 1 and 2 only, and both have the same `σ`. No comment, no withdrawal. The code repository of the authors shows no open issue.
- The exact constant of Logit-DP, or a remark on Lemma 4.5: NOT FOUND. arXiv has versions 1 and 2 only. Semantic Scholar lists 5 citing papers; two are on contrastive learning (2604.26467, 2612.19012), and I read their parts on sensitivity.
- arXiv API: 4 queries. Web search: 5 queries.

## 7. Not checked

- The list of papers that cite Dp-CLIP (Semantic Scholar refused: rate limit). OpenReview. Closed issues of the code repository. The proceedings version of Logit-DP.
- The code of Logit-DP: the link in the paper gives "not found". So I do not know which constant the experiments used.
- Version 1 of 2310.03104. The full text of 2212.05796 and 2612.19012 (only the parts on sensitivity).
- Theorem 5.4 of Dp-CLIP with its linear loss. The failure for `T > 1` is only a scale argument.
- The cosine limit in Section 2 is a proof by hand with a numerical check. It is not in Lean.

## Summary

**PASS WITH TEXT FIXES**. The file compiles without output. All 38 public theorems use only the three standard axioms. No serious problem. No theorem must change.

- Part A is fair. `printedSens` at `τ = 1` is Lemma 4.5 times `B`, for `n` and `n-1` records. The difference `2B(a - β)` is not a question of adjacency, of `n` or `n-1`, or of the range of the cosine. The proof of the paper uses one `p_n` for different rows. Real cosine similarities of unit embeddings come as near to `removeSens` as we want. So they also exceed the printed bound (proof by hand, numerical check).
- Part B is fair. The numbers 121, 11 and 1/100 satisfy the printed hypotheses. The constants come first. `κ = 1` is the printed loss, and the encoders are legal. `dpClipOne_dp` is correct.

Moderate text problems:
1. **M1.** The formula with the factor `b` is KNOWN: arXiv 2206.13033, Lemma 3.1. Dp-CLIP cites this lemma in its proof. The file and the referee report do not name it.
2. **M2.** Algorithm 1 of Logit-DP uses `n L`, not `(n-1) L`. This constant is also too small with the values of the proof (compiled in my scratch file). The file must say it.
3. **M3.** The text says "free logits" only. It must also say "free gradients", and it can say that real cosine similarities exceed the printed bound.
4. **M4.** Version 2 prints "Choose b < n/10. There exists universal constants". The file must name the reading in which the constants depend on `b`; then the statement holds for one step.

Not found: an earlier report of the missing `b`, or of the exact constants of Logit-DP. Not checked: the papers that cite Dp-CLIP, OpenReview, the code of Logit-DP.
