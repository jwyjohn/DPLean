# Independent audit of a Lean file, round 13, part p21_aslora (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The work belongs to round 15; the title and the file name keep the numbering of round 13. The files in `scratch/` (including the reviewer's own check files), the brief, the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict | Problems |
|---|---|---|
| `DPLean/Selection/PrivateCurvatureChoice.lean` (478 lines) | **PASS WITH TEXT FIXES** | No statement problem. Text: 2 moderate (T1, T2), 5 minor (T3 to T7). |

The single-file check printed nothing. No `sorry`, `axiom`, `native_decide` or `admit`. The eight public theorems that I tested
use only `propext`, `Classical.choice`, `Quot.sound`. The other two public theorems (`selectBProb_zero_loss`, `selectBProb_large`) are used by
`private_curvature_failure`, so its axiom list covers them.

## 1. The model

**Hand derivation.** For `L(A,B) = (k/2)(BA)²`: `∂L/∂A = kB²A`, `∂L/∂B = kBA²`, `∂²L/∂A² = kB²`, `∂²L/∂B² = kA²`.
At `(1, 0)` the gradients are 0 and 0, and the block Hessians are 0 for A and `k` for B. So the curvature term belongs to **B**.
The scores are `S_A = x²` and `S_B = y² - (η/2)k y² = (1 - ηk/2)y²`. B is selected if and only if `x² < (1 - ηk/2)y²`. This is `selectB`.
`factorLoss_initial` and `selectB_iff_scores` prove these two steps.

**`factorLaw v η k cA cB`.** Take independent `x, y, z ~ N(0, v)`. Put `b = -ηy`. The output is `(1, b - η(cB k b + z))` if B is selected and
`(1 - η(cA k b + z), b)` if not. This is the law of `(A², B²)` for the procedure of the docstring at the start-of-round timing.

- Round 1 updates B with gradient 0 plus noise `y`. This gives `b = -ηy`. The noise `x` of the gradient of A is used in the score only.
- One `z` for the two branches is correct, because only one factor is updated in round 2.
- `cA k` and `cB k` are arbitrary measurable functions of `b`. The state after round 1 is `(1, b)`, so the clipped gradients `clip(k b²)` and
  `clip(k b)` are covered. A Lean `example` proves the two derivative formulas at `(1, b)`; another uses the clipped functions.
- `unchangedA = {p | p.1 = 1}` is the event `A² = 1`. It is measurable (`measurableSet_unchangedA`). It is seen in the final factors.
- `v ≠ 0` is a hypothesis of every probability statement that needs it. `selectBProb_large` holds for each `v`, which is correct.
- The model has one noise scale for the two factors. This agrees with one joint clip.

## 2. The failure statements

**`private_curvature_failure`.** Let `v ≠ 0`, `η > 0`, `ηk ≥ 2`, and let `cA r`, `cB r` be measurable for each real `r`. Then `P_0(A² = 1) = 1/2`,
`P_k(A² = 1) = 0`, and for each real `ε` and each `δ < 1/2` the bound `P_0(S) ≤ e^ε P_k(S) + δ` fails for some measurable `S`.

- *Direction.* `Indist c P Q` means `Q(S) ≤ c(P(S))`. Here `P` is the law for `k` and `Q` is the law for 0. This is the correct direction for the event.
  Replacement is symmetric, so DP needs both directions and the failure of one is sufficient.
- *Adjacency.* One record with loss `(k/2)W²` is replaced by a record with zero loss. This agrees with the docstring table.
- *Vacuity.* Not vacuous. The Lean `example` takes `v = 100`, `η = 1`, `k = 2`, the clipped true gradients, `ε = 1000`, `δ = 1/4`.
- *Text.* The adversary, the size of `ηk` and the batch mean are not explained. See T1.

**`factorChoiceLaw_failure`.** The same conclusion if only the choice is released. It needs no sign condition on `η`. Correct.

**`factorLaw_unchangedA`.** For `v ≠ 0`, `η > 0` and any real `k`: `P_k(A² = 1)` is the probability that B is selected. The A branch needs
`z = -cA k b`, one point for fixed `(x, y)`. Correct.

**`factorLaw_arctan`.** For `v ≠ 0`, `η > 0`, `ηk < 2`: the probability is `(2/π) arctan √(1 - ηk/2)`. Negative `k` is allowed and gives more than 1/2.
A Lean `example` confirms the value 1/2 at `k = 0`. The angle count in the docstring is correct: two sectors, each of angle `2 arctan √(1 - ηk/2)`.

## 3. `noisyGapBit_approx_iff`

For `Δ > 0`, `τ > 0`, `ε ≥ 0` and `δ ∈ [0, ∞]`: the bit `1{d + τZ > 0}` is `(ε, δ)`-close for all ordered real `d, d'` with `|d - d'| ≤ Δ` if and only if
`G_ε(Δ/τ) = Φ(μ/2 - ε/μ) - e^ε Φ(-μ/2 - ε/μ) ≤ δ`, with `μ = Δ/τ`. Both directions are proved. Not vacuous (Lean `example` at `Δ = 1`, `τ = 2`, `ε = 1`).

**Duplicate?** In mathematics, yes, up to form. `winProb_two_zero` says that the first of two counts wins with probability `Φ((n₀ - n₁)/(√2 σ))`.
With `σ = τ/√2` this is `Φ((n₀ - n₁)/τ)`, the probability that the bit is true. One count that changes by at most `Δ` moves the gap by at most `Δ`, and each such
pair of gaps occurs. The value `δ(ε; Δ/(√2 σ))` is then `δ(ε; Δ/τ)`. The new form is an `Indist` criterion for a Boolean law, for every extended `δ`.
The old form is an `IsGreatest` statement for a set of real numbers. The new statement is useful as an interface, not as a new result. See T6.
This equivalence is my hand argument with a numerical check. I did not write it in Lean.

## 4. `noisy_curvature_gdp`

Let `P` be a common initial law, `T` a natural number, `σ, τ > 0`, `Γ ≥ 0`. For each round and data set let `g` and `c` be Markov kernels. Assume `hg`: for each state, `g` is
`(1/σ)`-GDP. Assume `hc`: for each state and each gradient output, `c` is `(Γ/τ)`-GDP. The measurable update and the final release do not depend on the data.
Then the release is `√(T(1/σ² + Γ²/τ²))`-GDP.

- It is a corollary of `gdp_compMech` and `runStages_indist_gdp` with the parameters substituted. Nothing in the statement is about curvature, clipping or factors:
  `g` and `c` can be any two kernels. All the content is in `hg` and `hc`. The docstring admits this ("assumes these bounds").
- It is still a correct statement for the described rule, because `c` can depend on the state and the released gradient, and `update` can contain any selection rule.
- Not vacuous. My Lean `example` has `σ = 1`, `Γ = 1`, `τ = 2`, any `T`, clipped gradient `clip(a s)` and clipped curvature `clip(a x²)` with Gaussian noise,
  add/remove of one record. Both hypotheses are proved there. `T = 0` gives parameter 0, which is correct because the initial law is common.
- The docstring says that the bounds are assumed and names the joint clip. It does not say plainly that the user must prove them. See T3 and T7.

## 5. Numbers

**Two-round procedure.** 2,000,000 runs for each line. The derivatives come from symbolic differentiation of the loss, with `η = 0.5` and unit clip.
The file's formula is not used. The standard error is about 0.00035.

| `ηk` | theory | `σ = 0.5` | `σ = 10` |
|---|---|---|---|
| 0 | 0.50000 | 0.49996 | 0.50023 |
| 1 | 0.39183 | 0.39152 | 0.39210 |
| 2 | 0 | 0 | 0 |
| 3 | 0 | 0 | 0 |

**Other timing (not a claim of the file).** Same program, but the Hessians are taken after the round-one update, at `(1, b)`, with the released gradients.

| `ηk` | `σ = 0.5` | `σ = 10` |
|---|---|---|
| 0 | 0.50002 | 0.49934 |
| 1 | 0.39871 | 0.80877 |
| 2 | 0.00006 | 0.84132 |
| 3 | 0.00000 | 0.77993 |
| 100 | 0.00001 | 0.82053 |

So the choice still depends on the record, but the value 0 and the conclusion "`δ ≥ 1/2` for every `ε` and every noise scale" belong to the start-of-round timing.
With a gradient that is computed and noised again at `(1, b)` the picture is the same (0.00006 and 0.84144 at `ηk = 2`). This is the reason for T2.

**Noisy gap.** A grid search over the gap, both directions and both events, against the formula and against the two-count value with `σ = τ/√2`:

| `(Δ, τ, ε)` | search | formula | two counts |
|---|---|---|---|
| (1, 2, 0.5) | 0.05244032 | 0.05244032 | 0.05244032 |
| (1, 1, 1) | 0.12693674 | 0.12693674 | 0.12693674 |
| (2, 1, 0.3) | 0.63350800 | 0.63350800 | 0.63350800 |

## 6. The source (arXiv 2605.05769v1, HTML)

I read the page through a tool that answers questions about it. The points below are paraphrases.

| Point | Source | File |
|---|---|---|
| Gradients in the score | Appendix D: clipped and noised. Algorithms 2 to 4: raw. | Noisy (Appendix D) |
| Curvature | Appendix D: from the same mini-batch as the gradient. Remark 1: the same in practice. Appendix C.2: population Hessian in the theory. | Private mini-batch |
| Rule | Appendix D and Section 4: arg-max. Method: softmax and moving average. | Arg-max |
| Conclusion | The score is a function of the noisy gradient, so the choice is post-processing. | Fails under this reading |
| Time of the score | Algorithm 1: line 7, after the update of line 6. Equation (1) is at `W_t`. Section 3: a by-product of local training. Appendix D: not stated. | Start of the round |
| Round 1 | Algorithm 5: `t mod 2`, so B. | B |
| Adjacency | One record in Section 2. Appendix D samples clients; Appendix I.1 samples records. | One record, `q = 1` |

**The reading is fair.** Three of its four points are the text of Appendix D. The fourth point, the timing, is a choice that the source leaves open and that its algorithm listing
does not support. The docstring states this choice as a part of the reading, but it does not say that the listing differs.

## 7. Docstring, sentence by sentence

| Part | Result |
|---|---|
| Table, construction, `factorLoss_initial`, `selectB_iff_scores`, output formula | Agree with the Lean statements. |
| `factorLaw_unchangedA`, `private_curvature_failure`, `factorChoiceLaw_failure`, `factorLaw_arctan` | Agree, with all conditions. The proof sketches are correct. |
| `noisyGapBit_approx_iff` | Agrees. "Attains the bound at that ε" is the first direction of the proof. |
| `noisy_curvature_gdp` | Agrees. |
| Source paragraph | The required wording is there. Timing: T2. |
| Parameters | Small mathematical example: stated. Adversary, size of `ηk`, batch mean: T1. |
| "`δ ≥ 1/2` is necessary for every `ε`" | True for `ηk ≥ 2` only: T1. |
| What stays valid | Present. T3 and T4 make it precise. |
| Code not read; experiments, convergence, random schedule outside | Stated. |
| Prior art | KNOWN is stated with the three required sources. T5 and T6. |
| Forbidden words | No software product, no "first" or "new" as a claim, no "the paper is wrong". |

## 8. Text fixes

Each old text occurs exactly once in the file (checked by a program).

### T1 (moderate)

Docstring lines 54 to 57. The text does not say that the record is chosen by an adversary, that `ηk ≥ 2` is a large curvature, or that the batch mean decides. The last sentence has lost its condition `ηk ≥ 2`: for `ηk < 2` the file proves no such bound.

Old text:

```text
The example takes full sampling `q = 1`, unit clipping `C = 1`, two rounds and any
`σ > 0`. These parameters describe a small mathematical example, not the experiments.
The example does not depend on the printed formula since `δ ≥ 1/2` is necessary for
every `ε` and every positive noise scale.
```

New text:

```text
The example takes full sampling `q = 1`, unit clipping `C = 1`, two rounds and any
`σ > 0`. These parameters describe a small mathematical example, not the experiments.
An adversary chooses the loss of the record, with curvature `k`. The condition `ηk ≥ 2`
is a large curvature compared with the learning rate. Clipping gradients does not bound
it. The only record is the whole batch here. In a larger batch the curvature of the
batch mean enters the score, so one record among `n` contributes its curvature over `n`.
For `ηk ≥ 2` the example does not depend on the printed formula since `δ ≥ 1/2` is
necessary for every `ε` and every positive noise scale.
```

### T2 (moderate)

Docstring lines 52 and 53. The start-of-round timing is a choice of the reading. Algorithm 1 of the source prints the scores (line 7) after the local update (line 6), and Appendix D gives no evaluation point. The exact values of this file need the start-of-round timing (Section 5).

Old text:

```text
model and this reading. The gradients are noisy, curvature comes from the same private
mini-batch, selection uses arg-max and the score is computed at the start of the round.
```

New text:

```text
model and this reading. The gradients are noisy, curvature comes from the same private
mini-batch, selection uses arg-max and the score is computed at the start of the round.
Appendix D states the first three points and does not fix the time of the score.
Algorithm 1 lists the score after the local update, and the listings of the score use
gradients without noise. Those variants are outside the theorems of this file, and the
probabilities above are for the start of the round only.
```

### T3 (minor)

Docstring lines 66 and 67. Say plainly that the user must establish the two conditional bounds, and give the constants for replacement: the example uses replacement, but the rule is given only for add/remove.

Old text:

```text
The composition theorem assumes these bounds. It does not implement clipping.
```

New text:

```text
The composition theorem assumes these bounds. It does not implement clipping. A user must
establish both bounds for the actual queries, with one joint clip for both factors.
For replacement of a record, as in the example above, the two sensitivities double.
```

### T4 (minor)

Docstring line 61. Curvature that was released without privacy does not help.

Old text:

```text
under one joint clip and public or previously released curvature, or omits curvature.
```

New text:

```text
under one joint clip and curvature that is public or comes from earlier private releases
already in the accounting, or omits curvature.
```

### T5 (minor)

Docstring lines 75 and 76. Theorem 3 of 2610.32175 is a noise condition. The post-processing argument is in the text after it and in Appendix F.

Old text:

```text
fine-tuning and 2605.17432 on layer selection. See also 2610.32175 Theorem 3 for
geometry from privatized gradients.
```

New text:

```text
fine-tuning and 2605.17432 on layer selection. See also 2610.32175, the text after
Theorem 3 and Appendix F, for geometry from privatized gradients.
```

### T6 (minor)

Docstring lines 81 and 82. "Related" is too weak: the two mechanisms have the same law up to a null event (Section 3).

Old text:

```text
See 2403.05598 for sign compression and `oneCountValues_two_isGreatest` for the
related two-candidate winner with noise scale `τ/√2` on each count.
```

New text:

```text
See 2403.05598 for sign compression. The library theorem `oneCountValues_two_isGreatest`
has the same exact value for the winner of two noisy counts with noise scale `τ/√2` on
each count. The gap of these counts is the noisy gap here, so the bit result is a
restatement as a criterion for `Indist`.
```

### T7 (minor)

Declaration docstring, lines 318 and 319. Name the hypotheses that carry the content.

Old text:

```text
/-- The curvature query may depend on the current noisy gradient.
```

New text:

```text
/-- The conditional bounds `hg` and `hc` are assumptions that the user must establish.
The curvature query may depend on the current noisy gradient.
```

I applied the seven fixes to a copy in my scratch folder and compiled it. It prints nothing.

## 9. Prior art and depth

Pages checked (HTML, through the same tool):

- 2207.01560, Theorem 4.2: a privacy theorem that pays for the greedy choice of a coordinate. Agrees with the docstring.
- 2503.12822, Propositions 4.1 and 4.2: accounting for a mask from private gradients. Agrees.
- 2605.17432, Section 3.2: queries for layer selection use privacy budget. Agrees.
- 2610.32175: see T5.
- 1805.06530, Theorem 8, and 1905.02383, Corollary 3.3: agree.
- 2403.05598: treats the noisy sign as one-bit quantization. It has no exact `(ε, δ)` statement for it. "Sign compression" is a fair description.

Two web searches found no source with this final-factor example and no public remark on this step of the source.

| Result | Status |
|---|---|
| A data-dependent selection is not free | KNOWN |
| The example with the final factors | NOT FOUND, FOLLOWS EASILY |
| The bit profile | KNOWN in this library (two-candidate winner), FOLLOWS EASILY |
| The accounting rule | FOLLOWS EASILY (composition) |

**Depth:** a remark with a small exact answer. It is not a result that people in the field would cite for its mathematics. The practical rule is useful.

## 10. Comparison with the brief

All four targets are complete, with no narrower hypothesis. The file proves more than required: any real `k`, the choice-only law, and the score identity.
For target 2 the brief asked to cite an existing theorem if there is one. The prover proved the statement again and called the old one "related" (T6).

## 11. Not checked

- The PDF of the source, its convergence proofs and its code.
- The proofs in the prior-art papers. The full citation lists.
- The equivalence of Section 3 in Lean. The after-update timing in Lean.
- A trained model or realistic curvature values.
- The full library build and the import of this file into the library root.
