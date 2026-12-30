# Referee check of round 13: data-dependent choice of the LoRA factor (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that chose the targets and coordinates this work. The candidates under review came from a search by a different model (gpt-6.3-astra); the Lean proofs were written later by that model. The work belongs to round 15; the title and the file name keep the numbering of round 13. The scouting notes and brief files that the review names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. A short list of the claims is `reviews/claims_scan15.md`; the claim names of the review differ from the theorem names of the final text (section 3.17 of `README.md`). Claims that are not in the final text were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan13_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. Where the review reads the code of a public program, that is the reviewer's reading of the source pages (the program was not run); this repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

Source: arXiv 2605.05769v1 (7 May 2026, the only version), HTML. Scout's note: `scratch/night13/peft5b/note.md`, Section 2.
My files: `scratch/night13/opus_s13_aslora/` (`derivation.md`, `aslora_values.py`, `simulate.py`, `stronger.py`).
Order kept: I read the source and wrote `derivation.md` before I opened the note.

## 0. Verdict

| Claim | Verdict |
|---|---|
| Main example (noisy gradients, Hessian of the private batch, arg-max) | **Correct.** All numbers rebuilt. The reading is the literal text of Appendix D. |
| Softmax example (Algorithms 2 to 5 as written, raw scores) | **Correct.** The bound 0.4685 holds; the true gap is 0.4951. Section 4 leaves softmax out of its analysis, so this tests the algorithm, not the proof. |
| "The printed inequality fails" as evidence against the selection step | **Incomplete.** At these parameters the printed formula also fails with no selection (Section 3). The note does not say this. |
| Prior art NOT FOUND | Only for this example. The effect is **PARTLY KNOWN / FOLLOWS EASILY**. |
| Importance "high" | **Medium at most.** The depth is low. |

What fails is one step: "the Hessian uses the same mini-batch, so the score is a function of the noisy gradient".

## 1. The printed statements

- **Theorem 1.** Hypotheses: per-round DP-SGD, subsampled Gaussian, sensitivity C, noise scale σ, sampling rate q. Conclusion: ε ≤ q²C²T log(1/δ)/σ². No range is given for ε, δ, σ, q or T. No "sufficiently large" condition.
- **Adjacency (Section 2).** The data sets differ in exactly one record. Add/remove or replace is not stated. Appendix D samples a fraction q of *clients*.
- **Noise (Section 2).** Sum of clipped gradients plus N(0, σ²C²I), then division by the batch size.
- **Algorithm 1.** Line 4: the mode of round t uses the scores up to round t-1. Line 6: DP-SGD on the chosen factor. Line 7: scores. Line 8: parameters **and scores** go to the server. Line 20: the output is the pair (A^T, B^T).
- **Algorithms 2 to 4.** The score uses the gradient of the local loss. No clip and no noise appear. Algorithm 3 uses a Hessian-vector product, Algorithm 4 a finite difference of the local loss.
- **Algorithm 5.** Warm-up: mode t mod 2, so round 1 updates B. After it: a random choice with softmax probability.
- **Section 4.** The theory uses the arg-max. It leaves out projection, moving average and softmax.
- **Appendix D.** The score is ‖ḡ_a‖² - (η/2)⟨ḡ_a, H_a ḡ_a⟩ with ḡ_a clipped and noised. H_a comes from the same mini-batch. The text concludes that the score is a function of ḡ_a, and uses post-processing.
- **Appendix C.2** calls H_a the population Hessian. Remark 1 says that in practice it comes from the same mini-batch.
- The theorem does not import Assumptions 1 to 4 (strong convexity, smoothness). Those serve the convergence theorems.

## 2. Readings

| Reading | Is the selection step post-processing? | Is the reading fair? |
|---|---|---|
| R1: raw gradient, raw Hessian (Algorithms 2 to 4 literally) | No. Derived, not simulated: replace a record with a large linear loss m·w₁₂ (A chosen with probability → 1 as m → ∞) by the loss ‖W‖² (probability 0.0039). Total variation above 0.99. | Fair for the algorithm; Appendix D says something else. |
| R2: noisy gradient, Hessian of the private batch | **No** | **Yes.** It is the text of Appendix D. |
| R3: noisy gradient, Hessian public, population, or from released noisy gradients | **Yes** | Fair only from C.2. Remark 1 and Appendix D say otherwise. |
| R4: the score without the curvature term, noisy gradients | **Yes** | It is an ablation (Algorithm 2) with the noise of Appendix D. |

R3 and R4 need one more condition. The score needs a noisy gradient of **both** factors, also of the factor that is not updated.
"The same ledger" holds if both factors share one clip C. With a clip C for each factor the parameter is √(2T)/σ, not √T/σ.
If the server sees the scores (line 8), R1 and R2 are worse, because the scores themselves are releases. The example does not need this.

## 3. The printed formula fails without any selection

Take q = C = 1 and a full batch. T rounds of the Gaussian mechanism have the exact parameter μ = √T/σ.

| T = 2, δ = 1e-5 | printed ε | exact δ at the printed ε, no selection | exact ε at δ = 1e-5 |
|---|---|---|---|
| σ = 10 (the note) | 0.230259 | **0.003443** | 0.49698 |
| σ = 3 | 2.5584 | 8.2e-9 | 1.8663 |
| σ = 2 | 5.7565 | 2.8e-16 | 2.9432 |
| σ = 1 | 23.026 | 4.5e-56 | 7.1078 |

So at σ = 10 a test "gap > δ" says nothing about the selection. The converted Rényi bound has a term of order √(T log(1/δ))/σ, and the printed formula has no such term.
The formula also has C² although the noise is already σC. So a smaller C lowers the printed ε, but the mechanism has the same privacy. C = 1 avoids this point.

The selection still causes the large gap, for two reasons that do not use the formula:

1. **Comparison with the exact Gaussian curve.** Two rounds at σ = 10 have total variation 0.05637 (0.06901 with a third release for the score, 0.07966 with separate clips). The selection event has 0.49501. So "no additional cost" fails for every accountant.
2. **A regime where the formula is valid without selection.** See the corrected statement (Section 5): the gap is 1/2 for every ε.

## 4. The scout's example, rebuilt

One client, one layer, rank one, A⁰ = (1,0), B⁰ = 0, loss ‖W‖² or 0, q = C = η = 1, T = 2, one warm-up round.
- At the start both gradients are zero, so B¹ ~ N(0, 100 I₂).
- With R = ‖B¹‖²: H_A = 2R·I and H_B = 2·I. So S_B = 0 and S_A = (1-R)‖ḡ_A‖². Factor A is chosen iff R < 1.
- P_f(A) = 1 - exp(-1/200) = 0.00498752. P_0(A) = 1/2 by symmetry.
- Gap = 0.493721083. My simulation of the full program (400,000 runs, only the product B²A² observed): 0.5018 and 0.00492. The event "second column nonzero" agreed with the choice in every run.
- Hypotheses: each hypothesis of Theorem 1 holds. The gradient sensitivity relative to the empty slot is at most 1.

**Timing.** The note scores *after* the round-one update. Section 3 of the source calls the score a by-product of local training, which suggests the gradient *before* the update.
With that timing H_A = 0, so A is always chosen under f: P_0 = 1/2 and P_f = 1 (simulation 0.49992 and 1.0). The event of the note then points the other way, and the claim survives with the opposite event (gap 1/2).

**Other parameters.** With the paper's C = 2 (printed ε = 0.921) the same probabilities give gap 0.4875. With Poisson sampling, a fixed divisor and an otherwise empty data set, the gap is 1/2 - e^ε((1-q)/2 + qp): 0.0485 at q = 0.1 and 0.00494 at q = 0.01. The leak is linear in q; the printed ε is quadratic in q.

**Softmax example.** S_A = 4(1-R)R²Y with Y chi-square with 2 degrees, S_B = 0. The note's bound: 1 - e^(-0.02) + 1/193 = 0.0249827, gap > 0.468549. Correct.
By quadrature P_f(A) = 0.003869, gap 0.49513. At temperature 1.9 (the paper's schedule one round after warm-up): 0.49481. At 0.2: 0.49497.

**How large must the curvature be?** Before-update timing, isotropic curvature k on the B factor, D noise coordinates in each factor. Then P_f(B) = F_{D,D}(1 - ηk/2), the F distribution function.

| D | ηk | P_f(B) (against 1/2) |
|---|---|---|
| 1 | 0.6 | 0.4435 (total variation 0.0565, just above the two-round Gaussian value) |
| 1 | 1 | 0.3918 |
| 768 | 0.05 | 0.3629 |
| 768 | 0.1 | 0.2387 |
| 768 | 0.2 | 0.0723 |
| 6144 | 0.1 | 0.0222 |

This is new against the note. In high dimension the noise norms concentrate, so a curvature step of about 4/(η√D) already decides the choice. Clipping does not limit curvature.
The number k is the curvature of the *batch mean*: one record in a batch of n contributes k_record/n. So a normal record in a large batch has a small effect. No trained model was tested.

## 5. Corrected exact statement

**Theorem S (choice of the factor from private curvature).** Rank one, scalar factors, A⁰ = 1, B⁰ = 0 (the usual LoRA start), learning rate η > 0, noise σ > 0.
The record's loss is f_k(W) = (k/2)W² or 0. Round 1 updates B. The score uses the noisy gradient and the Hessian at the start of round 1. Round 2 updates the factor with the larger score. The output is (A², B²).
- P_0(A² = 1) = 1/2.
- P_k(A² = 1) = (2/π)·arctan √(1 - ηk/2) if ηk < 2, and **0 if ηk ≥ 2**.

So for ηk ≥ 2 no pair (ε, δ) with δ < 1/2 holds, for any finite ε and any σ. More gradient noise does not help.
At σ = 2, T = 2, δ = 1e-5 the printed ε (5.756) is a valid bound without selection, and it fails with this selection.

For the note's timing (score after the update) the same value 1/2 is a supremum. Loss w₁₁² + w₂₁² - c(w₁₂² + w₂₂²): S_B = 0 and P_f(S_A ≤ 0) → 0 as c → ∞.
Simulation at σ = 2, c = 1e8: probability 5.9e-5, gap 0.481 at the printed ε. This loss is not convex. The scout's convex loss gives no violation at σ = 2 with its own event.

## 6. What stays valid in the source

- The privacy of the DP-SGD updates with a correct accountant. The experiments state that ε comes from Opacus, not from the printed formula.
- The post-processing step in readings R3 and R4 with one joint clip.
- The convergence results: not checked, not affected by this example.
- Unknown: how the authors' code computes the scores. The source links an anonymous code repository, but on 30 December 2026 it shows "expired". So I could not read it, and nothing follows about the reported budgets.

## 7. Positive result: how to pay for the selection

**(P1) Free choice.** Use only released noisy gradients (both factors under one clip C) and public or earlier released curvature. Cost: √T/σ at full batch, whatever the rule.

**(P2) Noisy curvature.** For each round take unit directions v_a from the already released noisy gradient. For each record form the vector of its curvatures v_aᵀH_i v_a over all layers and both factors, and clip it to ℓ2 norm Γ.
Add N(0, τ²I) to the sum. Compute the scores from the noisy gradients and this noisy vector. For add/remove neighbours, σ the noise multiplier, full batch:

    μ_total = √( T·(1/σ² + Γ²/τ²) ).

Any arg-max, softmax, moving average or schedule is then post-processing. For replacement use 2Γ and 2C.
*Budget:* a total μ that is 5% larger allows Γ/τ = 0.32/σ, so τ ≈ 3.1·σ·Γ. If the scores are computed every f rounds, divide the second term by f.
With clipping per layer and per factor instead, replace Γ² by 2NΓ² for N layers.

**(P3) Softmax as the only noise.** Suppose one record changes (S_A - S_B)/temperature by at most a. Then one choice is a-DP, and its exact curve over all score values is

    δ(ε) = (e^{a/2} - e^{ε/2})² / (e^a - 1)  for 0 ≤ ε ≤ a,

so the total variation is tanh(a/4). Checked numerically (a = 1, ε = 0.5: 0.0774047). KNOWN in substance (bounded-range analysis of the exponential mechanism).
The library already has the pure parameter for clipped scores (`softmax_box_iff`). The raw scores in the source have no bound, so a = ∞. A lower temperature makes a larger: the annealing schedule raises the cost.

**(P4) Hiding the score saves nothing at a fixed ε.** Release only the bit "noisy gap > 0" with sensitivity Δ and noise τ. The supremum of its profile over score values is the full Gaussian value G_ε(Δ/τ).
Reason: the best Gaussian test is a threshold, and the unknown true gap can move the threshold to zero. Checked numerically (0.125448 and 0.126937). This holds for each ε separately. FOLLOWS EASILY.

## 8. Prior art

| Source | What it has |
|---|---|
| 2207.01560, Theorem 4.2 (private greedy coordinate descent) | Pays for the greedy choice with noisy arg-max, separately from the update. **Closest method:** the source cites the same Gauss-Southwell idea. |
| 2503.12822, Propositions 4.1 and 4.2 (sparse private fine-tuning) | Selects parameter groups from private gradients and accounts for it. States that the version with raw gradients is not DP. |
| 2605.17432, Sections 1 and 3.2 | States that layer selection on private data uses privacy budget. |
| 2610.32175, Theorem 3 | Builds curvature only from privatized gradients, so post-processing is valid there. |
| 2305.13209 | Private second-order methods; treats the Hessian as a quantity to privatize (seen in search results only). |

The page of the source on pith.science has only a machine "first read" of the abstract, and "No comments yet". It lists two citing papers (2609.33147, 2608.03267). Neither questions the privacy of the choice; 2608.03267 repeats the "no additional cost" claim.
A machine summary on emergentmind says that theory and algorithm differ (arg-max against softmax). It does not find the Hessian step.
Searches for Lean, GitHub, Zenodo and December 2026 work found no such example.

**Library.** The source, its method name and this effect are absent from `README.md`, `docs/`, `DPLean/` and `reviews/`. Near items: `BoxSoftmax`, `VoteSoftmax`, `GaussianWinnerSup`, and the round 11 finding on raw statistics in an adaptive controller (`reviews/opus_scan11_adaptive_check.md`).

**Rating.** General effect KNOWN. This example, and the statement that the released adapter shows the choice: NOT FOUND, but FOLLOWS EASILY. Together: PARTLY KNOWN. Collision risk medium: Appendix D shows the dependence openly.

## 9. Importance

Low depth: one symmetric event and one sign. Practical value medium: the rule "curvature of a private batch is not post-processing" is easy to miss, two later papers cite the claim, and the leak survives when only the final adapter is released.
It concerns one method and one proof step. I advise a short entry, together with P2 and P4, not a headline.

## 10. Lean ranking

### Target 1 (recommended): Theorem S with ηk ≥ 2. About 120 to 250 lines.

*Definitions.* γ = `gaussianReal 0 v`, v = σ² ≠ 0 (NNReal). Probability space ℝ³ with law γ ⊗ γ ⊗ γ, coordinates (x, y, z): the score and update noise of A, of B, and the noise of round 2.
Let cA, cB : ℝ → ℝ → ℝ be measurable (the clipped gradients of round 2 as functions of k and the state). For k ≥ 0:

    b      = -η y
    selB   = x² < (1 - η k / 2) y²
    out k  = if selB then (1, b - η (cB k b + z)) else (1 - η (cA k b + z), b)

*Hypotheses.* η > 0, v ≠ 0, ηk ≥ 2, cA and cB measurable. With f_k the round-one gradients are zero, so the noisy gradients are (x, y): this is a docstring fact, or a two-line lemma with `deriv`.

*Statement.* Let M k be the law of `out k`, and E = {p | p.1 = 1}.
(i) M 0 E = 1/2. (ii) M k E = 0. (iii) For all real ε and δ < 1/2: ¬ Indist (Curve.approx ε δ) (M k) (M 0).

*Proof.*
1. If selB is false, then p.1 = 1 iff z = -cA k b (as η ≠ 0). For fixed (x, y) this is one point, which has γ-measure 0 (no atoms). By Fubini the event {not selB, p.1 = 1} is null. If selB is true, p.1 = 1. So M k E = (γ ⊗ γ){selB}.
2. If ηk ≥ 2, then 1 - ηk/2 ≤ 0, so x² < (1 - ηk/2)y² ≤ 0 is impossible. This gives (ii).
3. If k = 0, selB is x² < y². The swap (x, y) ↦ (y, x) preserves γ ⊗ γ, so x² < y² and y² < x² have the same measure m.
4. The tie x² = y² means x = y or x = -y. For fixed y these are two points, so the tie has measure 0 by Fubini. The three events are disjoint and cover ℝ², so 2m = 1. This gives (i).
5. If `Indist (approx ε δ) (M k) (M 0)` holds, then with E: 1/2 = M 0 E ≤ e^ε·0 + δ = δ. This contradicts δ < 1/2. ∎

*Minimum deliverable.* The two probabilities of selB on ℝ², and step 5 for the law of the choice.
*Helpful lemmas.* `Indist`, `Curve.approx_apply`; Mathlib `Measure.prod_swap`, `Measure.measure_prod_null` (all used already in `DPLean/`), and the no-atoms fact for `gaussianReal` with v ≠ 0 (I did not check its Mathlib name). The proof of `measurePreserving_swap` in `Selection/BestOfKProfile.lean` is private but shows the pattern.
*Optional.* The product version with A⁰ = (1,0): the event is "the second column of B²A² is zero". It needs b ≠ 0 almost surely.

### Target 2 (recommended with target 1): P4, the profile of the noisy choice. About 60 to 120 lines.

*Statement.* Δ > 0, τ > 0, ε ≥ 0, δ : ℝ≥0∞. For real d let N(d) be the law of the Boolean (0 < d + Z), Z ~ N(0, τ²). Then

    (∀ d d', |d - d'| ≤ Δ → Indist (Curve.approx ε δ) (N d) (N d')) ↔ deltaGauss ε (Δ/τ) ≤ δ.

*Proof.* (⇐) d ↦ d has sensitivity Δ, so `gaussian_mechanism_approx` bounds the law of d + Z, and `Indist.map` passes to the Boolean.
(⇒) Put μ = Δ/τ and t = -ε/μ - μ/2. Take d = τt and d' = τt + Δ. The event "true" has probability Φ(t) under d and Φ(t + μ) under d'. The hypothesis gives Φ(t + μ) ≤ e^ε Φ(t) + δ.
Since t + μ = -ε/μ + μ/2, the difference Φ(t + μ) - e^ε Φ(t) is `deltaGauss ε μ`. ∎
*Lemmas.* `gaussian_mechanism_approx`, `DP.approx_of_gdp`, `Indist.map`, `deltaGauss`; the last lines of the proof of `deltaGauss_exact` do the same calculation.
Before starting, compare with `GaussianThresholdBinary.lean` and `GaussianAboveThreshold.lean`: a part may already be there.

### Target 3 (optional): P2, the accounting rule. About 40 to 80 lines.

*Statement.* If in each of T rounds, given the past, the noisy gradient is (1/σ)-GDP and the noisy curvature vector is (Γ/τ)-GDP, then the final output after any selection rule is √(T(1/σ² + Γ²/τ²))-GDP.
*Hypotheses.* σ, τ > 0, Γ ≥ 0; each stage bound holds for every value of the past; the selection reads only past outputs and public data.
*Proof.* One round: `gdp_compMech` with 1/σ and Γ/τ gives √(1/σ² + Γ²/τ²). T rounds: `runStages_indist_gdp` adds the squares. The selection is a function of the recorded outputs, so `Indist.map` keeps the bound. ∎
It is a corollary of the library. Put it in the documents even without a new Lean file.

### Not recommended
The scout's constant 1 - exp(-1/200): it needs a radial integral and depends on the after-update timing. The softmax example: long, and outside the scope of Section 4 of the source.

## 11. Not read or not checked

- The PDF, the convergence proofs (Appendices E to H) in detail. The authors' code: the linked repository is expired.
- For 2503.12822, 2605.17432, 2207.01560, 2610.32175, 2609.33147 and 2608.03267 I used page summaries, some of them on the first part of the page only. I did not check their proofs.
- Google Scholar, OpenReview and Semantic Scholar citation lists.
- No trained model and no realistic curvature values. The table in Section 4 uses an isotropic model.
- No Lean file was written or compiled. Line counts are estimates. Sections 1 and 3 of the scout's note were outside my task.
