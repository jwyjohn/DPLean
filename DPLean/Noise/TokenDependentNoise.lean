import DPLean.Core.GaussianProfile
import DPLean.OneDirection.RandomShift
import DPLean.OneDirection.Probit
import DPLean.Core.Sensitivity
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Gaussian noise on token embeddings with a scale that depends on the token

This file is about one printed statement: the per-token privacy guarantee of PeCL (arXiv 2509.12958).
It is Theorem 1 in v1, and Proposition 1 in v2 and in the EMNLP 2026 version. The inequality as printed
fails for the parameters below, in all three versions and in both readings of the budget `ε_i`. The
examples of this file use only tokens with a positive fused score. In the paper they must be non-stopword
tokens, so that a filtering step keeps their scores. Then the noise rule applies to them, and the examples do
not depend on how one reads the rule for tokens with score zero.

We did not read the paper for this file. The source is the referee report
`reviews/codex_scan8_fresh_check.md`, Section 3, with the corrections of the later review
`reviews/codex_scan8_lean_audit_b8.md`, Section 4. That review compared the definitions with the HTML of v1 and
v2; for the proceedings version it relies on the referee report. The Lean theorems are statements about the definitions
of this file. The sections "Verdicts for each version" and "Modelling choices" say how these definitions
model the paper.

This is a worst-case mathematical statement about two tokens. No real text was recovered, no trained
model was attacked, and no scores of a real model were computed.

## The setting

A token `t` has an embedding `e t`. The mechanism clips it to norm `C` and adds isotropic Gaussian noise:
`clip C (e t) + N(0, σ_t² I)` (`peclRelease`). The scale `σ_t` depends on a budget `ε_t`:

* v1, Equation (5): `σ_t = C √(2 log (1.25 / δ)) / ε_t` (`peclSigmaV1`);
* v2 and published, Equation (7): `σ_t = 2 C √(2 log (1.25 / δ)) / ε_t` (`peclSigmaV2`).

The budget depends on the token: `ε_t = 1 + 9 (1 - S_t)²` (`peclBudget`), where
`S_t = 1 - exp (-γ S₁ - (1 - γ) S₂)` is the score (`peclScore`), `S₁ = -log p(t | prefix)` is the
surprise of the token for the model, and `S₂` is a contextual score from task frequencies (`peclContext`).
So two different tokens can get two different noise scales. Two isotropic Gaussian laws with different
scales can be told apart, and the means are not necessary for this.

The printed guarantee: the noisy embedding is `(ε_i, δ)`-differentially private for each token. For two
tokens `t`, `t'` there are two readings: the budget is that of the token on the left side of the
inequality (`PerTokenDPOwn`), or that of the token on the right side (`PerTokenDPOther`).

## The results

* `noisyEmbedding_scale_two_not_indist`: in each finite dimension at least one, for all means `m₁`, `m₂`
  and each `s > 0`, there is an event with `P S > e⁴ Q S + 10⁻⁶`, where `P = N(m₁, (2 s)² I)` and
  `Q = N(m₂, s² I)`. `noisyEmbedding_halfspace_gain` gives the event (a half-space).
* `noisyEmbedding_scale_two_other_direction`: the direction is important. In dimension one with equal
  means, the reverse inequality `Q S ≤ e⁴ P S` holds for every event.
* `pecl_pair_not_indist`: two tokens with probabilities `1/9` and `1/3` and contextual score `0` have the
  budgets `2` and `4`. For `δ = 10⁻⁶`, for the v1 scale and for the v2 scale, for each `C > 0` and for all
  embeddings, the inequality from the budget-2 token (left side) to the budget-4 token (right side) fails at
  every `ε` up to the LARGER budget. This one ordered failure is sufficient against both readings
  (`pecl_not_perTokenDP`).
* `pecl_count_example`: an instance that starts from token counts. Four tokens, six tasks, predictive
  probabilities `1/9, 1/3, 1/3, 2/9`. Each task frequency is the count divided by the largest count of the
  task (`peclTaskFreq`), as in the paper. The replacement of one token `0` by the token `1` in the first task
  keeps all four contextual scores (`peclContext_count`). Three of these contextual scores are `0`. All four
  fused scores (`peclTokenScore`) are strictly between `0` and `1`.
* `pecl_example`: a smaller instance of the Lean definitions, with three tokens and supplied frequencies. These
  frequencies are NOT the normalized frequencies of a whole vocabulary (`peclExampleFreq_not_realizable`).
* `noisyEmbedding_4096_hockeyStick`: in dimension 4096, for all means and each `s > 0`, the hockey-stick
  divergence at level 5 between `N(m₁, s² I)` and `N(m₂, (5 s / 4)² I)` is above `4999/5000`, in both
  directions.
* `pecl_4096`: two tokens with predictive probabilities `4/9` and `1/3` at a common prefix and with contextual
  scores `0` have the budgets `5` and `4`. For each printed noise scale with `δ = 10⁻⁶`, each `C > 0` and all
  embeddings, their noisy embeddings in dimension 4096 have hockey-stick divergence above `4999/5000` at
  level 5, in both directions. `pecl_4096_not_indist` is the `(ε, δ)` form. `pecl_4096_count_example` gets the
  contextual scores from explicit counts, those of `pecl_count_example`. `pecl_4096_example` is the
  smaller instance with supplied frequencies.
* `peclTokenBudget_add_le`: with the scoring weight `1/2`, the budget bounds 1 and 10 and the unfiltered score,
  two different tokens of positive probability at one prefix have budgets with sum at most 11, if both
  contextual scores are at least zero. So these assumptions exclude a pair with budgets 10 and 9.
* `noisyEmbedding_classical`, `pecl_common_scale`, `pecl_common_scale_budget`: a valid alternative. Let
  `0 < ε₀ ≤ 1` be a lower bound of all budgets. Gaussian noise with the common standard deviation
  `2 C √(2 log (1.25 / δ)) / ε₀` on every clipped embedding, also for tokens with score zero, gives the
  guarantee for every token, in both readings, for `C > 0` and each `δ` in `(0, 1)`.

## The proof

*Scales `2 s` and `s`.* Take a unit vector `u` with `⟪u, m₁ - m₂⟫ ≤ 0` and the half-space
`⟪u, y - m₁⟫ ≤ -8 s`. Its probability is `Φ(-4)` for the wide law and at most `Φ(-8)` for the narrow law.
Then `Φ(-4) ≥ 1 / (30 · 3⁹)` and `e⁴ Φ(-8) ≤ 2⁻²⁸`.

*Dimension 4096.* Take the ball `‖y - m₁‖² ≤ 5000 s²`. Exponential moments of the squared norm at `1/10`
and `-1/10` give `P(ball fails) ≤ e⁻³⁷` and `Q(ball) ≤ e⁻⁵²`. The ball gives one direction. Its
complement gives the other direction.

*One common scale.* The library theorem `gaussian_mechanism_approx` gives the Gaussian profile bound at the
sensitivity `2 C`. This bound is at most `Φ(-(z - ε / (2 z)))` with `z = √(2 log (1.25 / δ))`, and this is at
most `δ` for `0 < ε ≤ 1`.

*Where the printed argument stops.* It uses the calibration for two Gaussian laws with one common
covariance. With two scales the log likelihood ratio has the additional terms `d log (σ' / σ)` and
`(1 / σ'² - 1 / σ²) ‖y‖² / 2`. These terms need a separate analysis.

## Verdicts for each version (from the referee report, Section 3.1, and the later review, Section 4.8)

The versions are arXiv v1 (16 September 2025), arXiv v2 (22 May 2026) and the EMNLP 2026 proceedings
(pages 847 to 861, October 2026). The examples are:

* **A**: a Gaussian pair with budgets 10 and 9 and the factor `2 C`. It is an illustration: the unfiltered
  scoring equations with the weight `1/2` also exclude this pair (`peclTokenBudget_add_le`), and there is no
  evidence that the pair occurred in an experiment;
* **B**: two non-stopword tokens with positive scores and budgets 5 and 4, with the noise formula of each
  version;
* **C**: a token with score zero and a replacement with a positive score, with no noise at score zero. One law
  is deterministic and the other is continuous, so the inequality fails for each finite budget and each
  `δ < 1`, if the guarantee covers this comparison;
* **D**: two non-stopword tokens with probabilities `1/3`, contextual scores zero and the permitted scoring
  coefficient `log (9/8) / (2 log 3)` (not the experimental `1/2`). Both budgets are 9. The clipped embeddings
  are opposite with norm `C`, and `δ = 10⁻⁶`.

| Version and example | Verdict | Basis |
|---|---|---|
| v1, A | NOT CONFIRMED | Equation (5) uses `C` in the numerator. It also excludes zero-score tokens from the noise. The scoring equations exclude the pair under the assumptions above. |
| v1, B | CONFIRMED AS PRINTED FAILS | Both scores are positive. Equation (6) compares replacement token sequences. The scale ratio is `5/4`. |
| v1, C | CONFIRMED AS PRINTED FAILS | The implementation description gives score zero to stopwords. A deterministic output and a continuous output are distinguishable with probability one. |
| v1, D | CONFIRMED AS PRINTED FAILS | The noise formula also misses the factor two that its own sensitivity argument needs. |
| v2, A | DEPENDS ON A READING | Equation (7) gives the Gaussian formula. The next sentence excludes the zero-score endpoint. The scoring equations exclude the pair under the assumptions above. |
| v2, B | CONFIRMED AS PRINTED FAILS | Both tokens receive Gaussian noise. The score and budget equations admit the pair. |
| v2, C | DEPENDS ON A READING | The zero-score exclusion is explicit. It is ambiguous if the claim applies to tokens with an undefined budget. |
| v2, D | CONFIRMED AS PRINTED FAILS | With the permitted scoring coefficient above, equal positive scores can give budget 9. The classical calibration fails for the antipodal pair. |
| Published, A | DEPENDS ON A READING | Section 3.2 excludes zero-score tokens from the noise. Table 3 gives them positive noise. The scoring equations exclude the pair under the assumptions above. |
| Published, B | CONFIRMED AS PRINTED FAILS | Equations (1) to (7) and Appendix G apply to both positive-score tokens. |
| Published, C | DEPENDS ON A READING | Section 3.2 and the numerical case study describe different zero-score behaviour. |
| Published, D | CONFIRMED AS PRINTED FAILS | The common scale is not sufficient for the stated sensitivity at budget 9 and `δ = 10⁻⁶`. |

This file proves example B (`pecl_4096`, `pecl_4096_count_example`) and the variant with budgets 2 and 4 (`pecl_pair_not_indist`,
Section 3.11 of the report). It does not formalize the examples A, C and D.

## Modelling choices (from the referee report, Section 3.3, and the later review, Sections 4.2 to 4.8)

| Modelling choice | Verdict | Reason |
|---|---|---|
| Replace one token in the same position of two equal-length sequences | MATCHES THE PAPER | Explicit in v1. Consistent with Definition 1 and Lemma 1 in all versions. |
| Keep the preceding context fixed | MATCHES THE PAPER | A replacement can share its entire prefix. |
| Compare two different vocabulary embeddings | MATCHES THE PAPER | Lemma 1 compares embeddings of different tokens. |
| Observe the noisy embedding at the changed position | MATCHES THE PAPER | This is the output that the privacy theorem names. |
| Observe the entire sequence of noisy embeddings | MATCHES THE PAPER for a marginal counterexample | The projection to the changed position keeps any valid guarantee. |
| Observe the final trained model or only its generated text | CANNOT TELL | The counterexample is about the stated embedding mechanism. The final output needs a separate analysis. |
| The secret token determines its score and budget | MATCHES THE PAPER | The score uses the predictive probability of the token and corpus statistics. |
| Independent isotropic Gaussian coordinates | MATCHES THE PAPER | The covariance is `σ_i² I`. |
| Numerator `2 C` | MATCHES THE PAPER for v2 and published | Equation (7). |
| Numerator `2 C` in v1 | DIFFERS | Equation (5) and the appendix specify `C`. |
| `δ = 10⁻⁶` | MATCHES THE PAPER | Implementation details. |
| Budget bounds 1 and 10 | MATCHES THE PAPER | Main text and implementation details. |
| Scoring weight `0.5` | MATCHES THE PAPER | Experimental setting. |
| Dimension 4096 | MATCHES THE PAPER | The implementation names LLaMA-2-7B-hf. Its hidden width is in Table 2 of arXiv 2406.18972v1. |
| `C = 1` for a scale-invariant calculation | MATCHES THE PAPER | Division by `C > 0` keeps the divergence. (This file keeps a general `C > 0`.) |
| Both clipped means have norm exactly `C` | MATCHES THE PAPER as a permitted instance | The theorem admits such means. It was not established that they occur in the experiments. (This file permits all embeddings.) |
| Real token scores give budgets 10 and 9 at one prefix | NOT POSSIBLE for the unfiltered experimental scoring rule with contextual scores at least zero | `peclTokenBudget_add_le`. The real scores of the experiments and the effect of a filter were not examined. |
| Gaussian noise on a score-zero token | DIFFERS from the main-text instruction | The published case study gives a second reading. |
| One common budget that does not depend on the replaced token | DIFFERS | The stated allocation computes the budget from the token. |
| Normalized task frequencies as a free input of `peclContext` | WIDER than the paper | In the paper the largest normalized frequency of each nonempty task is one. The instances with counts satisfy this. |
| Support threshold `1/5` | MATCHES THE PAPER as a permitted value | The paper permits each threshold in `(0, 1)` and gives `0.2` as an example. |
| Score without a stopword filter | MATCHES THE PAPER for non-stopword tokens | A filter that sets a score to zero is not a part of `peclTokenScore`. |
| The unlearning threshold `0.6` as a noise threshold | DIFFERS | The threshold controls the unlearning term. Positive scores below it still get noise. |

Three more choices of this file:

* `peclRelease` adds noise to every token. This agrees with all versions for two non-stopword tokens of the
  examples, because their fused scores are positive (`peclTokenScore_mem`) and a filter does not change them.
* The predictive probabilities are free parameters. The report found no hypothesis of the proposition that
  excludes them. It was not established that they occur in a training run.
* `S₂` is the same function for the two neighbouring inputs. In the instances with counts this is not a
  restriction. The two tokens of the pair have the count 30 in the first five tasks and 0 in the sixth, and
  other tokens have the largest count 100 in each task. The support is five of six tasks, so the logarithm in
  `S₂` is `log (6 / 6) = 0`. The replacement of one token by the other in the first task gives the counts 29
  and 31 and the same contextual scores for all four tokens (`peclContext_count`).

## What stays valid (from the referee report, Section 3.13)

* Lemma 1 (the sensitivity of the clipped embedding is at most `2 C`) is correct.
* Lemma 2 (the score is in `[0, 1)` when `S₁, S₂ ≥ 0` and `0 ≤ γ ≤ 1`) is correct as a conditional
  statement. The contextual formula alone does not give `S₂ ≥ 0`.
* Corollary 1 (a score in `[0, 1]` gives a budget in the stated interval) is correct.
* The report could not certify the sequence-level composition claim of Remark 1.
* The counterexamples say nothing about the measured accuracy, backward transfer, unlearning performance or
  extraction success of the trained models.

If the noise scale is the same for the two neighbouring inputs, the usual Gaussian analysis applies. The
classical formula then still has a limited range of budgets. Our script evaluated the exact profile for two
opposite embeddings of norm `C` and the calibration target `δ = 10⁻⁶`. With the v2 scale the value is
approximately `3.1999 · 10⁻⁹` at the fixed budget 1 and `1.12437640649 · 10⁻⁶` at the fixed budget 9
(example D). With the v1 scale it is approximately `7.6597 · 10⁻⁴` at the fixed budget 1. These three numbers
are not Lean theorems, and they do not show that the scoring equations give the budget 1.

## Public wording (from the later review, Section 4.11)

> Proposition 1 of the EMNLP 2026 version states a per-token approximate local differential privacy
> guarantee for the perturbed embedding. The inequality as printed fails for these parameters. Take dimension
> 4096, `δ = 10⁻⁶`, scoring coefficient `1/2`, and two non-stopword tokens with predictive probabilities `4/9`
> and `1/3` at a common prefix. Both tokens can have contextual score zero in a six-task corpus. Their budgets
> are 5 and 4. Their Gaussian standard deviations have ratio `5/4`. At privacy level 5, the hockey-stick
> divergence exceeds `0.9998` in both directions. The printed proof invokes a Gaussian calibration for common
> covariance. The token-dependent covariances require a separate privacy analysis. This counterexample
> concerns the stated embedding release. It establishes no conclusion about the reported empirical results or
> the privacy profile of a particular trained model.

## Limits

* The theorems are about the noisy embedding of one token, for one pair of tokens in the worst case.
* The constants `10⁻⁶` and `4999/5000` are lower bounds, not exact values of the divergence.
* The instances with counts give token counts and a predictive distribution. They do not build token sequences,
  and they do not show that a model has these probabilities.
* The common scale is a sufficient repair. This file does not say that it is the best one, and it does not
  say anything about its accuracy.

## Earlier work

The privacy analysis of Gaussian mechanisms with a covariance that depends on the input is known work. One common
scale, calibrated to a public sensitivity bound, is also a known sufficient construction.

* Wei, Lu, Magdon-Ismail and Zikas, "The Normal Distributions Indistinguishability Spectrum and its
  Application to Privacy-Preserving Machine Learning", arXiv 2309.01243 (3 September 2023; v4, 18 May 2026).
  Section 4.1, Theorem 4.1 (the number in the HTML of v4) gives the exact privacy curve for two Gaussian laws
  with positive-definite covariance matrices, through two generalized chi-square distribution functions. The
  case of two isotropic laws with different scales is a special case.
* "Generalized PTR", arXiv 2301.00301 (31 December 2022): data-dependent privacy analysis, with a comparison
  of Gaussian laws with different covariance matrices.
* "The Relative Gaussian Mechanism", arXiv 2308.15250 (29 August 2023, revised 19 March 2024): Appendix A,
  Lemma 2 gives the Rényi divergence of Gaussian laws with different isotropic variances.
* "Average-Case Averages", arXiv 1906.02830 (June 2019): smooth sensitivity, background for noise scales that
  depend on the data.

We did not find a report of the failure of this specific printed inequality in the sources that we searched.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace DPLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### The noisy embedding -/

/-- The law of `m + N(0, σ² I)`: the vector `m` with isotropic Gaussian noise of scale `σ`. -/
noncomputable def noisyEmbedding (σ : ℝ) (m : E) : Measure E :=
  (isoGaussian E σ).map (fun z => m + z)

instance noisyEmbedding_isProbabilityMeasure (σ : ℝ) (m : E) :
    IsProbabilityMeasure (noisyEmbedding σ m) := by
  unfold noisyEmbedding; infer_instance

private theorem noisyEmbedding_real (σ : ℝ) (m : E) {S : Set E} (hS : MeasurableSet S) :
    (noisyEmbedding σ m).real S = (stdGaussian E).real ((fun z => m + σ • z) ⁻¹' S) := by
  rw [measureReal_def, noisyEmbedding, isoGaussian, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_apply (by fun_prop) hS]
  rfl

/-- One event with a sufficient gain excludes an `(ε, δ)` bound. -/
private theorem tdn_not_indist {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {A : Set Ω} (hA : MeasurableSet A) {ε δ : ℝ}
    (hδ : 0 ≤ δ) (h : δ < P.real A - Real.exp ε * Q.real A) :
    ¬ Indist (Curve.approx ε (ENNReal.ofReal δ)) Q P := by
  intro hI
  have h1 := indist_approx_iff.1 hI A hA
  have h2 := ENNReal.toReal_mono (by finiteness) h1
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal hδ] at h2
  simp only [measureReal_def] at h
  linarith

/-! ### Two bounds for the normal tail -/

private theorem tdn_Phi_neg_ge {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * phi b ≤ Phi (-a) := by
  have h := (convex_Icc (-b) (-a)).mul_sub_le_image_sub_of_le_deriv (f := Phi) (C := phi b)
    continuous_Phi.continuousOn (fun x _ => (hasDerivAt_Phi x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      rw [(hasDerivAt_Phi x).deriv, phi_eq, phi_eq]
      have : x ^ 2 ≤ b ^ 2 := by nlinarith [hx.1, hx.2]
      gcongr)
    (-b) (Set.left_mem_Icc.2 (by linarith)) (-a) (Set.right_mem_Icc.2 (by linarith)) (by linarith)
  have := Phi_pos (-b)
  linarith

private theorem tdn_Phi_neg_le {z : ℝ} (hz : 0 ≤ z) :
    Phi (-z) ≤ 1 / 2 * Real.exp (-z ^ 2 / 2) := by
  have h0 : Phi 0 = 1 / 2 := by have := Phi_neg 0; rw [neg_zero] at this; linarith
  have h1 : Curve.stdNormalCDF (-z) = gaussianReal z 1 (Set.Iic 0) := by
    have h : (gaussianReal 0 1).map (fun x => x + z) = gaussianReal z 1 := by
      rw [gaussianReal_map_add_const, zero_add]
    rw [← h, Measure.map_apply (by fun_prop) measurableSet_Iic, Curve.stdNormalCDF]
    congr 1; ext x; simp only [Set.mem_preimage, Set.mem_Iic]; constructor <;> intro <;> linarith
  have h2 : gaussianReal z 1 (Set.Iic 0) ≤
      ENNReal.ofReal (Real.exp (-z ^ 2 / 2)) * gaussianReal 0 1 (Set.Iic 0) := by
    rw [gaussianReal_apply _ one_ne_zero, gaussianReal_apply _ one_ne_zero,
      ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono (by fun_prop) fun x hx => ?_
    rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal, gaussianPDFReal, mul_left_comm, ← Real.exp_add]
    have hx' : x ≤ 0 := hx
    gcongr
    simp only [NNReal.coe_one]
    nlinarith [mul_nonneg hz (neg_nonneg.2 hx')]
  have h3 := h1.trans_le h2
  rw [show gaussianReal 0 1 (Set.Iic 0) = Curve.stdNormalCDF 0 from rfl, ← ofReal_Phi, ← ofReal_Phi,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_le_ofReal_iff (by positivity), h0] at h3
  linarith

private theorem tdn_sqrt_two_pi : √(2 * Real.pi) < 3 := by
  rw [Real.sqrt_lt' (by norm_num)]; nlinarith [Real.pi_lt_d2]

private theorem tdn_phi_ge (x : ℝ) : 1 / 3 * Real.exp (-x ^ 2 / 2) ≤ phi x := by
  rw [phi_eq, one_div]
  gcongr
  exact tdn_sqrt_two_pi.le

/-! ### Noise scales `2 s` and `s`: one half-space is sufficient -/

private theorem tdn_std_halfspace {u : E} (hu : ‖u‖ = 1) (t : ℝ) :
    (stdGaussian E).real {z | ⟪u, z⟫ ≤ t} = Phi t := by
  have h1 : (stdGaussian E).map (innerSL ℝ u) = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm, hu]
    simp
  rw [Phi, ← h1, measureReal_def, measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iic]
  rfl

/-- The event for the scales `2 s` and `s`. For all means there is a half-space `S` with
`P S - e⁴ Q S > 10⁻⁶`, where `P = N(m₁, (2 s)² I)` is the WIDE law and `Q = N(m₂, s² I)`. -/
theorem noisyEmbedding_halfspace_gain [Nontrivial E] (m₁ m₂ : E) {s : ℝ} (hs : 0 < s) :
    ∃ S : Set E, MeasurableSet S ∧ 1 / 10 ^ 6 <
      (noisyEmbedding (2 * s) m₁).real S - Real.exp 4 * (noisyEmbedding s m₂).real S := by
  obtain ⟨u, hu, hum⟩ : ∃ u : E, ‖u‖ = 1 ∧ ⟪u, m₁ - m₂⟫ ≤ 0 := by
    obtain ⟨u, hu⟩ := exists_norm_eq E (zero_le_one (α := ℝ))
    rcases le_total ⟪u, m₁ - m₂⟫ 0 with h | h
    · exact ⟨u, hu, h⟩
    · exact ⟨-u, by rwa [norm_neg], by rw [inner_neg_left]; linarith⟩
  have hS : MeasurableSet {y : E | ⟪u, y - m₁⟫ ≤ -(8 * s)} :=
    measurableSet_le (by fun_prop) measurable_const
  refine ⟨_, hS, ?_⟩
  have hP : (noisyEmbedding (2 * s) m₁).real {y : E | ⟪u, y - m₁⟫ ≤ -(8 * s)} = Phi (-4) := by
    rw [noisyEmbedding_real _ _ hS, ← tdn_std_halfspace hu]
    congr 1; ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, add_sub_cancel_left, real_inner_smul_right]
    constructor <;> intro h <;> nlinarith
  have hQ : (noisyEmbedding s m₂).real {y : E | ⟪u, y - m₁⟫ ≤ -(8 * s)} ≤ Phi (-8) := by
    rw [noisyEmbedding_real _ _ hS, ← tdn_std_halfspace hu]
    refine measureReal_mono fun z hz => ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hz ⊢
    rw [show m₂ + s • z - m₁ = s • z - (m₁ - m₂) by abel, inner_sub_right,
      real_inner_smul_right] at hz
    nlinarith
  rw [hP]
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_three
  have h1 : 1 / (30 * 3 ^ 9) ≤ Phi (-4) := by
    have h := tdn_Phi_neg_ge (a := 4) (b := 4.1) (by norm_num) (by norm_num)
    have h' := tdn_phi_ge 4.1
    have h3 : (1 / 3 ^ 9 : ℝ) ≤ Real.exp (-4.1 ^ 2 / 2) := by
      calc (1 / 3 ^ 9 : ℝ) ≤ 1 / Real.exp 1 ^ 9 := by gcongr
        _ = Real.exp (-9) := by rw [← Real.exp_nat_mul, one_div, ← Real.exp_neg]; norm_num
        _ ≤ _ := Real.exp_le_exp.2 (by norm_num)
    norm_num at h h' h3 ⊢
    linarith
  have h2 : Real.exp 4 * Phi (-8) ≤ 1 / 2 ^ 28 := by
    calc Real.exp 4 * Phi (-8) ≤ Real.exp 4 * Real.exp (-32) := by
          have := tdn_Phi_neg_le (z := 8) (by norm_num)
          norm_num at this
          gcongr
          linarith [Real.exp_pos (-32)]
      _ = 1 / Real.exp 1 ^ 28 := by
          rw [← Real.exp_add, ← Real.exp_nat_mul, one_div, ← Real.exp_neg]; norm_num
      _ ≤ _ := by gcongr; linarith
  have h3 := mul_le_mul_of_nonneg_left hQ (Real.exp_pos 4).le
  norm_num at h1 h2 ⊢
  linarith

/-! ### Dimension 4096: noise scales `s` and `5 s / 4` -/

private theorem tdn_gauss_sq {c : ℝ} (hc : c < 1 / 2) (a : ℝ) :
    Integrable (fun x : ℝ => Real.exp (c * (x + a) ^ 2)) (gaussianReal 0 1) ∧
    ∫ x, Real.exp (c * (x + a) ^ 2) ∂(gaussianReal 0 1) =
      (√(1 - 2 * c))⁻¹ * Real.exp (c * a ^ 2 / (1 - 2 * c)) := by
  have hr : 0 < 1 - 2 * c := by linarith
  set v : ℝ≥0 := ⟨(1 - 2 * c)⁻¹, by positivity⟩ with hv
  have hv0 : v ≠ 0 := by
    rw [← NNReal.coe_ne_zero]; exact (inv_pos.2 hr).ne'
  have hvc : (v : ℝ) = (1 - 2 * c)⁻¹ := rfl
  set K := (√(1 - 2 * c))⁻¹ * Real.exp (c * a ^ 2 / (1 - 2 * c))
  have key : ∀ x, gaussianPDFReal 0 1 x * Real.exp (c * (x + a) ^ 2) =
      K * gaussianPDFReal (2 * c * a / (1 - 2 * c)) v x := by
    intro x
    simp only [K, gaussianPDFReal, hvc, NNReal.coe_one, mul_one]
    rw [Real.sqrt_mul (by positivity) (1 - 2 * c)⁻¹, Real.sqrt_inv, mul_inv, inv_inv]
    have hs : √(1 - 2 * c) ≠ 0 := (Real.sqrt_pos.2 hr).ne'
    rw [mul_assoc, ← Real.exp_add]
    have e : -(x - 0) ^ 2 / 2 + c * (x + a) ^ 2 = c * a ^ 2 / (1 - 2 * c) +
        -(x - 2 * c * a / (1 - 2 * c)) ^ 2 / (2 * (1 - 2 * c)⁻¹) := by
      field_simp; ring
    rw [e, Real.exp_add]
    field_simp
  constructor
  · rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff_integrable_smul₀'
      (by fun_prop) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    refine ((integrable_gaussianPDFReal (2 * c * a / (1 - 2 * c)) v).const_mul K).congr
      (ae_of_all _ fun x => ?_)
    simp only [toReal_gaussianPDF, smul_eq_mul]
    exact (key x).symm
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul, key]
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hv0, mul_one]

private theorem tdn_mgf_sq {d : ℕ} {c : ℝ} (hc : c < 1 / 2) (u : EuclideanSpace ℝ (Fin d))
    (h : ∀ i, c * u i ^ 2 ≤ 0) :
    Integrable (fun z => Real.exp (c * ‖z + u‖ ^ 2)) (stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
    mgf (fun z => ‖z + u‖ ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin d))) c ≤
      (√(1 - 2 * c))⁻¹ ^ d := by
  have hr : 0 < 1 - 2 * c := by linarith
  have e : ∀ x : Fin d → ℝ, Real.exp (c * ‖WithLp.toLp 2 x + u‖ ^ 2) =
      ∏ i, Real.exp (c * (x i + u i) ^ 2) := by
    intro x
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Real.exp_sum]
    simp
  have hm : AEMeasurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      (Measure.pi (fun _ => gaussianReal 0 1)) := by fun_prop
  constructor
  · rw [← map_pi_eq_stdGaussian, integrable_map_measure (by fun_prop) hm]
    simp only [Function.comp_def, e]
    exact Integrable.fintype_prod (f := fun i (x : ℝ) => Real.exp (c * (x + u i) ^ 2))
      fun i => (tdn_gauss_sq hc _).1
  · rw [mgf, ← map_pi_eq_stdGaussian, integral_map hm (by fun_prop)]
    simp only [e]
    rw [integral_fintype_prod_eq_prod (f := fun i (x : ℝ) => Real.exp (c * (x + u i) ^ 2))]
    calc _ ≤ ∏ _i : Fin d, (√(1 - 2 * c))⁻¹ := by
          refine Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun x => (Real.exp_pos _).le)
            fun i _ => ?_
          rw [(tdn_gauss_sq hc _).2]
          refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
          exact div_nonpos_of_nonpos_of_nonneg (h i) hr.le
      _ = _ := by simp

private theorem tdn_pow_sqrt {r : ℝ} (hr : 0 ≤ r) : (√r)⁻¹ ^ 4096 = r⁻¹ ^ 2048 := by
  rw [show 4096 = 2 * 2048 by norm_num, pow_mul, inv_pow, Real.sq_sqrt hr]

/-- The event for dimension 4096: the ball `‖y - m₁‖² ≤ 5000 s²`. The law `N(m₁, s² I)` is outside the
ball with probability at most `e⁻³⁷`. The law `N(m₂, (5 s / 4)² I)` is inside it with probability at most
`e⁻⁵²`, for every mean `m₂`. -/
theorem noisyEmbedding_ball_4096 (m₁ m₂ : EuclideanSpace ℝ (Fin 4096)) {s : ℝ} (hs : 0 < s) :
    (noisyEmbedding s m₁).real {y | ‖y - m₁‖ ^ 2 ≤ 5000 * s ^ 2}ᶜ ≤ Real.exp (-37) ∧
    (noisyEmbedding (5 / 4 * s) m₂).real {y | ‖y - m₁‖ ^ 2 ≤ 5000 * s ^ 2} ≤ Real.exp (-52) := by
  have hS : MeasurableSet {y : EuclideanSpace ℝ (Fin 4096) | ‖y - m₁‖ ^ 2 ≤ 5000 * s ^ 2} :=
    measurableSet_le (by fun_prop) measurable_const
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  constructor
  · rw [noisyEmbedding_real _ _ hS.compl]
    obtain ⟨hi, hb⟩ := tdn_mgf_sq (d := 4096) (c := 1 / 10) (by norm_num) 0 (by simp)
    have h := measure_ge_le_exp_mul_mgf (μ := stdGaussian (EuclideanSpace ℝ (Fin 4096)))
      (X := fun z => ‖z + 0‖ ^ 2) (t := 1 / 10) 5000 (by norm_num) hi
    refine (measureReal_mono fun z hz => ?_).trans (h.trans ?_)
    · simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow, not_le, add_zero] at hz ⊢
      have : 0 < s ^ 2 := by positivity
      nlinarith
    · rw [tdn_pow_sqrt (by norm_num)] at hb
      have h1 : ((5 : ℝ) / 4) ^ 2048 ≤ Real.exp 463 := by
        have a1 : ((5 : ℝ) / 4) ^ 31 ≤ Real.exp 1 ^ 7 :=
          le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) e1.le 7)
        have a2 : ((5 : ℝ) / 4) ^ 2 ≤ Real.exp 1 := le_trans (by norm_num) e1.le
        calc ((5 : ℝ) / 4) ^ 2048 = (((5 : ℝ) / 4) ^ 31) ^ 66 * ((5 : ℝ) / 4) ^ 2 := by
              rw [← pow_mul, ← pow_add]
          _ ≤ (Real.exp 1 ^ 7) ^ 66 * Real.exp 1 := by gcongr
          _ = Real.exp 463 := by
              rw [← pow_mul, ← pow_succ, ← Real.exp_nat_mul]; norm_num
      calc _ ≤ Real.exp (-(1 / 10) * 5000) * Real.exp 463 := by
            gcongr
            refine hb.trans (le_trans (le_of_eq ?_) h1)
            congr 1; norm_num
        _ = _ := by rw [← Real.exp_add]; norm_num
  · rw [noisyEmbedding_real _ _ hS]
    set u : EuclideanSpace ℝ (Fin 4096) := (5 / 4 * s)⁻¹ • (m₂ - m₁) with hu
    obtain ⟨hi, hb⟩ := tdn_mgf_sq (d := 4096) (c := -(1 / 10)) (by norm_num) u
      (fun i => by nlinarith [sq_nonneg (u i)])
    have h := measure_le_le_exp_mul_mgf (μ := stdGaussian (EuclideanSpace ℝ (Fin 4096)))
      (X := fun z => ‖z + u‖ ^ 2) (t := -(1 / 10)) 3200 (by norm_num) hi
    refine (measureReal_mono fun z hz => ?_).trans (h.trans ?_)
    · simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hz ⊢
      have e3 : m₂ + (5 / 4 * s) • z - m₁ = (5 / 4 * s) • (z + u) := by
        rw [smul_add, hu, smul_inv_smul₀ (by positivity)]; abel
      rw [e3, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow] at hz
      have : 0 < s ^ 2 := by positivity
      by_contra hlt
      push Not at hlt
      nlinarith
    · rw [tdn_pow_sqrt (by norm_num)] at hb
      have h1 : ((5 : ℝ) / 6) ^ 2048 ≤ Real.exp (-372) := by
        have a1 : ((5 : ℝ) / 6) ^ 11 ≤ (Real.exp 1 ^ 2)⁻¹ := by
          rw [le_inv_comm₀ (by positivity) (by positivity)]
          exact (pow_le_pow_left₀ (by positivity) e2.le 2).trans (by norm_num)
        calc ((5 : ℝ) / 6) ^ 2048 = (((5 : ℝ) / 6) ^ 11) ^ 186 * ((5 : ℝ) / 6) ^ 2 := by
              rw [← pow_mul, ← pow_add]
          _ ≤ ((Real.exp 1 ^ 2)⁻¹) ^ 186 * 1 := by gcongr; norm_num
          _ = Real.exp (-372) := by
              rw [mul_one, inv_pow, ← pow_mul, ← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
      calc _ ≤ Real.exp (-(-(1 / 10)) * 3200) * Real.exp (-372) := by
            gcongr
            refine hb.trans (le_trans (le_of_eq ?_) h1)
            congr 1; norm_num
        _ = _ := by rw [← Real.exp_add]; norm_num


/-- One event with a sufficient gain gives a lower bound for the hockey-stick divergence. -/
private theorem tdn_lt_hockeyStick {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {A : Set Ω} (hA : MeasurableSet A) {ε δ : ℝ}
    (hδ : 0 ≤ δ) (h : δ < P.real A - Real.exp ε * Q.real A) :
    ENNReal.ofReal δ < hockeyStick ε P Q := by
  by_contra hlt
  exact tdn_not_indist hA hδ h (hockeyStick_le_iff.1 (not_lt.1 hlt))

/-- **Two noise scales with ratio two are not `(4, 10⁻⁶)`-close**, in each finite dimension at least one
and for all means. `Indist c Q P` says `P S ≤ c (Q S)` for each event. So this is the failure of
`P S ≤ e⁴ Q S + 10⁻⁶` for the wide law `P = N(m₁, (2 s)² I)` against the narrow law `Q = N(m₂, s² I)`. -/
theorem noisyEmbedding_scale_two_not_indist [Nontrivial E] (m₁ m₂ : E) {s : ℝ} (hs : 0 < s) :
    ¬ Indist (Curve.approx 4 (ENNReal.ofReal (1 / 10 ^ 6)))
      (noisyEmbedding s m₂) (noisyEmbedding (2 * s) m₁) := by
  obtain ⟨S, hS, h⟩ := noisyEmbedding_halfspace_gain m₁ m₂ hs
  exact tdn_not_indist hS (by norm_num) h

/-- **The direction is important.** In dimension one with equal means, the narrow law is bounded by the wide
law: `Q S ≤ e⁴ P S` for every event (the density ratio is at most two). So the theorem
`noisyEmbedding_scale_two_not_indist` does not hold for the reverse order of the two laws. -/
theorem noisyEmbedding_scale_two_other_direction (m : ℝ) {s : ℝ} (hs : 0 < s) :
    Indist (Curve.approx 4 0) (noisyEmbedding (2 * s) m) (noisyEmbedding s m) := by
  have hlaw : ∀ σ : ℝ, 0 < σ → ∀ S, MeasurableSet S → noisyEmbedding σ m S =
      ∫⁻ x in S, ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * σ⁻¹ *
        Real.exp (-(x - m) ^ 2 / (2 * σ ^ 2))) := by
    intro σ hσ S hS
    have h1 : stdGaussian ℝ = gaussianReal 0 1 := by
      have h : (stdGaussian ℝ).map (innerSL ℝ (1 : ℝ)) = gaussianReal 0 1 := by
        rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
          variance_dual_stdGaussian, innerSL_apply_norm]
        simp
      have e : (innerSL ℝ (1 : ℝ) : ℝ → ℝ) = id := by funext x; simp
      rwa [e, Measure.map_id] at h
    obtain ⟨w, hw⟩ : ∃ w : ℝ≥0, (w : ℝ) = σ ^ 2 := ⟨⟨σ ^ 2, by positivity⟩, rfl⟩
    have h2 : noisyEmbedding σ m = gaussianReal m w := by
      rw [noisyEmbedding, isoGaussian, h1]
      simp only [smul_eq_mul]
      rw [gaussianReal_map_const_mul, gaussianReal_map_const_add]
      congr 1
      · ring
      · ext; rw [hw]; simp
    have hv : w ≠ 0 := by
      rw [← NNReal.coe_ne_zero, hw]; exact (pow_pos hσ 2).ne'
    rw [h2, gaussianReal_apply _ hv]
    refine lintegral_congr fun x => ?_
    simp only [gaussianPDF, gaussianPDFReal, hw]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le, mul_inv]
  rw [indist_approx_iff]
  intro S hS
  rw [add_zero, hlaw s hs S hS, hlaw (2 * s) (by positivity) S hS,
    ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : 2 ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  calc (√(2 * Real.pi))⁻¹ * s⁻¹ * Real.exp (-(x - m) ^ 2 / (2 * s ^ 2))
      ≤ (√(2 * Real.pi))⁻¹ * s⁻¹ * Real.exp (-(x - m) ^ 2 / (2 * (2 * s) ^ 2)) := by
        have : -(x - m) ^ 2 / (2 * s ^ 2) ≤ -(x - m) ^ 2 / (2 * (2 * s) ^ 2) := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith [sq_nonneg s])
        gcongr
    _ = 2 * ((√(2 * Real.pi))⁻¹ * (2 * s)⁻¹ * Real.exp (-(x - m) ^ 2 / (2 * (2 * s) ^ 2))) := by
        rw [mul_inv]; ring
    _ ≤ _ := by gcongr

/-- **Dimension 4096.** For all means and each `s > 0`, the hockey-stick divergence
`sup_S (P S - e⁵ Q S)` between `N(m₁, s² I)` and `N(m₂, (5 s / 4)² I)` is above `4999/5000`, in both
directions. The variance of the second law is `(25/16) s²`. -/
theorem noisyEmbedding_4096_hockeyStick (m₁ m₂ : EuclideanSpace ℝ (Fin 4096)) {s : ℝ}
    (hs : 0 < s) :
    ENNReal.ofReal (4999 / 5000) <
        hockeyStick 5 (noisyEmbedding s m₁) (noisyEmbedding (5 / 4 * s) m₂) ∧
      ENNReal.ofReal (4999 / 5000) <
        hockeyStick 5 (noisyEmbedding (5 / 4 * s) m₂) (noisyEmbedding s m₁) := by
  have hS : MeasurableSet {y : EuclideanSpace ℝ (Fin 4096) | ‖y - m₁‖ ^ 2 ≤ 5000 * s ^ 2} :=
    measurableSet_le (by fun_prop) measurable_const
  obtain ⟨h1, h2⟩ := noisyEmbedding_ball_4096 m₁ m₂ hs
  have c1 := probReal_compl_eq_one_sub (μ := noisyEmbedding s m₁) hS
  have c2 := probReal_compl_eq_one_sub (μ := noisyEmbedding (5 / 4 * s) m₂) hS
  have small : ∀ x : ℝ, x ≤ -32 → Real.exp x ≤ 1 / 2 ^ 32 := by
    intro x hx
    calc Real.exp x ≤ Real.exp (-32) := Real.exp_le_exp.2 hx
      _ = 1 / Real.exp 1 ^ 32 := by
          rw [← Real.exp_nat_mul, one_div, ← Real.exp_neg]; norm_num
      _ ≤ _ := by gcongr; linarith [Real.exp_one_gt_d9]
  have a1 := small (-37) (by norm_num)
  have a2 := small (-52) (by norm_num)
  have b1 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 5).le
  have b2 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos 5).le
  rw [← Real.exp_add] at b1 b2
  have a3 := small (5 + -37) (by norm_num)
  have a4 := small (5 + -52) (by norm_num)
  norm_num at a1 a2 a3 a4
  constructor
  · refine tdn_lt_hockeyStick hS (by norm_num) ?_
    norm_num at b1 b2 h1 h2 ⊢
    linarith
  · refine tdn_lt_hockeyStick hS.compl (by norm_num) ?_
    norm_num at b1 b2 h1 h2 ⊢
    linarith

/-! ### The printed proposition -/

/-- The contextual score `S₂ = (1/N) Σ_n f_n log (N / (1 + #{n | f_n ≥ θ}))` of one token. The input is the list
of its normalized frequencies `f_n` in `N` tasks. The paper permits each support threshold `θ` in `(0, 1)` and
gives `0.2` as an example. The instances of this file use `θ = 1/5`. -/
noncomputable def peclContext {N : ℕ} (θ : ℝ) (f : Fin N → ℝ) : ℝ :=
  1 / N * ∑ n, f n * Real.log (N / (1 + (Finset.univ.filter fun n => θ ≤ f n).card))

/-- The sensitivity score `S = 1 - exp (-γ S₁ - (1 - γ) S₂)`. -/
noncomputable def peclScore (γ S₁ S₂ : ℝ) : ℝ := 1 - Real.exp (-γ * S₁ - (1 - γ) * S₂)

/-- The budget `ε = lo + (hi - lo) (1 - S)²` of a token with score `S`. -/
noncomputable def peclBudget (lo hi S : ℝ) : ℝ := lo + (hi - lo) * (1 - S) ^ 2

/-- The score of the token `t` with the experimental weight `γ = 1/2`. Here `p t` is the probability of `t`
after the common prefix, `S₁ = -log (p t)`, and `S₂ t` is the contextual score. -/
noncomputable def peclTokenScore {V : Type*} (p S₂ : V → ℝ) (t : V) : ℝ :=
  peclScore (1 / 2) (-Real.log (p t)) (S₂ t)

/-- The budget of the token `t` with the bounds 1 and 10 of the paper. It depends on the secret token. -/
noncomputable def peclTokenBudget {V : Type*} (p S₂ : V → ℝ) (t : V) : ℝ :=
  peclBudget 1 10 (peclTokenScore p S₂ t)

/-- The noise scale of v1, Equation (5): `σ = C √(2 log (1.25 / δ)) / ε`. -/
noncomputable def peclSigmaV1 (C δ ε : ℝ) : ℝ := C * √(2 * Real.log (1.25 / δ)) / ε

/-- The noise scale of v2 and of the published version, Equation (7): `σ = 2 C √(2 log (1.25 / δ)) / ε`. -/
noncomputable def peclSigmaV2 (C δ ε : ℝ) : ℝ := 2 * C * √(2 * Real.log (1.25 / δ)) / ε

/-- The per-token guarantee, first reading: `M t S ≤ e^(ε t) · M t' S + δ` for all tokens `t`, `t'` and all
events `S`. The budget is that of the token on the left side. -/
def PerTokenDPOwn {V Ω : Type*} [MeasurableSpace Ω] (ε : V → ℝ) (δ : ℝ) (M : V → Measure Ω) :
    Prop :=
  ∀ t t', Indist (Curve.approx (ε t) (ENNReal.ofReal δ)) (M t') (M t)

/-- The per-token guarantee, second reading: `M t S ≤ e^(ε t') · M t' S + δ` for all tokens `t`, `t'` and all
events `S`. The budget is that of the token on the right side. -/
def PerTokenDPOther {V Ω : Type*} [MeasurableSpace Ω] (ε : V → ℝ) (δ : ℝ)
    (M : V → Measure Ω) : Prop :=
  ∀ t t', Indist (Curve.approx (ε t') (ENNReal.ofReal δ)) (M t') (M t)

/-- The release: the clipped embedding of the token `t` plus isotropic Gaussian noise with the scale
`σ (ε t)`. The scale depends on the token. -/
noncomputable def peclRelease {V : Type*} (σ : ℝ → ℝ) (C : ℝ) (ε : V → ℝ) (e : V → E) (t : V) :
    Measure E :=
  noisyEmbedding (σ (ε t)) (clip C (e t))

/-- With the weight `1/2` the budget is `1 + 9 p(t) exp (-S₂ t)`. -/
theorem peclTokenBudget_eq {V : Type*} {p S₂ : V → ℝ} {t : V} (hp : 0 < p t) :
    peclTokenBudget p S₂ t = 1 + 9 * p t * Real.exp (-S₂ t) := by
  have h : (1 - peclTokenScore p S₂ t) ^ 2 = p t * Real.exp (-S₂ t) := by
    rw [peclTokenScore, peclScore, sub_sub_cancel, ← Real.exp_nat_mul]
    conv_rhs => rw [← Real.exp_log hp, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [peclTokenBudget, peclBudget, h]; ring

/-- A token with probability in `(0, 1)` and contextual score at least zero has a score strictly between zero
and one. So a non-stopword token of this kind gets Gaussian noise in every version. -/
theorem peclTokenScore_mem {V : Type*} {p S₂ : V → ℝ} {t : V} (hp : 0 < p t) (hp1 : p t < 1)
    (hS : 0 ≤ S₂ t) : 0 < peclTokenScore p S₂ t ∧ peclTokenScore p S₂ t < 1 := by
  have h := Real.log_neg hp hp1
  rw [peclTokenScore, peclScore]
  refine ⟨sub_pos.2 (Real.exp_lt_one_iff.2 ?_), sub_lt_self _ (Real.exp_pos _)⟩
  linarith

/-- Two different tokens at one prefix have `p a + p b ≤ 1`. If the contextual scores are at least zero, the
two budgets have sum at most 11. So the budgets 10 and 9 are not possible together. -/
theorem peclTokenBudget_add_le {V : Type*} {p S₂ : V → ℝ} {a b : V} (ha : 0 < p a) (hb : 0 < p b)
    (hab : p a + p b ≤ 1) (hSa : 0 ≤ S₂ a) (hSb : 0 ≤ S₂ b) :
    peclTokenBudget p S₂ a + peclTokenBudget p S₂ b ≤ 11 := by
  rw [peclTokenBudget_eq ha, peclTokenBudget_eq hb]
  have h1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (neg_nonpos.2 hSa)) ha.le
  have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (neg_nonpos.2 hSb)) hb.le
  linarith

private theorem tdn_z_pos {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1.25) :
    0 < √(2 * Real.log (1.25 / δ)) :=
  Real.sqrt_pos.2 (mul_pos two_pos (Real.log_pos ((one_lt_div h0).2 h1)))

/-- The two printed noise scales are positive. -/
theorem peclSigma_pos {C δ ε : ℝ} (hC : 0 < C) (h0 : 0 < δ) (h1 : δ < 1.25) (hε : 0 < ε) :
    0 < peclSigmaV1 C δ ε ∧ 0 < peclSigmaV2 C δ ε := by
  have := tdn_z_pos h0 h1
  unfold peclSigmaV1 peclSigmaV2
  constructor <;> positivity

/-- In both versions the ratio of two noise scales is the inverse ratio of the budgets. -/
theorem peclSigma_ratio (C δ : ℝ) {ε ε' : ℝ} (hε : ε ≠ 0) (hε' : ε' ≠ 0) :
    peclSigmaV1 C δ ε = ε' / ε * peclSigmaV1 C δ ε' ∧
      peclSigmaV2 C δ ε = ε' / ε * peclSigmaV2 C δ ε' := by
  unfold peclSigmaV1 peclSigmaV2
  constructor <;> field_simp

/-- **Two tokens with budgets 2 and 4.** Let `p a = 1/9`, `p b = 1/3` and let both contextual scores be zero.
Then the budgets are 2 and 4. For `δ = 10⁻⁶`, each printed noise scale, each `C > 0`, each family of
embeddings and each `ε` up to the LARGER budget, the inequality `M a S ≤ e^ε M b S + δ` fails for some
event `S`. -/
theorem pecl_pair_not_indist [Nontrivial E] {V : Type*} {p S₂ : V → ℝ} {a b : V}
    (hpa : p a = 1 / 9) (hpb : p b = 1 / 3) (hSa : S₂ a = 0) (hSb : S₂ b = 0) (e : V → E)
    {C : ℝ} (hC : 0 < C) {σ : ℝ → ℝ}
    (hσ : σ = peclSigmaV1 C (1 / 10 ^ 6) ∨ σ = peclSigmaV2 C (1 / 10 ^ 6)) :
    peclTokenBudget p S₂ a = 2 ∧ peclTokenBudget p S₂ b = 4 ∧
      ∀ ε ≤ max (peclTokenBudget p S₂ a) (peclTokenBudget p S₂ b),
        ¬ Indist (Curve.approx ε (ENNReal.ofReal (1 / 10 ^ 6)))
          (peclRelease σ C (peclTokenBudget p S₂) e b)
          (peclRelease σ C (peclTokenBudget p S₂) e a) := by
  have ha : peclTokenBudget p S₂ a = 2 := by
    rw [peclTokenBudget_eq (by rw [hpa]; norm_num), hpa, hSa]; norm_num
  have hb : peclTokenBudget p S₂ b = 4 := by
    rw [peclTokenBudget_eq (by rw [hpb]; norm_num), hpb, hSb]; norm_num
  refine ⟨ha, hb, fun ε hε h => ?_⟩
  rw [ha, hb] at hε
  have hpos := peclSigma_pos (δ := 1 / 10 ^ 6) (ε := 4) hC (by norm_num) (by norm_num)
    (by norm_num)
  have hr := peclSigma_ratio C (1 / 10 ^ 6) (ε := 2) (ε' := 4) (by norm_num) (by norm_num)
  have h2 : 0 < σ 4 ∧ σ 2 = 2 * σ 4 := by
    rcases hσ with rfl | rfl
    · exact ⟨hpos.1, by rw [hr.1]; norm_num⟩
    · exact ⟨hpos.2, by rw [hr.2]; norm_num⟩
  rw [peclRelease, peclRelease, ha, hb, h2.2] at h
  exact noisyEmbedding_scale_two_not_indist _ _ h2.1
    (h.mono (Curve.approx_mono (hε.trans (by norm_num)) le_rfl))

/-- **The inequality as printed fails for these parameters, in both readings of the budget**, for the noise
scale of v1 and for the noise scale of v2 and the published version. -/
theorem pecl_not_perTokenDP [Nontrivial E] {V : Type*} {p S₂ : V → ℝ} {a b : V}
    (hpa : p a = 1 / 9) (hpb : p b = 1 / 3) (hSa : S₂ a = 0) (hSb : S₂ b = 0) (e : V → E)
    {C : ℝ} (hC : 0 < C) {σ : ℝ → ℝ}
    (hσ : σ = peclSigmaV1 C (1 / 10 ^ 6) ∨ σ = peclSigmaV2 C (1 / 10 ^ 6)) :
    ¬ PerTokenDPOwn (peclTokenBudget p S₂) (1 / 10 ^ 6)
        (peclRelease σ C (peclTokenBudget p S₂) e) ∧
      ¬ PerTokenDPOther (peclTokenBudget p S₂) (1 / 10 ^ 6)
        (peclRelease σ C (peclTokenBudget p S₂) e) := by
  obtain ⟨-, -, h⟩ := pecl_pair_not_indist hpa hpb hSa hSb e hC hσ
  exact ⟨fun H => h _ (le_max_left _ _) (H a b), fun H => h _ (le_max_right _ _) (H a b)⟩

/-- **Two tokens with budgets 5 and 4 in dimension 4096.** Let `p a = 4/9`, `p b = 1/3` and let both
contextual scores be zero. For each printed noise scale with `δ = 10⁻⁶`, each `C > 0` and all embeddings, the
hockey-stick divergence at level 5 between the two noisy embeddings is above `4999/5000`, in both
directions. -/
theorem pecl_4096 {V : Type*} {p S₂ : V → ℝ} {a b : V}
    (hpa : p a = 4 / 9) (hpb : p b = 1 / 3) (hSa : S₂ a = 0) (hSb : S₂ b = 0)
    (e : V → EuclideanSpace ℝ (Fin 4096)) {C : ℝ} (hC : 0 < C) {σ : ℝ → ℝ}
    (hσ : σ = peclSigmaV1 C (1 / 10 ^ 6) ∨ σ = peclSigmaV2 C (1 / 10 ^ 6)) :
    peclTokenBudget p S₂ a = 5 ∧ peclTokenBudget p S₂ b = 4 ∧
      ENNReal.ofReal (4999 / 5000) <
        hockeyStick 5 (peclRelease σ C (peclTokenBudget p S₂) e a)
          (peclRelease σ C (peclTokenBudget p S₂) e b) ∧
      ENNReal.ofReal (4999 / 5000) <
        hockeyStick 5 (peclRelease σ C (peclTokenBudget p S₂) e b)
          (peclRelease σ C (peclTokenBudget p S₂) e a) := by
  have ha : peclTokenBudget p S₂ a = 5 := by
    rw [peclTokenBudget_eq (by rw [hpa]; norm_num), hpa, hSa]; norm_num
  have hb : peclTokenBudget p S₂ b = 4 := by
    rw [peclTokenBudget_eq (by rw [hpb]; norm_num), hpb, hSb]; norm_num
  have hpos := peclSigma_pos (δ := 1 / 10 ^ 6) (ε := 5) hC (by norm_num) (by norm_num)
    (by norm_num)
  have hr := peclSigma_ratio C (1 / 10 ^ 6) (ε := 4) (ε' := 5) (by norm_num) (by norm_num)
  have h2 : 0 < σ 5 ∧ σ 4 = 5 / 4 * σ 5 := by
    rcases hσ with rfl | rfl
    · exact ⟨hpos.1, hr.1⟩
    · exact ⟨hpos.2, hr.2⟩
  refine ⟨ha, hb, ?_⟩
  rw [peclRelease, peclRelease, ha, hb, h2.2]
  exact noisyEmbedding_4096_hockeyStick _ _ h2.1

/-- The `(ε, δ)` form of `pecl_4096`: no `ε` up to the larger budget 5 and no `δ` up to `4999/5000` is
possible, in both directions. So both readings of the budget fail for each ordered pair. -/
theorem pecl_4096_not_indist {V : Type*} {p S₂ : V → ℝ} {a b : V}
    (hpa : p a = 4 / 9) (hpb : p b = 1 / 3) (hSa : S₂ a = 0) (hSb : S₂ b = 0)
    (e : V → EuclideanSpace ℝ (Fin 4096)) {C : ℝ} (hC : 0 < C) {σ : ℝ → ℝ}
    (hσ : σ = peclSigmaV1 C (1 / 10 ^ 6) ∨ σ = peclSigmaV2 C (1 / 10 ^ 6))
    {ε δ : ℝ} (hε : ε ≤ 5) (hδ : δ ≤ 4999 / 5000) :
    ¬ Indist (Curve.approx ε (ENNReal.ofReal δ)) (peclRelease σ C (peclTokenBudget p S₂) e b)
        (peclRelease σ C (peclTokenBudget p S₂) e a) ∧
      ¬ Indist (Curve.approx ε (ENNReal.ofReal δ)) (peclRelease σ C (peclTokenBudget p S₂) e a)
        (peclRelease σ C (peclTokenBudget p S₂) e b) := by
  obtain ⟨-, -, h1, h2⟩ := pecl_4096 hpa hpb hSa hSb e hC hσ
  have hc := Curve.approx_mono hε (ENNReal.ofReal_le_ofReal hδ)
  exact ⟨fun h => h1.not_ge (hockeyStick_le_iff.2 (h.mono hc)),
    fun h => h2.not_ge (hockeyStick_le_iff.2 (h.mono hc))⟩

/-- The normalized task frequencies of one distinguished token: `0.3` in five tasks and `0` in the sixth. Not all
tokens of a vocabulary can have these frequencies together (`peclExampleFreq_not_realizable`). -/
noncomputable def peclExampleFreq : Fin 6 → ℝ := ![3 / 10, 3 / 10, 3 / 10, 3 / 10, 3 / 10, 0]

/-- The contextual score of the example is zero: the support is five of six tasks, and `log (6 / 6) = 0`. -/
theorem peclContext_example : peclContext (1 / 5) peclExampleFreq = 0 := by
  have h : (Finset.univ.filter fun n => (1 / 5 : ℝ) ≤ peclExampleFreq n).card = 5 := by
    have : (Finset.univ.filter fun n => (1 / 5 : ℝ) ≤ peclExampleFreq n) =
        Finset.univ.erase 5 := by
      ext n
      fin_cases n <;> simp [peclExampleFreq] <;> norm_num
    rw [this]; simp
  rw [peclContext, h]
  norm_num

/-- The predictive distribution of the first example (budgets 2 and 4 for the first two tokens). -/
noncomputable def peclExampleProb : Fin 3 → ℝ := ![1 / 9, 1 / 3, 5 / 9]

/-- **An instance with supplied frequencies.** Three tokens with probabilities `1/9, 1/3, 5/9`, each with the
task frequencies `peclExampleFreq`. This is an instance of the Lean definitions only. Take a corpus
with at least one nonempty task whose entire vocabulary is these three tokens. Then the three tokens cannot all have these
normalized frequencies (`peclExampleFreq_not_realizable`; see `pecl_count_example` for an instance with counts).
The probabilities are positive and have sum one. All three fused scores are strictly between zero and one. The
per-token guarantee with `δ = 10⁻⁶` fails in both readings, for both printed noise scales and for all
embeddings. -/
theorem pecl_example [Nontrivial E] (e : Fin 3 → E) {C : ℝ} (hC : 0 < C) {σ : ℝ → ℝ}
    (hσ : σ = peclSigmaV1 C (1 / 10 ^ 6) ∨ σ = peclSigmaV2 C (1 / 10 ^ 6)) :
    let S₂ : Fin 3 → ℝ := fun _ => peclContext (1 / 5) peclExampleFreq
    (∀ t, 0 < peclExampleProb t) ∧ ∑ t, peclExampleProb t = 1 ∧
      (∀ t, 0 < peclTokenScore peclExampleProb S₂ t ∧ peclTokenScore peclExampleProb S₂ t < 1) ∧
      ¬ PerTokenDPOwn (peclTokenBudget peclExampleProb S₂) (1 / 10 ^ 6)
        (peclRelease σ C (peclTokenBudget peclExampleProb S₂) e) ∧
      ¬ PerTokenDPOther (peclTokenBudget peclExampleProb S₂) (1 / 10 ^ 6)
        (peclRelease σ C (peclTokenBudget peclExampleProb S₂) e) := by
  intro S₂
  have hS : ∀ t, S₂ t = 0 := fun _ => peclContext_example
  have h0 : ∀ t, 0 < peclExampleProb t := by
    intro t; fin_cases t <;> simp [peclExampleProb]
  have h1 : ∀ t, peclExampleProb t < 1 := by
    intro t; fin_cases t <;> simp [peclExampleProb] <;> norm_num
  refine ⟨h0, ?_, fun t => peclTokenScore_mem (h0 t) (h1 t) (hS t).ge, ?_⟩
  · simp [peclExampleProb, Fin.sum_univ_succ]; norm_num
  · exact pecl_not_perTokenDP (a := 0) (b := 1) (by simp [peclExampleProb])
      (by simp [peclExampleProb]) (hS 0) (hS 1) e hC hσ

/-- The predictive distribution of the second example (budgets 5 and 4 for the first two tokens). -/
noncomputable def peclExampleProb' : Fin 3 → ℝ := ![4 / 9, 1 / 3, 2 / 9]

/-- **An instance with supplied frequencies in dimension 4096.** Three tokens with probabilities
`4/9, 1/3, 2/9`, each with the task frequencies `peclExampleFreq`. As in `pecl_example`, in a
corpus with at least one nonempty task whose entire vocabulary is these three tokens, the three tokens cannot all
have these normalized frequencies (see `pecl_4096_count_example` for an instance with counts). All three fused
scores are strictly between zero and one. The per-token guarantee fails in both readings for each
claimed `δ'` up to `4999/5000`, when the noise is calibrated with `δ = 10⁻⁶`. -/
theorem pecl_4096_example (e : Fin 3 → EuclideanSpace ℝ (Fin 4096)) {C : ℝ} (hC : 0 < C)
    {σ : ℝ → ℝ} (hσ : σ = peclSigmaV1 C (1 / 10 ^ 6) ∨ σ = peclSigmaV2 C (1 / 10 ^ 6))
    {δ' : ℝ} (hδ' : δ' ≤ 4999 / 5000) :
    let S₂ : Fin 3 → ℝ := fun _ => peclContext (1 / 5) peclExampleFreq
    (∀ t, 0 < peclExampleProb' t) ∧ ∑ t, peclExampleProb' t = 1 ∧
      (∀ t, 0 < peclTokenScore peclExampleProb' S₂ t ∧ peclTokenScore peclExampleProb' S₂ t < 1) ∧
      ¬ PerTokenDPOwn (peclTokenBudget peclExampleProb' S₂) δ'
        (peclRelease σ C (peclTokenBudget peclExampleProb' S₂) e) ∧
      ¬ PerTokenDPOther (peclTokenBudget peclExampleProb' S₂) δ'
        (peclRelease σ C (peclTokenBudget peclExampleProb' S₂) e) := by
  intro S₂
  have hS : ∀ t, S₂ t = 0 := fun _ => peclContext_example
  have h0 : ∀ t, 0 < peclExampleProb' t := by
    intro t; fin_cases t <;> simp [peclExampleProb']
  have h1 : ∀ t, peclExampleProb' t < 1 := by
    intro t; fin_cases t <;> simp [peclExampleProb'] <;> norm_num
  have hp0 : peclExampleProb' 0 = 4 / 9 := by simp [peclExampleProb']
  have hp1 : peclExampleProb' 1 = 1 / 3 := by simp [peclExampleProb']
  obtain ⟨ha, hb, -, -⟩ := pecl_4096 hp0 hp1 (hS 0) (hS 1) e hC hσ
  have key := fun (ε : ℝ) (hε : ε ≤ 5) =>
    (pecl_4096_not_indist hp0 hp1 (hS 0) (hS 1) e hC hσ hε hδ').1
  refine ⟨h0, ?_, fun t => peclTokenScore_mem (h0 t) (h1 t) (hS t).ge,
    fun H => key _ ha.le (H 0 1), fun H => key _ (hb.trans_le (by norm_num)) (H 0 1)⟩
  simp [peclExampleProb', Fin.sum_univ_succ]; norm_num

/-! ### Two instances with explicit token counts

The two examples above take the task frequencies as given. The paper divides the count of a token in a task by the largest count in that
task. The next instances start from counts, so they satisfy this normalization. -/

/-- The normalized frequency of the token `t` in the task `n`: the count of `t`, divided by the largest count in the task. -/
noncomputable def peclTaskFreq {N : ℕ} {V : Type*} [Fintype V] (cnt : Fin N → V → ℕ) (t : V)
    (n : Fin N) : ℝ :=
  (cnt n t : ℝ) / ((Finset.univ.sup (cnt n) : ℕ) : ℝ)

/-- In a task with at least one token, some token has the normalized frequency one. -/
theorem exists_peclTaskFreq_eq_one {N : ℕ} {V : Type*} [Fintype V] {cnt : Fin N → V → ℕ}
    {n : Fin N} (h : ∃ t, 0 < cnt n t) : ∃ t, peclTaskFreq cnt t n = 1 := by
  obtain ⟨t₀, h₀⟩ := h
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨t₀, Finset.mem_univ _⟩ (cnt n)
  have hpos : 0 < cnt n t := ht ▸ h₀.trans_le (Finset.le_sup (f := cnt n) (Finset.mem_univ t₀))
  refine ⟨t, ?_⟩
  rw [peclTaskFreq, ht, div_self]
  exact_mod_cast hpos.ne'

/-- The frequencies of `pecl_example` and `pecl_4096_example` are not the normalized frequencies of a whole
vocabulary: no counts with a nonempty task give every token the frequencies `peclExampleFreq`. -/
theorem peclExampleFreq_not_realizable {V : Type*} [Fintype V] {cnt : Fin 6 → V → ℕ}
    (h : ∃ n t, 0 < cnt n t) : ¬ ∀ t n, peclTaskFreq cnt t n = peclExampleFreq n := by
  intro H
  obtain ⟨n, hn⟩ := h
  obtain ⟨t, ht⟩ := exists_peclTaskFreq_eq_one hn
  rw [H] at ht
  fin_cases n <;> norm_num [peclExampleFreq] at ht

/-- Token counts for four tokens in six tasks. In the first five tasks the counts are `30, 30, 100, 0`. In the
sixth task they are `0, 0, 0, 100`. -/
def peclCount : Fin 6 → Fin 4 → ℕ :=
  ![![30, 30, 100, 0], ![30, 30, 100, 0], ![30, 30, 100, 0], ![30, 30, 100, 0], ![30, 30, 100, 0],
    ![0, 0, 0, 100]]

/-- The counts after the replacement of one token `0` by the token `1` in the first task. -/
def peclCount' : Fin 6 → Fin 4 → ℕ :=
  ![![29, 31, 100, 0], ![30, 30, 100, 0], ![30, 30, 100, 0], ![30, 30, 100, 0], ![30, 30, 100, 0],
    ![0, 0, 0, 100]]

private theorem tdn_sup_count (n : Fin 6) :
    Finset.univ.sup (peclCount n) = 100 ∧ Finset.univ.sup (peclCount' n) = 100 := by
  revert n; decide

/-- The contextual scores from the counts: zero for the first three tokens and `(log 3) / 6` for the last one.
The replacement of one token `0` by the token `1` does not change them. -/
theorem peclContext_count :
    (fun t => peclContext (1 / 5) (peclTaskFreq peclCount t)) = ![0, 0, 0, Real.log 3 / 6] ∧
      (fun t => peclContext (1 / 5) (peclTaskFreq peclCount' t)) =
        ![0, 0, 0, Real.log 3 / 6] := by
  have key : ∀ cnt : Fin 6 → Fin 4 → ℕ, (∀ n, Finset.univ.sup (cnt n) = 100) →
      (∀ t n, 20 ≤ cnt n t ↔ (t ≠ 3 ∧ n ≠ 5) ∨ (t = 3 ∧ n = 5)) →
      (∀ n, cnt n 3 = if n = 5 then 100 else 0) →
      (fun t => peclContext (1 / 5) (peclTaskFreq cnt t)) = ![0, 0, 0, Real.log 3 / 6] := by
    intro cnt hsup hge h3
    have hf : ∀ t, (Finset.univ.filter fun n => (1 / 5 : ℝ) ≤ peclTaskFreq cnt t n) =
        Finset.univ.filter fun n => (t ≠ 3 ∧ n ≠ 5) ∨ (t = 3 ∧ n = 5) := by
      intro t
      ext n
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hge, peclTaskFreq, hsup, le_div_iff₀ (by norm_num)]
      norm_num
    funext t
    rw [peclContext, hf]
    by_cases ht : t = 3
    · subst ht
      have hc : (Finset.univ.filter fun n : Fin 6 =>
          ((3 : Fin 4) ≠ 3 ∧ n ≠ 5) ∨ ((3 : Fin 4) = 3 ∧ n = 5)).card = 1 := by decide
      rw [hc, ← Finset.sum_mul]
      have hs : ∑ n, peclTaskFreq cnt 3 n = 1 := by
        simp only [peclTaskFreq, hsup, h3]
        rw [Finset.sum_eq_single 5 (by intro n _ hn; simp [hn]) (by simp)]
        norm_num
      rw [hs]
      norm_num
      ring
    · have hc : (Finset.univ.filter fun n : Fin 6 => (t ≠ 3 ∧ n ≠ 5) ∨ (t = 3 ∧ n = 5)).card = 5 := by
        revert t; decide
      rw [hc]
      norm_num
      fin_cases t <;> first | rfl | exact absurd rfl ht
  exact ⟨key _ (fun n => (tdn_sup_count n).1) (by decide) (by decide),
    key _ (fun n => (tdn_sup_count n).2) (by decide) (by decide)⟩

/-- The predictive distribution of the first instance with counts (budgets 2 and 4 for the first two tokens). -/
noncomputable def peclCountProb : Fin 4 → ℝ := ![1 / 9, 1 / 3, 1 / 3, 2 / 9]

/-- The predictive distribution of the second instance with counts (budgets 5 and 4 for the first two tokens). -/
noncomputable def peclCountProb' : Fin 4 → ℝ := ![4 / 9, 1 / 3, 1 / 9, 1 / 9]

private theorem tdn_count_scores {p S₂ : Fin 4 → ℝ} (h0 : ∀ t, 0 < p t) (h1 : ∀ t, p t < 1)
    (hS : S₂ = ![0, 0, 0, Real.log 3 / 6]) (t : Fin 4) :
    0 < peclTokenScore p S₂ t ∧ peclTokenScore p S₂ t < 1 := by
  refine peclTokenScore_mem (h0 t) (h1 t) ?_
  have := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
  rw [hS]
  fin_cases t <;> simp
  positivity

/-- **An instance with explicit counts, budgets 2 and 4.** Four tokens, the counts `peclCount` in six tasks, and
the probabilities `1/9, 1/3, 1/3, 2/9`. The replacement of one token `0` by the token `1` in the first task gives
the counts `peclCount'` and keeps all four contextual scores. The predictive distribution at the common prefix is
the same for both inputs, so the budget function (the map from a token to its budget) is also the same. But the
budgets at the changed position are different: the token `0` has the budget 2 and the token `1` has the budget 4.
The probabilities are positive with sum one. All four fused scores are strictly between zero and one. The
per-token guarantee with `δ = 10⁻⁶` fails in both readings, for both printed noise scales, for each `C > 0` and
for all embeddings into a nontrivial space. -/
theorem pecl_count_example [Nontrivial E] (e : Fin 4 → E) {C : ℝ} (hC : 0 < C) {σ : ℝ → ℝ}
    (hσ : σ = peclSigmaV1 C (1 / 10 ^ 6) ∨ σ = peclSigmaV2 C (1 / 10 ^ 6)) :
    let S₂ : Fin 4 → ℝ := fun t => peclContext (1 / 5) (peclTaskFreq peclCount t)
    S₂ = (fun t => peclContext (1 / 5) (peclTaskFreq peclCount' t)) ∧
      (∀ t, 0 < peclCountProb t) ∧ ∑ t, peclCountProb t = 1 ∧
      (∀ t, 0 < peclTokenScore peclCountProb S₂ t ∧ peclTokenScore peclCountProb S₂ t < 1) ∧
      peclTokenBudget peclCountProb S₂ 0 = 2 ∧ peclTokenBudget peclCountProb S₂ 1 = 4 ∧
      ¬ PerTokenDPOwn (peclTokenBudget peclCountProb S₂) (1 / 10 ^ 6)
        (peclRelease σ C (peclTokenBudget peclCountProb S₂) e) ∧
      ¬ PerTokenDPOther (peclTokenBudget peclCountProb S₂) (1 / 10 ^ 6)
        (peclRelease σ C (peclTokenBudget peclCountProb S₂) e) := by
  intro S₂
  have hS : S₂ = ![0, 0, 0, Real.log 3 / 6] := peclContext_count.1
  have hS0 : S₂ 0 = 0 := by rw [hS]; rfl
  have hS1 : S₂ 1 = 0 := by rw [hS]; rfl
  have h0 : ∀ t, 0 < peclCountProb t := by
    intro t; fin_cases t <;> simp [peclCountProb]
  have h1 : ∀ t, peclCountProb t < 1 := by
    intro t; fin_cases t <;> simp [peclCountProb] <;> norm_num
  have hp0 : peclCountProb 0 = 1 / 9 := by simp [peclCountProb]
  have hp1 : peclCountProb 1 = 1 / 3 := by simp [peclCountProb]
  obtain ⟨ha, hb, -⟩ := pecl_pair_not_indist hp0 hp1 hS0 hS1 e hC hσ
  refine ⟨hS.trans peclContext_count.2.symm, h0, ?_, tdn_count_scores h0 h1 hS, ha, hb,
    pecl_not_perTokenDP hp0 hp1 hS0 hS1 e hC hσ⟩
  simp [peclCountProb, Fin.sum_univ_succ]; norm_num

/-- **An instance with explicit counts in dimension 4096, budgets 5 and 4.** The counts are those of
`pecl_count_example` and the probabilities are `4/9, 1/3, 1/9, 1/9`. The per-token guarantee fails in both
readings for each claimed `δ'` up to `4999/5000`, when the noise is calibrated with `δ = 10⁻⁶`. -/
theorem pecl_4096_count_example (e : Fin 4 → EuclideanSpace ℝ (Fin 4096)) {C : ℝ} (hC : 0 < C)
    {σ : ℝ → ℝ} (hσ : σ = peclSigmaV1 C (1 / 10 ^ 6) ∨ σ = peclSigmaV2 C (1 / 10 ^ 6))
    {δ' : ℝ} (hδ' : δ' ≤ 4999 / 5000) :
    let S₂ : Fin 4 → ℝ := fun t => peclContext (1 / 5) (peclTaskFreq peclCount t)
    S₂ = (fun t => peclContext (1 / 5) (peclTaskFreq peclCount' t)) ∧
      (∀ t, 0 < peclCountProb' t) ∧ ∑ t, peclCountProb' t = 1 ∧
      (∀ t, 0 < peclTokenScore peclCountProb' S₂ t ∧ peclTokenScore peclCountProb' S₂ t < 1) ∧
      peclTokenBudget peclCountProb' S₂ 0 = 5 ∧ peclTokenBudget peclCountProb' S₂ 1 = 4 ∧
      ¬ PerTokenDPOwn (peclTokenBudget peclCountProb' S₂) δ'
        (peclRelease σ C (peclTokenBudget peclCountProb' S₂) e) ∧
      ¬ PerTokenDPOther (peclTokenBudget peclCountProb' S₂) δ'
        (peclRelease σ C (peclTokenBudget peclCountProb' S₂) e) := by
  intro S₂
  have hS : S₂ = ![0, 0, 0, Real.log 3 / 6] := peclContext_count.1
  have hS0 : S₂ 0 = 0 := by rw [hS]; rfl
  have hS1 : S₂ 1 = 0 := by rw [hS]; rfl
  have h0 : ∀ t, 0 < peclCountProb' t := by
    intro t; fin_cases t <;> simp [peclCountProb']
  have h1 : ∀ t, peclCountProb' t < 1 := by
    intro t; fin_cases t <;> simp [peclCountProb'] <;> norm_num
  have hp0 : peclCountProb' 0 = 4 / 9 := by simp [peclCountProb']
  have hp1 : peclCountProb' 1 = 1 / 3 := by simp [peclCountProb']
  obtain ⟨ha, hb, -, -⟩ := pecl_4096 hp0 hp1 hS0 hS1 e hC hσ
  have key := fun (ε : ℝ) (hε : ε ≤ 5) =>
    (pecl_4096_not_indist hp0 hp1 hS0 hS1 e hC hσ hε hδ').1
  refine ⟨hS.trans peclContext_count.2.symm, h0, ?_, tdn_count_scores h0 h1 hS, ha, hb,
    fun H => key _ ha.le (H 0 1), fun H => key _ (hb.trans_le (by norm_num)) (H 0 1)⟩
  simp [peclCountProb', Fin.sum_univ_succ]; norm_num

/-! ### One common noise scale -/

/-- **The classical calibration for one common scale.** For `0 < ε ≤ 1`, `0 < δ < 1` and two means at distance
at most `2 C`, the SAME scale `2 C √(2 log (1.25 / δ)) / ε` gives `(ε, δ)`-closeness. This is a corollary of
`gaussian_mechanism_approx`. -/
theorem noisyEmbedding_classical {C δ ε : ℝ} (hC : 0 < C) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) {m₁ m₂ : E} (hm : ‖m₁ - m₂‖ ≤ 2 * C) :
    Indist (Curve.approx ε (ENNReal.ofReal δ)) (noisyEmbedding (peclSigmaV2 C δ ε) m₁)
      (noisyEmbedding (peclSigmaV2 C δ ε) m₂) := by
  have hσ := (peclSigma_pos hC hδ0 (hδ1.trans (by norm_num)) hε0).2
  have hz := tdn_z_pos hδ0 (hδ1.trans (by norm_num))
  have hz2 : √(2 * Real.log (1.25 / δ)) ^ 2 = 2 * Real.log (1.25 / δ) :=
    Real.sq_sqrt (mul_nonneg two_pos.le
      (Real.log_nonneg ((one_le_div hδ0).2 (hδ1.le.trans (by norm_num)))))
  have hμ : 2 * C / peclSigmaV2 C δ ε = ε / √(2 * Real.log (1.25 / δ)) := by
    rw [peclSigmaV2]; field_simp
  set z := √(2 * Real.log (1.25 / δ)) with hzdef
  -- the Gaussian mechanism theorem of the library, for the two-point input space
  have h := gaussian_mechanism_approx (E := E) hσ (Adj := fun a b : Bool => a = true ∧ b = false)
    (Δ := 2 * C) (by positivity) (f := fun a => if a then m₁ else m₂)
    (by rintro a b ⟨rfl, rfl⟩; simpa [dist_eq_norm] using hm) hε0.le
  have h' : Indist (Curve.approx ε (deltaGauss ε (2 * C / peclSigmaV2 C δ ε)))
      (noisyEmbedding (peclSigmaV2 C δ ε) m₁) (noisyEmbedding (peclSigmaV2 C δ ε) m₂) := by
    have := h (a := true) (b := false) ⟨rfl, rfl⟩
    simpa [ShiftNoise.mech, ShiftNoise.ofGDP, noisyEmbedding] using this
  refine h'.mono (Curve.approx_mono le_rfl ?_)
  -- the closed form of the profile is at most `δ`
  have hδz : δ = 5 / 4 * Real.exp (-z ^ 2 / 2) := by
    rw [show -z ^ 2 / 2 = -Real.log (1.25 / δ) by rw [neg_div, hz2]; ring, Real.exp_neg,
      Real.exp_log (by positivity)]
    field_simp; norm_num
  rw [hμ]
  refine tsub_le_self.trans ?_
  rw [← ofReal_Phi]
  refine ENNReal.ofReal_le_ofReal ?_
  have harg : -ε / (ε / z) + ε / z / 2 = -(z - ε / (2 * z)) := by field_simp; ring
  rw [harg]
  set r := z - ε / (2 * z) with hr
  have e2 := Real.exp_one_lt_d9
  rcases le_total 0 r with h0 | h0
  · have hr2 : z ^ 2 - 1 ≤ r ^ 2 := by
      have : r ^ 2 = z ^ 2 - ε + (ε / (2 * z)) ^ 2 := by rw [hr]; field_simp; ring
      rw [this]; linarith [sq_nonneg (ε / (2 * z))]
    have h3 : Real.exp (1 / 2) ≤ 2 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [← Real.exp_nat_mul]; norm_num; linarith
    calc Phi (-r) ≤ 1 / 2 * Real.exp (-r ^ 2 / 2) := tdn_Phi_neg_le h0
      _ ≤ 1 / 2 * Real.exp (1 / 2 + -z ^ 2 / 2) := by gcongr; linarith
      _ ≤ 1 / 2 * (2 * Real.exp (-z ^ 2 / 2)) := by rw [Real.exp_add]; gcongr
      _ ≤ δ := by rw [hδz]; linarith [Real.exp_pos (-z ^ 2 / 2)]
  · -- the small remaining range `0.44 < z² ≤ 1 / 2`
    have hzsq : z ^ 2 ≤ 1 / 2 := by
      have : z * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hz.le h0
      have h4 : z * r = z ^ 2 - ε / 2 := by rw [hr]; field_simp
      linarith
    have h5 : 15 / 16 ≤ δ := by
      rw [hδz]; linarith [Real.add_one_le_exp (-z ^ 2 / 2)]
    have h6 : 2 / 5 < z ^ 2 := by
      linarith [Real.add_one_le_exp (-z ^ 2 / 2)]
    have h7 : 63 / 100 ≤ z := by nlinarith
    have h8 : ε / (2 * z) ≤ 4 / 5 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h9 : Phi (-r) ≤ Phi (1 / 5) := Phi_strictMono.monotone (by rw [hr]; linarith)
    have h10 := tdn_Phi_neg_ge (a := 1 / 5) (b := 1) (by norm_num) (by norm_num)
    have h11 := tdn_phi_ge 1
    have h12 := Real.add_one_le_exp (-1 ^ 2 / 2 : ℝ)
    have h13 := Phi_neg (1 / 5)
    norm_num at h10 h11 h12
    linarith

/-- **A valid alternative: one common scale.** Let `ε₀ ≤ 1` be a lower bound of all budgets. If every token
(also a token with score zero) gets the noise scale `2 C √(2 log (1.25 / δ)) / ε₀`, then the per-token
guarantee holds for all tokens, in both readings, for all embeddings and each `δ` in `(0, 1)`. -/
theorem pecl_common_scale {V : Type*} (e : V → E) {C δ ε₀ : ℝ} (hC : 0 < C) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1) {ε : V → ℝ} (hε : ∀ t, ε₀ ≤ ε t) :
    PerTokenDPOwn ε δ (fun t => noisyEmbedding (peclSigmaV2 C δ ε₀) (clip C (e t))) ∧
      PerTokenDPOther ε δ (fun t => noisyEmbedding (peclSigmaV2 C δ ε₀) (clip C (e t))) := by
  have h : ∀ t t', Indist (Curve.approx ε₀ (ENNReal.ofReal δ))
      (noisyEmbedding (peclSigmaV2 C δ ε₀) (clip C (e t')))
      (noisyEmbedding (peclSigmaV2 C δ ε₀) (clip C (e t))) := fun t t' =>
    noisyEmbedding_classical hC hδ0 hδ1 hε0 hε1 (norm_clip_sub_clip_le_two hC.le _ _)
  exact ⟨fun t t' => (h t t').mono (Curve.approx_mono (hε t) le_rfl),
    fun t t' => (h t t').mono (Curve.approx_mono (hε t') le_rfl)⟩

/-- The common scale for the budgets of the paper. They are at least 1, so the scale for the smallest budget
`ε₀ = 1` gives the guarantee for every token, with no condition on the scores. -/
theorem pecl_common_scale_budget {V : Type*} (e : V → E) (p S₂ : V → ℝ) {C δ : ℝ} (hC : 0 < C)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    PerTokenDPOwn (peclTokenBudget p S₂) δ
        (fun t => noisyEmbedding (peclSigmaV2 C δ 1) (clip C (e t))) ∧
      PerTokenDPOther (peclTokenBudget p S₂) δ
        (fun t => noisyEmbedding (peclSigmaV2 C δ 1) (clip C (e t))) := by
  refine pecl_common_scale e hC hδ0 hδ1 one_pos le_rfl fun t => ?_
  rw [peclTokenBudget, peclBudget]
  linarith [mul_nonneg (show (0 : ℝ) ≤ 10 - 1 by norm_num)
    (sq_nonneg (1 - peclTokenScore p S₂ t))]

end DPLean
