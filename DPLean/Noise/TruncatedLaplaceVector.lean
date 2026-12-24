import DPLean.OneDirection.RandomShift
import DPLean.Core.Sensitivity
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Truncated Laplace noise on every coordinate of a word embedding

This file is about Theorem 3 of arXiv 2410.08027, version 1 (the only arXiv version). The reading is: the noise
coordinates are independent, the observer gets the noisy embedding, and two inputs are any two different words of a
public vocabulary. For the parameters below, the inequality as printed fails. The parameters are those of the
experiments of the paper: dimension 300 with budgets `0.05, 0.1, 0.2, 0.5, 1, 5`, dimension 500 with budget `10`,
dimension 1700 with budget `20`, and `δ = 4^(-d)` in dimension `d`.

The embeddings are artificial. They are not those of a trained model. For all eight settings, the inequality as printed
fails for the noisy vector and for the word that Algorithm 1 returns. The construction for the released word uses one
original projection site outside the clipping ball, with a norm above `5 C`. Equation (2) of the paper permits this. For the four
budgets through `0.5`, a separate Lean construction uses three sites inside the clipping ball.

In dimension one the printed guarantee holds whenever `0 < ε < 2 δ`. At `ε = 2 δ` the printed width is undefined. The limiting
ordinary Laplace law satisfies pure `ε`-differential privacy (not in Lean). The finite-width theorem of this file excludes this
endpoint.

In dimension `d` a repair keeps the printed rate and uses a corrected half-width with its own normalizer. Let `m` be the number
of informative coordinates, and let `C > 0`, `ε > 0` and `δ > 0`. Then `2 ε ≤ √d` and `6 √m δ ≤ 1` are sufficient. The corrected
half-width can be larger or smaller than the printed one. It is larger at the settings of the numerical list below. It is
smaller for `d = m = C = 1` and `ε = δ = 0.1` (`truncLapCorrectedWidth_lt_printed`).

The formalization uses the mathematical analysis in Sections 1 and 6 of the referee report
`reviews/codex_scan9_text_check.md`. An independent audit (`reviews/codex_scan10_lean_audit_d1.md`, Section 2) compared the
definitions and claims with arXiv 2410.08027v1. The audit also checked the abstract and the bibliographic record of the EMNLP 2024
proceedings version (pages 3980 to 3993). The theorem and the proof of the proceedings version remain unchecked, so this file makes
no statement about them. The Lean theorems are statements about the definitions of this file. The section "Modelling choices"
says how the definitions model the paper.

## The setting

A word `w` has a public embedding `φ w` in `ℝ^d`. The mechanism clips it to the Euclidean norm `C` and adds noise
(`truncLapMech`). The noise coordinates are independent. Each one has the density `e^(-α |z|) / B` on `[-A, A]`
(`truncLap`). The printed parameters are

* `α = ε / (2 C √d)` (`truncLapPrintedRate`),
* `A = -(1 / α) log (1 - ε / (2 δ^(1/d) √d))` (`truncLapPrintedWidth`),
* `B = 2 C / δ^(1/d)` (`truncLapPrintedNorm`),

for `0 < ε < 2 δ^(1/d) √d`. Then `B` is the correct normalizer (`truncLapPrinted_spec`). The printed claim is
`(ε, δ)`-differential privacy for every pair of words: `DP (fun w w' => w ≠ w') (Curve.approx ε δ)`.

Algorithm 1 returns the word whose original embedding is nearest to the noisy vector. `IsNearestWord φ proj` says
that `proj` is such a rule. For every nonempty finite vocabulary, a measurable nearest-word rule exists
(`exists_isNearestWord`). The counterexamples hold for every measurable nearest-word rule, including every measurable
treatment of ties.

## The results

*The exact loss of one pair.*

* `hockeyStick_truncLapVec`, `truncLapVec_isLeast`: let `α > 0` and `A > 0`, let `s` be the difference of the two centers, and let
  `α ‖s‖₁ ≤ ε`. Then the hockey-stick divergence at level `ε` is `1 - ∏ i, (1 - T |s i|)`
  (`truncLapLoss`), in both directions, and this is the least `δ ≥ 0` for the pair. Here `T r` is the probability that one
  noise coordinate is above `A - r` (`truncLapTail`, `truncLap_real_Ioi`). The value is attained by the event "outside
  the support of the other law", which has probability zero under the other law (`truncLapVec_event`).

*The printed guarantee fails.*

* `truncLapMech_line_fails`: take two words with clipped embeddings `C e₁` and `-C e₁`. The mechanism with the
  printed parameters has no `(ε', δ')` guarantee, for every comparison level `ε'` and every nonnegative
  `δ' < min (1/2) (δ^(1/d) - ε / (2 √d))`.
* `truncLapWord_line_fails`: the same for the released word, if `δ^(1/d) ≤ 1/2`. The original sites are `C e₁`, `-C e₁` and
  `(2 A - 3 C) e₁`. Every additional site is on the same line at a coordinate of at most `C`.
* `truncLap_dim_four_fails`, `truncLap_dim_four_printed`: `d = 4`, `C = 1`, `ε = 1/2`, `δ = 1/256`, three words.
  The printed parameters are `α = 1/8`, `A = 8 log 2`, `B = 8` (`truncLapPrinted_dim_four`). The noisy vector and the
  released word have no `(ε', δ')` guarantee for every `ε'` and every `δ'` with `0 ≤ δ' < 1/8`. This is a small mathematical
  illustration, not a setting of the experiments.
* `truncLap_quarter_fails`: `δ = 4^(-d)`, each `d` and `ε > 0` with `4^(-d) < 1/4 - ε / (2 √d)`, and a vocabulary of `n ≥ 3`
  different embeddings.
* `truncLap_experiments_fail`: all eight settings of the experiments (`truncLapSettings`), each `C > 0`, a vocabulary
  of 10000 different embeddings, the noisy vector and the released word. One site is outside the clipping ball. The other 9999
  sites are at different positions of the segment from `-C e₁` to `C e₁`.
* `truncLapWord_ball_fails`, `truncLapWord_ball_dim_four`, `truncLapWord_ball_experiments`: the released word also fails
  with three embeddings that all have norm at most `C`. The general theorem needs `2 ε < √d` and
  `e^ε (1 + ε / (2 √d)) < 2 - 4 · 4^(-d)`. This covers `d = 4` as above and the four settings with `ε ≤ 1/2`.

*The true `δ` of the printed mechanism.* Fix a nonempty set `S` of `m` informative coordinates. Assume that every original embedding
is zero outside `S`. The mechanism adds noise in all `d` coordinates, and the observer gets the noisy vector.

* `truncLapLoss_le_diagonal`: for `0 < R ≤ A` and `e^(α R) ≤ (2 e^(α A) - 1) (1 - α R)` (the concavity condition), the displacement with
  the equal coordinates `R / √m` on `S` maximizes the loss `1 - ∏ i, (1 - T |s i|)` over the displacements on `S` of Euclidean norm at
  most `R`.
* `truncLapVec_worst_isLeast`: for clipped embeddings, take `R = 2 C` and assume also `2 α C √m ≤ ε`. This gives the least `δ` that is
  valid for all vocabularies.
* `truncLap_true_delta`: with the printed parameters, `δ = 4^(-d)` and `0 < 2 ε < √d`, these conditions hold automatically. The least `δ`
  that is valid for all vocabularies is `1 - (1 - (1 - 2 c) / (4 c) · (e^(c / √m) - 1))^m` with `c = ε / √d` (`truncLapWorst d m ε`).
  It is attained by two words.
* `truncLapWorst_ge`: this value is at least `1 - exp (-√m (1 - 2 ε / √d) / 4)`.
* `truncLapWorst_values`: lower bounds at the eight settings (table below).
* `truncLap_experiments_delta`: at each of the eight settings there are two words such that a guarantee `(ε', δ')` needs
  `δ' > 0.264`, for every `ε'`. This full-dimensional result permits displacements in all coordinates.
* `truncLap_experiments_delta_padded`: there are also two such words that are zero outside the first 300 coordinates. For them a
  guarantee needs `δ' > 0.121`.

| `d` | informative `m` | `ε` | printed `δ` | Lean bound: the true `δ` is above | true `δ` (numerical) |
|---:|---:|---:|---:|---:|---:|
| 300 | 300 | 0.05 | `4^(-300)` | 0.986 | 0.986920 |
| 300 | 300 | 0.1 | `4^(-300)` | 0.986 | 0.986589 |
| 300 | 300 | 0.2 | `4^(-300)` | 0.985 | 0.985901 |
| 300 | 300 | 0.5 | `4^(-300)` | 0.983 | 0.983618 |
| 300 | 300 | 1 | `4^(-300)` | 0.978 | 0.978959 |
| 300 | 300 | 5 | `4^(-300)` | 0.839 | 0.842946 |
| 500 | 500 | 10 | `4^(-500)` | 0.445 | 0.449246 |
| 1700 | 1700 | 20 | `4^(-1700)` | 0.264 | 0.266267 |
| 500 | 300 | 10 | `4^(-500)` | 0.366 | 0.370893 |
| 1700 | 300 | 20 | `4^(-1700)` | 0.121 | 0.122908 |

The last column is a numerical evaluation of the exact formula of `truncLap_true_delta`, not a Lean theorem.

*What is valid, and the repair.*

* `truncLapMech_dim_one`: in dimension one the printed guarantee holds, for `C > 0` and `0 < ε < 2 δ`.
* `truncLapPrintedWidth_endpoint`: at `ε = 2 δ` the Lean formula of the printed width has the value `0`, because Lean defines
  `log 0 = 0`, and the measure `truncLap α 0 B` is zero. So the Lean definitions have no meaning at this endpoint.
* `truncLapCorrectedWidth_isLeast`: fix a rate `α > 0`. The corrected half-width is
  `A* = (1 / α) log (1 + (e^(2 α C / √m) - 1) / (2 (1 - (1 - δ)^(1/m))))` (`truncLapCorrectedWidth`), with its own normalizer. Assume
  `C > 0`, `0 < δ < 1`, `A* ≥ 2 C`, `2 α C √m ≤ ε`, and the concavity condition for `R = 2 C` at `A*`. Then `A*` is the least positive
  half-width that gives the `(ε, δ)` guarantee of the noisy vector for all vocabularies that are zero outside `S`. The competing
  half-widths do not need the concavity condition.
* `truncLap_corrected_isLeast`: with the printed rate, `C > 0`, `ε > 0` and `δ > 0`, the conditions `2 ε ≤ √d` and `6 √m δ ≤ 1` are
  sufficient for this. `truncLap_corrected_printed_delta` is the case `δ = 4^(-d)`, `d ≥ 2`, `2 ε ≤ √d`.
* `truncLapCorrectedWidth_lt_printed`: for `d = m = C = 1` and `ε = δ = 0.1` these conditions hold, and the corrected half-width is
  smaller than the printed one. (Numerical values, not Lean theorems: `8.45109` and `13.86294`.)

Numerical evaluations for `C = 1`, `m = d` and `δ = 4^(-d)` give the following pairs of printed and corrected half-widths. They are not
Lean theorems. At `(d, ε) = (300, 0.05), (300, 5), (500, 10), (1700, 20)`, the pairs are approximately `(4.01, 285580)`,
`(5.97, 2887.8)`, `(10.05, 3107.1)`, `(14.48, 9726.4)`.

## The proof

*Exact loss.* On the common part of the two supports the density ratio is at most `e^(α ‖s‖₁) ≤ e^ε`. So only the points
outside the support of the second law can give a loss. A point stays in this support if every coordinate stays in
its interval. The coordinates are independent, so this probability is a product.

*Where the printed argument stops.* Appendix B of the paper bounds the volume of the support difference by `(2 C)^d`. The product of the
coordinate exit lengths controls only simultaneous exits. The support difference also contains the points that leave through a single
coordinate. For an axial displacement of length `2 C < 2 A`, its volume is `2 C (2 A)^(d - 1)`. (This paragraph is from Section 1.5 of
the referee report and from the audit. The volumes are not in Lean.)

*Worst displacement.* Put `F u = -log (1 + κ - κ e^(√u))` with `κ = 1 / (2 (e^(α A) - 1))`. The log of the probability to
stay is `-∑ i, F ((α s i)²)`. The function `F` increases, and it is concave under the condition of the theorem. Then
use Jensen's inequality.

## Verdicts (from the referee report, Section 1.1)

The following verdicts concern arXiv version 1 and the stated mathematical readings. CONFIRMED AS PRINTED FAILS means that the
inequality as printed fails for these parameters. The last column says which results have Lean proofs. The entries "not in Lean" rely on
the referee report.

| Example | Verdict | In this file |
|---|---|---|
| Theorem 3, noisy vector, displacement along one coordinate | CONFIRMED AS PRINTED FAILS | `truncLapMech_line_fails`, `truncLap_experiments_fail` |
| Theorem 3, displacement with equal coordinates, `d = 300`, `500`, `1700` | CONFIRMED AS PRINTED FAILS | `truncLap_true_delta`, `truncLapWorst_values` |
| 300 original dimensions, dummy coordinates equal to zero | CONFIRMED AS PRINTED FAILS | `truncLap_experiments_delta_padded` |
| Algorithm 1, three words in the clipping ball, `ε ≤ 1/2` | CONFIRMED AS PRINTED FAILS | `truncLapWord_ball_experiments` (the middle word is at a different place) |
| Algorithm 1, a third word outside the clipping ball, all eight budgets | CONFIRMED AS PRINTED FAILS | `truncLapWord_line_fails`, `truncLap_experiments_fail` |
| Algorithm 1, only unit vectors, all eight budgets | CONFIRMED AS PRINTED FAILS | not in Lean |
| Theorem 3 with one common noise value for all coordinates (literal repeated subscript) | DEPENDS ON A READING | not in Lean |
| EMNLP 2024 proceedings version, all examples | NOT CONFIRMED | no statement |

## Modelling choices (from the referee report, Section 1.3)

| Modelling choice | Verdict | Reason |
|---|---|---|
| Any two different vocabulary words | MATCHES THE PAPER | Definition 2 quantifies over all word pairs. |
| One changed word in a sentence of fixed length | MATCHES THE PAPER | A sentence of length one is sufficient. |
| Public embedding table | MATCHES THE PAPER | Section 2 of the paper. |
| Euclidean clipping, any threshold `C > 0` | MATCHES THE PAPER | Equation (1). The threshold is a hyperparameter. |
| Independent coordinates | MATCHES THE PAPER | Section 4 of the paper says this. The vector in Theorem 3 repeats one subscript. |
| Observe the noisy vector in Theorem 3 | MATCHES THE PAPER | This is the mechanism of the theorem. |
| Observe only the projected word in Algorithm 1 | MATCHES THE PAPER | The returned object is a string. |
| Projection onto the original embeddings | MATCHES THE PAPER | Equation (2). |
| All original embeddings have norm at most `C` | DIFFERS | Equation (1) permits larger embeddings, and the third word of `truncLapWord_line_fails` is larger. The theorems `truncLapWord_ball_*` satisfy this extra restriction. |
| Artificial vocabulary | MATCHES THE PAPER | The theorem has no condition on the embedding table. |
| Vocabulary of exactly 10000 words | DIFFERS for the small examples | This is an experimental choice. `truncLap_experiments_fail` has 10000 words. |
| Any displacement in all padded coordinates (`d = 500`, `1700`) | DIFFERS for the padding experiment | The full-dimensional result permits displacements in all coordinates. The padded result assumes 300 informative coordinates and zero padding. |
| Real GloVe, fastText or trained random embeddings that give the examples | CANNOT TELL | The tables were not examined. |
| The public code does the stated clipping | CANNOT TELL | The code was not examined. |

Two more choices of this file.

* The printed theorem permits `ε = 2 δ^(1/d) √d`. There the logarithm has the argument zero, so the printed formula gives no finite
  width, and the limit law is the ordinary Laplace law. This file needs the strict inequality.
* The dummy coordinates are zeros in this file (`φ w i = 0` for `i ∉ S`). Zero padding is preserved by clipping. Dummy coordinates with
  a fixed nonzero value can become different after clipping, because two words can have different clipping factors. The paper specifies
  the padded dimensions at the budgets `10` and `20`, but it leaves the padding values unspecified.

## What stays valid (from the referee report, Section 1.15)

* Theorem 1 (ordinary Laplace noise, with the usual symmetric density) and Theorem 2 (Gaussian noise, under its stated
  sufficient conditions).
* The density-ratio argument on the common part of the supports.
* The guarantee in dimension one, for `0 < ε < 2 δ` (`truncLapMech_dim_one`).
* For finite support and `δ ≤ e^(-d)`, the comparison of the noise variances around the clipped center.
* Post-processing of a mechanism that has a valid guarantee.

Of this list, this file proves only the density ratio (inside the proof of the exact loss) and dimension one. The report
found no reason to doubt the measured utility or attack scores.

## Limits

* These are worst-case statements about artificial public vocabularies. They do not give the privacy loss of a trained
  embedding table, and no attack on a real text was made.
* The condition of `truncLap_quarter_fails` is only sufficient. For `δ = 4^(-d)` the printed guarantee can be valid for
  `ε` very close to `√d / 2`, because the worst loss goes to zero there (from the referee report; not in Lean).
* `truncLap_true_delta` and the calibration theorems are about the noisy vector. They do not contain the nearest-word projection.
* The referee report also gives unit-norm examples for all eight settings. For `A > 2 C` and `α ‖s‖₁ ≤ ε`, it realizes the exact
  vector loss after projection, if additional unrestricted public sites are permitted. These constructions are not in this Lean file.
* The theorem on the worst displacement needs the concavity condition. The report gives a numerical example outside this
  condition where the displacement with equal coordinates is not the worst one.
* This file does not say anything about the accuracy of the repaired mechanism.

## Earlier work

The verdicts are from the referee report (Section 1.16) and from the audit report (Section 2.8). The search was not exhaustive.

* KNOWN: the scalar truncated Laplace calibration, with half-width `(Δ / ε) log (1 + (e^ε - 1) / (2 δ))`. Source: "Privacy and Utility
  Tradeoff in Approximate Differential Privacy", arXiv 1810.00877 (1 October 2018; v2, 5 February 2019).
* FOLLOWS EASILY from the scalar argument: the product formula for the exact loss of a fixed displacement, and the guarantee in
  dimension one.
* NOT FOUND: a public counterexample to Theorem 3 at the eight settings, the constructions for the released word, the condition under
  which the displacement with equal coordinates is the worst one, and the least half-width under the stated hypotheses.

Two related sources. "Distributed Least-Squares Optimization Solvers with Differential Privacy", arXiv 2403.01435v1 (March 2024), has
independent truncated Laplace noise on a vector. Its adjacency relation changes exactly one coordinate, so the scalar calculation
applies. arXiv 2106.07094v1 (13 June 2021) has a discrete mechanism. Appendix B of the paper names it as the motivation of its proof.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace DPLean

/-! ### One coordinate: the truncated Laplace law -/

/-- The truncated Laplace law on `ℝ`, with the printed density `e^(-α |z|) / B` on `[-A, A]` and `0` outside. The
normalizer `B` is a free parameter, as in the paper. The total mass is one for `B = truncLapMass α A`. -/
noncomputable def truncLap (α A B : ℝ) : Measure ℝ :=
  volume.withDensity fun z => ENNReal.ofReal (if |z| ≤ A then Real.exp (-(α * |z|)) / B else 0)

/-- The correct normalizer `2 (1 - e^(-α A)) / α`: the integral of `e^(-α |z|)` over `[-A, A]`. -/
noncomputable def truncLapMass (α A : ℝ) : ℝ := 2 * (1 - Real.exp (-(α * A))) / α

/-- The probability `T r` that one noise coordinate is above `A - r`, in closed form, for `r ≥ 0`. This is the scalar formula of
the referee report with `α B = 2 (1 - e^(-α A))`. See `truncLap_real_Ioi`. -/
noncomputable def truncLapTail (α A r : ℝ) : ℝ :=
  if r ≤ A then (Real.exp (α * r) - 1) / (2 * (Real.exp (α * A) - 1))
  else if r ≤ 2 * A then 1 - (Real.exp (α * (2 * A - r)) - 1) / (2 * (Real.exp (α * A) - 1))
  else 1

private theorem tlv_dens_meas (α A B : ℝ) :
    Measurable fun z : ℝ => ENNReal.ofReal (if |z| ≤ A then Real.exp (-(α * |z|)) / B else 0) := by
  refine ENNReal.measurable_ofReal.comp (Measurable.ite ?_ (by fun_prop) measurable_const)
  exact measurableSet_le (by fun_prop) measurable_const

private theorem tlv_singleton (α A B x : ℝ) : truncLap α A B {x} = 0 :=
  withDensity_absolutelyContinuous _ _ (measure_singleton x)

instance truncLap_nullSingletonClass (α A B : ℝ) : NullSingletonClass (truncLap α A B) :=
  ⟨tlv_singleton α A B⟩

private theorem tlv_neg (α A B : ℝ) : (truncLap α A B).map (fun z => -z) = truncLap α A B := by
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply measurable_neg hS, truncLap, withDensity_apply _ hS,
    withDensity_apply _ (measurable_neg hS), ← lintegral_indicator (measurable_neg hS),
    ← lintegral_indicator hS, ← lintegral_neg_eq_self]
  refine lintegral_congr fun z => ?_
  by_cases h : z ∈ S <;> simp [Set.indicator, h]

/-- The mass of a right tail that starts at `a ∈ [0, A]`. -/
private theorem tlv_Ioi {α A B a : ℝ} (hα : 0 < α) (hB : 0 < B) (h0 : 0 ≤ a) (ha : a ≤ A) :
    truncLap α A B (Ioi a) =
      ENNReal.ofReal ((Real.exp (-(α * a)) - Real.exp (-(α * A))) / (α * B)) := by
  have h1 : truncLap α A B (Ioi a) = ∫⁻ z in Ioc a A, ENNReal.ofReal (Real.exp (-(α * z)) / B) := by
    rw [truncLap, withDensity_apply _ measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun z => ?_
    simp only [Set.indicator, Set.mem_Ioi, Set.mem_Ioc]
    by_cases h : a < z
    · have hz : |z| = z := abs_of_nonneg (h0.trans h.le)
      by_cases h' : z ≤ A <;> simp [h, h', hz]
    · simp [h]
  have hc : Continuous fun z : ℝ => Real.exp (-(α * z)) / B := by fun_prop
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (ae_of_all _ fun z => by positivity),
    ← intervalIntegral.integral_of_le ha]
  congr 1
  have hd : ∀ z ∈ uIcc a A, HasDerivAt (fun z : ℝ => -(Real.exp (-(α * z)) / (α * B)))
      (Real.exp (-(α * z)) / B) z := by
    intro z _
    have h : HasDerivAt (fun z : ℝ => -(α * z)) (-α) z := by
      simpa using (hasDerivAt_id z).const_mul (-α)
    refine ((h.exp.div_const (α * B)).fun_neg).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  ring

private theorem tlv_mass_pos {α A : ℝ} (hα : 0 < α) (hA : 0 < A) : 0 < truncLapMass α A := by
  have : Real.exp (-(α * A)) < 1 := Real.exp_lt_one_iff.2 (by have := mul_pos hα hA; linarith)
  unfold truncLapMass
  have h : 0 < 1 - Real.exp (-(α * A)) := by linarith
  positivity

/-- The printed density with the correct normalizer is a probability density. -/
theorem truncLap_isProbabilityMeasure {α A : ℝ} (hα : 0 < α) (hA : 0 < A) :
    IsProbabilityMeasure (truncLap α A (truncLapMass α A)) := by
  have hB := tlv_mass_pos hα hA
  set B := truncLapMass α A with hBdef
  have h1 := tlv_Ioi (B := B) hα hB le_rfl hA.le
  have h2 : truncLap α A B (Iio 0) = truncLap α A B (Ioi 0) := by
    conv_rhs => rw [← tlv_neg, Measure.map_apply measurable_neg measurableSet_Ioi]
    congr 1; ext z; simp
  constructor
  rw [← measure_add_measure_compl (s := Iio (0 : ℝ)) measurableSet_Iio, compl_Iio, h2,
    ← Ioi_ae_eq_Ici.measure_eq, h1, ← ENNReal.ofReal_add, ← ENNReal.ofReal_one]
  · congr 1
    rw [mul_zero, neg_zero, Real.exp_zero, hBdef, truncLapMass]
    have : 1 - Real.exp (-(α * A)) ≠ 0 := by
      have : Real.exp (-(α * A)) < 1 := Real.exp_lt_one_iff.2 (by have := mul_pos hα hA; linarith)
      linarith
    field_simp
    norm_num
  all_goals
    have : Real.exp (-(α * A)) ≤ Real.exp (-(α * 0)) :=
      Real.exp_le_exp.2 (by nlinarith)
    exact div_nonneg (by linarith) (by positivity)

private theorem tlv_exp_pos {α A : ℝ} (hα : 0 < α) (hA : 0 < A) : 0 < Real.exp (α * A) - 1 := by
  have := Real.one_lt_exp_iff.2 (mul_pos hα hA); linarith

/-- `truncLapTail α A r` is the probability that the noise is above `A - r`. -/
theorem truncLap_real_Ioi {α A r : ℝ} (hα : 0 < α) (hA : 0 < A) (hr : 0 ≤ r) :
    (truncLap α A (truncLapMass α A)).real (Ioi (A - r)) = truncLapTail α A r := by
  have hP := truncLap_isProbabilityMeasure hα hA
  have hB := tlv_mass_pos hα hA
  have hE := tlv_exp_pos hα hA
  -- the tail from a point of `[0, A]`
  have key : ∀ t, 0 ≤ t → t ≤ A → (truncLap α A (truncLapMass α A)).real (Ioi (A - t)) =
      (Real.exp (α * t) - 1) / (2 * (Real.exp (α * A) - 1)) := by
    intro t h0 h1
    rw [measureReal_def, tlv_Ioi hα hB (by linarith) (by linarith), ENNReal.toReal_ofReal]
    · have e1 : Real.exp (-(α * (A - t))) = Real.exp (α * t) / Real.exp (α * A) := by
        rw [← Real.exp_sub]; congr 1; ring
      have e2 : Real.exp (-(α * A)) = 1 / Real.exp (α * A) := by
        rw [Real.exp_neg, one_div]
      have h3 := Real.exp_pos (α * A)
      rw [truncLapMass, e1, e2]
      have : 1 - 1 / Real.exp (α * A) = (Real.exp (α * A) - 1) / Real.exp (α * A) := by field_simp
      rw [this]
      field_simp
    · refine div_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 ?_)) (by positivity)
      nlinarith
  unfold truncLapTail
  split_ifs with h1 h2
  · exact key r hr h1
  · rw [← key (2 * A - r) (by linarith) (by linarith)]
    have h3 : (truncLap α A (truncLapMass α A)).real (Ioi (A - (2 * A - r))) =
        (truncLap α A (truncLapMass α A)).real (Iio (A - r)) := by
      rw [measureReal_def, measureReal_def]
      conv_lhs => rw [← tlv_neg, Measure.map_apply measurable_neg measurableSet_Ioi]
      congr 2; ext z; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
      constructor <;> intro <;> linarith
    rw [h3, measureReal_congr Iio_ae_eq_Iic, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic]
  · have h3 : (truncLap α A (truncLapMass α A)) (Iic (A - r)) = 0 := by
      rw [truncLap, withDensity_apply _ measurableSet_Iic]
      refine (setLIntegral_eq_zero_iff measurableSet_Iic (tlv_dens_meas _ _ _)).2
        (ae_of_all _ fun z hz => ?_)
      have hz' : z ≤ A - r := hz
      have : ¬ |z| ≤ A := fun h => by have := (abs_le.1 h).1; linarith
      simp [this]
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, measureReal_def, h3]; simp

/-! ### One coordinate: two centers -/

private theorem tlv_shift (α A B x : ℝ) : (truncLap α A B).map (fun z => x + z) =
    volume.withDensity fun y =>
      ENNReal.ofReal (if |y - x| ≤ A then Real.exp (-(α * |y - x|)) / B else 0) := by
  have hm := tlv_dens_meas α A B
  refine Measure.ext fun S hS => ?_
  have hS' : MeasurableSet ((fun z => x + z) ⁻¹' S) := (measurable_const_add x) hS
  rw [Measure.map_apply (measurable_const_add x) hS, truncLap, withDensity_apply _ hS,
    withDensity_apply _ hS', ← lintegral_indicator hS', ← lintegral_indicator hS]
  conv_rhs => rw [← lintegral_add_left_eq_self _ x]
  refine lintegral_congr fun z => ?_
  by_cases h : x + z ∈ S <;> simp [Set.indicator, h]

private theorem tlv_dom {α A B : ℝ} (hα : 0 ≤ α) (hB : 0 ≤ B) (x x' : ℝ) :
    ((truncLap α A B).map (fun z => x + z)).restrict {y | |y - x'| ≤ A} ≤
      ENNReal.ofReal (Real.exp (α * |x - x'|)) • (truncLap α A B).map (fun z => x' + z) := by
  have hK : MeasurableSet {y : ℝ | |y - x'| ≤ A} := measurableSet_le (by fun_prop) measurable_const
  have hm : Measurable fun y : ℝ =>
      ENNReal.ofReal (if |y - x'| ≤ A then Real.exp (-(α * |y - x'|)) / B else 0) :=
    (tlv_dens_meas α A B).comp (measurable_id.sub_const x')
  rw [tlv_shift, tlv_shift, restrict_withDensity hK, ← withDensity_indicator hK,
    ← withDensity_smul _ hm]
  refine withDensity_mono (ae_of_all _ fun y => ?_)
  by_cases hy : |y - x'| ≤ A
  · rw [Set.indicator_of_mem (by exact hy)]
    simp only [Pi.smul_apply, smul_eq_mul, ite_eq_left hy]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    split_ifs
    · rw [← mul_div_assoc, ← Real.exp_add]
      gcongr
      have h : |y - x'| ≤ |y - x| + |x - x'| := abs_sub_le _ _ _
      nlinarith
    · positivity
  · rw [Set.indicator_of_notMem (by exact hy)]; exact zero_le

/-- The probability that the noise stays in the support that is moved by `s`. -/
private theorem tlv_stay {α A : ℝ} (hα : 0 < α) (hA : 0 < A) (s : ℝ) :
    (truncLap α A (truncLapMass α A)).real {z | |z + s| ≤ A} = 1 - truncLapTail α A |s| := by
  have hP := truncLap_isProbabilityMeasure hα hA
  have key : ∀ t : ℝ, 0 ≤ t →
      (truncLap α A (truncLapMass α A)).real {z | |z + t| ≤ A} = 1 - truncLapTail α A t := by
    intro t ht
    rw [← truncLap_real_Ioi hα hA ht, ← probReal_compl_eq_one_sub measurableSet_Ioi, compl_Ioi]
    refine measureReal_congr ?_
    have h0 : (truncLap α A (truncLapMass α A)) {z | ¬ |z| ≤ A} = 0 := by
      have hS' : MeasurableSet {z : ℝ | |z| ≤ A} := measurableSet_le (by fun_prop) measurable_const
      have hS : MeasurableSet {z : ℝ | ¬ |z| ≤ A} := hS'.compl
      rw [truncLap, withDensity_apply _ hS]
      refine (setLIntegral_eq_zero_iff hS (tlv_dens_meas _ _ _)).2 (ae_of_all _ fun z hz => ?_)
      have hz' : ¬ |z| ≤ A := hz
      simp [hz']
    have h1 : ∀ᵐ z ∂(truncLap α A (truncLapMass α A)), |z| ≤ A := h0
    filter_upwards [h1] with z hz
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · have h' : |z + t| ≤ A := h
      have := (abs_le.1 h').2
      show z ≤ A - t
      linarith
    · have h' : z ≤ A - t := h
      have := (abs_le.1 hz).1
      exact abs_le.2 ⟨by linarith, by linarith⟩
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs, key s hs]
  · rw [abs_of_nonpos hs, ← key (-s) (by linarith)]
    conv_lhs => rw [← tlv_neg]
    have hK : MeasurableSet {z : ℝ | |z + s| ≤ A} := measurableSet_le (by fun_prop) measurable_const
    rw [measureReal_def, Measure.map_apply measurable_neg hK, measureReal_def]
    congr 2; ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [show -z + s = -(z + -s) by ring, abs_neg]

private theorem tlv_pi_mono {ι : Type*} [Fintype ι] {μ ν : ι → Measure ℝ} (h : ∀ i, μ i ≤ ν i) :
    Measure.pi μ ≤ Measure.pi ν := by
  rw [Measure.pi, Measure.pi]
  refine Measure.le_iff.2 fun S hS => ?_
  rw [toMeasure_apply _ _ hS, toMeasure_apply _ _ hS]
  refine (OuterMeasure.le_boundedBy.2 fun s => (OuterMeasure.boundedBy_le s).trans ?_) S
  exact Finset.prod_le_prod fun i _ => h i _

private theorem tlv_pi_smul {ι : Type*} [Fintype ι] (c : ι → ℝ≥0) (ν : ι → Measure ℝ)
    [∀ i, IsFiniteMeasure (ν i)] :
    Measure.pi (fun i => (c i : ℝ≥0∞) • ν i) = (∏ i, (c i : ℝ≥0∞)) • Measure.pi ν := by
  have : ∀ i, IsFiniteMeasure ((c i : ℝ≥0∞) • ν i) := fun i =>
    Measure.smul_finite _ ENNReal.coe_ne_top
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul, ← Finset.prod_mul_distrib]
  rfl

/-! ### The vector: the exact loss of a fixed displacement -/

variable {d : ℕ}

/-- The law of `x + η`, where the coordinates of `η` are independent with the law `truncLap α A B`. -/
noncomputable def truncLapVec (α A B : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d => truncLap α A B).map fun η => x + WithLp.toLp 2 η

/-- The loss `1 - ∏ i, (1 - T |s i|)` of the displacement `s`: the probability that at least one coordinate leaves the
support of the second law. -/
noncomputable def truncLapLoss (α A : ℝ) (s : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 - ∏ i, (1 - truncLapTail α A |s i|)

/-- The vector law with the correct normalizer is a probability measure. -/
theorem truncLapVec_isProbabilityMeasure {α A : ℝ} (hα : 0 < α) (hA : 0 < A)
    (x : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (truncLapVec α A (truncLapMass α A) x) := by
  have := truncLap_isProbabilityMeasure hα hA
  unfold truncLapVec; infer_instance

private theorem tlv_vec_eq (α A B : ℝ) [IsProbabilityMeasure (truncLap α A B)]
    (x : EuclideanSpace ℝ (Fin d)) : truncLapVec α A B x =
      (Measure.pi fun i => (truncLap α A B).map (fun z => x i + z)).map
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)) := by
  have : ∀ i, IsProbabilityMeasure ((truncLap α A B).map (fun z => x i + z)) := fun i => inferInstance
  rw [← Measure.pi_map_pi (μ := fun _ : Fin d => truncLap α A B) (f := fun i z => x i + z)
    (fun i => by fun_prop), Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop), truncLapVec]
  congr 1

/-- `T r` is a probability. -/
theorem truncLapTail_mem {α A r : ℝ} (hα : 0 < α) (hA : 0 < A) (hr : 0 ≤ r) :
    truncLapTail α A r ∈ Set.Icc (0 : ℝ) 1 := by
  have := truncLap_isProbabilityMeasure hα hA
  rw [← truncLap_real_Ioi hα hA hr]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- The loss of a displacement is in `[0, 1]`. -/
theorem truncLapLoss_mem {α A : ℝ} (hα : 0 < α) (hA : 0 < A) (s : EuclideanSpace ℝ (Fin d)) :
    truncLapLoss α A s ∈ Set.Icc (0 : ℝ) 1 := by
  have h := fun i => truncLapTail_mem hα hA (abs_nonneg (s i))
  have h1 : 0 ≤ ∏ i, (1 - truncLapTail α A |s i|) :=
    Finset.prod_nonneg fun i _ => by linarith [(h i).2]
  have h2 : ∏ i, (1 - truncLapTail α A |s i|) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => by linarith [(h i).2]) fun i _ => by linarith [(h i).1]
  unfold truncLapLoss
  exact ⟨by linarith, by linarith⟩

/-- The box around `x'`. -/
private def tlvBox (A : ℝ) (x' : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i, |y i - x' i| ≤ A}

private theorem tlv_box_meas (A : ℝ) (x' : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (tlvBox A x') := by
  have : tlvBox A x' = ⋂ i, {y : EuclideanSpace ℝ (Fin d) | |y i - x' i| ≤ A} := by
    ext y; simp [tlvBox]
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const

private theorem tlv_box_mass {α A : ℝ} (hα : 0 < α) (hA : 0 < A) (x x' : EuclideanSpace ℝ (Fin d)) :
    (truncLapVec α A (truncLapMass α A) x).real (tlvBox A x') =
      ∏ i, (1 - truncLapTail α A |(x - x') i|) := by
  have hP := truncLap_isProbabilityMeasure hα hA
  have e : (fun η : Fin d → ℝ => x + WithLp.toLp 2 η) ⁻¹' tlvBox A x' =
      Set.univ.pi fun i => {z | |z + (x i - x' i)| ≤ A} := by
    ext η
    simp only [tlvBox, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_imp_iff,
      PiLp.add_apply]
    refine forall_congr' fun i => ?_
    rw [show x i + η i - x' i = η i + (x i - x' i) by ring]
  rw [truncLapVec, measureReal_def, Measure.map_apply (by fun_prop) (tlv_box_meas A x'), e,
    Measure.pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => tlv_stay hα hA _

private theorem tlv_box_restrict {α A : ℝ} (hα : 0 < α) (hA : 0 < A)
    (x x' : EuclideanSpace ℝ (Fin d)) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) :
    truncLapVec α A (truncLapMass α A) x (S ∩ tlvBox A x') ≤
      ENNReal.ofReal (Real.exp (α * ∑ i, |(x - x') i|)) * truncLapVec α A (truncLapMass α A) x' S := by
  have hP := truncLap_isProbabilityMeasure hα hA
  have hB := tlv_mass_pos hα hA
  set B := truncLapMass α A
  have hp : ∀ (y : EuclideanSpace ℝ (Fin d)) i,
      IsProbabilityMeasure ((truncLap α A B).map (fun z => y i + z)) := fun y i => inferInstance
  set T : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hT : T ⁻¹' (S ∩ tlvBox A x') = T ⁻¹' S ∩ Set.univ.pi fun i => {y | |y - x' i| ≤ A} := by
    ext y; simp [tlvBox, T]
  rw [tlv_vec_eq, tlv_vec_eq, T.map_apply, T.map_apply, hT,
    ← Measure.restrict_apply (T.measurable hS), Measure.restrict_pi_pi]
  have h1 := tlv_pi_mono fun i => tlv_dom hα.le hB.le (A := A) (x i) (x' i)
  have h2 := tlv_pi_smul (fun i => Real.toNNReal (Real.exp (α * |x i - x' i|)))
    fun i => (truncLap α A B).map (fun z => x' i + z)
  refine (h1 _).trans (le_of_eq ?_)
  have h3 : ENNReal.ofReal (Real.exp (α * ∑ i, |(x - x') i|)) =
      ∏ i, ((Real.toNNReal (Real.exp (α * |x i - x' i|)) : ℝ≥0) : ℝ≥0∞) := by
    rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
    rfl
  rw [h3]
  exact congrArg (fun μ => μ (T ⁻¹' S)) h2

/-- The event "outside the support of the second law". It has probability `truncLapLoss` under the law with center `x`, and
probability zero under the law with center `x'`. -/
theorem truncLapVec_event {α A : ℝ} (hα : 0 < α) (hA : 0 < A) (x x' : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet {y : EuclideanSpace ℝ (Fin d) | ¬ ∀ i, |y i - x' i| ≤ A} ∧
    (truncLapVec α A (truncLapMass α A) x).real {y | ¬ ∀ i, |y i - x' i| ≤ A} =
      truncLapLoss α A (x - x') ∧
    truncLapVec α A (truncLapMass α A) x' {y | ¬ ∀ i, |y i - x' i| ≤ A} = 0 := by
  have hp := truncLapVec_isProbabilityMeasure (d := d) hα hA
  have hm := tlv_box_meas A x'
  have h : ∀ y : EuclideanSpace ℝ (Fin d), (truncLapVec α A (truncLapMass α A) y).real (tlvBox A x')ᶜ =
      truncLapLoss α A (y - x') := by
    intro y
    rw [probReal_compl_eq_one_sub hm, tlv_box_mass hα hA, truncLapLoss]
  refine ⟨hm.compl, h x, ?_⟩
  have h0 := h x'
  have h1 : truncLapLoss α A (x' - x') = 0 := by
    simp [truncLapLoss, truncLapTail, hA.le]
  rw [h1, measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
  exact h0.resolve_right (measure_ne_top _ _)

/-- **Exact loss of a fixed displacement.** If `α ‖x - x'‖₁ ≤ ε`, the hockey-stick divergence at level `ε` between the two
vector laws is `1 - ∏ i, (1 - T |x i - x' i|)`. -/
theorem hockeyStick_truncLapVec {α A ε : ℝ} (hα : 0 < α) (hA : 0 < A)
    {x x' : EuclideanSpace ℝ (Fin d)} (h : α * ∑ i, |(x - x') i| ≤ ε) :
    hockeyStick ε (truncLapVec α A (truncLapMass α A) x) (truncLapVec α A (truncLapMass α A) x') =
      ENNReal.ofReal (truncLapLoss α A (x - x')) := by
  have hp := truncLapVec_isProbabilityMeasure (d := d) hα hA
  obtain ⟨hm, h1, h2⟩ := truncLapVec_event hα hA x x'
  have h1' : truncLapVec α A (truncLapMass α A) x {y | ¬ ∀ i, |y i - x' i| ≤ A} =
      ENNReal.ofReal (truncLapLoss α A (x - x')) := by
    rw [← h1, ofReal_measureReal]
  refine le_antisymm ?_ ?_
  · rw [hockeyStick_le_iff, indist_approx_iff]
    intro S hS
    rw [← measure_inter_add_sdiff S (tlv_box_meas A x')]
    refine add_le_add ((tlv_box_restrict hα hA x x' hS).trans ?_) ?_
    · gcongr
    · rw [← h1']; exact measure_mono fun y hy => hy.2
  · have h3 := apply_le_hockeyStick ε (truncLapVec α A (truncLapMass α A) x)
      (truncLapVec α A (truncLapMass α A) x') hm
    rwa [h2, mul_zero, zero_add, h1'] at h3

/-- The loss does not change if the two centers are exchanged. -/
theorem truncLapLoss_neg_sub (α A : ℝ) (x x' : EuclideanSpace ℝ (Fin d)) :
    truncLapLoss α A (x' - x) = truncLapLoss α A (x - x') := by
  unfold truncLapLoss
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [PiLp.sub_apply, PiLp.sub_apply, abs_sub_comm]

/-- The lower bound for one pair at any level `ε`: here no condition on `ε` is necessary. -/
theorem truncLapVec_loss_le {α A ε δ : ℝ} (hα : 0 < α) (hA : 0 < A) (hδ : 0 ≤ δ)
    {x x' : EuclideanSpace ℝ (Fin d)}
    (h : Indist (Curve.approx ε (ENNReal.ofReal δ)) (truncLapVec α A (truncLapMass α A) x')
      (truncLapVec α A (truncLapMass α A) x)) : truncLapLoss α A (x - x') ≤ δ := by
  have hp := truncLapVec_isProbabilityMeasure (d := d) hα hA
  obtain ⟨hm, h1, h2⟩ := truncLapVec_event hα hA x x'
  have h3 := indist_approx_iff.1 h _ hm
  rw [h2, mul_zero, zero_add, ← ofReal_measureReal, h1] at h3
  exact (ENNReal.ofReal_le_ofReal_iff hδ).1 h3

/-- **The least `δ` of a pair of centers.** If `α ‖x - x'‖₁ ≤ ε`, the least `δ` such that the two vector laws are
`(ε, δ)`-indistinguishable in both directions is `truncLapLoss α A (x - x')`. -/
theorem truncLapVec_isLeast {α A ε : ℝ} (hα : 0 < α) (hA : 0 < A)
    {x x' : EuclideanSpace ℝ (Fin d)} (h : α * ∑ i, |(x - x') i| ≤ ε) :
    IsLeast {δ : ℝ | 0 ≤ δ ∧ SymIndist (Curve.approx ε (ENNReal.ofReal δ))
      (truncLapVec α A (truncLapMass α A) x) (truncLapVec α A (truncLapMass α A) x')}
      (truncLapLoss α A (x - x')) := by
  refine ⟨⟨(truncLapLoss_mem hα hA _).1, ?_, ?_⟩, fun δ hδ => truncLapVec_loss_le hα hA hδ.1 hδ.2.2⟩
  · rw [← hockeyStick_le_iff, hockeyStick_truncLapVec hα hA, truncLapLoss_neg_sub]
    simpa only [PiLp.sub_apply, abs_sub_comm] using h
  · rw [← hockeyStick_le_iff, hockeyStick_truncLapVec hα hA h]

/-! ### The printed parameters and the mechanism -/

/-- The printed rate `α = ε / D₁` with `D₁ = 2 C √d`. -/
noncomputable def truncLapPrintedRate (C ε : ℝ) (d : ℕ) : ℝ := ε / (2 * C * √d)

/-- The printed support half-width `A = -(1 / α) log (1 - ε / (2 δ^(1/d) √d))`. The formula has a meaning for
`ε < 2 δ^(1/d) √d`. -/
noncomputable def truncLapPrintedWidth (C ε δ : ℝ) (d : ℕ) : ℝ :=
  -(1 / truncLapPrintedRate C ε d) * Real.log (1 - ε / (2 * δ ^ (1 / (d : ℝ)) * √d))

/-- The printed normalizer `B = D / δ^(1/d)` with `D = 2 C`. -/
noncomputable def truncLapPrintedNorm (C δ : ℝ) (d : ℕ) : ℝ := 2 * C / δ ^ (1 / (d : ℝ))

/-- The mechanism of Theorem 3 of arXiv 2410.08027v1: clip the public embedding `φ w` to the Euclidean norm `C` and add
independent truncated Laplace noise with the printed parameters. The output is the noisy vector. -/
noncomputable def truncLapMech {W : Type*} (C ε δ : ℝ) (φ : W → EuclideanSpace ℝ (Fin d)) (w : W) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  truncLapVec (truncLapPrintedRate C ε d) (truncLapPrintedWidth C ε δ d) (truncLapPrintedNorm C δ d)
    (clip C (φ w))

/-- For `0 < ε < 2 δ^(1/d) √d` the printed parameters are consistent: the rate is positive, the half-width is above
`C / δ^(1/d)`, and the printed normalizer is the correct one. -/
theorem truncLapPrinted_spec {C ε δ : ℝ} (hd : 0 < d) (hC : 0 < C) (hε : 0 < ε) (hδ : 0 < δ)
    (h : ε < 2 * δ ^ (1 / (d : ℝ)) * √d) :
    0 < truncLapPrintedRate C ε d ∧ C / δ ^ (1 / (d : ℝ)) < truncLapPrintedWidth C ε δ d ∧
    Real.exp (-(truncLapPrintedRate C ε d * truncLapPrintedWidth C ε δ d)) =
      1 - ε / (2 * δ ^ (1 / (d : ℝ)) * √d) ∧
    truncLapPrintedNorm C δ d =
      truncLapMass (truncLapPrintedRate C ε d) (truncLapPrintedWidth C ε δ d) := by
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hp : 0 < δ ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hδ _
  set p := δ ^ (1 / (d : ℝ)) with hpdef
  have hα : 0 < truncLapPrintedRate C ε d := by unfold truncLapPrintedRate; positivity
  set α := truncLapPrintedRate C ε d with hαdef
  set x := ε / (2 * p * √d) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := (div_lt_one (by positivity)).2 h
  have hw : truncLapPrintedWidth C ε δ d = -(1 / α) * Real.log (1 - x) := rfl
  have he : Real.exp (-(α * truncLapPrintedWidth C ε δ d)) = 1 - x := by
    rw [hw, show -(α * (-(1 / α) * Real.log (1 - x))) = Real.log (1 - x) by field_simp,
      Real.exp_log (by linarith)]
  have hxa : x / α = C / p := by
    rw [hx, hαdef, truncLapPrintedRate]; field_simp
  refine ⟨hα, ?_, he, ?_⟩
  · have hl := Real.log_lt_sub_one_of_pos (show 0 < 1 - x by linarith) (by linarith)
    rw [hw, ← hxa, div_eq_mul_one_div, mul_comm x, neg_mul, ← mul_neg]
    have h1 : 0 < 1 / α := by positivity
    exact mul_lt_mul_of_pos_left (by linarith) h1
  · rw [truncLapMass, he, truncLapPrintedNorm, ← hpdef, mul_div_assoc, ← hxa]
    ring

/-- For `δ = 4^(-d)` the root `δ^(1/d)` is `1/4`. -/
theorem truncLapPrinted_quarter (hd : 0 < d) :
    ((1 / 4 : ℝ) ^ d) ^ (1 / (d : ℝ)) = 1 / 4 := by
  rw [one_div (d : ℝ)]
  exact Real.pow_rpow_inv_natCast (by norm_num) hd.ne'

/-- A lower bound for the scalar tail. -/
private theorem tlv_tail_lower {α A r : ℝ} (hα : 0 < α) (hA : 0 < A) (h : r ≤ A) :
    α * r / (2 * (Real.exp (α * A) - 1)) ≤ truncLapTail α A r := by
  have := tlv_exp_pos hα hA
  rw [truncLapTail, ite_eq_left h]
  gcongr
  have := Real.add_one_le_exp (α * r)
  linarith

private theorem tlv_tail_half {α A r : ℝ} (hα : 0 < α) (hA : 0 < A) (h : A ≤ r) :
    1 / 2 ≤ truncLapTail α A r := by
  have hE := tlv_exp_pos hα hA
  rcases h.eq_or_lt with rfl | h
  · rw [truncLapTail, ite_eq_left le_rfl]
    exact le_of_eq (by field_simp)
  · rw [truncLapTail, ite_eq_right (not_le.2 h)]
    split_ifs
    · have : (Real.exp (α * (2 * A - r)) - 1) / (2 * (Real.exp (α * A) - 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have := Real.exp_le_exp.2 (show α * (2 * A - r) ≤ α * A by nlinarith)
        linarith
      linarith
    · norm_num

/-- With the printed parameters the mass above `A - 2 C` is at least
`min (1/2) (δ^(1/d) - ε / (2 √d))`. -/
private theorem tlv_printed_tail {C ε δ : ℝ} (hd : 0 < d) (hC : 0 < C) (hε : 0 < ε) (hδ : 0 < δ)
    (h : ε < 2 * δ ^ (1 / (d : ℝ)) * √d) :
    min (1 / 2) (δ ^ (1 / (d : ℝ)) - ε / (2 * √d)) ≤
      truncLapTail (truncLapPrintedRate C ε d) (truncLapPrintedWidth C ε δ d) (2 * C) := by
  obtain ⟨hα, hw, he, -⟩ := truncLapPrinted_spec hd hC hε hδ h
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hp : 0 < δ ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hδ _
  have hA : 0 < truncLapPrintedWidth C ε δ d := lt_trans (by positivity) hw
  rcases le_total (2 * C) (truncLapPrintedWidth C ε δ d) with h2 | h2
  · refine (min_le_right _ _).trans (le_trans (le_of_eq ?_) (tlv_tail_lower hα hA h2))
    have hx1 : ε / (2 * δ ^ (1 / (d : ℝ)) * √d) < 1 := (div_lt_one (by positivity)).2 h
    have hx0 : 0 < ε / (2 * δ ^ (1 / (d : ℝ)) * √d) := by positivity
    have he' : Real.exp (truncLapPrintedRate C ε d * truncLapPrintedWidth C ε δ d) =
        (1 - ε / (2 * δ ^ (1 / (d : ℝ)) * √d))⁻¹ := by rw [← he, Real.exp_neg, inv_inv]
    have h3 : 0 < 1 - ε / (2 * δ ^ (1 / (d : ℝ)) * √d) := by linarith
    have h4 : ∀ y : ℝ, 0 < 1 - y → (1 - y)⁻¹ - 1 = y / (1 - y) := by
      intro y hy; field_simp; ring
    rw [he', h4 _ h3, truncLapPrintedRate]
    generalize δ ^ (1 / (d : ℝ)) = p at *
    have h5 : 1 - ε / (2 * p * √d) = (2 * p * √d - ε) / (2 * p * √d) := by field_simp
    have h6 : 0 < 2 * p * √d - ε := by linarith
    rw [h5]
    field_simp
  · exact (min_le_left _ _).trans (tlv_tail_half hα hA h2)

/-! ### The printed guarantee fails: vocabularies on a line -/

/-- The probability of a half-space in the direction of one coordinate. -/
private theorem tlv_halfspace {α A : ℝ} (hα : 0 < α) (hA : 0 < A) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) {r : ℝ} (hr : 0 ≤ r) :
    (truncLapVec α A (truncLapMass α A) x).real {z | A - r + x i < z i} = truncLapTail α A r := by
  have hP := truncLap_isProbabilityMeasure hα hA
  have hm : MeasurableSet {z : EuclideanSpace ℝ (Fin d) | A - r + x i < z i} :=
    measurableSet_lt measurable_const (by fun_prop)
  have e : (fun η : Fin d → ℝ => x + WithLp.toLp 2 η) ⁻¹' {z | A - r + x i < z i} =
      Function.eval i ⁻¹' Ioi (A - r) := by
    ext η
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, PiLp.add_apply, Set.mem_Ioi, Function.eval]
    constructor <;> intro h <;> linarith
  rw [truncLapVec, measureReal_def, Measure.map_apply (by fun_prop) hm, e,
    (measurePreserving_eval (fun _ : Fin d => truncLap α A (truncLapMass α A)) i).measure_preimage
      measurableSet_Ioi.nullMeasurableSet, ← measureReal_def, truncLap_real_Ioi hα hA hr]

/-- One event with probability zero under one law excludes every level `ε`. -/
private theorem tlv_not_indist {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsFiniteMeasure P] {S : Set Ω} (hS : MeasurableSet S) {ε δ : ℝ} (hδ : 0 ≤ δ) (hQ : Q S = 0)
    (h : δ < P.real S) : ¬ Indist (Curve.approx ε (ENNReal.ofReal δ)) Q P := by
  intro hI
  have h1 := indist_approx_iff.1 hI S hS
  rw [hQ, mul_zero, zero_add, ← ofReal_measureReal] at h1
  exact absurd h1 (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ).2 h))

/-- `proj` returns a word whose original public embedding is nearest to the noisy vector (Equation (2) of the paper).
The treatment of ties is free. -/
def IsNearestWord {W : Type*} (φ : W → EuclideanSpace ℝ (Fin d))
    (proj : EuclideanSpace ℝ (Fin d) → W) : Prop :=
  ∀ z v, ‖φ (proj z) - z‖ ≤ ‖φ v - z‖

/-- A measurable nearest-word rule exists for each nonempty finite vocabulary `Fin n` (take the least index in a tie). -/
theorem exists_isNearestWord {n : ℕ} [NeZero n] (φ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ proj : EuclideanSpace ℝ (Fin d) → Fin n, Measurable proj ∧ IsNearestWord φ proj := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  set e : ℕ → EuclideanSpace ℝ (Fin d) := fun k => φ (Fin.ofNat n k) with he
  refine ⟨fun z => Fin.ofNat n (SimpleFunc.nearestPtInd e (n - 1) z),
    (measurable_of_countable (Fin.ofNat n)).comp
      (SimpleFunc.measurable (SimpleFunc.nearestPtInd e (n - 1))), fun z v => ?_⟩
  have h := SimpleFunc.edist_nearestPt_le e z (k := v) (N := n - 1) (by omega)
  rw [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg, dist_eq_norm,
    dist_eq_norm] at h
  have hv : e v = φ v := by simp [he]
  rw [hv] at h
  exact h

section Line

variable [NeZero d] {W : Type*} {C ε δ : ℝ}

/-- The two probabilities of the half-space `z₁ > A - C`: large for the center `C e₁`, zero for the center `-C e₁`. -/
private theorem tlv_line_half (hC : 0 < C) (hε : 0 < ε) (hδ : 0 < δ)
    (h : ε < 2 * δ ^ (1 / (d : ℝ)) * √d) {φ : W → EuclideanSpace ℝ (Fin d)} {a b : W}
    (ha : clip C (φ a) = EuclideanSpace.single 0 C)
    (hb : clip C (φ b) = EuclideanSpace.single 0 (-C)) :
    min (1 / 2) (δ ^ (1 / (d : ℝ)) - ε / (2 * √d)) ≤
      (truncLapMech C ε δ φ a).real {z | truncLapPrintedWidth C ε δ d - C < z 0} ∧
    truncLapMech C ε δ φ b {z | truncLapPrintedWidth C ε δ d - C ≤ z 0} = 0 := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨hα, hw, -, hB⟩ := truncLapPrinted_spec hd hC hε hδ h
  have hA : 0 < truncLapPrintedWidth C ε δ d := lt_trans (by positivity) hw
  have hp := truncLapVec_isProbabilityMeasure (d := d) hα hA
  constructor
  · have h1 := tlv_halfspace hα hA (EuclideanSpace.single (0 : Fin d) C) 0 (r := 2 * C) (by positivity)
    rw [truncLapMech, ha, hB]
    refine (tlv_printed_tail hd hC hε hδ h).trans (le_of_eq ?_)
    rw [← h1]
    congr 1; ext z; simp only [Set.mem_ofPred_eq, PiLp.single_apply, ite_true]
    constructor <;> intro <;> linarith
  · have hP := truncLap_isProbabilityMeasure hα hA
    have hm : MeasurableSet {z : EuclideanSpace ℝ (Fin d) | truncLapPrintedWidth C ε δ d - C ≤ z 0} :=
      measurableSet_le measurable_const (by fun_prop)
    have e : (fun η : Fin d → ℝ => EuclideanSpace.single (0 : Fin d) (-C) + WithLp.toLp 2 η) ⁻¹'
        {z | truncLapPrintedWidth C ε δ d - C ≤ z 0} =
        Function.eval 0 ⁻¹' Ici (truncLapPrintedWidth C ε δ d) := by
      ext η
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, PiLp.add_apply, Set.mem_Ici, Function.eval,
        PiLp.single_apply, ite_true]
      constructor <;> intro h <;> linarith
    rw [truncLapMech, hb, hB, truncLapVec, Measure.map_apply (by fun_prop) hm, e,
      (measurePreserving_eval (fun _ : Fin d => truncLap (truncLapPrintedRate C ε d)
        (truncLapPrintedWidth C ε δ d) (truncLapMass (truncLapPrintedRate C ε d)
        (truncLapPrintedWidth C ε δ d))) 0).measure_preimage measurableSet_Ici.nullMeasurableSet,
      ← Ioi_ae_eq_Ici.measure_eq]
    have h0 := truncLap_real_Ioi hα hA le_rfl
    have h1 : truncLapTail (truncLapPrintedRate C ε d) (truncLapPrintedWidth C ε δ d) 0 = 0 := by
      simp [truncLapTail, hA.le]
    rw [sub_zero, h1, measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
    exact h0.resolve_right (measure_ne_top _ _)

/-- **The noisy vector on a line.** Let two words have the clipped embeddings `C e₁` and `-C e₁`. With the printed
parameters for `(ε, δ)`, the noisy vector has no `(ε', δ')` guarantee, for every level `ε'` and every nonnegative
`δ' < min (1/2) (δ^(1/d) - ε / (2 √d))`. The printed claim is the case `ε' = ε`, `δ' = δ`. The last hypothesis gives
`ε < 2 δ^(1/d) √d`, so the printed parameters have a meaning. -/
theorem truncLapMech_line_fails (hC : 0 < C) (hε : 0 < ε) (hδ : 0 < δ) {ε' δ' : ℝ} (hδ0 : 0 ≤ δ')
    (h1 : δ' < 1 / 2) (h2 : δ' < δ ^ (1 / (d : ℝ)) - ε / (2 * √d))
    {φ : W → EuclideanSpace ℝ (Fin d)} {a b : W}
    (ha : clip C (φ a) = EuclideanSpace.single 0 C)
    (hb : clip C (φ b) = EuclideanSpace.single 0 (-C)) :
    ¬ DP (fun w w' : W => w ≠ w') (Curve.approx ε' (ENNReal.ofReal δ')) (truncLapMech C ε δ φ) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have h : ε < 2 * δ ^ (1 / (d : ℝ)) * √d := by
    have h3 : ε / (2 * √d) < δ ^ (1 / (d : ℝ)) := by linarith
    rw [div_lt_iff₀ (by positivity)] at h3
    linarith
  obtain ⟨hP, hQ⟩ := tlv_line_half (W := W) hC hε hδ h ha hb
  obtain ⟨hα, hw, -, hB⟩ := truncLapPrinted_spec hd hC hε hδ h
  have hA : 0 < truncLapPrintedWidth C ε δ d := lt_trans (by positivity) hw
  have hp : IsProbabilityMeasure (truncLapMech C ε δ φ a) := by
    rw [truncLapMech, hB]; exact truncLapVec_isProbabilityMeasure hα hA _
  have hab : b ≠ a := by
    rintro rfl
    have h4 := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v 0) (ha.symm.trans hb)
    simp only [PiLp.single_apply, ite_true] at h4
    linarith
  intro hD
  exact tlv_not_indist (measurableSet_lt measurable_const (by fun_prop)) hδ0
    (measure_mono_null (fun z hz => le_of_lt hz) hQ) (lt_of_lt_of_le (lt_min h1 h2) hP) (hD hab)

/-- Two sites on the line `ℝ e₁`: the other coordinates cancel in the comparison of the distances. -/
private theorem tlv_line_norm (s t : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ‖(EuclideanSpace.single 0 s : EuclideanSpace ℝ (Fin d)) - z‖ ≤
      ‖(EuclideanSpace.single 0 t : EuclideanSpace ℝ (Fin d)) - z‖ ↔
      s ^ 2 - 2 * s * z 0 ≤ t ^ 2 - 2 * t * z 0 := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, norm_sub_sq_real,
    norm_sub_sq_real, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
    PiLp.norm_single, PiLp.norm_single]
  simp only [conj_trivial, Real.norm_eq_abs, sq_abs]
  constructor <;> intro <;> linarith

/-- **The released word on a line.** All embeddings are `t w e₁`. The words `a` and `b` are at `C` and `-C`, the word `v` is at
`2 A - 3 C`, and all other words are at most at `C`. The nearest word is `v` exactly if the first noisy coordinate is above
`A - C` (up to a null set). So the released word has no `(ε', δ')` guarantee, for every `ε'` and every nonnegative
`δ' < δ^(1/d) - ε / (2 √d)`, if `δ^(1/d) ≤ 1/2`. Clipping is applied to the input word only, as in Equation (1) of the paper. The
projection uses the original embeddings, as in Equation (2). The word `v` is outside the clipping ball. -/
theorem truncLapWord_line_fails [MeasurableSpace W] [MeasurableSingletonClass W]
    (hC : 0 < C) (hε : 0 < ε) (hδ : 0 < δ) (hp2 : δ ^ (1 / (d : ℝ)) ≤ 1 / 2) {ε' δ' : ℝ}
    (hδ0 : 0 ≤ δ') (h2 : δ' < δ ^ (1 / (d : ℝ)) - ε / (2 * √d))
    {t : W → ℝ} {a b v : W} (ha : t a = C) (hb : t b = -C)
    (hv : t v = 2 * truncLapPrintedWidth C ε δ d - 3 * C) (ht : ∀ w, w ≠ v → t w ≤ C)
    {proj : EuclideanSpace ℝ (Fin d) → W} (hm : Measurable proj)
    (hproj : IsNearestWord (fun w => EuclideanSpace.single 0 (t w)) proj) :
    ¬ DP (fun w w' : W => w ≠ w') (Curve.approx ε' (ENNReal.ofReal δ'))
      (fun w => (truncLapMech C ε δ (fun w => EuclideanSpace.single 0 (t w)) w).map proj) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hx : 0 < ε / (2 * √d) := by positivity
  have hp0 : 0 < δ ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hδ _
  have h : ε < 2 * δ ^ (1 / (d : ℝ)) * √d := by
    have h3 : ε / (2 * √d) < δ ^ (1 / (d : ℝ)) := by linarith
    rw [div_lt_iff₀ (by positivity)] at h3
    linarith
  set φ : W → EuclideanSpace ℝ (Fin d) := fun w => EuclideanSpace.single 0 (t w) with hφ
  have hca : clip C (φ a) = EuclideanSpace.single 0 C := by
    rw [hφ]; simp only [ha]
    refine clip_of_norm_le ?_
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hC]
  have hcb : clip C (φ b) = EuclideanSpace.single 0 (-C) := by
    rw [hφ]; simp only [hb]
    refine clip_of_norm_le ?_
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_neg, abs_of_pos hC]
  obtain ⟨hP, hQ⟩ := tlv_line_half (W := W) hC hε hδ h hca hcb
  obtain ⟨hα, hw, -, hB⟩ := truncLapPrinted_spec hd hC hε hδ h
  have hA2 : 2 * C < truncLapPrintedWidth C ε δ d := by
    refine lt_of_le_of_lt ?_ hw
    rw [le_div_iff₀ hp0]
    nlinarith
  have hA : 0 < truncLapPrintedWidth C ε δ d := by linarith
  set A := truncLapPrintedWidth C ε δ d
  have hp : IsProbabilityMeasure (truncLapMech C ε δ φ a) := by
    rw [truncLapMech, hB]; exact truncLapVec_isProbabilityMeasure hα hA _
  have hab : b ≠ a := by rintro rfl; linarith
  have hav : a ≠ v := by rintro rfl; linarith
  -- the third word wins to the right of `A - C`
  have hwin : {z : EuclideanSpace ℝ (Fin d) | A - C < z 0} ⊆ proj ⁻¹' {v} := by
    intro z hz
    have hz' : A - C < z 0 := hz
    by_contra hne
    have h3 := (tlv_line_norm _ _ z).1 (hproj z v)
    have h4 := ht _ hne
    rw [hv] at h3
    nlinarith [mul_pos (show 0 < 2 * A - 3 * C - t (proj z) by linarith)
      (show 0 < 2 * z 0 - (2 * A - 3 * C) - t (proj z) by linarith)]
  -- and it loses to the left
  have hlose : proj ⁻¹' {v} ⊆ {z : EuclideanSpace ℝ (Fin d) | A - C ≤ z 0} := by
    intro z hz
    have hz' : proj z = v := hz
    show A - C ≤ z 0
    by_contra hne
    push Not at hne
    have h3 := (tlv_line_norm _ _ z).1 (hproj z a)
    rw [hz', ha, hv] at h3
    nlinarith [mul_pos (show 0 < 2 * A - 4 * C by linarith) (show 0 < A - C - z 0 by linarith)]
  have hpm : IsProbabilityMeasure ((truncLapMech C ε δ φ a).map proj) := inferInstance
  intro hD
  refine tlv_not_indist (measurableSet_singleton v) hδ0 ?_ ?_ (hD hab)
  · rw [Measure.map_apply hm (measurableSet_singleton v)]
    exact measure_mono_null hlose hQ
  · rw [measureReal_def, Measure.map_apply hm (measurableSet_singleton v), ← measureReal_def]
    exact lt_of_lt_of_le (lt_min (by linarith) h2) (hP.trans (measureReal_mono hwin))

end Line

/-! ### The example in dimension four -/

/-- The printed parameters for `d = 4`, `C = 1`, `ε = 1/2`, `δ = 1/256`. -/
theorem truncLapPrinted_dim_four :
    truncLapPrintedRate 1 (1 / 2) 4 = 1 / 8 ∧
    truncLapPrintedWidth 1 (1 / 2) (1 / 256) 4 = 8 * Real.log 2 ∧
    truncLapPrintedNorm 1 (1 / 256) 4 = 8 := by
  have h2 : √((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have hq : (1 / 256 : ℝ) ^ (1 / ((4 : ℕ) : ℝ)) = 1 / 4 := by
    rw [show (1 / 256 : ℝ) = (1 / 4) ^ 4 by norm_num]; exact truncLapPrinted_quarter (by norm_num)
  have h1 : truncLapPrintedRate 1 (1 / 2) 4 = 1 / 8 := by
    rw [truncLapPrintedRate, h2]; norm_num
  refine ⟨h1, ?_, ?_⟩
  · rw [truncLapPrintedWidth, h1, hq, h2,
      show (1 - 1 / 2 / (2 * (1 / 4) * 2) : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
    ring
  · rw [truncLapPrintedNorm, hq]; norm_num

/-- Three public embeddings in dimension four: `-e₁`, `e₁` and `(2 A - 3) e₁` with `A = 8 log 2`. -/
noncomputable def truncLapFourWords : Fin 3 → EuclideanSpace ℝ (Fin 4) :=
  ![EuclideanSpace.single 0 (-1), EuclideanSpace.single 0 1,
    EuclideanSpace.single 0 (2 * (8 * Real.log 2) - 3)]

/-- **The example in dimension four.** With the printed parameters for `C = 1`, `ε = 1/2`, `δ = 1/256`, the noisy vector and
the released word have no `(ε', δ')` guarantee, for every `ε'` and every `δ'` with `0 ≤ δ' < 1/8`. -/
theorem truncLap_dim_four_fails {ε' δ' : ℝ} (h0 : 0 ≤ δ') (h1 : δ' < 1 / 8) :
    ¬ DP (fun w w' : Fin 3 => w ≠ w') (Curve.approx ε' (ENNReal.ofReal δ'))
      (truncLapMech 1 (1 / 2) (1 / 256) truncLapFourWords) ∧
    ∀ proj : EuclideanSpace ℝ (Fin 4) → Fin 3, Measurable proj →
      IsNearestWord truncLapFourWords proj →
      ¬ DP (fun w w' : Fin 3 => w ≠ w') (Curve.approx ε' (ENNReal.ofReal δ'))
        (fun w => (truncLapMech 1 (1 / 2) (1 / 256) truncLapFourWords w).map proj) := by
  have h2 : √((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have hq : (1 / 256 : ℝ) ^ (1 / ((4 : ℕ) : ℝ)) = 1 / 4 := by
    rw [show (1 / 256 : ℝ) = (1 / 4) ^ 4 by norm_num]; exact truncLapPrinted_quarter (by norm_num)
  have hlt : δ' < (1 / 256 : ℝ) ^ (1 / ((4 : ℕ) : ℝ)) - 1 / 2 / (2 * √((4 : ℕ) : ℝ)) := by
    rw [hq, h2]; norm_num; linarith
  have hφ : truncLapFourWords = fun w : Fin 3 => EuclideanSpace.single 0
      ((![-1, 1, 2 * (8 * Real.log 2) - 3] : Fin 3 → ℝ) w) := by
    funext w; fin_cases w <;> rfl
  have hl := Real.log_two_gt_d9
  constructor
  · refine truncLapMech_line_fails (a := 1) (b := 0) one_pos (by norm_num) (by norm_num) h0
      (by linarith) hlt ?_ ?_
    · refine clip_of_norm_le ?_
      show ‖EuclideanSpace.single 0 (1 : ℝ)‖ ≤ 1
      rw [PiLp.norm_single]; simp
    · refine clip_of_norm_le ?_
      show ‖EuclideanSpace.single 0 (-1 : ℝ)‖ ≤ 1
      rw [PiLp.norm_single]; simp
  · intro proj hm hproj
    rw [hφ] at hproj ⊢
    refine truncLapWord_line_fails (a := 1) (b := 0) (v := 2) one_pos (by norm_num) (by norm_num)
      (by rw [hq]; norm_num) h0 hlt rfl rfl ?_ ?_ hm hproj
    · rw [truncLapPrinted_dim_four.2.1]; simp
    · intro w hw
      fin_cases w
      · simp
      · simp
      · exact absurd rfl hw

/-- The printed claim itself in dimension four: the noisy vector and the released word fail `(1/2, 1/256)`-differential
privacy. -/
theorem truncLap_dim_four_printed :
    ¬ DP (fun w w' : Fin 3 => w ≠ w') (Curve.approx (1 / 2) (ENNReal.ofReal (1 / 256)))
      (truncLapMech 1 (1 / 2) (1 / 256) truncLapFourWords) ∧
    ∀ proj : EuclideanSpace ℝ (Fin 4) → Fin 3, Measurable proj →
      IsNearestWord truncLapFourWords proj →
      ¬ DP (fun w w' : Fin 3 => w ≠ w') (Curve.approx (1 / 2) (ENNReal.ofReal (1 / 256)))
        (fun w => (truncLapMech 1 (1 / 2) (1 / 256) truncLapFourWords w).map proj) :=
  truncLap_dim_four_fails (by norm_num) (by norm_num)

/-! ### The settings of the experiments -/

/-- **The printed family `δ = 4^(-d)`.** If `4^(-d) < 1/4 - ε / (2 √d)`, then for each vocabulary size `n ≥ 3` there are `n`
different embeddings such that the noisy vector and the released word fail the printed `(ε, δ)` guarantee. In the construction one
embedding is outside the clipping ball, and the others are on the segment from `-C e₁` to `C e₁`. -/
theorem truncLap_quarter_fails (hd : 0 < d) {n : ℕ} (hn : 3 ≤ n) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (h : (1 / 4 : ℝ) ^ d < 1 / 4 - ε / (2 * √d)) :
    ∃ φ : Fin n → EuclideanSpace ℝ (Fin d), Function.Injective φ ∧
      ¬ DP (fun w w' : Fin n => w ≠ w') (Curve.approx ε (ENNReal.ofReal ((1 / 4) ^ d)))
        (truncLapMech C ε ((1 / 4) ^ d) φ) ∧
      (∃ proj, Measurable proj ∧ IsNearestWord φ proj) ∧
      ∀ proj, Measurable proj → IsNearestWord φ proj →
        ¬ DP (fun w w' : Fin n => w ≠ w') (Curve.approx ε (ENNReal.ofReal ((1 / 4) ^ d)))
          (fun w => (truncLapMech C ε ((1 / 4) ^ d) φ w).map proj) := by
  have : NeZero d := ⟨hd.ne'⟩
  have : NeZero n := ⟨by omega⟩
  have hδ : (0 : ℝ) < (1 / 4) ^ d := by positivity
  have hq := truncLapPrinted_quarter hd
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hx : 0 < ε / (2 * √d) := by positivity
  have hlt : (1 / 4 : ℝ) ^ d < ((1 / 4 : ℝ) ^ d) ^ (1 / (d : ℝ)) - ε / (2 * √d) := by rwa [hq]
  have hr : ε < 2 * ((1 / 4 : ℝ) ^ d) ^ (1 / (d : ℝ)) * √d := by
    have h3 : ε / (2 * √d) < ((1 / 4 : ℝ) ^ d) ^ (1 / (d : ℝ)) := by linarith
    rw [div_lt_iff₀ (by positivity)] at h3
    linarith
  have hA := (truncLapPrinted_spec hd hC hε hδ hr).2.1
  rw [hq] at hA
  set A := truncLapPrintedWidth C ε ((1 / 4) ^ d) d with hAdef
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  -- word `0` is the far site; the words `1, ..., n - 1` go from `C` down to `-C`
  set t : Fin n → ℝ := fun i =>
    if (i : ℕ) = 0 then 2 * A - 3 * C else C - 2 * C * (((i : ℕ) : ℝ) - 1) / (n - 2) with ht
  have ht0 : t ⟨0, by omega⟩ = 2 * A - 3 * C := by simp [ht]
  have hti : ∀ i : Fin n, (i : ℕ) ≠ 0 → t i = C - 2 * C * (((i : ℕ) : ℝ) - 1) / (n - 2) :=
    fun i hi => ite_eq_right hi
  have htle : ∀ i : Fin n, (i : ℕ) ≠ 0 → t i ≤ C := by
    intro i hi
    have : (1 : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi
    have h5 : 0 ≤ 2 * C * (((i : ℕ) : ℝ) - 1) / (n - 2) :=
      div_nonneg (mul_nonneg (by positivity) (by linarith)) hn2.le
    rw [hti i hi]; linarith
  have h1 : t ⟨1, by omega⟩ = C := by rw [hti _ (by simp)]; simp
  have hlast : t ⟨n - 1, by omega⟩ = -C := by
    rw [hti _ (by simp; omega)]
    have : (((n - 1 : ℕ) : ℝ)) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
    simp only [this]
    field_simp; ring
  have hclip : ∀ s : ℝ, |s| = C → clip C (EuclideanSpace.single (0 : Fin d) s) =
      EuclideanSpace.single 0 s := fun s h => clip_of_norm_le (by
    rw [PiLp.norm_single, Real.norm_eq_abs, h])
  refine ⟨fun i => EuclideanSpace.single 0 (t i), ?_, ?_, exists_isNearestWord _, ?_⟩
  · intro i j hij
    have h6 : t i = t j := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v 0) hij
      simpa using this
    have hfar : ∀ k : Fin n, (k : ℕ) ≠ 0 → t k ≠ 2 * A - 3 * C := by
      intro k hk h7
      have := htle k hk
      linarith
    by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0
    · exact Fin.ext (hi.trans hj.symm)
    · exact absurd (h6.symm.trans (ite_eq_left hi)) (hfar j hj)
    · exact absurd (h6.trans (ite_eq_left hj)) (hfar i hi)
    · rw [hti i hi, hti j hj] at h6
      have h8 : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by
        have h9 : 2 * C * (((i : ℕ) : ℝ) - 1) / (n - 2) = 2 * C * (((j : ℕ) : ℝ) - 1) / (n - 2) := by
          linarith
        rw [div_left_inj' hn2.ne'] at h9
        have := mul_left_cancel₀ (by positivity) h9
        linarith
      exact Fin.ext (by exact_mod_cast h8)
  · refine truncLapMech_line_fails (a := ⟨1, by omega⟩) (b := ⟨n - 1, by omega⟩) hC hε hδ hδ.le
      (by linarith) hlt ?_ ?_
    · rw [h1]; exact hclip C (abs_of_pos hC)
    · rw [hlast]; exact hclip (-C) (by rw [abs_neg, abs_of_pos hC])
  · intro proj hm hproj
    exact truncLapWord_line_fails (a := ⟨1, by omega⟩) (b := ⟨n - 1, by omega⟩) (v := ⟨0, by omega⟩)
      hC hε hδ (by rw [hq]; norm_num) hδ.le hlt h1 hlast ht0
      (fun w hw => htle w fun h => hw (Fin.ext h)) hm hproj

/-- The eight pairs `(d, ε)` of the experiments: the dimension that the noise calibration uses, and the budget. -/
def truncLapSettings : Set (ℕ × ℝ) :=
  {(300, 0.05), (300, 0.1), (300, 0.2), (300, 0.5), (300, 1), (300, 5), (500, 10), (1700, 20)}

/-- Simple facts that all eight settings share. -/
private theorem tlv_settings {ε : ℝ} (h : (d, ε) ∈ truncLapSettings) :
    300 ≤ d ∧ 0 < ε ∧ 2 * ε + 1 < √d ∧ √d < 42 := by
  have key : ∀ (n : ℕ) (e : ℝ), 0 ≤ 2 * e + 1 → (2 * e + 1) ^ 2 < n → (n : ℝ) < 42 ^ 2 →
      2 * e + 1 < √(n : ℝ) ∧ √(n : ℝ) < 42 := fun n e h0 h1 h2 =>
    ⟨Real.lt_sqrt_of_sq_lt h1, (Real.sqrt_lt' (by norm_num)).2 h2⟩
  simp only [truncLapSettings, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  exact ⟨by norm_num, by norm_num, key _ _ (by norm_num) (by norm_num) (by norm_num)⟩

private theorem tlv_settings_gap {ε : ℝ} (h : (d, ε) ∈ truncLapSettings) :
    (1 / 4 : ℝ) ^ d < 1 / 4 - ε / (2 * √d) := by
  obtain ⟨h1, h2, h3, h4⟩ := tlv_settings h
  have hs : 0 < √(d : ℝ) := by linarith
  have h5 : (1 / 4 : ℝ) ^ d ≤ (1 / 4) ^ 4 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h6 : (1 / 168 : ℝ) < 1 / 4 - ε / (2 * √d) := by
    rw [show (1 / 4 : ℝ) - ε / (2 * √d) = (√d - 2 * ε) / (4 * √d) by
        field_simp; ring,
      div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  norm_num at h5
  linarith

/-- **All eight settings of the experiments.** For each `C > 0` there is a vocabulary of 10000 different embeddings such that
the noisy vector and the released word fail the printed `(ε, 4^(-d))` guarantee. The embeddings are artificial, and one of them is
outside the clipping ball (see `truncLap_quarter_fails`). -/
theorem truncLap_experiments_fail {ε : ℝ} (h : (d, ε) ∈ truncLapSettings) {C : ℝ} (hC : 0 < C) :
    ∃ φ : Fin 10000 → EuclideanSpace ℝ (Fin d), Function.Injective φ ∧
      ¬ DP (fun w w' : Fin 10000 => w ≠ w') (Curve.approx ε (ENNReal.ofReal ((1 / 4) ^ d)))
        (truncLapMech C ε ((1 / 4) ^ d) φ) ∧
      (∃ proj, Measurable proj ∧ IsNearestWord φ proj) ∧
      ∀ proj, Measurable proj → IsNearestWord φ proj →
        ¬ DP (fun w w' : Fin 10000 => w ≠ w') (Curve.approx ε (ENNReal.ofReal ((1 / 4) ^ d)))
          (fun w => (truncLapMech C ε ((1 / 4) ^ d) φ w).map proj) :=
  truncLap_quarter_fails (by have := (tlv_settings h).1; omega) (by norm_num) hC (tlv_settings h).2.1
    (tlv_settings_gap h)

/-! ### The worst displacement -/

/-- The step that gives the concavity: `t ↦ t ((1 + κ) e^(-t) - κ)` increases on `[0, c]`. -/
private theorem tlv_mono_aux {κ s t : ℝ} (hκ : 0 < κ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < 1)
    (h : κ * Real.exp t ≤ (1 + κ) * (1 - t)) :
    s * Real.exp t * (1 + κ - κ * Real.exp s) ≤ t * Real.exp s * (1 + κ - κ * Real.exp t) := by
  set r := t - s with hr
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r < 1 := by linarith
  -- `s (e^r - 1) ≤ t r`
  have h1 : s * (Real.exp r - 1) ≤ t * r := by
    have h2 : (1 - r) * Real.exp r ≤ 1 := by
      have h3 := Real.add_one_le_exp (-r)
      calc (1 - r) * Real.exp r ≤ Real.exp (-r) * Real.exp r := by gcongr; linarith
        _ = 1 := by rw [← Real.exp_add]; simp
    have h4 : (1 - r) * (s * (Real.exp r - 1)) ≤ (1 - r) * (t * r) := by
      have : s * ((1 - r) * Real.exp r) ≤ s * 1 := mul_le_mul_of_nonneg_left h2 hs
      nlinarith [mul_nonneg hr0 hr0, mul_nonneg (mul_nonneg hr0 hr0) (sub_nonneg.2 ht.le)]
    exact le_of_mul_le_mul_left h4 (by linarith)
  have he : Real.exp t = Real.exp s * Real.exp r := by rw [← Real.exp_add]; congr 1; ring
  have h5 : s * Real.exp t ≤ Real.exp s * (s + t * r) := by
    rw [he]; nlinarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos s).le]
  have h6 : 0 ≤ Real.exp s * (r * ((1 + κ) * (1 - t) - κ * Real.exp t)) :=
    mul_nonneg (Real.exp_pos s).le (mul_nonneg hr0 (by linarith))
  have h7 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 1 + κ by linarith)
  have h8 : t = s + r := by ring
  nlinarith [h6, h7]

private theorem tlv_arg_pos {κ c u : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (h : κ * Real.exp c ≤ (1 + κ) * (1 - c)) (hu : u ≤ c) : 0 < 1 + κ - κ * Real.exp u := by
  have : κ * Real.exp u ≤ κ * Real.exp c := by gcongr
  nlinarith

/-- The function `-F` of the module docstring is convex. -/
private theorem tlv_convexOn {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (h : κ * Real.exp c ≤ (1 + κ) * (1 - c)) :
    ConvexOn ℝ (Icc 0 (c ^ 2)) fun u => Real.log (1 + κ - κ * Real.exp √u) := by
  have hc1 : c < 1 := by
    by_contra hn
    have h1 := mul_pos hκ (Real.exp_pos c)
    nlinarith
  have hsq : ∀ u ≤ c ^ 2, √u ≤ c := fun u hu => Real.sqrt_le_iff.2 ⟨hc.le, hu⟩
  have hpos : ∀ u ≤ c ^ 2, 0 < 1 + κ - κ * Real.exp √u := fun u hu => tlv_arg_pos hκ hc h (hsq u hu)
  have hd : ∀ u ∈ Ioo 0 (c ^ 2), HasDerivAt (fun u => Real.log (1 + κ - κ * Real.exp √u))
      (-(κ * (Real.exp √u * (1 / (2 * √u)))) / (1 + κ - κ * Real.exp √u)) u := by
    intro u hu
    exact ((((Real.hasDerivAt_sqrt hu.1.ne').exp).const_mul κ).const_sub (1 + κ)).log
      (hpos u hu.2.le).ne'
  refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _) ?_ ?_ ?_
  · refine ContinuousOn.log (by fun_prop) fun u hu => (hpos u hu.2).ne'
  · rw [interior_Icc]
    exact fun u hu => (hd u hu).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro u hu v hv huv
    rw [(hd u hu).deriv, (hd v hv).deriv]
    have hu0 : 0 < √u := Real.sqrt_pos.2 hu.1
    have hv0 : 0 < √v := Real.sqrt_pos.2 hv.1
    have hv1 := hsq v hv.2.le
    have hle : κ * Real.exp √v ≤ (1 + κ) * (1 - √v) := by
      have : κ * Real.exp √v ≤ κ * Real.exp c := by gcongr
      nlinarith
    have key := tlv_mono_aux hκ hu0.le (Real.sqrt_le_sqrt huv) (by linarith) hle
    have p1 := hpos u hu.2.le
    have p2 := hpos v hv.2.le
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ p2 p1]
    have e1 : κ * (Real.exp √v * (1 / (2 * √v))) * (1 + κ - κ * Real.exp √u) =
        κ / (2 * √u * √v) * (√u * Real.exp √v * (1 + κ - κ * Real.exp √u)) := by
      field_simp
    have e2 : κ * (Real.exp √u * (1 / (2 * √u))) * (1 + κ - κ * Real.exp √v) =
        κ / (2 * √u * √v) * (√v * Real.exp √u * (1 + κ - κ * Real.exp √v)) := by
      field_simp
    rw [e1, e2]
    gcongr

/-- **The worst displacement.** Let `s` have norm at most `R ≤ A` and be zero outside `S`, and let `m = |S|`. Under the concavity
condition `e^(α R) ≤ (2 e^(α A) - 1) (1 - α R)`, the loss of `s` is at most the loss of the displacement with `m` equal
coordinates `R / √m`. With `κ = 1 / (2 (e^(α A) - 1))` and `c = α R` the condition is `κ e^c ≤ (1 + κ) (1 - c)`. -/
theorem truncLapLoss_le_diagonal {α A R : ℝ} (hα : 0 < α) (hR : 0 < R) (hRA : R ≤ A)
    (h : Real.exp (α * R) ≤ (2 * Real.exp (α * A) - 1) * (1 - α * R)) {S : Finset (Fin d)}
    (hS : S.Nonempty) {s : EuclideanSpace ℝ (Fin d)} (hs : ∀ i ∉ S, s i = 0) (hn : ‖s‖ ≤ R) :
    truncLapLoss α A s ≤ 1 - (1 - truncLapTail α A (R / √S.card)) ^ S.card := by
  have hA : 0 < A := hR.trans_le hRA
  have hE := tlv_exp_pos hα hA
  set E := Real.exp (α * A) with hEdef
  set κ := 1 / (2 * (E - 1)) with hκdef
  have hκ : 0 < κ := by positivity
  have hc : 0 < α * R := by positivity
  have hcond : κ * Real.exp (α * R) ≤ (1 + κ) * (1 - α * R) := by
    have e : (1 + κ) * (1 - α * R) = κ * ((2 * E - 1) * (1 - α * R)) := by
      rw [hκdef]; field_simp; ring
    rw [e]; gcongr
  set F : ℝ → ℝ := fun u => Real.log (1 + κ - κ * Real.exp √u) with hF
  have hm : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  -- the factor of coordinate `i` in terms of `F`
  have hfac : ∀ r, 0 ≤ r → r ≤ R → 1 - truncLapTail α A r = Real.exp (F ((α * r) ^ 2)) := by
    intro r h0 h1
    have h2 : α * r ≤ α * R := by gcongr
    rw [hF]
    simp only
    rw [Real.sqrt_sq (by positivity), Real.exp_log (tlv_arg_pos hκ hc hcond h2), truncLapTail,
      ite_eq_left (h1.trans hRA), hκdef]
    ring
  have hsum : ∑ i ∈ S, (s i) ^ 2 ≤ R ^ 2 := by
    calc ∑ i ∈ S, (s i) ^ 2 ≤ ∑ i, (s i) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
      _ = ‖s‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq s).symm
      _ ≤ R ^ 2 := by gcongr
  have hsi : ∀ i, |s i| ≤ R := fun i => by
    have h1 := PiLp.norm_apply_le s i
    rw [Real.norm_eq_abs] at h1
    exact h1.trans hn
  have hprod : ∏ i, (1 - truncLapTail α A |s i|) = Real.exp (∑ i ∈ S, F ((α * |s i|) ^ 2)) := by
    rw [Real.exp_sum, ← Finset.prod_subset (Finset.subset_univ S) fun i _ hi => ?_]
    · exact Finset.prod_congr rfl fun i _ => hfac _ (abs_nonneg _) (hsi i)
    · rw [hs i hi]; simp [truncLapTail, hA.le]
  have hmem : ∀ i ∈ S, (α * |s i|) ^ 2 ∈ Icc 0 ((α * R) ^ 2) := fun i _ =>
    ⟨by positivity, by have := hsi i; gcongr⟩
  -- Jensen
  have hJ := (tlv_convexOn hκ hc hcond).map_sum_le (t := S) (w := fun _ => (S.card : ℝ)⁻¹)
    (p := fun i => (α * |s i|) ^ 2) (fun _ _ => by positivity) (by simp [hm.ne']) hmem
  simp only [smul_eq_mul, ← Finset.mul_sum] at hJ
  -- `F` decreases
  have hmean : (S.card : ℝ)⁻¹ * ∑ i ∈ S, (α * |s i|) ^ 2 ≤ (α * (R / √S.card)) ^ 2 := by
    have e1 : ∑ i ∈ S, (α * |s i|) ^ 2 = α ^ 2 * ∑ i ∈ S, (s i) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, sq_abs]
    have e2 : (α * (R / √S.card)) ^ 2 = (S.card : ℝ)⁻¹ * (α ^ 2 * R ^ 2) := by
      rw [mul_pow, div_pow, Real.sq_sqrt hm.le]; ring
    rw [e1, e2]; gcongr
  have hRm : R / √S.card ≤ R := by
    refine div_le_self hR.le (Real.one_le_sqrt.2 ?_)
    exact_mod_cast hS.card_pos
  have hanti : F ((α * (R / √S.card)) ^ 2) ≤ F ((S.card : ℝ)⁻¹ * ∑ i ∈ S, (α * |s i|) ^ 2) := by
    refine Real.log_le_log ?_ ?_
    · rw [Real.sqrt_sq (by positivity)]
      exact tlv_arg_pos hκ hc hcond (by gcongr)
    · gcongr
  have hfin : (S.card : ℝ) * F ((α * (R / √S.card)) ^ 2) ≤ ∑ i ∈ S, F ((α * |s i|) ^ 2) := by
    have h1 := hanti.trans hJ
    have h2 := mul_le_mul_of_nonneg_left h1 hm.le
    rwa [← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul] at h2
  rw [truncLapLoss, hprod, hfac _ (by positivity) hRm, ← Real.exp_nat_mul]
  have := Real.exp_le_exp.2 hfin
  linarith

/-- The vector with the value `r` in the coordinates of `S` and `0` in the others. -/
noncomputable def truncLapDiag (S : Finset (Fin d)) (r : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => if i ∈ S then r else 0

private theorem tlv_diag_norm (S : Finset (Fin d)) (r : ℝ) :
    ‖truncLapDiag S r‖ = √S.card * |r| := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  congr 1
  simp [truncLapDiag, ite_pow, Finset.sum_ite_mem]

private theorem tlv_diag_loss {α A : ℝ} (hA : 0 ≤ A) (S : Finset (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    truncLapLoss α A (truncLapDiag S r - truncLapDiag S (-r)) =
      1 - (1 - truncLapTail α A (2 * r)) ^ S.card := by
  have h : ∀ i, 1 - truncLapTail α A |(truncLapDiag S r - truncLapDiag S (-r)) i| =
      if i ∈ S then 1 - truncLapTail α A (2 * r) else 1 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [truncLapDiag, PiLp.sub_apply, hi, ite_true]
      rw [show r - -r = 2 * r by ring, abs_of_nonneg (by positivity)]
    · simp [truncLapDiag, hi, truncLapTail, hA]
  rw [truncLapLoss, Finset.prod_congr rfl fun i _ => h i, Finset.prod_ite_mem]
  simp

/-- Two words: `C / √m` in each coordinate of `S`, and the opposite vector, where `m = |S|`. Both have norm `C`. -/
noncomputable def truncLapDiagWords (C : ℝ) (S : Finset (Fin d)) (b : Bool) :
    EuclideanSpace ℝ (Fin d) :=
  truncLapDiag S (if b then C / √S.card else -(C / √S.card))

private theorem tlv_diag_clip {C : ℝ} (hC : 0 < C) {S : Finset (Fin d)} (hS : S.Nonempty) (b : Bool) :
    clip C (truncLapDiagWords C S b) = truncLapDiagWords C S b := by
  have hm : (0 : ℝ) < √S.card := Real.sqrt_pos.2 (by exact_mod_cast hS.card_pos)
  refine clip_of_norm_le (le_of_eq ?_)
  have h : |if b then C / √S.card else -(C / √S.card)| = C / √S.card := by
    cases b
    · simp [abs_of_pos hC, abs_div, abs_of_pos hm]
    · simp [abs_of_pos hC, abs_div, abs_of_pos hm]
  rw [truncLapDiagWords, tlv_diag_norm, h]
  field_simp

/-- The two words `±(C / √m)` on `S` need at least the loss of the diagonal displacement, at every level `ε'`. -/
theorem truncLapDiagWords_needs {α A C ε' δ' : ℝ} (hα : 0 < α) (hA : 0 < A) (hC : 0 < C)
    (hδ : 0 ≤ δ') {S : Finset (Fin d)} (hS : S.Nonempty)
    (h : DP (fun w w' : Bool => w ≠ w') (Curve.approx ε' (ENNReal.ofReal δ'))
      (fun w => truncLapVec α A (truncLapMass α A) (clip C (truncLapDiagWords C S w)))) :
    1 - (1 - truncLapTail α A (2 * C / √S.card)) ^ S.card ≤ δ' := by
  have h1 := truncLapVec_loss_le hα hA hδ (h (show false ≠ true by simp))
  rw [tlv_diag_clip hC hS, tlv_diag_clip hC hS] at h1
  simp only [truncLapDiagWords, ite_true, Bool.false_eq_true, ite_false] at h1
  rw [tlv_diag_loss hA.le S (by positivity), ← mul_div_assoc] at h1
  exact h1

/-- The `ℓ₁` norm is at most `√m` times the Euclidean norm. -/
private theorem tlv_l1 {S : Finset (Fin d)} {s : EuclideanSpace ℝ (Fin d)} (hs : ∀ i ∉ S, s i = 0) :
    ∑ i, |s i| ≤ √S.card * ‖s‖ := by
  have e : ∑ i, |s i| = ∑ i ∈ S, |s i| :=
    (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by simp [hs i hi]).symm
  rw [e, EuclideanSpace.norm_eq, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  refine (sq_sum_le_card_mul_sum_sq).trans ?_
  gcongr
  exact Finset.sum_le_univ_sum_of_nonneg fun i => by positivity

/-- **The least `δ` over all vocabularies.** Every original embedding is zero outside `S`, and `m = |S|`. If `2 C ≤ A`, the concavity
condition holds for `R = 2 C`, and `2 α C √m ≤ ε`, then the least `δ` that is valid for every such vocabulary is
`1 - (1 - T (2 C / √m))^m`. It is attained by the two words `truncLapDiagWords C S`. -/
theorem truncLapVec_worst_isLeast {α A C ε : ℝ} (hα : 0 < α) (hC : 0 < C) (hCA : 2 * C ≤ A)
    (h : Real.exp (α * (2 * C)) ≤ (2 * Real.exp (α * A) - 1) * (1 - α * (2 * C)))
    {S : Finset (Fin d)} (hS : S.Nonempty) (hε : α * (2 * C * √S.card) ≤ ε) :
    IsLeast {δ : ℝ | 0 ≤ δ ∧ ∀ (W : Type) (φ : W → EuclideanSpace ℝ (Fin d)),
      (∀ w, ∀ i ∉ S, φ w i = 0) → DP (fun w w' : W => w ≠ w') (Curve.approx ε (ENNReal.ofReal δ))
        (fun w => truncLapVec α A (truncLapMass α A) (clip C (φ w)))}
      (1 - (1 - truncLapTail α A (2 * C / √S.card)) ^ S.card) := by
  have hA : 0 < A := by linarith
  have h2C : 0 < 2 * C := by positivity
  have hT := truncLapTail_mem hα hA (show 0 ≤ 2 * C / √S.card by positivity)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have := pow_le_one₀ (n := S.card) (show 0 ≤ 1 - truncLapTail α A (2 * C / √S.card) by linarith [hT.2])
      (by linarith [hT.1])
    linarith
  · intro W φ hφ w w' _
    have hz : ∀ i ∉ S, (clip C (φ w') - clip C (φ w)) i = 0 := by
      intro i hi
      simp [clip, hφ w i hi, hφ w' i hi]
    have hn := norm_clip_sub_clip_le_two hC.le (φ w') (φ w)
    rw [close_measure_iff, ← hockeyStick_le_iff, hockeyStick_truncLapVec hα hA]
    · exact ENNReal.ofReal_le_ofReal (truncLapLoss_le_diagonal hα h2C hCA h hS hz hn)
    · refine le_trans ?_ hε
      gcongr
      refine (tlv_l1 hz).trans ?_
      rw [mul_comm]
      gcongr
  · intro δ hδ
    refine truncLapDiagWords_needs hα hA hC hδ.1 hS (hδ.2 Bool (truncLapDiagWords C S) ?_)
    intro w i hi
    simp [truncLapDiagWords, truncLapDiag, hi]

/-! ### The true `δ` of the printed mechanism for `δ = 4^(-d)` -/

/-- The exact worst loss of the printed mechanism for `δ = 4^(-d)`, with `m` informative coordinates and `c = ε / √d`:
`1 - (1 - (1 - 2 c) / (4 c) · (e^(c / √m) - 1))^m`. See `truncLap_true_delta`. -/
noncomputable def truncLapWorst (d m : ℕ) (ε : ℝ) : ℝ :=
  1 - (1 - (1 - 2 * (ε / √d)) / (4 * (ε / √d)) * (Real.exp (ε / √d / √m) - 1)) ^ m

/-- The printed parameters for `δ = 4^(-d)`. -/
private theorem tlv_quarter_facts (hd : 0 < d) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (h : 2 * ε < √d) :
    0 < truncLapPrintedRate C ε d ∧ 4 * C < truncLapPrintedWidth C ε ((1 / 4) ^ d) d ∧
    Real.exp (truncLapPrintedRate C ε d * truncLapPrintedWidth C ε ((1 / 4) ^ d) d) =
      (1 - 2 * (ε / √d))⁻¹ ∧
    truncLapPrintedNorm C ((1 / 4) ^ d) d =
      truncLapMass (truncLapPrintedRate C ε d) (truncLapPrintedWidth C ε ((1 / 4) ^ d) d) ∧
    truncLapPrintedRate C ε d * (2 * C) = ε / √d := by
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hq := truncLapPrinted_quarter hd
  obtain ⟨h1, h2, h3, h4⟩ := truncLapPrinted_spec (δ := (1 / 4) ^ d) hd hC hε (by positivity)
    (by rw [hq]; linarith)
  rw [hq] at h2 h3
  refine ⟨h1, by linarith, ?_, h4, ?_⟩
  · rw [← inv_inv (Real.exp _), ← Real.exp_neg, h3]
    congr 2; field_simp; ring
  · rw [truncLapPrintedRate]; field_simp

private theorem tlv_quarter_tail (hd : 0 < d) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (h : 2 * ε < √d) {m : ℕ} (hm : 0 < m) :
    truncLapTail (truncLapPrintedRate C ε d) (truncLapPrintedWidth C ε ((1 / 4) ^ d) d)
      (2 * C / √m) = (1 - 2 * (ε / √d)) / (4 * (ε / √d)) * (Real.exp (ε / √d / √m) - 1) := by
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hm1 : (1 : ℝ) ≤ √m := Real.one_le_sqrt.2 (by exact_mod_cast hm)
  obtain ⟨h1, h2, h3, -, h5⟩ := tlv_quarter_facts hd hC hε h
  have hc : 0 < ε / √d := by positivity
  have hc2 : ε / √d < 1 / 2 := by rw [div_lt_iff₀ hs]; linarith
  have hr : 2 * C / √m ≤ 2 * C := div_le_self (by positivity) hm1
  rw [truncLapTail, ite_eq_left (by linarith), h3, ← mul_div_assoc, h5]
  generalize ε / √d = c at *
  have h6 : 0 < 1 - 2 * c := by linarith
  have h7 : (1 - 2 * c)⁻¹ - 1 = 2 * c / (1 - 2 * c) := by field_simp; ring
  rw [h7]
  field_simp
  ring

/-- **The true `δ` of the printed mechanism for `δ = 4^(-d)`.** Let `0 < ε < √d / 2`, let every original embedding be zero outside
`S`, and let `m = |S|`. The least `δ` such that the noisy vector with the printed parameters is `(ε, δ)`-differentially private for
every such vocabulary is `truncLapWorst d m ε`. For `m = d` take `S = univ`. -/
theorem truncLap_true_delta (hd : 0 < d) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (h : 2 * ε < √d)
    {S : Finset (Fin d)} (hS : S.Nonempty) :
    IsLeast {δ : ℝ | 0 ≤ δ ∧ ∀ (W : Type) (φ : W → EuclideanSpace ℝ (Fin d)),
      (∀ w, ∀ i ∉ S, φ w i = 0) → DP (fun w w' : W => w ≠ w') (Curve.approx ε (ENNReal.ofReal δ))
        (truncLapMech C ε ((1 / 4) ^ d) φ)}
      (truncLapWorst d S.card ε) := by
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  obtain ⟨h1, h2, h3, h4, h5⟩ := tlv_quarter_facts hd hC hε h
  have hc : 0 < ε / √d := by positivity
  have hc2 : ε / √d < 1 / 2 := by rw [div_lt_iff₀ hs]; linarith
  have hSd : √(S.card : ℝ) ≤ √d := by
    refine Real.sqrt_le_sqrt ?_
    exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin d)
  have key := truncLapVec_worst_isLeast (ε := ε) (A := truncLapPrintedWidth C ε ((1 / 4) ^ d) d)
    h1 hC (by linarith) (by
    rw [h3, h5]
    generalize ε / √d = c at *
    have h6 : 0 < 1 - 2 * c := by linarith
    have h7 : (1 - c) * Real.exp c ≤ 1 := by
      have h8 := Real.add_one_le_exp (-c)
      calc (1 - c) * Real.exp c ≤ Real.exp (-c) * Real.exp c := by gcongr; linarith
        _ = 1 := by rw [← Real.exp_add]; simp
    have h9 : 2 * (1 - 2 * c)⁻¹ - 1 = (1 + 2 * c) / (1 - 2 * c) := by field_simp; ring
    rw [h9, div_mul_eq_mul_div, le_div_iff₀ h6]
    have h10 : 1 - 2 * c ≤ (1 + 2 * c) * (1 - c) * (1 - c) := by nlinarith [mul_pos hc hc]
    nlinarith [mul_le_mul_of_nonneg_left h7 (show 0 ≤ (1 + 2 * c) * (1 - c) by nlinarith),
      mul_le_mul_of_nonneg_right h10 (Real.exp_pos c).le]) hS
    (by rw [← mul_assoc, h5, div_mul_eq_mul_div, div_le_iff₀ hs]; gcongr)
  rw [tlv_quarter_tail hd hC hε h hS.card_pos] at key
  unfold truncLapMech
  rw [h4]
  exact key

/-- A simple lower bound for the worst loss. -/
theorem truncLapWorst_ge {ε : ℝ} (hd : 0 < d) (hε : 0 < ε) (h : 2 * ε < √d) {m : ℕ} (hm : 0 < m) :
    1 - Real.exp (-(√m * (1 - 2 * (ε / √d)) / 4)) ≤ truncLapWorst d m ε := by
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hm0 : (0 : ℝ) < √m := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hT := tlv_quarter_tail hd one_pos hε h hm
  obtain ⟨h1, h2, -, -, -⟩ := tlv_quarter_facts hd one_pos hε h
  have hT1 := (truncLapTail_mem h1 (by linarith) (show 0 ≤ 2 * 1 / √(m : ℝ) by positivity)).2
  rw [hT] at hT1
  unfold truncLapWorst
  have hc : 0 < ε / √d := by positivity
  have hc2 : ε / √d < 1 / 2 := by rw [div_lt_iff₀ hs]; linarith
  generalize ε / √d = c at *
  set T := (1 - 2 * c) / (4 * c) * (Real.exp (c / √m) - 1) with hTdef
  have h6 : (1 - 2 * c) / (4 * √m) ≤ T := by
    have h7 := Real.add_one_le_exp (c / √m)
    have h8 : 0 < 1 - 2 * c := by linarith
    calc (1 - 2 * c) / (4 * √m) = (1 - 2 * c) / (4 * c) * (c / √m) := by field_simp
      _ ≤ T := by rw [hTdef]; gcongr; linarith
  have h9 : (1 - T) ^ m ≤ Real.exp (-(√m * (1 - 2 * c) / 4)) := by
    calc (1 - T) ^ m ≤ Real.exp (-T) ^ m := by
          have := Real.add_one_le_exp (-T)
          gcongr
          linarith
      _ = Real.exp (-(m * T)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := by
          refine Real.exp_le_exp.2 (neg_le_neg ?_)
          have h10 : √(m : ℝ) * √m = m := Real.mul_self_sqrt (Nat.cast_nonneg _)
          calc √m * (1 - 2 * c) / 4 = √m * √m * ((1 - 2 * c) / (4 * √m)) := by field_simp
            _ = m * ((1 - 2 * c) / (4 * √m)) := by rw [h10]
            _ ≤ m * T := by gcongr
  linarith

/-- A finite check with the partial sums of the exponential series. -/
private theorem tlv_worst_gt {ε a b : ℝ} (hd : 0 < d) (hε : 0 < ε) (h : 2 * ε < √d) {m : ℕ}
    (hm : 0 < m) (ha : 0 ≤ a) (hab : 4 * a * √d ≤ √m * (√d - 2 * ε)) (hb : b < 1) (n : ℕ)
    (hsum : 1 / (1 - b) < ∑ i ∈ Finset.range n, a ^ i / (i.factorial : ℝ)) :
    b < truncLapWorst d m ε := by
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  refine lt_of_lt_of_le ?_ (truncLapWorst_ge hd hε h hm)
  have h1 : a ≤ √m * (1 - 2 * (ε / √d)) / 4 := by
    have : √m * (1 - 2 * (ε / √d)) / 4 = √m * (√d - 2 * ε) / (4 * √d) := by field_simp
    rw [this, le_div_iff₀ (by positivity)]
    linarith
  have h2 : Real.exp (-(√m * (1 - 2 * (ε / √d)) / 4)) ≤ Real.exp (-a) :=
    Real.exp_le_exp.2 (neg_le_neg h1)
  have h3 : Real.exp (-a) < 1 - b := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by linarith), ← one_div]
    exact hsum.trans_le (Real.sum_le_exp_of_nonneg ha n)
  linarith

/-- Lower bounds for the worst loss at the eight settings of the experiments, and at the two padded settings with 300
informative coordinates. -/
theorem truncLapWorst_values :
    0.986 < truncLapWorst 300 300 0.05 ∧ 0.986 < truncLapWorst 300 300 0.1 ∧
    0.985 < truncLapWorst 300 300 0.2 ∧ 0.983 < truncLapWorst 300 300 0.5 ∧
    0.978 < truncLapWorst 300 300 1 ∧ 0.839 < truncLapWorst 300 300 5 ∧
    0.445 < truncLapWorst 500 500 10 ∧ 0.264 < truncLapWorst 1700 1700 20 ∧
    0.366 < truncLapWorst 500 300 10 ∧ 0.121 < truncLapWorst 1700 300 20 := by
  have a1 : (17.32 : ℝ) < √(300 : ℕ) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have a2 : (22.36 : ℝ) < √(500 : ℕ) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have a3 : (41.231 : ℝ) < √(1700 : ℕ) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have b1 : √(300 : ℕ) < (17.321 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have b2 : √(500 : ℕ) < (22.361 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have b3 : √(1700 : ℕ) < (41.2311 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine tlv_worst_gt (a := 4.305) (n := 18) (by norm_num) (by norm_num) (lt_trans (by norm_num) a1) (by norm_num)
      (by norm_num) (by nlinarith) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine tlv_worst_gt (a := 4.28) (n := 18) (by norm_num) (by norm_num) (lt_trans (by norm_num) a1) (by norm_num)
      (by norm_num) (by nlinarith) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine tlv_worst_gt (a := 4.23) (n := 18) (by norm_num) (by norm_num) (lt_trans (by norm_num) a1) (by norm_num)
      (by norm_num) (by nlinarith) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine tlv_worst_gt (a := 4.08) (n := 18) (by norm_num) (by norm_num) (lt_trans (by norm_num) a1) (by norm_num)
      (by norm_num) (by nlinarith) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine tlv_worst_gt (a := 3.83) (n := 18) (by norm_num) (by norm_num) (lt_trans (by norm_num) a1) (by norm_num)
      (by norm_num) (by nlinarith) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine tlv_worst_gt (a := 1.83) (n := 12) (by norm_num) (by norm_num) (lt_trans (by norm_num) a1) (by norm_num)
      (by norm_num) (by nlinarith) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine tlv_worst_gt (a := 0.59) (n := 10) (by norm_num) (by norm_num) (lt_trans (by norm_num) a2) (by norm_num)
      (by norm_num) (by nlinarith) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine tlv_worst_gt (a := 0.3076) (n := 10) (by norm_num) (by norm_num) (lt_trans (by norm_num) a3) (by norm_num)
      (by norm_num) (by nlinarith) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine tlv_worst_gt (a := 0.4569) (n := 10) (by norm_num) (by norm_num) (lt_trans (by norm_num) a2) (by norm_num)
      (by norm_num) ?_ (by norm_num) ?_
    · nlinarith
    · norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine tlv_worst_gt (a := 0.1292) (n := 10) (by norm_num) (by norm_num) (lt_trans (by norm_num) a3) (by norm_num)
      (by norm_num) ?_ (by norm_num) ?_
    · nlinarith
    · norm_num [Finset.sum_range_succ, Nat.factorial]

/-- The two words `truncLapDiagWords C S` need this `δ'` at every level `ε'`: a larger `ε'` does not help, because the event has
probability zero under one input. -/
theorem truncLap_delta_every_level (hd : 0 < d) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (h : 2 * ε < √d)
    {S : Finset (Fin d)} (hS : S.Nonempty) {ε' δ' : ℝ} (hδ : 0 ≤ δ')
    (hDP : DP (fun w w' : Bool => w ≠ w') (Curve.approx ε' (ENNReal.ofReal δ'))
      (truncLapMech C ε ((1 / 4) ^ d) (truncLapDiagWords C S))) :
    truncLapWorst d S.card ε ≤ δ' := by
  obtain ⟨h1, h2, -, h4, -⟩ := tlv_quarter_facts hd hC hε h
  unfold truncLapMech at hDP
  rw [h4] at hDP
  have := truncLapDiagWords_needs h1 (by linarith) hC hδ hS hDP
  rwa [tlv_quarter_tail hd hC hε h hS.card_pos] at this

/-- At each of the eight settings there are two words such that every guarantee `(ε', δ')` has `δ' > 0.264`. The printed `δ` is
`4^(-d)` with `d ≥ 300`. -/
theorem truncLap_experiments_delta {ε : ℝ} (h : (d, ε) ∈ truncLapSettings) {C : ℝ} (hC : 0 < C) :
    ∃ φ : Bool → EuclideanSpace ℝ (Fin d), ∀ ε' δ' : ℝ, 0 ≤ δ' →
      DP (fun w w' : Bool => w ≠ w') (Curve.approx ε' (ENNReal.ofReal δ'))
        (truncLapMech C ε ((1 / 4) ^ d) φ) → 0.264 < δ' := by
  obtain ⟨h1, h2, h3, -⟩ := tlv_settings h
  have hd : 0 < d := by omega
  have : NeZero d := ⟨hd.ne'⟩
  refine ⟨truncLapDiagWords C Finset.univ, fun ε' δ' h0 hDP => ?_⟩
  refine lt_of_lt_of_le ?_ (truncLap_delta_every_level hd hC h2 (by linarith) Finset.univ_nonempty h0 hDP)
  rw [Finset.card_univ, Fintype.card_fin]
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, -, -⟩ := truncLapWorst_values
  simp only [truncLapSettings, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [lt_trans (by norm_num) v1, lt_trans (by norm_num) v2, lt_trans (by norm_num) v3,
    lt_trans (by norm_num) v4, lt_trans (by norm_num) v5, lt_trans (by norm_num) v6,
    lt_trans (by norm_num) v7, v8]

/-- The same with at most 300 informative coordinates (the other coordinates are zero for both words): `δ' > 0.121`. -/
theorem truncLap_experiments_delta_padded {ε : ℝ} (h : (d, ε) ∈ truncLapSettings) {C : ℝ} (hC : 0 < C) :
    ∃ φ : Bool → EuclideanSpace ℝ (Fin d), (∀ w, ∀ i : Fin d, 300 ≤ (i : ℕ) → φ w i = 0) ∧
      ∀ ε' δ' : ℝ, 0 ≤ δ' →
      DP (fun w w' : Bool => w ≠ w') (Curve.approx ε' (ENNReal.ofReal δ'))
        (truncLapMech C ε ((1 / 4) ^ d) φ) → 0.121 < δ' := by
  obtain ⟨h1, h2, h3, -⟩ := tlv_settings h
  have hd : 0 < d := by omega
  set S : Finset (Fin d) := Finset.univ.filter fun i => (i : ℕ) < 300 with hS
  have hcard : S.card = 300 := by
    rw [hS, Fin.card_filter_val_lt]; omega
  have hSn : S.Nonempty := Finset.card_pos.1 (by omega)
  refine ⟨truncLapDiagWords C S, ?_, fun ε' δ' h0 hDP => ?_⟩
  · intro w i hi
    have : i ∉ S := by simp [hS, hi]
    simp [truncLapDiagWords, truncLapDiag, this]
  refine lt_of_lt_of_le ?_ (truncLap_delta_every_level hd hC h2 (by linarith) hSn h0 hDP)
  rw [hcard]
  obtain ⟨v1, v2, v3, v4, v5, v6, -, -, v7, v8⟩ := truncLapWorst_values
  simp only [truncLapSettings, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [lt_trans (by norm_num) v1, lt_trans (by norm_num) v2, lt_trans (by norm_num) v3,
    lt_trans (by norm_num) v4, lt_trans (by norm_num) v5, lt_trans (by norm_num) v6,
    lt_trans (by norm_num) v7, v8]

/-! ### The released word when all embeddings have norm at most `C` -/

private theorem tlv_exp_neg_le {y : ℝ} (hy : 0 ≤ y) : Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  have h := Real.quadratic_le_exp_of_nonneg hy
  have h1 : 0 < 1 - y + y ^ 2 / 2 := by nlinarith [sq_nonneg (y - 1)]
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) h1]
  refine le_trans ?_ h
  rw [inv_le_iff_one_le_mul₀ h1]
  nlinarith [sq_nonneg (y ^ 2)]

/-- The scalar bound for the second input. Here `c = 2 C α` and `r = A - (2 - u) C`. -/
private theorem tlv_ball_tail {α A C c u : ℝ} (hc0 : 0 < c) (hc2 : c < 1 / 2)
    (hu0 : 0 < u) (hu1 : u ≤ 1) (hE : Real.exp (α * A) = (1 - 2 * c)⁻¹) (hαc : α * (2 * C) = c)
    (hrA : A - (2 - u) * C ≤ A) :
    truncLapTail α A (A - (2 - u) * C) ≤ (1 + u / 2 + c / 2) / 4 := by
  have hv : 0 ≤ 1 - u / 2 := by linarith
  have e1 : Real.exp (α * (A - (2 - u) * C)) =
      Real.exp (α * A) * Real.exp (-(c * (1 - u / 2))) := by
    rw [← Real.exp_add, ← hαc]; congr 1; ring
  have h7 := tlv_exp_neg_le (mul_nonneg hc0.le hv)
  have h8 : (c * (1 - u / 2)) ^ 2 ≤ c ^ 2 := by
    have h : c * (1 - u / 2) ≤ c := mul_le_of_le_one_right hc0.le (by linarith)
    have h9 : 0 ≤ c * (1 - u / 2) := mul_nonneg hc0.le hv
    gcongr
  have h6 : 0 < 1 - 2 * c := by linarith
  have h10 : (1 - 2 * c)⁻¹ - 1 = 2 * c / (1 - 2 * c) := by field_simp; ring
  have h11 : (1 + u / 2 + c / 2) / 4 * (2 * (2 * c / (1 - 2 * c))) =
      (1 - 2 * c)⁻¹ * (c * (1 + u / 2 + c / 2)) := by field_simp; ring
  have h12 : (1 - 2 * c)⁻¹ * Real.exp (-(c * (1 - u / 2))) - 1 =
      (1 - 2 * c)⁻¹ * (Real.exp (-(c * (1 - u / 2))) - (1 - 2 * c)) := by field_simp
  rw [truncLapTail, ite_eq_left hrA, e1, hE, h10, div_le_iff₀ (by positivity), h11, h12]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 h6.le)
  linarith

/-- The cell of the right word, between two half-spaces. -/
private theorem tlv_ball_cell [NeZero d] {C u : ℝ} (hC : 0 < C) (hu0 : 0 < u)
    {proj : EuclideanSpace ℝ (Fin d) → Fin 3} (hproj : IsNearestWord
      (fun w => EuclideanSpace.single 0 ((![-C, (1 - u) * C, C] : Fin 3 → ℝ) w)) proj)
    (z : EuclideanSpace ℝ (Fin d)) :
    (C < z 0 → proj z = 2) ∧ (proj z = 2 → (1 - u) * C < z 0) := by
  have huC : 0 < u * C := by positivity
  have h3 := fun w => (tlv_line_norm _ _ z).1 (hproj z w)
  constructor
  · intro hz
    have h4 := h3 2
    change _ ≤ C ^ 2 - 2 * C * z 0 at h4
    generalize proj z = w at h4
    fin_cases w
    · exfalso
      change (-C) ^ 2 - 2 * (-C) * z 0 ≤ _ at h4
      nlinarith [mul_pos hC (hC.trans hz)]
    · exfalso
      change ((1 - u) * C) ^ 2 - 2 * ((1 - u) * C) * z 0 ≤ _ at h4
      nlinarith [mul_pos huC (show 0 < z 0 - C by linarith), mul_pos huC huC]
    · rfl
  · intro hz
    have h4 := h3 1
    rw [hz] at h4
    change C ^ 2 - 2 * C * z 0 ≤ ((1 - u) * C) ^ 2 - 2 * ((1 - u) * C) * z 0 at h4
    have h6 : (2 - u) * C ≤ 2 * z 0 := by
      refine le_of_mul_le_mul_left ?_ huC
      linarith
    linarith

/-- **All embeddings in the clipping ball.** If `e^ε (1 + ε / (2 √d)) < 2 - 4 · 4^(-d)`, there are three different embeddings of
norm at most `C` such that the released word fails the printed `(ε, 4^(-d))` guarantee. The words are at `-C e₁`,
`(1 - u) C e₁` and `C e₁` with a small `u > 0`. The event is "the released word is the last one". -/
theorem truncLapWord_ball_fails (hd : 0 < d) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (h : 2 * ε < √d)
    (hgap : Real.exp ε * (1 + ε / (2 * √d)) < 2 - 4 * (1 / 4) ^ d) :
    ∃ φ : Fin 3 → EuclideanSpace ℝ (Fin d), Function.Injective φ ∧ (∀ w, ‖φ w‖ ≤ C) ∧
      (∃ proj, Measurable proj ∧ IsNearestWord φ proj) ∧
      ∀ proj, Measurable proj → IsNearestWord φ proj →
        ¬ DP (fun w w' : Fin 3 => w ≠ w') (Curve.approx ε (ENNReal.ofReal ((1 / 4) ^ d)))
          (fun w => (truncLapMech C ε ((1 / 4) ^ d) φ w).map proj) := by
  have : NeZero d := ⟨hd.ne'⟩
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  obtain ⟨hα, hA4, hE, hB, hαc⟩ := tlv_quarter_facts hd hC hε h
  have hA : 0 < truncLapPrintedWidth C ε ((1 / 4) ^ d) d := by linarith
  have hc0 : 0 < ε / √d := by positivity
  have hc2 : ε / √d < 1 / 2 := by rw [div_lt_iff₀ hs]; linarith
  rw [show ε / (2 * √d) = ε / √d / 2 by field_simp] at hgap
  -- the position of the middle word
  obtain ⟨u, hu0, hu1, hu2⟩ : ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧
      Real.exp ε * u ≤ 2 - 4 * (1 / 4 : ℝ) ^ d - Real.exp ε * (1 + ε / √d / 2) := by
    have hg0 : 0 < 2 - 4 * (1 / 4 : ℝ) ^ d - Real.exp ε * (1 + ε / √d / 2) := by linarith
    refine ⟨min 1 ((2 - 4 * (1 / 4 : ℝ) ^ d - Real.exp ε * (1 + ε / √d / 2)) / Real.exp ε),
      lt_min one_pos (div_pos hg0 (Real.exp_pos ε)), min_le_left _ _, ?_⟩
    rw [mul_comm, ← le_div_iff₀ (Real.exp_pos ε)]
    exact min_le_right _ _
  have huC : 0 < u * C := by positivity
  have huC1 : u * C ≤ C := mul_le_of_le_one_left hC.le hu1
  have hnorm : ∀ w : Fin 3, ‖(EuclideanSpace.single 0 ((![-C, (1 - u) * C, C] : Fin 3 → ℝ) w) :
      EuclideanSpace ℝ (Fin d))‖ ≤ C := by
    intro w
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_le]
    fin_cases w
    · exact ⟨le_rfl, show -C ≤ C by linarith⟩
    · exact ⟨show -C ≤ (1 - u) * C by linarith, show (1 - u) * C ≤ C by linarith⟩
    · exact ⟨show -C ≤ C by linarith, le_rfl⟩
  refine ⟨fun w => EuclideanSpace.single 0 ((![-C, (1 - u) * C, C] : Fin 3 → ℝ) w), ?_, hnorm,
    exists_isNearestWord _, ?_⟩
  · have hinj : Function.Injective (![-C, (1 - u) * C, C] : Fin 3 → ℝ) := by
      have e1 : -C ≠ (1 - u) * C := by intro h; linarith
      have e2 : -C ≠ C := by intro h; linarith
      have e3 : (1 - u) * C ≠ C := by intro h; linarith
      intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd hij e1
        | exact absurd hij e2
        | exact absurd hij e3
        | exact absurd hij.symm e1
        | exact absurd hij.symm e2
        | exact absurd hij.symm e3
    intro i j hij
    refine hinj ?_
    have := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v 0) hij
    simpa only [PiLp.single_apply, ite_true] using this
  · intro proj hm hproj hD
    have hcell := tlv_ball_cell hC hu0 hproj
    have hI := hD (show (0 : Fin 3) ≠ 2 by decide)
    have hS := indist_approx_iff.1 hI _ (measurableSet_singleton (2 : Fin 3))
    rw [Measure.map_apply hm (measurableSet_singleton _),
      Measure.map_apply hm (measurableSet_singleton _), truncLapMech, truncLapMech,
      clip_of_norm_le (hnorm 0), clip_of_norm_le (hnorm 2), hB] at hS
    have hpr := truncLapVec_isProbabilityMeasure (d := d) hα hA
    have hP := measureReal_mono (μ := truncLapVec (truncLapPrintedRate C ε d)
      (truncLapPrintedWidth C ε ((1 / 4) ^ d) d) (truncLapMass (truncLapPrintedRate C ε d)
      (truncLapPrintedWidth C ε ((1 / 4) ^ d) d)) (EuclideanSpace.single (0 : Fin d) C))
      (s₁ := {z | truncLapPrintedWidth C ε ((1 / 4) ^ d) d - truncLapPrintedWidth C ε ((1 / 4) ^ d) d +
        (EuclideanSpace.single (0 : Fin d) C : EuclideanSpace ℝ (Fin d)) 0 < z 0})
      (s₂ := proj ⁻¹' {2}) fun z hz => (hcell z).1 (by simpa using hz)
    have hrA : truncLapPrintedWidth C ε ((1 / 4) ^ d) d - (2 - u) * C ≤
        truncLapPrintedWidth C ε ((1 / 4) ^ d) d := by linarith
    have hQ := measureReal_mono (μ := truncLapVec (truncLapPrintedRate C ε d)
      (truncLapPrintedWidth C ε ((1 / 4) ^ d) d) (truncLapMass (truncLapPrintedRate C ε d)
      (truncLapPrintedWidth C ε ((1 / 4) ^ d) d)) (EuclideanSpace.single (0 : Fin d) (-C)))
      (s₁ := proj ⁻¹' {2})
      (s₂ := {z | truncLapPrintedWidth C ε ((1 / 4) ^ d) d -
        (truncLapPrintedWidth C ε ((1 / 4) ^ d) d - (2 - u) * C) +
        (EuclideanSpace.single (0 : Fin d) (-C) : EuclideanSpace ℝ (Fin d)) 0 < z 0}) fun z hz => by
          have := (hcell z).2 hz
          simp only [Set.mem_ofPred_eq, PiLp.single_apply, ite_true]
          linarith
    rw [tlv_halfspace hα hA _ 0 hA.le] at hP
    rw [tlv_halfspace hα hA _ 0 (by linarith)] at hQ
    have hP' := (tlv_tail_half hα hA le_rfl).trans hP
    have hQ' := hQ.trans (tlv_ball_tail hc0 hc2 hu0 hu1 hE hαc hrA)
    have hS' := ENNReal.toReal_mono (by finiteness) hS
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (by positivity)] at hS'
    have h14 := mul_le_mul_of_nonneg_left hQ' (Real.exp_pos ε).le
    have h15 := hP'.trans (hS'.trans (add_le_add_left h14 _))
    have h16 := mul_pos (Real.exp_pos ε) hu0
    linarith

private theorem tlv_exp_half : Real.exp (1 / 2) < 5 / 3 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
  by_contra hn
  push Not at hn
  nlinarith

/-- The case `d = 4`, `C = 1`, `ε = 1/2`, `δ = 1/256` with three embeddings of norm at most `1`. -/
theorem truncLapWord_ball_dim_four :
    ∃ φ : Fin 3 → EuclideanSpace ℝ (Fin 4), Function.Injective φ ∧ (∀ w, ‖φ w‖ ≤ 1) ∧
      (∃ proj, Measurable proj ∧ IsNearestWord φ proj) ∧
      ∀ proj, Measurable proj → IsNearestWord φ proj →
        ¬ DP (fun w w' : Fin 3 => w ≠ w') (Curve.approx (1 / 2) (ENNReal.ofReal (1 / 256)))
          (fun w => (truncLapMech 1 (1 / 2) (1 / 256) φ w).map proj) := by
  have h2 : √((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have h := truncLapWord_ball_fails (d := 4) (by norm_num) (C := 1) (ε := 1 / 2) one_pos (by norm_num)
    (by rw [h2]; norm_num) (by rw [h2]; have := tlv_exp_half; norm_num at this ⊢; linarith)
  rwa [show ((1 : ℝ) / 4) ^ 4 = 1 / 256 by norm_num] at h

/-- The four settings of the experiments with `ε ≤ 1/2`, with three embeddings of norm at most `C`. -/
theorem truncLapWord_ball_experiments {ε : ℝ} (h : (d, ε) ∈ truncLapSettings) (h5 : ε ≤ 1 / 2)
    {C : ℝ} (hC : 0 < C) :
    ∃ φ : Fin 3 → EuclideanSpace ℝ (Fin d), Function.Injective φ ∧ (∀ w, ‖φ w‖ ≤ C) ∧
      (∃ proj, Measurable proj ∧ IsNearestWord φ proj) ∧
      ∀ proj, Measurable proj → IsNearestWord φ proj →
        ¬ DP (fun w w' : Fin 3 => w ≠ w') (Curve.approx ε (ENNReal.ofReal ((1 / 4) ^ d)))
          (fun w => (truncLapMech C ε ((1 / 4) ^ d) φ w).map proj) := by
  obtain ⟨h1, h2, h3, -⟩ := tlv_settings h
  have hs : (17 : ℝ) ≤ √d := Real.le_sqrt_of_sq_le (by
    have : (300 : ℝ) ≤ d := by exact_mod_cast h1
    linarith)
  refine truncLapWord_ball_fails (by omega) hC h2 (by linarith) ?_
  have h4 : Real.exp ε < 5 / 3 := (Real.exp_le_exp.2 h5).trans_lt tlv_exp_half
  have h6 : ε / (2 * √d) ≤ 1 / 68 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h7 : (1 / 4 : ℝ) ^ d ≤ (1 / 4) ^ 4 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h8 : 0 < ε / (2 * √d) := by positivity
  norm_num at h7
  nlinarith [Real.exp_pos ε]

/-! ### Dimension one: the printed guarantee is valid -/

/-- The density is at most `1 / B`, so `T r ≤ r / B`. -/
private theorem tlv_tail_le {α A r : ℝ} (hα : 0 < α) (hA : 0 < A) (hr : 0 ≤ r) :
    truncLapTail α A r ≤ r / truncLapMass α A := by
  have hB := tlv_mass_pos hα hA
  rw [← truncLap_real_Ioi hα hA hr]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [truncLap, withDensity_apply _ measurableSet_Ioi]
  calc _ ≤ ∫⁻ z in Ioi (A - r), (Ioc (A - r) A).indicator
        (fun _ => ENNReal.ofReal (1 / truncLapMass α A)) z := by
        refine setLIntegral_mono (measurable_const.indicator measurableSet_Ioc) fun z hz => ?_
        by_cases h : |z| ≤ A
        · rw [ite_eq_left h, Set.indicator_of_mem (show z ∈ Ioc (A - r) A from
            ⟨hz, (abs_le.1 h).2⟩)]
          refine ENNReal.ofReal_le_ofReal ?_
          gcongr
          exact Real.exp_le_one_iff.2 (by have := mul_nonneg hα.le (abs_nonneg z); linarith)
        · rw [ite_eq_right h, ENNReal.ofReal_zero]; exact zero_le
    _ = ENNReal.ofReal (1 / truncLapMass α A) * ENNReal.ofReal r := by
        rw [setLIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_left.2 (Ioc_subset_Ioi_self), setLIntegral_const, Real.volume_Ioc,
          sub_sub_cancel]
    _ = ENNReal.ofReal (r / truncLapMass α A) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- **Dimension one.** For `0 < ε < 2 δ` the printed mechanism satisfies the printed `(ε, δ)` guarantee, for every vocabulary.
The printed restriction for `d = 1` also permits `ε = 2 δ`. There the printed width is undefined, and this theorem excludes it. -/
theorem truncLapMech_dim_one {C ε δ : ℝ} (hC : 0 < C) (hε : 0 < ε) (hδ : 0 < δ) (h : ε < 2 * δ)
    {W : Type*} (φ : W → EuclideanSpace ℝ (Fin 1)) :
    DP (fun w w' : W => w ≠ w') (Curve.approx ε (ENNReal.ofReal δ)) (truncLapMech C ε δ φ) := by
  have hδ1 : δ ^ (1 / ((1 : ℕ) : ℝ)) = δ := by simp
  have hs1 : √((1 : ℕ) : ℝ) = 1 := by simp
  obtain ⟨h1, h2, -, h4⟩ := truncLapPrinted_spec (d := 1) one_pos hC hε hδ
    (by rw [hδ1, hs1]; linarith)
  have hA : 0 < truncLapPrintedWidth C ε δ 1 := lt_trans (by positivity) h2
  have hmass : 2 * C / truncLapMass (truncLapPrintedRate C ε 1) (truncLapPrintedWidth C ε δ 1) = δ := by
    rw [← h4, truncLapPrintedNorm, hδ1]; field_simp
  have hB := tlv_mass_pos h1 hA
  intro w w' _
  have hn := norm_clip_sub_clip_le_two hC.le (φ w') (φ w)
  have hn0 : |(clip C (φ w') - clip C (φ w)) 0| ≤ 2 * C := by
    have h5 := PiLp.norm_apply_le (clip C (φ w') - clip C (φ w)) 0
    rw [Real.norm_eq_abs] at h5
    exact h5.trans hn
  rw [close_measure_iff, ← hockeyStick_le_iff]
  unfold truncLapMech
  rw [h4, hockeyStick_truncLapVec h1 hA]
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [truncLapLoss, Fin.prod_univ_one, sub_sub_cancel]
    refine (tlv_tail_le h1 hA (abs_nonneg _)).trans (le_trans ?_ hmass.le)
    gcongr
  · rw [Fin.sum_univ_one]
    calc _ ≤ truncLapPrintedRate C ε 1 * (2 * C) := by gcongr
      _ = ε := by rw [truncLapPrintedRate, hs1]; field_simp

/-! ### The repair: the corrected half-width -/

/-- The corrected half-width for the rate `α`, the clipping norm `C`, the target `δ` and `m` informative coordinates. -/
noncomputable def truncLapCorrectedWidth (α C δ : ℝ) (m : ℕ) : ℝ :=
  1 / α * Real.log (1 + (Real.exp (α * (2 * C / √m)) - 1) / (2 * (1 - (1 - δ) ^ (1 / (m : ℝ)))))

private theorem tlv_tail_half_lt {α A r : ℝ} (hα : 0 < α) (hA : 0 < A) (h : A < r) :
    1 / 2 < truncLapTail α A r := by
  have hE := tlv_exp_pos hα hA
  rw [truncLapTail, ite_eq_right (not_le.2 h)]
  split_ifs
  · have : (Real.exp (α * (2 * A - r)) - 1) / (2 * (Real.exp (α * A) - 1)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have := Real.exp_lt_exp.2 (show α * (2 * A - r) < α * A by nlinarith)
      linarith
    linarith
  · norm_num

/-- Facts about `1 - (1 - δ)^(1/m)`. -/
private theorem tlv_root {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) {m : ℕ} (hm : 0 < m) :
    0 < 1 - (1 - δ) ^ (1 / (m : ℝ)) ∧ 1 - (1 - δ) ^ (1 / (m : ℝ)) ≤ δ ∧
      ((1 - δ) ^ (1 / (m : ℝ))) ^ m = 1 - δ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨?_, ?_, ?_⟩
  · have := Real.rpow_lt_one (show 0 ≤ 1 - δ by linarith) (by linarith) (show 0 < 1 / (m : ℝ) by positivity)
    linarith
  · have h2 := Real.rpow_le_rpow_of_exponent_ge (show 0 < 1 - δ by linarith) (by linarith)
      (show 1 / (m : ℝ) ≤ 1 from (div_le_one hm').2 (by exact_mod_cast hm))
    rw [Real.rpow_one] at h2
    linarith
  · rw [one_div]; exact Real.rpow_inv_natCast_pow (by linarith) hm.ne'

/-- **The corrected width is the least one.** The rate `α > 0` is fixed, every original embedding is zero outside `S`, and
`m = |S|`. Let `C > 0`, `0 < δ < 1` and `2 α C √m ≤ ε`, and let the corrected half-width be at least `2 C` and satisfy the concavity
condition for `R = 2 C`. Then it is the least half-width `A > 0` such that truncated Laplace noise with its own normalizer is
`(ε, δ)`-differentially private for every such vocabulary. The other half-widths do not need the concavity condition. -/
theorem truncLapCorrectedWidth_isLeast {α C ε δ : ℝ} (hα : 0 < α) (hC : 0 < C) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {S : Finset (Fin d)} (hS : S.Nonempty) (hε : α * (2 * C * √S.card) ≤ ε)
    (hw : 2 * C ≤ truncLapCorrectedWidth α C δ S.card)
    (h : Real.exp (α * (2 * C)) ≤
      (2 * Real.exp (α * truncLapCorrectedWidth α C δ S.card) - 1) * (1 - α * (2 * C))) :
    IsLeast {A : ℝ | 0 < A ∧ ∀ (W : Type) (φ : W → EuclideanSpace ℝ (Fin d)),
      (∀ w, ∀ i ∉ S, φ w i = 0) → DP (fun w w' : W => w ≠ w') (Curve.approx ε (ENNReal.ofReal δ))
        (fun w => truncLapVec α A (truncLapMass α A) (clip C (φ w)))}
      (truncLapCorrectedWidth α C δ S.card) := by
  have hm := hS.card_pos
  have hm1 : (1 : ℝ) ≤ √S.card := Real.one_le_sqrt.2 (by exact_mod_cast hm)
  obtain ⟨t0, -, tpow⟩ := tlv_root hδ0 hδ1 hm
  set t := 1 - (1 - δ) ^ (1 / (S.card : ℝ)) with ht
  set r := 2 * C / √S.card with hr
  have hr0 : 0 < r := by positivity
  have hrC : r ≤ 2 * C := div_le_self (by positivity) hm1
  have her : 0 < Real.exp (α * r) - 1 := tlv_exp_pos hα hr0
  set As := truncLapCorrectedWidth α C δ S.card with hAs
  have hAs0 : 0 < As := by linarith
  have hexp : Real.exp (α * As) = 1 + (Real.exp (α * r) - 1) / (2 * t) := by
    rw [hAs, truncLapCorrectedWidth, ← hr, ← ht, ← mul_assoc, mul_one_div_cancel hα.ne', one_mul,
      Real.exp_log (by positivity)]
  have hpow : (1 - t) ^ S.card = 1 - δ := by rw [ht, sub_sub_cancel]; exact tpow
  have hthalf : t ≤ 1 / 2 := by
    have h1 := Real.exp_le_exp.2 (show α * r ≤ α * As by gcongr; linarith)
    rw [hexp] at h1
    have h2 : (Real.exp (α * r) - 1) * (2 * t) ≤ Real.exp (α * r) - 1 := by
      rw [← le_div_iff₀ (by positivity)]; linarith
    nlinarith
  constructor
  · have key := (truncLapVec_worst_isLeast hα hC hw h hS hε).1
    have hT : truncLapTail α As r = t := by
      rw [truncLapTail, ite_eq_left (hrC.trans hw), hexp, add_sub_cancel_left]
      field_simp
    rw [hT, hpow, sub_sub_cancel] at key
    exact ⟨hAs0, key.2⟩
  · rintro A ⟨hA, hD⟩
    have h1 := truncLapDiagWords_needs hα hA hC hδ0.le hS (hD Bool (truncLapDiagWords C S) (by
      intro w i hi
      simp [truncLapDiagWords, truncLapDiag, hi]))
    have hT := truncLapTail_mem hα hA hr0.le
    have h2 : truncLapTail α A r ≤ t := by
      have h3 : (1 - t) ^ S.card ≤ (1 - truncLapTail α A r) ^ S.card := by rw [hpow]; linarith
      have := (pow_le_pow_iff_left₀ (by linarith) (by linarith [hT.2]) hm.ne').1 h3
      linarith
    have hrA : r ≤ A := by
      by_contra hn
      have := tlv_tail_half_lt hα hA (not_le.1 hn)
      linarith
    have hEA := tlv_exp_pos hα hA
    rw [truncLapTail, ite_eq_left hrA, div_le_iff₀ (by positivity)] at h2
    have h4 : Real.exp (α * As) ≤ Real.exp (α * A) := by
      rw [hexp]
      have : (Real.exp (α * r) - 1) / (2 * t) ≤ Real.exp (α * A) - 1 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    exact le_of_mul_le_mul_left (Real.exp_le_exp.1 h4) hα

/-- **The repair with the printed rate.** Let `C > 0`, `ε > 0`, `δ > 0`, `2 ε ≤ √d` and `6 √m δ ≤ 1`. Truncated Laplace noise with the
printed rate and the corrected half-width, with its own normalizer, is `(ε, δ)`-differentially private for all vocabularies that are
zero outside `S`, where `m = |S|`. No smaller positive half-width has this property. -/
theorem truncLap_corrected_isLeast (hd : 0 < d) {C ε δ : ℝ} (hC : 0 < C) (hε : 0 < ε) (h : 2 * ε ≤ √d)
    (hδ0 : 0 < δ) {S : Finset (Fin d)} (hS : S.Nonempty) (hδ : 6 * √S.card * δ ≤ 1) :
    IsLeast {A : ℝ | 0 < A ∧ ∀ (W : Type) (φ : W → EuclideanSpace ℝ (Fin d)),
      (∀ w, ∀ i ∉ S, φ w i = 0) → DP (fun w w' : W => w ≠ w') (Curve.approx ε (ENNReal.ofReal δ))
        (fun w => truncLapVec (truncLapPrintedRate C ε d) A (truncLapMass (truncLapPrintedRate C ε d) A)
          (clip C (φ w)))}
      (truncLapCorrectedWidth (truncLapPrintedRate C ε d) C δ S.card) := by
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hm := hS.card_pos
  have hm1 : (1 : ℝ) ≤ √S.card := Real.one_le_sqrt.2 (by exact_mod_cast hm)
  have hα : 0 < truncLapPrintedRate C ε d := by unfold truncLapPrintedRate; positivity
  have hαc : truncLapPrintedRate C ε d * (2 * C) = ε / √d := by
    rw [truncLapPrintedRate]; field_simp
  have hSd : √(S.card : ℝ) ≤ √d := by
    refine Real.sqrt_le_sqrt ?_
    exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin d)
  have hδ1 : δ < 1 := by nlinarith
  obtain ⟨t0, t1, -⟩ := tlv_root hδ0 hδ1 hm
  have hc0 : 0 < ε / √d := by positivity
  have hc2 : ε / √d ≤ 1 / 2 := by rw [div_le_iff₀ hs]; linarith
  -- the exponential of the corrected width is at least `1 + 3 c`
  have hE : 1 + 3 * (ε / √d) ≤ Real.exp (truncLapPrintedRate C ε d *
      truncLapCorrectedWidth (truncLapPrintedRate C ε d) C δ S.card) := by
    have e1 : truncLapPrintedRate C ε d * (2 * C / √S.card) = ε / √d / √S.card := by
      rw [← mul_div_assoc, hαc]
    have h1 := Real.add_one_le_exp (ε / √d / √S.card)
    have h2 : 0 ≤ (Real.exp (ε / √d / √S.card) - 1) / (2 * (1 - (1 - δ) ^ (1 / (S.card : ℝ)))) :=
      div_nonneg (by have : 0 < ε / √d / √S.card := by positivity
                     linarith) (by positivity)
    rw [truncLapCorrectedWidth, e1, ← mul_assoc, mul_one_div_cancel hα.ne', one_mul,
      Real.exp_log (by linarith)]
    gcongr
    rw [le_div_iff₀ (by positivity)]
    calc 3 * (ε / √d) * (2 * (1 - (1 - δ) ^ (1 / (S.card : ℝ)))) ≤ 3 * (ε / √d) * (2 * δ) := by gcongr
      _ = ε / √d / √S.card * (6 * √S.card * δ) := by field_simp; ring
      _ ≤ ε / √d / √S.card * 1 := by gcongr
      _ ≤ _ := by linarith
  -- `e^c ≤ 1 + 2 c`
  have hexpc : Real.exp (ε / √d) ≤ 1 + 2 * (ε / √d) := by
    generalize ε / √d = c at *
    have h7 : (1 - c) * Real.exp c ≤ 1 := by
      have h8 := Real.add_one_le_exp (-c)
      calc (1 - c) * Real.exp c ≤ Real.exp (-c) * Real.exp c := by gcongr; linarith
        _ = 1 := by rw [← Real.exp_add]; simp
    have h9 : (1 - c) * Real.exp c ≤ (1 - c) * (1 + 2 * c) := by nlinarith
    exact le_of_mul_le_mul_left h9 (by linarith)
  refine truncLapCorrectedWidth_isLeast hα hC hδ0 hδ1 hS ?_ ?_ ?_
  · rw [← mul_assoc, hαc, div_mul_eq_mul_div, div_le_iff₀ hs]; gcongr
  · refine le_of_mul_le_mul_left (Real.exp_le_exp.1 ?_) hα
    rw [hαc]; linarith
  · rw [hαc]
    generalize ε / √d = c at *
    nlinarith

/-- The repair for the printed value `δ = 4^(-d)`, for `d ≥ 2` and `0 < 2 ε ≤ √d`. -/
theorem truncLap_corrected_printed_delta (hd : 2 ≤ d) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (h : 2 * ε ≤ √d) {S : Finset (Fin d)} (hS : S.Nonempty) :
    IsLeast {A : ℝ | 0 < A ∧ ∀ (W : Type) (φ : W → EuclideanSpace ℝ (Fin d)),
      (∀ w, ∀ i ∉ S, φ w i = 0) →
        DP (fun w w' : W => w ≠ w') (Curve.approx ε (ENNReal.ofReal ((1 / 4) ^ d)))
        (fun w => truncLapVec (truncLapPrintedRate C ε d) A (truncLapMass (truncLapPrintedRate C ε d) A)
          (clip C (φ w)))}
      (truncLapCorrectedWidth (truncLapPrintedRate C ε d) C ((1 / 4) ^ d) S.card) := by
  refine truncLap_corrected_isLeast (by omega) hC hε h (by positivity) hS ?_
  have h1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
  have h2 : (S.card : ℝ) ≤ d := by
    exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin d)
  have h3 : √(S.card : ℝ) ≤ d := (Real.sqrt_le_self_iff.2 (Or.inr h1)).trans h2
  have h4 : ∀ n : ℕ, 2 ≤ n → 6 * n ≤ 4 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
  have h5 : (6 : ℝ) * d ≤ 4 ^ d := by exact_mod_cast h4 d hd
  calc 6 * √(S.card : ℝ) * (1 / 4) ^ d ≤ 6 * d * (1 / 4) ^ d := by gcongr
    _ ≤ 4 ^ d * (1 / 4) ^ d := by gcongr
    _ = 1 := by rw [← mul_pow]; norm_num

/-- **The corrected half-width can be smaller than the printed one.** For `d = m = C = 1` and `ε = δ = 1/10` the conditions of
`truncLap_corrected_isLeast` hold, the printed half-width is `20 log 2`, and the corrected half-width is smaller. -/
theorem truncLapCorrectedWidth_lt_printed :
    2 * (1 / 10 : ℝ) ≤ √((1 : ℕ) : ℝ) ∧ 6 * √((1 : ℕ) : ℝ) * (1 / 10) ≤ 1 ∧
      truncLapPrintedWidth 1 (1 / 10) (1 / 10) 1 = 20 * Real.log 2 ∧
      truncLapCorrectedWidth (truncLapPrintedRate 1 (1 / 10) 1) 1 (1 / 10) 1 < truncLapPrintedWidth 1 (1 / 10) (1 / 10) 1 := by
  have hr : truncLapPrintedRate 1 (1 / 10) 1 = 1 / 20 := by
    rw [truncLapPrintedRate, Nat.cast_one, Real.sqrt_one]; norm_num
  have hp : truncLapPrintedWidth 1 (1 / 10) (1 / 10) 1 = 20 * Real.log 2 := by
    have e : (1 - 1 / 10 / (2 * (1 / 10) ^ (1 / ((1 : ℕ) : ℝ)) * √((1 : ℕ) : ℝ)) : ℝ) = 2⁻¹ := by
      rw [Nat.cast_one, Real.sqrt_one, div_one, Real.rpow_one]; norm_num
    rw [truncLapPrintedWidth, hr, e, Real.log_inv]; ring
  have he : Real.exp (1 / 10) ≤ 10 / 9 := by
    have h1 := Real.add_one_le_exp (-(1 / 10) : ℝ)
    rw [Real.exp_neg] at h1
    have h2 := (le_inv_comm₀ (by norm_num) (Real.exp_pos _)).1 h1
    exact h2.trans (by norm_num)
  refine ⟨by norm_num, by norm_num, hp, ?_⟩
  have e : truncLapCorrectedWidth (1 / 20) 1 (1 / 10) 1 =
      20 * Real.log (1 + (Real.exp (1 / 10) - 1) / (1 / 5)) := by
    rw [truncLapCorrectedWidth, Nat.cast_one, Real.sqrt_one, div_one, div_one, Real.rpow_one]; norm_num
  rw [hr, hp, e]
  have h0 := Real.add_one_le_exp (1 / 10 : ℝ)
  have hl := Real.log_lt_log (x := 1 + (Real.exp (1 / 10) - 1) / (1 / 5)) (y := 2)
    (by rw [div_eq_mul_inv]; norm_num; linarith) (by rw [div_eq_mul_inv]; norm_num; linarith)
  linarith

/-- **The endpoint `ε = 2 δ` in dimension one.** The Lean formula of the printed width has the value `0`, because Lean defines
`log 0 = 0`, and the truncated Laplace measure with the half-width `0` is zero. So the Lean definitions do not model the printed
mechanism at this endpoint, and `truncLapMech_dim_one` excludes it. -/
theorem truncLapPrintedWidth_endpoint {C δ : ℝ} (hδ : 0 < δ) (α B : ℝ) :
    truncLapPrintedWidth C (2 * δ) δ 1 = 0 ∧ truncLap α 0 B = 0 := by
  constructor
  · have e : 1 - 2 * δ / (2 * δ ^ (1 / ((1 : ℕ) : ℝ)) * √((1 : ℕ) : ℝ)) = 0 := by
      rw [Nat.cast_one, Real.sqrt_one, div_one, Real.rpow_one, mul_one, div_self (by positivity), sub_self]
    rw [truncLapPrintedWidth, e, Real.log_zero, mul_zero]
  · rw [truncLap]
    refine (withDensity_congr_ae ?_).trans withDensity_zero
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with z hz
    simp [hz]

end DPLean
