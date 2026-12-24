import DPLean.Core.Indist
import DPLean.Selection.PermuteFlip

/-!
# Label privacy of KL-regularised policies: the printed bounds, counterexamples, the range where the printed constant
holds, and a repaired bound

## The setting

The source is arXiv 2505.18407 (Zhang, Panaganti, Shi, Ziani, Wierman), version 1 of 23 May 2025 and version 2 of 15 October 2025.
This file proves statements about ITS OWN definitions. The definitions model Theorem 3 (pure label-DP part, private learning from
human feedback) and the approximate part of Theorem 1 (bandits), as the referee report `reviews/codex_scan8_audit_check.md`
(Section 8) gives them. We did not read the source again for this file.

*The mechanism of Theorem 3* (`PrefModel`). The prompts, the response pairs, the features `φ x a` and the reference policy `π₀` are
public. Each comparison `i` has a feature difference `x_i` and one private preference bit. The estimate `θ` maximises the logistic
likelihood of the linear reward difference `⟪θ, x_i⟫` (Section 4.3 and Appendix D of the source). Section 3.2 of the source prints a
different expression for the generation of the preferences, with exponentiated rewards. If the true parameter is zero, both
expressions give the probability `1/2` to each preference. With `Σ = ∑ x_i x_iᵀ + λ I`, the policy is proportional to
`π₀(a | x) exp ((⟪θ, φ x a⟫ - β₀ ‖φ x a‖_{Σ⁻¹}) / η)` (equation (11) of version 1, equation (13) of version 2). The release is ONE
action, sampled from the policy at a fixed prompt. The mechanism adds no other noise. Two inputs are neighbours if exactly one
preference bit is different (`OneLabelAdj`).

*The printed bound* (`PrefModel.printedEps`): pure label-DP with `ε = (2 + 2 e^(2B)) / (η (λ_min(Σ) - λ))`. Here
`λ_min(Σ) - λ = λ_min(∑ x_i x_iᵀ)` (`PrefModel.lamMin_cov_sub`).

*The hypotheses* (`PrefModel.Admissible`). Both versions bound each feature norm by one and the norm of the true parameter by `B`. We
take a finite set of actions, positive normalised reference probabilities, positive `η`, `β₀`, `λ`, and positive coverage
`λ_min(Σ) > λ`. Version 2 also has a uniform regularity condition on the reference policy. It is not a field of `Admissible`. The
examples have two prompts and satisfy it. The examples have the reward zero, so we read the range of the true reward as a range that
includes zero.

## The results

*Theorem 3.*

* `printed_theorem3_fails`: reading 1, the bound on the individual features (Section 3.2). The inequality as printed fails for these
  parameters: four comparisons, features `±1`, the uniform reference policy, `η = 1`, the true parameter `0`, `B = log 3 / 2`, two
  against three positive labels. The probability of one action changes by the factor `2`. The printed parameter is `1/2`, and
  `2 > e^(1/2)`. The estimates have no constraint, and both are in the ball of radius `B`.
* `printed_theorem3_fails_mechanism`: the same for each mechanism that maximises the likelihood over the ball of radius `B`.
* `printed_theorem3_fails_unit_diff`: reading 2. The compared (training) differences have norm at most one, but the features at the
  evaluation prompt are `±1`. The inequality fails for 100 comparisons.
* `printed_theorem3_fails_unbounded_estimate`: reading 3. The features at each prompt have distance at most one, but only the true
  parameter is bounded. The inequality fails for ten comparisons.
* `PrefModel.printed_bound_of_diam_le_one`: the printed parameter IS sufficient under stronger hypotheses. The feature distance is at
  most one at EVERY prompt (each training prompt and the evaluation prompt), and the estimator maximises the likelihood over the
  closed ball of radius `B`. The coverage, `η` and the reference probabilities at the evaluation prompt are positive. So the
  inequality does not fail in every reading. A bound of one at the evaluation prompt only is not sufficient. The external audit of
  this file checked an example for that; the example is not in this file.
* `PrefModel.repaired_label_dp`: the repaired bound `ε = 4 (2 + e^(2B) + e^(-2B)) / (η (λ_min(Σ) - λ))` (`PrefModel.repairedEps`). The
  parameter space has a positive finite dimension, the features have norm at most one, and `η`, the coverage and the reference
  probabilities at the evaluation prompt are positive. Then each mechanism that maximises the likelihood over the closed ball of
  radius `B` is label-DP with this parameter. `PrefModel.exists_isBallMLE` shows that the constrained fit exists for `0 ≤ B`.
* `PrefModel.repaired_label_dp_mle`: the same parameter, in both directions, for ONE neighbouring pair whose unconstrained estimates
  exist and have norm at most `B`. This theorem does not say that such estimates exist for all label vectors.
  `PrefModel.label_dp_general` has explicit constants for the size of the feature differences.
* `repaired_constant_optimal`: the constant `4` is optimal uniformly over a family. For each `C < 4` and all fixed positive `η`, `β₀`,
  `λ`, there is a symmetric example with two actions for which the multiplier `C` is not sufficient. The proof chooses the number
  `n = 2 m` of comparisons with `m ≥ 2`, the radius `B = log ((m + 1) / (m - 1)) / 2` and the reference probability `p` in `(0, 1)`.
  The regularity of the reference policy has no fixed upper bound in this family. The best multiplier for a fixed `B`, a fixed
  number of comparisons or a uniform reference policy stays open.
* `sharp_logRatio_isLUB`, `sharp_quotient`: for fixed `m`, the log ratio of one action over all `0 < p < 1` has the least upper bound
  `2 B / η` (an `IsLUB`). No `p` attains it. It is at least `1 - 1 / m²` times the repaired parameter.

*Theorem 1, approximate part.*

* `printed_theorem1_v1_fails`, `printed_theorem1_v2_fails`: let `D` have two rewards `0` for the first arm and 10000 rewards `1/100`
  for the second arm. Let `D⁺` have one more reward `1` for the first arm. Take a uniform reference policy, `R = 1`, `β₀ = 1/2`,
  `η = 1/1000`, `N₀ = 400`. This one observation changes the best arm (`isBestArm_banditD`, `isBestArm_banditD'`). In the two
  versions, the approximate inequality as printed fails for these parameters from `D` to `D⁺`, with the budget of `D`. If the same
  budget of `D` is used for the pair, both directions fail. If the budget of version 2 is computed again at `D⁺`, then `δ > 1`, and the
  printed `ε` has the logarithm of a negative number (from the audit, not in this file). So it is not defined, and the second direction
  then has no guarantee to test. The first direction is sufficient. All counts are at least two (`bandit_example_hypotheses`).

## Version-specific verdicts (from the referee report)

"Fails" means: the inequality as printed fails for the parameters of the example.

| Version and example | Verdict | In this file |
|---|---|---|
| v1 Theorem 3, `n = 4`, `η = 1`, unit-norm features | Fails | `printed_theorem3_fails` |
| v2 Theorem 3, same example | Fails (same pure formula) | `printed_theorem3_fails` |
| Both, bounded estimates | Fails | `printed_theorem3_fails_mechanism` |
| Both, compared differences at most one, evaluation features of norm one | Fails | `printed_theorem3_fails_unit_diff` |
| Both, distance at most one at every prompt, estimates in the ball | The printed constant holds | `PrefModel.printed_bound_of_diam_le_one` |
| Both, distance at most one at every prompt, only the true parameter bounded | Fails | `printed_theorem3_fails_unbounded_estimate` |
| v1 Theorem 1, first bandit example of the research note | No failure shown (numerically, the printed `δ` is above one) | not used |
| v2 Theorem 1, first bandit example of the research note | Depends on a reading (budget of `D` for the direction from `D⁺` to `D`) | not used |
| v1 Theorem 1, second bandit pair | Fails | `printed_theorem1_v1_fails` |
| v2 Theorem 1, second bandit pair | Fails | `printed_theorem1_v2_fails` |
| v2 Corollary 1, each bandit example | No failure shown (it needs `β₀ > 1`; the examples have `β₀ = 1/2`) | no statement |

## Modelling choices (from the referee report)

| Choice | v1 | v2 | Finding |
|---|---|---|---|
| Single action released | matches | matches | Sections 3.3 and 4 |
| One preference-label flip | matches | matches | label-DP definitions |
| Fixed features and response pairs across neighbours | matches | matches | same public design |
| One-dimensional linear model | matches | matches | no restriction to a higher dimension |
| Features `+1, -1` | matches | matches | each has norm one |
| Comparison difference of norm two | matches | matches | follows from the permitted features |
| Additional restriction `‖x_i‖ ≤ 1` | differs | differs | the stated bound is for individual features |
| Bound on the true parameter | matches | matches | the example has the true parameter `0` |
| Both fitted parameters inside the ball | additional reading | additional reading | not in the displayed definition of the estimate; the first example satisfies it |
| Finite action set | covered | covered | the examples have two actions |
| Positive coverage | used | used | `λ_min(Σ) > λ`, so the displayed parameter is finite |
| Positive reference probabilities | used | follows from regularity | the examples have a positive normalised reference policy |
| Uniform regularity of the reference policy | no such condition found | required | the uniform policy has regularity zero; the family for the constant `4` has no common bound |
| True reward zero | depends on the notation | depends on the notation | the examples read the reward range as a range that includes zero |
| Feature distance at most one at every prompt | additional restriction | additional restriction | only in `printed_bound_of_diam_le_one` and reading 3 |
| Bandit penalty `1 / √N` | explicit | used in Appendix B | `banditWeight` has this exact penalty |
| Logistic likelihood of linear reward differences | matches | matches | Section 4.3 and Appendix D |
| Logistic model with exponentiated reward differences | not clear | not clear | Section 3.2 prints this other expression |
| Equal reference probabilities | matches | matches | satisfies regularity |
| Equal confidence penalties at the evaluation actions | matches | matches | `symModel_penalty` |
| One added bandit observation | matches | matches | ordinary adjacency |
| Count one in the first bandit example | matches | matches | weak coverage; not used here |
| Minimum count two in the second bandit example | matches | matches | also the coverage of the pure part |
| `β₀ = 1/2` in Theorem 1 | matches | matches | the theorem allows positive `β₀` |
| `β₀ = 1/2` in Corollary 1 of v2 | not clear | differs | v2 needs `β₀ > 1` |
| Both directions with the budget of one data set | not clear | not clear | the parameters depend on the data set |

The first direction in `printed_theorem1_v2_fails` uses the budget of its own first data set. So the last row does not matter for the
conclusion. The second direction keeps that budget.

## The proof

*The example.* For training features `±c` with `c > 0` and `0 < k < n` positive labels, the estimate satisfies
`sigmoid (2 c θ) = k / n`. So `θ = log (k / (n - k)) / (2 c)` (`symModel_isMLE`, from `log u ≤ u - 1`). The two evaluation actions have
the same penalty, and it cancels in the ratio of their probabilities.

*The repaired bound.* Write `d = θ' - θ`, `S = ∑ x_i x_iᵀ` and `γ = 1 / (2 + e^(2B) + e^(-2B))`. The logistic function has the slope at
least `γ` on `[-2B, 2B]`. Add the first-order conditions of the two fits (`PrefModel.first_order`). For the changed label `i` this
gives `γ λ_min(S) ‖d‖² ≤ (y'_i - y_i) ⟪x_i, d⟫` (`PrefModel.curvature_le`), and so the sensitivity (`PrefModel.norm_sub_le`). The log
ratio of normalised exponential weights is at most the range of the score change, divided by `η` (`expMech_ratio_le`). The norm of
`x_i` is at most two, and the distance of two evaluation features is at most two. This is the factor four.

*Where the printed proof stops (from the referee report and the audit; not in Lean).* Appendix D uses a norm bound on the fitted
parameters along the segment between the two estimates. A bound on the true parameter does not give this. After equation (28) of
version 1 and equation (33) of version 2, a matrix inequality is used in a bilinear form with two different vectors. The estimate of
a feature difference in equation (30) of version 1 and equation (35) of version 2 needs one more factor if only the individual
features are bounded. We use the pure parameter of the main Theorem 3. In version 2, the restatement in the appendix assigns the two
parameters differently from its prose. Bandit part, version 1: the argument for the arms with a low count uses the smallest penalty,
but the arm with this penalty is possibly not the arm with the best score. Version 2: the last comparison, after equations (14) and
(15), needs control of the best arm in the two data sets, and one more observation can change that arm.

*Sharpness.* `log ((1 + x) / (1 - x)) ≥ 2 x` with `x = 1 / m`, and a reference policy that is near a point mass.

## What stays valid, and limits

* The rate `1 / (η (λ_min(Σ) - λ))` of Theorem 3 stays valid with the repaired constant under the hypotheses of
  `PrefModel.repaired_label_dp`: features of norm at most one, positive `η`, coverage and reference probabilities at the evaluation
  prompt, and an estimator that maximises the likelihood over the closed ball of radius `B`.
* The printed constant stays valid under the stronger hypotheses of `PrefModel.printed_bound_of_diam_le_one`.
* From the referee report (Section 8.12), not proved here: the pure bandit part of Theorem 1 is valid under its coverage
  hypothesis; the pure lemma for exponential policies is valid; the first direction of Proposition 1 is valid; the conclusion of
  Proposition 3 of version 2 is valid. The converse in Proposition 1 as printed fails for the mechanism that releases the size of
  the data set.
* The report did not verify Theorem 2, the general full-record bounds for human feedback, or all utility and composition
  corollaries. It did not establish Corollary 1 of version 2. This file says nothing about them.
* The report also gives a repaired approximate bandit bound (Section 8.11) and an example for the approximate part of Theorem 3
  (Section 8.7). They are not in this file.
* For the first bandit example of the report (Section 8.9), a numerical evaluation gives `δ > 1` in version 1. In version 2 the
  violation uses the budget of `D` for the direction from `D⁺` to `D`. This file does not use that example. No bandit example here
  satisfies the additional hypotheses of Corollary 1 of version 2.
* The expression of Section 3.2 with exponentiated rewards, used as the FITTED likelihood, is not in this file. A numerical
  calculation gives the log ratio `0.656722...` for the example with four comparisons, also above `1/2`.
* The examples are small mathematical examples. They are not attacks on a trained model. The bandit example has a very small `η`.

Careful wording: under the individual feature bound of Section 3.2 and the fitted likelihood of Section 4.3, the pure label-DP
inequality as printed in Theorem 3 of arXiv 2505.18407v1 and v2 fails for the specified example with four comparisons. The ratio of
the action probabilities is two and the displayed bound is `e^(1/2)`. The repaired bound keeps the dependence on the coverage and on
`η` if the estimator maximises the likelihood over the closed ball of radius `B`. The approximate bandit
inequality as printed in Theorem 1 also fails for the specified neighbouring data sets. The pure bandit guarantee keeps its coverage
hypothesis. These examples do not show a failure of Corollary 1 of version 2.

## Earlier work

The model, the policies and the printed bounds are from arXiv 2505.18407. We did not find these counterexamples or a corresponding
correction in the sources that the referee and the auditor examined. Appendix A of arXiv 2608.26324 discusses the earlier result on
private alignment; it has no corresponding counterexample. The repaired upper bound follows easily from the curvature method of
Appendix D of the source and the standard analysis of normalised exponential weights.
-/

open MeasureTheory Finset
open scoped ENNReal RealInnerProductSpace

namespace DPLean

namespace PrintedLabelDP

/-! ### Releasing one item of a finite set -/

section Release

variable {A : Type*} [Fintype A] [MeasurableSpace A]

/-- The law of one released item, if the item `a` has the probability `p a`. -/
noncomputable def itemLaw (p : A → ℝ) : Measure A := ∑ a, ENNReal.ofReal (p a) • Measure.dirac a

theorem itemLaw_singleton [MeasurableSingletonClass A] (p : A → ℝ) (a : A) :
    itemLaw p {a} = ENNReal.ofReal (p a) := by
  classical
  simp [itemLaw, Measure.finsetSum_apply, Set.indicator_apply, Finset.sum_ite_eq']

/-- A pointwise bound on the probabilities gives pure differential privacy. -/
theorem indist_itemLaw {p q : A → ℝ} {ε : ℝ} (h : ∀ a, q a ≤ Real.exp ε * p a) :
    Indist (Curve.pureDP ε) (itemLaw p) (itemLaw q) := by
  rw [indist_pureDP_iff]
  intro S _
  simp only [itemLaw, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos ε).le]
  gcongr
  exact h a

/-- An `(ε, δ)` bound for the two laws gives the bound for each single item. -/
theorem le_of_indist_itemLaw [MeasurableSingletonClass A] {p q : A → ℝ} {ε δ : ℝ} (hδ : 0 ≤ δ)
    (hp : ∀ a, 0 ≤ p a) (h : Indist (Curve.approx ε (ENNReal.ofReal δ)) (itemLaw p) (itemLaw q)) (a : A) :
    q a ≤ Real.exp ε * p a + δ := by
  have h1 := indist_approx_iff.1 h {a} (measurableSet_singleton a)
  have h2 : 0 ≤ Real.exp ε * p a := mul_nonneg (Real.exp_pos ε).le (hp a)
  rw [itemLaw_singleton, itemLaw_singleton, ← ENNReal.ofReal_mul (Real.exp_pos ε).le,
    ← ENNReal.ofReal_add h2 hδ] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg h2 hδ)).1 h1

variable [DecidableEq A]

omit [MeasurableSpace A] in
theorem expMech_nonneg {w : A → ℝ} (hw : ∀ a, 0 < w a) (a : A) : 0 ≤ expMech w univ a := by
  simp only [expMech, mem_univ, ite_true]
  exact div_nonneg (hw a).le (sum_nonneg fun b _ => (hw b).le)

theorem isProbabilityMeasure_itemLaw_expMech [Nonempty A] {w : A → ℝ} (hw : ∀ a, 0 < w a) :
    IsProbabilityMeasure (itemLaw (expMech w univ)) := by
  constructor
  have h0 : (0 : ℝ) < ∑ b, w b := sum_pos (fun b _ => hw b) univ_nonempty
  simp only [itemLaw, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => expMech_nonneg hw a]
  simp only [expMech, mem_univ, ite_true]
  rw [← sum_div, div_self h0.ne', ENNReal.ofReal_one]

omit [MeasurableSpace A] in
/-- **Normalised exponential weights.** If the log ratios `Δ a` of the weights have a range of at most `ε`, then the ratio of the
normalised weights is at most `e^ε`. -/
theorem expMech_ratio_le {w w' Δ : A → ℝ} {ε : ℝ} (hw : ∀ a, 0 < w a)
    (hΔ : ∀ a, w' a = w a * Real.exp (Δ a)) (hε : ∀ a b, Δ a - Δ b ≤ ε) (a : A) :
    expMech w' univ a ≤ Real.exp ε * expMech w univ a := by
  have hw' : ∀ a, 0 < w' a := fun a => by rw [hΔ]; exact mul_pos (hw a) (Real.exp_pos _)
  have h0 : (0 : ℝ) < ∑ b, w b := sum_pos (fun b _ => hw b) ⟨a, mem_univ a⟩
  have h0' : (0 : ℝ) < ∑ b, w' b := sum_pos (fun b _ => hw' b) ⟨a, mem_univ a⟩
  simp only [expMech, mem_univ, ite_true]
  rw [← mul_div_assoc, div_le_div_iff₀ h0' h0, mul_sum, mul_sum]
  refine sum_le_sum fun b _ => ?_
  have h1 : Real.exp (Δ a) ≤ Real.exp ε * Real.exp (Δ b) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [hε a b])
  rw [hΔ a, hΔ b]
  nlinarith [mul_le_mul_of_nonneg_left h1 (mul_pos (hw a) (hw b)).le]

end Release

/-! ### The model of Section 4.3 -/

/-- Two label vectors are neighbours if exactly one label is different. -/
def OneLabelAdj {n : ℕ} (y y' : Fin n → Bool) : Prop := ∃ i, y i ≠ y' i ∧ ∀ j, j ≠ i → y j = y' j

theorem OneLabelAdj.symm {n : ℕ} {y y' : Fin n → Bool} (h : OneLabelAdj y y') : OneLabelAdj y' y := by
  obtain ⟨i, h1, h2⟩ := h
  exact ⟨i, h1.symm, fun j hj => (h2 j hj).symm⟩

/-- The least value of the Rayleigh quotient of `T`. For a symmetric `T` on a nontrivial space this is the smallest eigenvalue
(`lamMin_isLeast`). -/
noncomputable def lamMin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (T : E →ₗ[ℝ] E) : ℝ :=
  ⨅ v : {v : E // v ≠ 0}, ⟪T v, v⟫ / ‖(v : E)‖ ^ 2

/-- The public part of the preference-learning problem. The prompts, the response pairs, the features `φ` and the reference policy
`π₀` are public. Only the labels are private. `lam` is the regulariser of the covariance matrix, `β₀` is the weight of the
confidence penalty, `η` is the weight of the KL term. -/
structure PrefModel (X A E : Type*) (n : ℕ) where
  /-- the feature map -/
  φ : X → A → E
  /-- the reference policy -/
  π₀ : X → A → ℝ
  /-- the prompt of each comparison -/
  prompt : Fin n → X
  /-- the first response of each comparison -/
  fst : Fin n → A
  /-- the second response of each comparison -/
  snd : Fin n → A
  /-- the weight of the KL term -/
  η : ℝ
  /-- the weight of the confidence penalty -/
  β₀ : ℝ
  /-- the regulariser of the covariance matrix -/
  lam : ℝ

namespace PrefModel

variable {X A E : Type*} {n : ℕ} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The feature difference `x_i` of the comparison `i`. -/
def diff (M : PrefModel X A E n) (i : Fin n) : E := M.φ (M.prompt i) (M.fst i) - M.φ (M.prompt i) (M.snd i)

/-- The Bradley-Terry (logistic) probability of the label `b` in the comparison `i`, for the linear reward `⟪θ, φ x a⟫`. The label
`true` means that the first response is preferred. -/
noncomputable def labelProb (M : PrefModel X A E n) (θ : E) (i : Fin n) (b : Bool) : ℝ :=
  if b then Real.sigmoid ⟪M.diff i, θ⟫ else 1 - Real.sigmoid ⟪M.diff i, θ⟫

/-- The negative log-likelihood of the labels `y`. -/
noncomputable def nll (M : PrefModel X A E n) (y : Fin n → Bool) (θ : E) : ℝ :=
  -∑ i, Real.log (M.labelProb θ i (y i))

/-- `θ` is a maximum likelihood estimate (no constraint). -/
def IsMLE (M : PrefModel X A E n) (y : Fin n → Bool) (θ : E) : Prop := ∀ θ', M.nll y θ ≤ M.nll y θ'

/-- `θ` maximises the likelihood over the closed ball of radius `B`. -/
def IsBallMLE (M : PrefModel X A E n) (B : ℝ) (y : Fin n → Bool) (θ : E) : Prop :=
  ‖θ‖ ≤ B ∧ ∀ θ', ‖θ'‖ ≤ B → M.nll y θ ≤ M.nll y θ'

theorem IsMLE.isBallMLE {M : PrefModel X A E n} {B : ℝ} {y : Fin n → Bool} {θ : E} (h : M.IsMLE y θ) (hB : ‖θ‖ ≤ B) :
    M.IsBallMLE B y θ := ⟨hB, fun θ' _ => h θ'⟩

/-- The operator `S = ∑ i, x_i x_iᵀ`. -/
noncomputable def info (M : PrefModel X A E n) : E →ₗ[ℝ] E :=
  ∑ i, (innerₛₗ ℝ (M.diff i)).smulRight (M.diff i)

/-- The operator `Σ = ∑ i, x_i x_iᵀ + λ I`. -/
noncomputable def cov (M : PrefModel X A E n) : E →ₗ[ℝ] E := M.info + M.lam • (1 : E →ₗ[ℝ] E)

/-- The confidence penalty `‖φ x a‖_{Σ⁻¹}`. -/
noncomputable def penalty (M : PrefModel X A E n) (x : X) (a : A) : ℝ := √⟪M.φ x a, Ring.inverse M.cov (M.φ x a)⟫

/-- The weight `π₀(a | x) exp ((⟪θ, φ x a⟫ - β₀ ‖φ x a‖_{Σ⁻¹}) / η)`. -/
noncomputable def weight (M : PrefModel X A E n) (θ : E) (x : X) (a : A) : ℝ :=
  M.π₀ x a * Real.exp ((⟪θ, M.φ x a⟫ - M.β₀ * M.penalty x a) / M.η)

/-- The policy: the normalised weights (equation (11) of v1, equation (13) of v2). -/
noncomputable def policy [Fintype A] [DecidableEq A] (M : PrefModel X A E n) (θ : E) (x : X) : A → ℝ :=
  expMech (M.weight θ x) univ

/-- The released object: one action, sampled from the policy at the fixed prompt `x`. -/
noncomputable def release [Fintype A] [DecidableEq A] [MeasurableSpace A] (M : PrefModel X A E n) (θ : E) (x : X) :
    Measure A := itemLaw (M.policy θ x)

/-- The pure label-DP parameter that Theorem 3 prints: `(2 + 2 e^(2B)) / (η (λ_min(Σ) - λ))`. -/
noncomputable def printedEps (M : PrefModel X A E n) (B : ℝ) : ℝ :=
  (2 + 2 * Real.exp (2 * B)) / (M.η * (lamMin M.cov - M.lam))

/-- The repaired parameter: `4 (2 + e^(2B) + e^(-2B)) / (η (λ_min(Σ) - λ))`. -/
noncomputable def repairedEps (M : PrefModel X A E n) (B : ℝ) : ℝ :=
  4 * (2 + Real.exp (2 * B) + Real.exp (-(2 * B))) / (M.η * (lamMin M.cov - M.lam))

/-- The hypotheses of Theorem 3: features of norm at most one, a true parameter of norm at most `B`, a positive reference policy,
positive `η`, `β₀`, `λ`, and `λ_min(Σ) > λ`. -/
structure Admissible [Fintype A] (M : PrefModel X A E n) (θstar : E) (B : ℝ) : Prop where
  norm_φ : ∀ x a, ‖M.φ x a‖ ≤ 1
  norm_θstar : ‖θstar‖ ≤ B
  π₀_pos : ∀ x a, 0 < M.π₀ x a
  π₀_sum : ∀ x, ∑ a, M.π₀ x a = 1
  η_pos : 0 < M.η
  β₀_pos : 0 < M.β₀
  lam_pos : 0 < M.lam
  coverage : M.lam < lamMin M.cov

end PrefModel

/-! ### The smallest eigenvalue -/

section LamMin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem bddBelow_rayleigh [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E) :
    BddBelow (Set.range fun v : {v : E // v ≠ 0} => ⟪T v, v⟫ / ‖(v : E)‖ ^ 2) := by
  refine ⟨-‖LinearMap.toContinuousLinearMap T‖, ?_⟩
  rintro _ ⟨⟨v, hv⟩, rfl⟩
  have h0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h1 := abs_real_inner_le_norm (T v) v
  have h2 : ‖T v‖ ≤ ‖LinearMap.toContinuousLinearMap T‖ * ‖v‖ := (LinearMap.toContinuousLinearMap T).le_opNorm v
  simp only
  rw [le_div_iff₀ (by positivity)]
  nlinarith [neg_abs_le ⟪T v, v⟫, mul_le_mul_of_nonneg_right h2 h0.le]

theorem lamMin_mul_le [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E) (v : E) : lamMin T * ‖v‖ ^ 2 ≤ ⟪T v, v⟫ := by
  by_cases hv : v = 0
  · simp [hv]
  · have h0 : 0 < ‖v‖ := norm_pos_iff.2 hv
    rw [← le_div_iff₀ (by positivity)]
    exact ciInf_le (bddBelow_rayleigh T) ⟨v, hv⟩

/-- For a symmetric operator, `lamMin` is the smallest eigenvalue. -/
theorem lamMin_isLeast [FiniteDimensional ℝ E] [Nontrivial E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) :
    IsLeast {μ : ℝ | Module.End.HasEigenvalue T μ} (lamMin T) := by
  constructor
  · exact hT.hasEigenvalue_iInf_of_finiteDimensional
  · intro μ hμ
    obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
    have h0 : 0 < ‖v‖ := norm_pos_iff.2 hv.2
    have h1 := lamMin_mul_le T v
    rw [hv.apply_eq_smul, real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
    exact le_of_mul_le_mul_right h1 (by positivity)

theorem lamMin_add_smul [FiniteDimensional ℝ E] [Nontrivial E] (T : E →ₗ[ℝ] E) (l : ℝ) :
    lamMin (T + l • (1 : E →ₗ[ℝ] E)) = lamMin T + l := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have : Nonempty {v : E // v ≠ 0} := ⟨⟨u, hu⟩⟩
  unfold lamMin
  rw [ciInf_add (bddBelow_rayleigh T)]
  refine iInf_congr fun v => ?_
  have h0 : ‖(v : E)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 v.2)
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  rw [add_div, mul_div_cancel_right₀ _ h0]

theorem lamMin_smul_one [Nontrivial E] (s : ℝ) : lamMin (s • (1 : E →ₗ[ℝ] E)) = s := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have : Nonempty {v : E // v ≠ 0} := ⟨⟨u, hu⟩⟩
  unfold lamMin
  refine (iInf_congr fun v => ?_).trans (ciInf_const (ι := {v : E // v ≠ 0}) (a := s))
  have h0 : ‖(v : E)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 v.2)
  simp only [LinearMap.smul_apply, Module.End.one_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
  exact mul_div_cancel_right₀ _ h0

end LamMin

namespace PrefModel

variable {X A E : Type*} {n : ℕ} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem info_inner (M : PrefModel X A E n) (u v : E) : ⟪M.info u, v⟫ = ∑ i, ⟪M.diff i, u⟫ * ⟪M.diff i, v⟫ := by
  simp [info, LinearMap.sum_apply, sum_inner, real_inner_smul_left]

theorem info_isSymmetric (M : PrefModel X A E n) : M.info.IsSymmetric := by
  intro u v
  rw [info_inner, real_inner_comm, info_inner]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem cov_isSymmetric (M : PrefModel X A E n) : M.cov.IsSymmetric := by
  intro u v
  have h := M.info_isSymmetric u v
  simp only [cov, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [h]

/-- `λ_min(Σ) - λ` is the smallest eigenvalue of `S = ∑ i, x_i x_iᵀ`. -/
theorem lamMin_cov_sub [FiniteDimensional ℝ E] [Nontrivial E] (M : PrefModel X A E n) :
    lamMin M.cov - M.lam = lamMin M.info := by
  rw [cov, lamMin_add_smul]; ring

/-- For `λ > 0` the operator `Σ` is invertible. So `Ring.inverse` in `penalty` is the true inverse. -/
theorem isUnit_cov [FiniteDimensional ℝ E] (M : PrefModel X A E n) (h : 0 < M.lam) : IsUnit M.cov := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have h1 : ⟪M.cov v, v⟫ = ∑ i, ⟪M.diff i, v⟫ * ⟪M.diff i, v⟫ + M.lam * ‖v‖ ^ 2 := by
    simp only [cov, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, inner_add_left, info_inner,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [hv, inner_zero_left] at h1
  have h2 : 0 ≤ ∑ i, ⟪M.diff i, v⟫ * ⟪M.diff i, v⟫ := sum_nonneg fun i _ => mul_self_nonneg _
  have h3 : ‖v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖v‖, mul_nonneg h.le (sq_nonneg ‖v‖)]
  exact norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 h3)

/-- Each label vector has a positive probability for each parameter. -/
theorem labelProb_pos (M : PrefModel X A E n) (θ : E) (i : Fin n) (b : Bool) : 0 < M.labelProb θ i b := by
  cases b
  · simpa [labelProb] using Real.sigmoid_lt_one _
  · simpa [labelProb] using Real.sigmoid_pos _

theorem weight_pos {M : PrefModel X A E n} {x : X} (hπ : ∀ a, 0 < M.π₀ x a) (θ : E) (a : A) : 0 < M.weight θ x a :=
  mul_pos (hπ a) (Real.exp_pos _)

/-! ### The sensitivity of the estimate -/

/-- The label as a real number. -/
def lab (b : Bool) : ℝ := if b then 1 else 0

private theorem hasDerivAt_term (b : Bool) (t : ℝ) :
    HasDerivAt (fun t => -Real.log (if b then Real.sigmoid t else 1 - Real.sigmoid t)) (Real.sigmoid t - lab b) t := by
  have h1 := Real.sigmoid_pos t
  have h2 : 0 < 1 - Real.sigmoid t := sub_pos.2 (Real.sigmoid_lt_one t)
  cases b
  · have h := (((Real.hasDerivAt_sigmoid t).const_sub 1).log h2.ne').neg
    simp only [Bool.false_eq_true, ite_false, lab]
    convert h using 1
    field_simp
    ring
  · have h := ((Real.hasDerivAt_sigmoid t).log h1.ne').neg
    simp only [ite_true, lab]
    convert h using 1
    field_simp
    ring

/-- First-order condition: at a minimiser over the ball, the derivative in the direction of each point of the ball is not
negative. -/
theorem first_order (M : PrefModel X A E n) {B : ℝ} {y : Fin n → Bool} {θ θ' : E} (h : M.IsBallMLE B y θ) (h' : ‖θ'‖ ≤ B) :
    0 ≤ ∑ i, (Real.sigmoid ⟪M.diff i, θ⟫ - lab (y i)) * ⟪M.diff i, θ' - θ⟫ := by
  set g : ℝ → ℝ := fun τ => M.nll y (θ + τ • (θ' - θ)) with hg
  have hd : HasDerivAt g (∑ i, (Real.sigmoid ⟪M.diff i, θ⟫ - lab (y i)) * ⟪M.diff i, θ' - θ⟫) 0 := by
    have h1 : g = fun τ => ∑ i, -Real.log (if y i then Real.sigmoid (⟪M.diff i, θ⟫ + τ * ⟪M.diff i, θ' - θ⟫)
        else 1 - Real.sigmoid (⟪M.diff i, θ⟫ + τ * ⟪M.diff i, θ' - θ⟫)) := by
      funext τ
      simp only [hg, nll, labelProb, inner_add_right, real_inner_smul_right, sum_neg_distrib]
    rw [h1]
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h2 : HasDerivAt (fun τ : ℝ => ⟪M.diff i, θ⟫ + τ * ⟪M.diff i, θ' - θ⟫) ⟪M.diff i, θ' - θ⟫ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ⟪M.diff i, θ' - θ⟫).const_add ⟪M.diff i, θ⟫
    have h3 := hasDerivAt_term (y i) (⟪M.diff i, θ⟫ + 0 * ⟪M.diff i, θ' - θ⟫)
    have h4 := HasDerivAt.comp (0 : ℝ) h3 h2
    simpa [Function.comp_def] using h4
  have ht := hd.tendsto_slope_zero_right
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with τ hτ
  have hball : ‖θ + τ • (θ' - θ)‖ ≤ B := by
    have h5 : θ + τ • (θ' - θ) = (1 - τ) • θ + τ • θ' := by module
    rw [h5]
    calc ‖(1 - τ) • θ + τ • θ'‖ ≤ ‖(1 - τ) • θ‖ + ‖τ • θ'‖ := norm_add_le _ _
      _ = (1 - τ) * ‖θ‖ + τ * ‖θ'‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hτ.2]), Real.norm_of_nonneg hτ.1.le]
      _ ≤ B := by nlinarith [h.1, hτ.1, hτ.2]
  have h6 : g 0 ≤ g (0 + τ) := by simpa [hg] using h.2 _ hball
  exact smul_nonneg (inv_nonneg.2 hτ.1.le) (sub_nonneg.2 h6)

/-- The derivative of the logistic function on `[-r, r]` is at least `1 / (2 + e^r + e^(-r))`. -/
theorem sigmoid_curvature {r t : ℝ} (ht : |t| ≤ r) :
    1 / (2 + Real.exp r + Real.exp (-r)) ≤ Real.sigmoid t * (1 - Real.sigmoid t) := by
  have h1 : Real.sigmoid t * (1 - Real.sigmoid t) = 1 / (2 + Real.exp t + Real.exp (-t)) := by
    rw [← Real.sigmoid_neg, Real.sigmoid_def, Real.sigmoid_def, neg_neg, ← mul_inv, one_div]
    congr 1
    have : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    linear_combination this
  have h2 : Real.cosh t ≤ Real.cosh r := Real.cosh_le_cosh.2 (ht.trans (le_abs_self r))
  rw [Real.cosh_eq, Real.cosh_eq] at h2
  rw [h1]
  apply one_div_le_one_div_of_le (by positivity)
  linarith

theorem sigmoid_strong_mono {r s t : ℝ} (hs : |s| ≤ r) (ht : |t| ≤ r) :
    1 / (2 + Real.exp r + Real.exp (-r)) * (t - s) ^ 2 ≤ (Real.sigmoid t - Real.sigmoid s) * (t - s) := by
  have key : ∀ {s t : ℝ}, |s| ≤ r → |t| ≤ r → s ≤ t →
      1 / (2 + Real.exp r + Real.exp (-r)) * (t - s) ≤ Real.sigmoid t - Real.sigmoid s := by
    intro s t hs ht hst
    refine (convex_Icc (-r) r).mul_sub_le_image_sub_of_le_deriv continuous_sigmoid.continuousOn
      differentiable_sigmoid.differentiableOn ?_ s (abs_le.1 hs) t (abs_le.1 ht) hst
    intro u hu
    rw [interior_Icc] at hu
    rw [Real.deriv_sigmoid]
    exact sigmoid_curvature (abs_le.2 ⟨hu.1.le, hu.2.le⟩)
  rcases le_total s t with h | h
  · nlinarith [mul_le_mul_of_nonneg_right (key hs ht h) (sub_nonneg.2 h)]
  · nlinarith [mul_le_mul_of_nonneg_right (key ht hs h) (sub_nonneg.2 h)]

/-- **The curvature bound.** For two label vectors and two minimisers over the same ball, the squared distance of the minimisers
is controlled by the change of the labels. -/
theorem curvature_le [FiniteDimensional ℝ E] (M : PrefModel X A E n) {B R : ℝ} {y y' : Fin n → Bool} {θ θ' : E}
    (hR : ∀ i, ‖M.diff i‖ ≤ R) (h : M.IsBallMLE B y θ) (h' : M.IsBallMLE B y' θ') :
    1 / (2 + Real.exp (R * B) + Real.exp (-(R * B))) * (lamMin M.info * ‖θ' - θ‖ ^ 2) ≤
      ∑ i, (lab (y' i) - lab (y i)) * ⟪M.diff i, θ' - θ⟫ := by
  have h1 := M.first_order h h'.1
  have h2 := M.first_order h' h.1
  have hin : ∀ {u : E}, ‖u‖ ≤ B → ∀ i, |⟪M.diff i, u⟫| ≤ R * B := fun hu i =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hR i) hu (norm_nonneg _) ((norm_nonneg _).trans (hR i)))
  have h3 : lamMin M.info * ‖θ' - θ‖ ^ 2 ≤ ∑ i, ⟪M.diff i, θ' - θ⟫ ^ 2 := by
    have := lamMin_mul_le M.info (θ' - θ)
    rw [info_inner] at this
    simpa only [sq] using this
  have h4 : 1 / (2 + Real.exp (R * B) + Real.exp (-(R * B))) * ∑ i, ⟪M.diff i, θ' - θ⟫ ^ 2 ≤
      ∑ i, (Real.sigmoid ⟪M.diff i, θ'⟫ - Real.sigmoid ⟪M.diff i, θ⟫) * ⟪M.diff i, θ' - θ⟫ := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [inner_sub_right]
    exact sigmoid_strong_mono (hin h.1 i) (hin h'.1 i)
  have h5 : ∑ i, (Real.sigmoid ⟪M.diff i, θ'⟫ - lab (y' i)) * ⟪M.diff i, θ - θ'⟫ =
      -∑ i, (Real.sigmoid ⟪M.diff i, θ'⟫ - lab (y' i)) * ⟪M.diff i, θ' - θ⟫ := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← neg_sub θ' θ, inner_neg_right]; ring
  have h6 : ∑ i, (Real.sigmoid ⟪M.diff i, θ'⟫ - Real.sigmoid ⟪M.diff i, θ⟫) * ⟪M.diff i, θ' - θ⟫ =
      ∑ i, (Real.sigmoid ⟪M.diff i, θ'⟫ - lab (y' i)) * ⟪M.diff i, θ' - θ⟫
      - ∑ i, (Real.sigmoid ⟪M.diff i, θ⟫ - lab (y i)) * ⟪M.diff i, θ' - θ⟫
      + ∑ i, (lab (y' i) - lab (y i)) * ⟪M.diff i, θ' - θ⟫ := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h7 := mul_le_mul_of_nonneg_left h3
    (show 0 ≤ 1 / (2 + Real.exp (R * B) + Real.exp (-(R * B))) by positivity)
  rw [h5] at h2
  linarith

/-- With coverage, the minimiser over the ball is unique. -/
theorem IsBallMLE.unique [FiniteDimensional ℝ E] {M : PrefModel X A E n} {B : ℝ} {y : Fin n → Bool} {θ θ' : E}
    (hs : 0 < lamMin M.info) (h : M.IsBallMLE B y θ) (h' : M.IsBallMLE B y θ') : θ' = θ := by
  have h1 := M.curvature_le (R := ∑ i, ‖M.diff i‖)
    (fun i => single_le_sum (f := fun i => ‖M.diff i‖) (fun j _ => norm_nonneg _) (mem_univ i)) h h'
  simp only [sub_self, zero_mul, sum_const_zero] at h1
  by_contra hne
  have h0 : 0 < ‖θ' - θ‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have : 0 < 1 / (2 + Real.exp ((∑ i, ‖M.diff i‖) * B) + Real.exp (-((∑ i, ‖M.diff i‖) * B))) *
    (lamMin M.info * ‖θ' - θ‖ ^ 2) := by positivity
  linarith

/-- **Sensitivity.** One label change moves the estimate by at most `R (2 + e^(RB) + e^(-RB)) / λ_min(S)`. -/
theorem norm_sub_le [FiniteDimensional ℝ E] (M : PrefModel X A E n) {B R : ℝ} {y y' : Fin n → Bool} {θ θ' : E}
    (hs : 0 < lamMin M.info) (hR : ∀ i, ‖M.diff i‖ ≤ R) (hy : OneLabelAdj y y')
    (h : M.IsBallMLE B y θ) (h' : M.IsBallMLE B y' θ') :
    ‖θ' - θ‖ ≤ R * (2 + Real.exp (R * B) + Real.exp (-(R * B))) / lamMin M.info := by
  obtain ⟨i, _, hi⟩ := hy
  have h1 := M.curvature_le hR h h'
  have h2 : ∑ j, (lab (y' j) - lab (y j)) * ⟪M.diff j, θ' - θ⟫ = (lab (y' i) - lab (y i)) * ⟪M.diff i, θ' - θ⟫ := by
    refine sum_eq_single i (fun j _ hj => ?_) (fun h => absurd (mem_univ i) h)
    rw [hi j hj]; ring
  have h3 : |lab (y' i) - lab (y i)| ≤ 1 := by
    cases y i <;> cases y' i <;> simp [lab]
  have h4 : (lab (y' i) - lab (y i)) * ⟪M.diff i, θ' - θ⟫ ≤ R * ‖θ' - θ‖ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    calc _ ≤ 1 * (‖M.diff i‖ * ‖θ' - θ‖) := mul_le_mul h3 (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one
      _ ≤ R * ‖θ' - θ‖ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right (hR i) (norm_nonneg _)
  rw [h2] at h1
  have hG : 0 < 2 + Real.exp (R * B) + Real.exp (-(R * B)) := by positivity
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR i)
  rcases (norm_nonneg (θ' - θ)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  have h5 := h1.trans h4
  rw [one_div, inv_mul_le_iff₀ hG] at h5
  rw [le_div_iff₀ hs]
  refine le_of_mul_le_mul_right ?_ h0
  linarith

/-! ### The repaired theorem -/

/-- **The guarantee with explicit constants.** Let the compared feature differences have norm at most `R`, and let two features at
the evaluation prompt `x` have distance at most `ρ`. If both estimates minimise over the ball of radius `B`, the release satisfies
pure label-DP with `ε = R ρ (2 + e^(RB) + e^(-RB)) / (η (λ_min(Σ) - λ))`. -/
theorem label_dp_general [Fintype A] [DecidableEq A] [MeasurableSpace A] [FiniteDimensional ℝ E] [Nontrivial E]
    (M : PrefModel X A E n) {B R ρ : ℝ} {x : X} {y y' : Fin n → Bool} {θ θ' : E}
    (hη : 0 < M.η) (hπ : ∀ a, 0 < M.π₀ x a) (hs : M.lam < lamMin M.cov)
    (hR : ∀ i, ‖M.diff i‖ ≤ R) (hρ : ∀ a b, ‖M.φ x a - M.φ x b‖ ≤ ρ) (hy : OneLabelAdj y y')
    (h : M.IsBallMLE B y θ) (h' : M.IsBallMLE B y' θ') :
    Indist (Curve.pureDP (R * ρ * (2 + Real.exp (R * B) + Real.exp (-(R * B))) / (M.η * (lamMin M.cov - M.lam))))
      (M.release θ x) (M.release θ' x) := by
  have hs' : 0 < lamMin M.info := by rw [← lamMin_cov_sub]; linarith
  have h1 := M.norm_sub_le hs' hR hy h h'
  refine indist_itemLaw fun a => expMech_ratio_le (Δ := fun a => ⟪θ' - θ, M.φ x a⟫ / M.η) (weight_pos hπ θ) ?_ ?_ a
  · intro a
    rw [weight, weight, mul_assoc, ← Real.exp_add, inner_sub_left]
    congr 2
    ring
  · intro a b
    rw [← sub_div, ← inner_sub_right, lamMin_cov_sub, div_le_iff₀ hη]
    calc ⟪θ' - θ, M.φ x a - M.φ x b⟫ ≤ ‖θ' - θ‖ * ‖M.φ x a - M.φ x b‖ := real_inner_le_norm _ _
      _ ≤ R * (2 + Real.exp (R * B) + Real.exp (-(R * B))) / lamMin M.info * ρ :=
        mul_le_mul h1 (hρ a b) (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = _ := by field_simp

/-- **The repaired theorem.** Features of norm at most one; the mechanism `est` returns a minimiser over the ball of radius `B`
for each label vector. Then the release of one action is pure label-DP with the repaired parameter. -/
theorem repaired_label_dp [Fintype A] [DecidableEq A] [MeasurableSpace A] [FiniteDimensional ℝ E] [Nontrivial E]
    (M : PrefModel X A E n) {B : ℝ} (x : X) (hφ : ∀ x a, ‖M.φ x a‖ ≤ 1)
    (hη : 0 < M.η) (hπ : ∀ a, 0 < M.π₀ x a) (hs : M.lam < lamMin M.cov)
    (est : (Fin n → Bool) → E) (hest : ∀ y, M.IsBallMLE B y (est y)) :
    DP OneLabelAdj (Curve.pureDP (M.repairedEps B)) (fun y => M.release (est y) x) := by
  intro y y' hy
  have h2 : ∀ x a b, ‖M.φ x a - M.φ x b‖ ≤ 2 := fun x a b =>
    (_root_.norm_sub_le _ _).trans (by linarith [hφ x a, hφ x b])
  have h := M.label_dp_general hη hπ hs (fun i => h2 _ _ _) (h2 x) hy (hest y) (hest y')
  rw [show (2 : ℝ) * 2 = 4 by norm_num] at h
  exact h

/-- **The repaired theorem for one pair**, with estimates without a constraint: both maximum likelihood estimates exist and have
norm at most `B`. -/
theorem repaired_label_dp_mle [Fintype A] [DecidableEq A] [MeasurableSpace A] [FiniteDimensional ℝ E] [Nontrivial E]
    (M : PrefModel X A E n) {B : ℝ} (x : X) (hφ : ∀ x a, ‖M.φ x a‖ ≤ 1)
    (hη : 0 < M.η) (hπ : ∀ a, 0 < M.π₀ x a) (hs : M.lam < lamMin M.cov) {y y' : Fin n → Bool} (hy : OneLabelAdj y y')
    {θ θ' : E} (h : M.IsMLE y θ) (h' : M.IsMLE y' θ') (hB : ‖θ‖ ≤ B) (hB' : ‖θ'‖ ≤ B) :
    SymIndist (Curve.pureDP (M.repairedEps B)) (M.release θ x) (M.release θ' x) := by
  have h2 : ∀ x a b, ‖M.φ x a - M.φ x b‖ ≤ 2 := fun x a b =>
    (_root_.norm_sub_le _ _).trans (by linarith [hφ x a, hφ x b])
  have h3 := M.label_dp_general hη hπ hs (fun i => h2 _ _ _) (h2 x) hy (h.isBallMLE hB) (h'.isBallMLE hB')
  have h4 := M.label_dp_general hη hπ hs (fun i => h2 _ _ _) (h2 x) hy.symm (h'.isBallMLE hB') (h.isBallMLE hB)
  rw [show (2 : ℝ) * 2 = 4 by norm_num] at h3 h4
  exact ⟨h3, h4⟩

/-- **The printed constant under stronger hypotheses.** If the feature distance is at most one at EVERY prompt (each
training prompt and the evaluation prompt), and the estimator maximises the likelihood over the closed ball of radius `B`, then the
printed parameter is sufficient. The coverage, `η` and the reference probabilities at `x` are positive. -/
theorem printed_bound_of_diam_le_one [Fintype A] [DecidableEq A] [MeasurableSpace A] [FiniteDimensional ℝ E] [Nontrivial E]
    (M : PrefModel X A E n) {B : ℝ} (x : X) (hφ : ∀ x a b, ‖M.φ x a - M.φ x b‖ ≤ 1)
    (hη : 0 < M.η) (hπ : ∀ a, 0 < M.π₀ x a) (hs : M.lam < lamMin M.cov)
    (est : (Fin n → Bool) → E) (hest : ∀ y, M.IsBallMLE B y (est y)) :
    DP OneLabelAdj (Curve.pureDP (M.printedEps B)) (fun y => M.release (est y) x) := by
  intro y y' hy
  have hB : 0 ≤ B := (norm_nonneg _).trans (hest y).1
  have h := M.label_dp_general hη hπ hs (fun i => hφ _ _ _) (hφ x) hy (hest y) (hest y')
  rw [close_measure_iff, indist_pureDP_iff]
  intro S hS
  refine (indist_pureDP_iff.1 h S hS).trans ?_
  gcongr
  rw [printedEps]
  have hd : 0 < M.η * (lamMin M.cov - M.lam) := mul_pos hη (by linarith)
  apply div_le_div_of_nonneg_right _ hd.le
  have h1 : Real.exp (-(1 * B)) ≤ Real.exp (2 * B) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (1 * B) ≤ Real.exp (2 * B) := Real.exp_le_exp.2 (by linarith)
  linarith

/-- The minimiser over the ball exists for each label vector. So the mechanism of `repaired_label_dp` exists. -/
theorem exists_isBallMLE [FiniteDimensional ℝ E] (M : PrefModel X A E n) {B : ℝ} (hB : 0 ≤ B) (y : Fin n → Bool) :
    ∃ θ, M.IsBallMLE B y θ := by
  have hc : Continuous (M.nll y) := by
    unfold nll
    refine (continuous_finsetSum _ fun i _ => ?_).neg
    refine Continuous.log ?_ fun θ => (M.labelProb_pos θ i (y i)).ne'
    have h1 : Continuous fun θ : E => Real.sigmoid ⟪M.diff i, θ⟫ :=
      continuous_sigmoid.comp (continuous_const.inner continuous_id)
    cases y i
    · simp only [labelProb, Bool.false_eq_true, ite_false]
      exact continuous_const.sub h1
    · simpa [labelProb] using h1
  obtain ⟨θ, h1, h2⟩ := (isCompact_closedBall (0 : E) B).exists_isMinOn ⟨0, by simpa using hB⟩ hc.continuousOn
  exact ⟨θ, by simpa using h1, fun θ' h' => h2 (by simpa using h')⟩

end PrefModel

/-! ### A one-dimensional family with two actions -/

/-- The parameter space is `ℝ`. The features of the two actions are `±c` at the training prompt `false` and `±e` at the evaluation
prompt `true`. All `n` comparisons compare the action `true` (feature `c`) with the action `false` (feature `-c`) at the training
prompt. The reference policy gives the probability `p` to the action `true`. -/
noncomputable def symModel (n : ℕ) (c e p η β₀ lam : ℝ) : PrefModel Bool Bool ℝ n where
  φ x a := (if x then e else c) * (if a then 1 else -1)
  π₀ _ a := if a then p else 1 - p
  prompt _ := false
  fst _ := true
  snd _ := false
  η := η
  β₀ := β₀
  lam := lam

/-- The label vector in which the first `k` labels are `true` and the other labels are `false`. -/
def firstLabels (n k : ℕ) : Fin n → Bool := fun i => decide (i.val < k)

theorem oneLabelAdj_firstLabels {n k : ℕ} (hk : k < n) : OneLabelAdj (firstLabels n k) (firstLabels n (k + 1)) := by
  refine ⟨⟨k, hk⟩, by simp [firstLabels], fun j hj => ?_⟩
  have h1 : j.val ≠ k := fun h => hj (Fin.ext h)
  simp only [firstLabels, decide_eq_decide]
  omega

theorem sum_firstLabels {n k : ℕ} (hk : k ≤ n) (u v : ℝ) :
    ∑ i, (if firstLabels n k i then u else v) = k * u + (n - k) * v := by
  have h1 : ∑ i : Fin n, (if firstLabels n k i then u else v) = ∑ i ∈ range n, if i < k then u else v := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if i < k then u else v)]
    simp [firstLabels]
  rw [h1, sum_ite, sum_const, sum_const]
  have h2 : (range n).filter (fun i => i < k) = range k := by ext i; simp; omega
  have h3 : #((range n).filter (fun i => ¬ i < k)) = n - k := by
    have := card_filter_add_card_filter_not (s := range n) (fun i => i < k)
    rw [h2, card_range, card_range] at this
    omega
  rw [h2, h3, card_range, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hk]

section Family

variable {n : ℕ} {c e p η β₀ lam : ℝ}

theorem symModel_diff (i : Fin n) : (symModel n c e p η β₀ lam).diff i = 2 * c := by
  simp [PrefModel.diff, symModel]; ring

theorem symModel_info : (symModel n c e p η β₀ lam).info = (n * (2 * c) ^ 2) • (1 : ℝ →ₗ[ℝ] ℝ) := by
  ext
  have h := (symModel n c e p η β₀ lam).info_inner 1 1
  simp only [symModel_diff, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, RCLike.inner_apply, conj_trivial,
    one_mul] at h
  simp only [h, LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul]
  ring

/-- In the family, `λ_min(Σ) - λ = n (2 c)²`. -/
theorem symModel_lamMin : lamMin (symModel n c e p η β₀ lam).cov - lam = n * (2 * c) ^ 2 := by
  have h := (symModel n c e p η β₀ lam).lamMin_cov_sub
  rw [symModel_info, lamMin_smul_one] at h
  exact h

/-- The negative log-likelihood for `k` positive labels of `n`. -/
theorem symModel_nll {k : ℕ} (hk : k ≤ n) (θ : ℝ) : (symModel n c e p η β₀ lam).nll (firstLabels n k) θ =
    -(k * Real.log (Real.sigmoid (2 * c * θ)) + (n - k) * Real.log (1 - Real.sigmoid (2 * c * θ))) := by
  rw [PrefModel.nll, ← sum_firstLabels hk]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have h : ⟪2 * c, θ⟫ = 2 * c * θ := by simp [mul_comm]
  rw [PrefModel.labelProb, symModel_diff, h]
  split_ifs <;> rfl

theorem sigmoid_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Real.sigmoid (Real.log (a / b)) = a / (a + b) := by
  rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (div_pos ha hb)]
  field_simp

/-- **The estimate in the family.** For `k` positive labels of `n`, `0 < k < n`, the maximum likelihood estimate is
`log (k / (n - k)) / (2 c)`. -/
theorem symModel_isMLE {k : ℕ} (hc : 0 < c) (hk0 : 0 < k) (hk : k < n) :
    (symModel n c e p η β₀ lam).IsMLE (firstLabels n k) (Real.log (k / (n - k)) / (2 * c)) := by
  intro θ'
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hk' : (0 : ℝ) < n - k := sub_pos.2 (by exact_mod_cast hk)
  have hn : (0 : ℝ) < n := by linarith
  rw [symModel_nll hk.le, symModel_nll hk.le, mul_div_cancel₀ _ (by positivity : 2 * c ≠ 0),
    sigmoid_log_div hk0' hk', neg_le_neg_iff]
  set q := Real.sigmoid (2 * c * θ')
  have hq0 : 0 < q := Real.sigmoid_pos _
  have hq1 : 0 < 1 - q := sub_pos.2 (Real.sigmoid_lt_one _)
  have e1 : (k : ℝ) / (k + (n - k)) = k / n := by congr 1; ring
  have e2 : 1 - (k : ℝ) / n = (n - k) / n := by field_simp
  rw [e1, e2]
  have h1 := Real.log_le_sub_one_of_pos (show 0 < q / (k / n) by positivity)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < (1 - q) / ((n - k) / n) by positivity)
  rw [Real.log_div hq0.ne' (by positivity)] at h1
  rw [Real.log_div hq1.ne' (by positivity)] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 hk0'.le
  have h4 := mul_le_mul_of_nonneg_left h2 hk'.le
  have h5 : k * (q / (k / n) - 1) + (n - k) * ((1 - q) / ((n - k) / n) - 1) = 0 := by
    field_simp
    ring
  linarith

/-- The two actions have the same confidence penalty. -/
theorem symModel_penalty (x : Bool) : (symModel n c e p η β₀ lam).penalty x true =
    (symModel n c e p η β₀ lam).penalty x false := by
  have h : (symModel n c e p η β₀ lam).φ x false = -(symModel n c e p η β₀ lam).φ x true := by simp [symModel]
  rw [PrefModel.penalty, PrefModel.penalty, h, map_neg, inner_neg_neg]

/-- The probability of the action `false` at the evaluation prompt. -/
theorem symModel_policy (hp0 : 0 < p) (hp1 : p < 1) (θ : ℝ) :
    (symModel n c e p η β₀ lam).policy θ true false = (1 - p) / (p * Real.exp (2 * e * θ / η) + (1 - p)) := by
  have hq : 0 < 1 - p := sub_pos.2 hp1
  set M := symModel n c e p η β₀ lam with hM
  set K := Real.exp ((-(e * θ) - β₀ * M.penalty true false) / η) with hK
  have hK0 : 0 < K := Real.exp_pos _
  have h1 : M.weight θ true false = (1 - p) * K := by
    simp [PrefModel.weight, hK, hM, symModel, mul_comm]
  have h2 : M.weight θ true true = p * Real.exp (2 * e * θ / η) * K := by
    rw [mul_assoc, hK, ← Real.exp_add, PrefModel.weight, hM, symModel_penalty]
    have h3 : ⟪θ, (symModel n c e p η β₀ lam).φ true true⟫ = e * θ := by simp [symModel]
    rw [h3]
    simp only [symModel, ite_true]
    congr 2
    ring
  have h4 : 0 < p * Real.exp (2 * e * θ / η) + (1 - p) := by positivity
  simp only [PrefModel.policy, expMech, mem_univ, ite_true, Fintype.sum_bool]
  rw [h1, h2, ← add_mul, mul_div_mul_right _ _ hK0.ne']

theorem symModel_admissible {θstar B : ℝ} (hn : 0 < n) (hc : 0 < c) (hc1 : c ≤ 1) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hp0 : 0 < p) (hp1 : p < 1) (hη : 0 < η) (hβ : 0 < β₀) (hl : 0 < lam) (hB : |θstar| ≤ B) :
    (symModel n c e p η β₀ lam).Admissible θstar B where
  norm_φ x a := by
    cases x <;> cases a <;> simp [symModel, abs_of_pos hc, abs_of_nonneg he, hc1, he1]
  norm_θstar := hB
  π₀_pos x a := by cases a <;> simp [symModel, hp0, hp1]
  π₀_sum x := by simp [symModel]
  η_pos := hη
  β₀_pos := hβ
  lam_pos := hl
  coverage := by
    have h := symModel_lamMin (n := n) (c := c) (e := e) (p := p) (η := η) (β₀ := β₀) (lam := lam)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 : 0 < (n : ℝ) * (2 * c) ^ 2 := by positivity
    change lam < _
    linarith

theorem symModel_printedEps (B : ℝ) : (symModel n c e p η β₀ lam).printedEps B =
    (2 + 2 * Real.exp (2 * B)) / (η * (n * (2 * c) ^ 2)) := by
  rw [← symModel_lamMin (n := n) (c := c) (e := e) (p := p) (η := η) (β₀ := β₀) (lam := lam)]; rfl

theorem symModel_repairedEps (B : ℝ) : (symModel n c e p η β₀ lam).repairedEps B =
    4 * (2 + Real.exp (2 * B) + Real.exp (-(2 * B))) / (η * (n * (2 * c) ^ 2)) := by
  rw [← symModel_lamMin (n := n) (c := c) (e := e) (p := p) (η := η) (β₀ := β₀) (lam := lam)]; rfl

/-- A pure guarantee for a pair of releases bounds the ratio of the probabilities of the action `false`. -/
theorem symModel_le_of_indist (hp0 : 0 < p) (hp1 : p < 1) {ε θ θ' : ℝ}
    (h : Indist (Curve.pureDP ε) ((symModel n c e p η β₀ lam).release θ' true)
      ((symModel n c e p η β₀ lam).release θ true)) :
    (symModel n c e p η β₀ lam).policy θ true false ≤
      Real.exp ε * (symModel n c e p η β₀ lam).policy θ' true false := by
  have hw : ∀ a, 0 < (symModel n c e p η β₀ lam).weight θ' true a :=
    PrefModel.weight_pos (fun a => by cases a <;> simp [symModel, hp0, hp1]) θ'
  have h1 := le_of_indist_itemLaw (δ := 0) le_rfl (expMech_nonneg hw)
    (by simpa [Curve.pureDP, PrefModel.release, PrefModel.policy] using h) false
  simpa [PrefModel.policy] using h1

end Family

/-! ### The example with four comparisons -/

/-- The example: four comparisons, features `±1`, uniform reference policy, `η = 1`. -/
noncomputable def fourModel (β₀ lam : ℝ) : PrefModel Bool Bool ℝ 4 := symModel 4 1 1 (1 / 2) 1 β₀ lam

theorem fourModel_mle_two (β₀ lam : ℝ) : (fourModel β₀ lam).IsMLE (firstLabels 4 2) 0 := by
  have h := symModel_isMLE (n := 4) (k := 2) (c := 1) (e := 1) (p := 1 / 2) (η := 1) (β₀ := β₀) (lam := lam)
    one_pos (by norm_num) (by norm_num)
  norm_num at h
  exact h

theorem fourModel_mle_three (β₀ lam : ℝ) : (fourModel β₀ lam).IsMLE (firstLabels 4 3) (Real.log 3 / 2) := by
  have h := symModel_isMLE (n := 4) (k := 3) (c := 1) (e := 1) (p := 1 / 2) (η := 1) (β₀ := β₀) (lam := lam)
    one_pos (by norm_num) (by norm_num)
  norm_num at h
  exact h

theorem fourModel_policy_two (β₀ lam : ℝ) : (fourModel β₀ lam).policy 0 true false = 1 / 2 := by
  rw [fourModel, symModel_policy (by norm_num) (by norm_num)]
  norm_num

theorem fourModel_policy_three (β₀ lam : ℝ) : (fourModel β₀ lam).policy (Real.log 3 / 2) true false = 1 / 4 := by
  rw [fourModel, symModel_policy (by norm_num) (by norm_num),
    show 2 * 1 * (Real.log 3 / 2) / 1 = Real.log 3 by ring, Real.exp_log (by norm_num)]
  norm_num

/-- With `B = log 3 / 2` the printed parameter is exactly `1 / 2`. -/
theorem fourModel_printedEps (β₀ lam : ℝ) : (fourModel β₀ lam).printedEps (Real.log 3 / 2) = 1 / 2 := by
  rw [fourModel, symModel_printedEps, mul_div_cancel₀ _ (two_ne_zero), Real.exp_log (by norm_num)]
  norm_num

theorem exp_half_lt_two : Real.exp (1 / 2) < 2 := by
  have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]

/-- **The inequality of Theorem 3 as printed fails for these parameters.** Take four comparisons, features `±1`, the uniform
reference policy, `η = 1`, the true parameter `0`, `B = log 3 / 2`, and any `β₀ > 0` and `λ > 0`. All hypotheses hold. The label
vectors with two and with three positive labels are neighbours. Their estimates are `0` and `log 3 / 2`, and both have norm at
most `B`. The probability of the action `false` changes by the factor `2`. The printed parameter is `1 / 2`, and `2 > e^(1/2)`. -/
theorem printed_theorem3_fails {β₀ lam : ℝ} (hβ : 0 < β₀) (hl : 0 < lam) :
    (fourModel β₀ lam).Admissible 0 (Real.log 3 / 2) ∧
    OneLabelAdj (firstLabels 4 2) (firstLabels 4 3) ∧
    (fourModel β₀ lam).IsMLE (firstLabels 4 2) 0 ∧
    (fourModel β₀ lam).IsMLE (firstLabels 4 3) (Real.log 3 / 2) ∧
    ‖(0 : ℝ)‖ ≤ Real.log 3 / 2 ∧ ‖Real.log 3 / 2‖ ≤ Real.log 3 / 2 ∧
    (fourModel β₀ lam).release 0 true {false} = 2 * (fourModel β₀ lam).release (Real.log 3 / 2) true {false} ∧
    (fourModel β₀ lam).printedEps (Real.log 3 / 2) = 1 / 2 ∧
    ¬ Indist (Curve.pureDP ((fourModel β₀ lam).printedEps (Real.log 3 / 2)))
      ((fourModel β₀ lam).release (Real.log 3 / 2) true) ((fourModel β₀ lam).release 0 true) := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨symModel_admissible (by norm_num) one_pos le_rfl zero_le_one le_rfl (by norm_num) (by norm_num) one_pos hβ hl
    (by rw [abs_zero]; positivity), oneLabelAdj_firstLabels (by norm_num), fourModel_mle_two _ _, fourModel_mle_three _ _,
    by rw [norm_zero]; positivity, by rw [Real.norm_of_nonneg (by positivity)], ?_, fourModel_printedEps _ _, ?_⟩
  · rw [PrefModel.release, PrefModel.release, itemLaw_singleton, itemLaw_singleton, fourModel_policy_two,
      fourModel_policy_three, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  · intro h
    rw [fourModel_printedEps] at h
    have h1 := symModel_le_of_indist (by norm_num) (by norm_num) h
    have h2 := fourModel_policy_two β₀ lam
    have h4 := fourModel_policy_three β₀ lam
    rw [fourModel] at h2 h4
    rw [h2, h4] at h1
    linarith [exp_half_lt_two]

/-- **The same example as a statement about mechanisms.** No mechanism that fits the parameter by maximum likelihood over the ball
of radius `B = log 3 / 2` and then releases one action satisfies the printed label-DP parameter in this model. -/
theorem printed_theorem3_fails_mechanism (β₀ lam : ℝ) (est : (Fin 4 → Bool) → ℝ)
    (hest : ∀ y, (fourModel β₀ lam).IsBallMLE (Real.log 3 / 2) y (est y)) :
    ¬ DP OneLabelAdj (Curve.pureDP ((fourModel β₀ lam).printedEps (Real.log 3 / 2)))
      (fun y => (fourModel β₀ lam).release (est y) true) := by
  intro h
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hs : 0 < lamMin (fourModel β₀ lam).info := by
    rw [fourModel, symModel_info, lamMin_smul_one]; norm_num
  have e1 : est (firstLabels 4 2) = 0 :=
    ((fourModel_mle_two β₀ lam).isBallMLE (by rw [norm_zero]; positivity)).unique hs (hest _)
  have e2 : est (firstLabels 4 3) = Real.log 3 / 2 :=
    ((fourModel_mle_three β₀ lam).isBallMLE (by rw [Real.norm_of_nonneg (by positivity)])).unique hs (hest _)
  have h1 := h (oneLabelAdj_firstLabels (n := 4) (k := 2) (by norm_num)).symm
  simp only [e1, e2, close_measure_iff] at h1
  rw [fourModel_printedEps] at h1
  have h1 := symModel_le_of_indist (by norm_num) (by norm_num) h1
  have h2 := fourModel_policy_two β₀ lam
  have h4 := fourModel_policy_three β₀ lam
  rw [fourModel] at h2 h4
  rw [h2, h4] at h1
  linarith [exp_half_lt_two]

/-! ### Two other readings of the hypotheses -/

/-- **Reading 2.** The compared feature differences have norm at most one, but the features at the evaluation prompt are `±1`. The
inequality as printed fails also here: `n = 100`, `η = 1 / 10`, `50` against `51` positive labels, `B = log (51 / 49)`. Both
estimates are in the ball of radius `B`. -/
theorem printed_theorem3_fails_unit_diff {β₀ lam : ℝ} (hβ : 0 < β₀) (hl : 0 < lam) :
    let M := symModel 100 (1 / 2) 1 (1 / 2) (1 / 10) β₀ lam
    let B := Real.log (51 / 49)
    M.Admissible 0 B ∧ (∀ i, ‖M.diff i‖ ≤ 1) ∧ OneLabelAdj (firstLabels 100 50) (firstLabels 100 51) ∧
    M.IsMLE (firstLabels 100 50) 0 ∧ M.IsMLE (firstLabels 100 51) B ∧ ‖(0 : ℝ)‖ ≤ B ∧ ‖B‖ ≤ B ∧
    ¬ Indist (Curve.pureDP (M.printedEps B)) (M.release B true) (M.release 0 true) := by
  intro M B
  have hB : 0 < B := Real.log_pos (by norm_num)
  have m1 := symModel_isMLE (n := 100) (k := 50) (c := 1 / 2) (e := 1) (p := 1 / 2) (η := 1 / 10) (β₀ := β₀) (lam := lam)
    (by norm_num) (by norm_num) (by norm_num)
  have m2 := symModel_isMLE (n := 100) (k := 51) (c := 1 / 2) (e := 1) (p := 1 / 2) (η := 1 / 10) (β₀ := β₀) (lam := lam)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at m1 m2
  refine ⟨symModel_admissible (by norm_num) (by norm_num) (by norm_num) zero_le_one le_rfl (by norm_num) (by norm_num)
    (by norm_num) hβ hl (by rw [abs_zero]; exact hB.le), fun i => by rw [symModel_diff]; norm_num,
    oneLabelAdj_firstLabels (by norm_num), m1, m2, by rw [norm_zero]; exact hB.le, by rw [Real.norm_of_nonneg hB.le], ?_⟩
  intro h
  have h1 := symModel_le_of_indist (by norm_num) (by norm_num) h
  have hE : Real.exp B = 51 / 49 := Real.exp_log (by norm_num)
  have e1 : Real.exp (2 * B) = (51 / 49) ^ 2 := by rw [← hE, ← Real.exp_nat_mul]; norm_num
  have e2 : Real.exp (2 * 1 * B / (1 / 10)) = (51 / 49) ^ 20 := by
    rw [← hE, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e3 : Real.exp (5 / 12) < 8 / 5 := by
    refine lt_of_pow_lt_pow_left₀ 12 (by norm_num) ?_
    rw [← Real.exp_nat_mul, show ((12 : ℕ) : ℝ) * (5 / 12) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    calc Real.exp 1 ^ 5 < 2.7182818286 ^ 5 := by gcongr; exact Real.exp_one_lt_d9
      _ < _ := by norm_num
  have e4 : Real.exp (M.printedEps B) ≤ Real.exp (5 / 12) := by
    rw [Real.exp_le_exp, symModel_printedEps, e1]; norm_num
  rw [symModel_policy (by norm_num) (by norm_num), symModel_policy (by norm_num) (by norm_num), e2] at h1
  norm_num at h1
  change _ ≤ Real.exp (M.printedEps B) * _ at h1
  linarith

/-- **Reading 3.** At each prompt all feature differences have norm at most one, but only the true parameter is in the ball of radius `B`; the
estimates are not. The inequality as printed fails also here: ten comparisons, features `±1/2`, `η = 1`, true parameter `0`,
`B = 0`, eight against nine positive labels. The probability ratio is `2` and the printed parameter is `2 / 5`. If also the
estimates are in the ball, then the printed parameter is sufficient (`PrefModel.printed_bound_of_diam_le_one`). -/
theorem printed_theorem3_fails_unbounded_estimate {β₀ lam : ℝ} (hβ : 0 < β₀) (hl : 0 < lam) :
    let M := symModel 10 (1 / 2) (1 / 2) (1 / 2) 1 β₀ lam
    M.Admissible 0 0 ∧ (∀ x a b, ‖M.φ x a - M.φ x b‖ ≤ 1) ∧ OneLabelAdj (firstLabels 10 8) (firstLabels 10 9) ∧
    M.IsMLE (firstLabels 10 8) (Real.log 4) ∧ M.IsMLE (firstLabels 10 9) (Real.log 9) ∧
    M.policy (Real.log 4) true false = 2 * M.policy (Real.log 9) true false ∧ M.printedEps 0 = 2 / 5 ∧
    ¬ Indist (Curve.pureDP (M.printedEps 0)) (M.release (Real.log 9) true) (M.release (Real.log 4) true) := by
  intro M
  have m1 := symModel_isMLE (n := 10) (k := 8) (c := 1 / 2) (e := 1 / 2) (p := 1 / 2) (η := 1) (β₀ := β₀) (lam := lam)
    (by norm_num) (by norm_num) (by norm_num)
  have m2 := symModel_isMLE (n := 10) (k := 9) (c := 1 / 2) (e := 1 / 2) (p := 1 / 2) (η := 1) (β₀ := β₀) (lam := lam)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at m1 m2
  have p1 : M.policy (Real.log 4) true false = 1 / 5 := by
    rw [symModel_policy (by norm_num) (by norm_num), show 2 * (1 / 2) * Real.log 4 / 1 = Real.log 4 by ring,
      Real.exp_log (by norm_num)]; norm_num
  have p2 : M.policy (Real.log 9) true false = 1 / 10 := by
    rw [symModel_policy (by norm_num) (by norm_num), show 2 * (1 / 2) * Real.log 9 / 1 = Real.log 9 by ring,
      Real.exp_log (by norm_num)]; norm_num
  have p3 : M.printedEps 0 = 2 / 5 := by rw [symModel_printedEps]; norm_num
  refine ⟨symModel_admissible (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) one_pos hβ hl (by simp), ?_, oneLabelAdj_firstLabels (by norm_num), m1, m2, by rw [p1, p2]; norm_num,
    p3, ?_⟩
  · intro x a b
    cases x <;> cases a <;> cases b <;> simp [M, symModel] <;> norm_num
  · intro h
    rw [p3] at h
    have h1 := symModel_le_of_indist (by norm_num) (by norm_num) h
    change M.policy _ _ _ ≤ _ * M.policy _ _ _ at h1
    rw [p1, p2] at h1
    have : Real.exp (2 / 5) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by norm_num)
    linarith [exp_half_lt_two]

/-! ### Sharpness of the constant four -/

/-- The estimate `t = log ((m + 1) / (m - 1)) / 2` for `m + 1` positive labels of `2 m`. -/
noncomputable def sharpT (m : ℕ) : ℝ := Real.log ((m + 1) / (m - 1)) / 2

theorem sharpT_pos {m : ℕ} (hm : 2 ≤ m) : 0 < sharpT m := by
  have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
  refine div_pos (Real.log_pos ?_) two_pos
  rw [lt_div_iff₀ (by linarith)]; linarith

theorem sharp_mle {m : ℕ} (hm : 2 ≤ m) (p η β₀ lam : ℝ) :
    (symModel (2 * m) 1 1 p η β₀ lam).IsMLE (firstLabels (2 * m) m) 0 ∧
    (symModel (2 * m) 1 1 p η β₀ lam).IsMLE (firstLabels (2 * m) (m + 1)) (sharpT m) := by
  have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
  constructor
  · have h1 := symModel_isMLE (n := 2 * m) (k := m) (c := 1) (e := 1) (p := p) (η := η) (β₀ := β₀) (lam := lam)
      one_pos (by omega) (by omega)
    have h2 : (m : ℝ) / (((2 * m : ℕ) : ℝ) - m) = 1 := by
      push_cast; rw [show (2 : ℝ) * m - m = m by ring]; exact div_self (by linarith)
    rw [h2, Real.log_one, zero_div] at h1
    exact h1
  · have h1 := symModel_isMLE (n := 2 * m) (k := m + 1) (c := 1) (e := 1) (p := p) (η := η) (β₀ := β₀) (lam := lam)
      one_pos (by omega) (by omega)
    have h2 : ((m + 1 : ℕ) : ℝ) / (((2 * m : ℕ) : ℝ) - (m + 1 : ℕ)) = (m + 1) / (m - 1) := by
      push_cast; congr 1; ring
    rw [h2, mul_one] at h1
    exact h1

/-- In the family, the probability ratio of the action `false` is `p e^(2 t / η) + 1 - p`. -/
theorem sharp_ratio {n : ℕ} {p η β₀ lam t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (symModel n 1 1 p η β₀ lam).policy 0 true false / (symModel n 1 1 p η β₀ lam).policy t true false =
      p * Real.exp (2 * t / η) + (1 - p) := by
  have hq : 0 < 1 - p := sub_pos.2 hp1
  have h1 : 0 < p * Real.exp (2 * t / η) + (1 - p) := by positivity
  rw [symModel_policy hp0 hp1, symModel_policy hp0 hp1]
  simp only [mul_one, mul_zero, zero_div, Real.exp_zero]
  field_simp
  ring

/-- **The least upper bound over the reference policies.** Over all positive reference policies `(p, 1 - p)`, the log ratio of the
probabilities of the action `false` has the least upper bound `2 t / η`. No reference policy attains it. -/
theorem sharp_logRatio_isLUB {n : ℕ} {η β₀ lam t : ℝ} (hη : 0 < η) (ht : 0 < t) :
    IsLUB {r : ℝ | ∃ p : ℝ, 0 < p ∧ p < 1 ∧ r = Real.log ((symModel n 1 1 p η β₀ lam).policy 0 true false /
      (symModel n 1 1 p η β₀ lam).policy t true false)} (2 * t / η) ∧
    ∀ p : ℝ, 0 < p → p < 1 → Real.log ((symModel n 1 1 p η β₀ lam).policy 0 true false /
      (symModel n 1 1 p η β₀ lam).policy t true false) < 2 * t / η := by
  have hE : 1 < Real.exp (2 * t / η) := Real.one_lt_exp_iff.2 (by positivity)
  have hlt : ∀ p : ℝ, 0 < p → p < 1 → Real.log ((symModel n 1 1 p η β₀ lam).policy 0 true false /
      (symModel n 1 1 p η β₀ lam).policy t true false) < 2 * t / η := by
    intro p hp0 hp1
    rw [sharp_ratio hp0 hp1, Real.log_lt_iff_lt_exp (by nlinarith)]
    nlinarith
  refine ⟨⟨?_, ?_⟩, hlt⟩
  · rintro _ ⟨p, hp0, hp1, rfl⟩
    exact (hlt p hp0 hp1).le
  · intro b hb
    by_contra hlt'
    push Not at hlt'
    -- choose `p` with `p E + 1 - p > e^b`
    have h1 : max (Real.exp b) 1 < Real.exp (2 * t / η) := max_lt (Real.exp_lt_exp.2 hlt') hE
    obtain ⟨v, hv1, hv2⟩ := exists_between h1
    have hv3 : 1 < v := (le_max_right _ _).trans_lt hv1
    have hd : 0 < Real.exp (2 * t / η) - 1 := by linarith
    have hp0 : 0 < (v - 1) / (Real.exp (2 * t / η) - 1) := div_pos (by linarith) hd
    have hp1 : (v - 1) / (Real.exp (2 * t / η) - 1) < 1 := by rw [div_lt_one hd]; linarith
    have h2 := hb ⟨_, hp0, hp1, rfl⟩
    rw [sharp_ratio hp0 hp1] at h2
    have h3 : (v - 1) / (Real.exp (2 * t / η) - 1) * Real.exp (2 * t / η) +
        (1 - (v - 1) / (Real.exp (2 * t / η) - 1)) = v := by field_simp; ring
    rw [h3, Real.log_le_iff_le_exp (by linarith)] at h2
    linarith [(le_max_left (Real.exp b) 1).trans_lt hv1]

/-- With `n = 2 m` comparisons and `B = t`, the repaired parameter is `2 m / ((m² - 1) η)`. -/
theorem sharp_repairedEps {m : ℕ} (hm : 2 ≤ m) {p η β₀ lam : ℝ} (hη : 0 < η) :
    (symModel (2 * m) 1 1 p η β₀ lam).repairedEps (sharpT m) = 2 * m / ((m ^ 2 - 1) * η) := by
  have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (0 : ℝ) < m - 1 := by linarith
  have h2 : (0 : ℝ) < m + 1 := by linarith
  have h3 : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  rw [symModel_repairedEps, sharpT, mul_div_cancel₀ _ two_ne_zero, Real.exp_neg, Real.exp_log (by positivity)]
  push_cast
  rw [show (m : ℝ) ^ 2 - 1 = (m - 1) * (m + 1) by ring]
  field_simp
  ring

/-- The least upper bound `2 t / η` is at least the part `1 - 1 / m²` of the repaired parameter. -/
theorem sharp_quotient {m : ℕ} (hm : 2 ≤ m) {p η β₀ lam : ℝ} (hη : 0 < η) :
    (1 - 1 / (m : ℝ) ^ 2) * (symModel (2 * m) 1 1 p η β₀ lam).repairedEps (sharpT m) ≤ 2 * sharpT m / η := by
  have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (0 : ℝ) < m - 1 := by linarith
  have h3 : (0 : ℝ) < (m : ℝ) ^ 2 - 1 := by nlinarith
  rw [sharp_repairedEps hm hη, sharpT, mul_div_cancel₀ _ two_ne_zero]
  have h4 : (1 - 1 / (m : ℝ) ^ 2) * (2 * m / ((m ^ 2 - 1) * η)) = 2 / m / η := by
    field_simp
  rw [h4]
  gcongr
  -- `log ((1 + x) / (1 - x)) ≥ 2 x` for `x = 1 / m`
  have hx0 : (0 : ℝ) ≤ 1 / m := by positivity
  have hx1 : 1 / (m : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h5 := Real.sum_range_le_log_div hx0 hx1 1
  have h6 : (1 + 1 / (m : ℝ)) / (1 - 1 / m) = (m + 1) / (m - 1) := by field_simp
  rw [h6] at h5
  norm_num at h5
  rw [div_eq_mul_inv]
  linarith

/-- **The constant `4` of the repaired theorem cannot be smaller.** For each `C < 4` and all fixed positive `η`, `β₀`, `λ` there
are a number `2 m` of comparisons, a reference probability `p`, a radius `B` (so an admissible model with features `±1`), and two neighbouring label vectors with estimates in the ball of radius `B`, such that the
parameter `C (2 + e^(2B) + e^(-2B)) / (η (λ_min(Σ) - λ))` is not sufficient. So `4` is optimal uniformly over this family. The theorem
does not give the best constant for a fixed `B`, a fixed number of comparisons or a fixed reference policy. -/
theorem repaired_constant_optimal {C η β₀ lam : ℝ} (hC : C < 4) (hη : 0 < η) (hβ : 0 < β₀) (hl : 0 < lam) :
    ∃ (m : ℕ) (p B : ℝ) (y y' : Fin (2 * m) → Bool) (θ θ' : ℝ),
      let M := symModel (2 * m) 1 1 p η β₀ lam
      M.Admissible 0 B ∧ OneLabelAdj y y' ∧ M.IsMLE y θ ∧ M.IsMLE y' θ' ∧ ‖θ‖ ≤ B ∧ ‖θ'‖ ≤ B ∧
      ¬ Indist (Curve.pureDP (C * (2 + Real.exp (2 * B) + Real.exp (-(2 * B))) / (M.η * (lamMin M.cov - M.lam))))
        (M.release θ' true) (M.release θ true) := by
  -- choose `m` with `C / 4 < 1 - 1 / m²`
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - C / 4))
  set m := k + 2 with hm
  have hm2 : 2 ≤ m := by omega
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hd : 0 < 1 - C / 4 := by linarith
  have hCm : C / 4 < 1 - 1 / (m : ℝ) ^ 2 := by
    have h1 : 1 / (1 - C / 4) < (m : ℝ) ^ 2 := by
      have : (k : ℝ) ≤ m := by exact_mod_cast (by omega : k ≤ m)
      nlinarith
    have := (one_div_lt hd (by positivity)).1 h1
    linarith
  have ht := sharpT_pos hm2
  set ε := C / 4 * (symModel (2 * m) 1 1 (1 / 2) η β₀ lam).repairedEps (sharpT m) with hε
  have hrep : 0 < (symModel (2 * m) 1 1 (1 / 2) η β₀ lam).repairedEps (sharpT m) := by
    rw [sharp_repairedEps hm2 hη]
    have : (0 : ℝ) < (m : ℝ) ^ 2 - 1 := by nlinarith
    positivity
  have hlt : ε < 2 * sharpT m / η := (mul_lt_mul_of_pos_right hCm hrep).trans_le (sharp_quotient hm2 hη)
  obtain ⟨_, ⟨p, hp0, hp1, rfl⟩, hp2, _⟩ :=
    (sharp_logRatio_isLUB (n := 2 * m) (β₀ := β₀) (lam := lam) hη ht).1.exists_between hlt
  refine ⟨m, p, sharpT m, firstLabels (2 * m) m, firstLabels (2 * m) (m + 1), 0, sharpT m, ?_⟩
  intro M
  refine ⟨symModel_admissible (by omega) one_pos le_rfl zero_le_one le_rfl hp0 hp1 hη hβ hl (by rw [abs_zero]; exact ht.le),
    oneLabelAdj_firstLabels (by omega), (sharp_mle hm2 p η β₀ lam).1, (sharp_mle hm2 p η β₀ lam).2,
    by rw [norm_zero]; exact ht.le, by rw [Real.norm_of_nonneg ht.le], ?_⟩
  intro h
  have e1 : C * (2 + Real.exp (2 * sharpT m) + Real.exp (-(2 * sharpT m))) / (M.η * (lamMin M.cov - M.lam)) = ε := by
    have e2 : M.η * (lamMin M.cov - M.lam) = η * ((2 * m : ℕ) * (2 * 1) ^ 2) := by
      rw [← symModel_lamMin (n := 2 * m) (c := 1) (e := 1) (p := p) (η := η) (β₀ := β₀) (lam := lam)]; rfl
    rw [e2, hε, symModel_repairedEps]
    ring
  rw [e1] at h
  have h1 := symModel_le_of_indist hp0 hp1 h
  have h2 : 0 < (symModel (2 * m) 1 1 p η β₀ lam).policy (sharpT m) true false := by
    rw [symModel_policy hp0 hp1]
    have : 0 < 1 - p := sub_pos.2 hp1
    positivity
  have h3 : 0 < (symModel (2 * m) 1 1 p η β₀ lam).policy 0 true false := by
    rw [symModel_policy hp0 hp1]
    have : 0 < 1 - p := sub_pos.2 hp1
    positivity
  rw [Real.lt_log_iff_exp_lt (div_pos h3 h2), lt_div_iff₀ h2] at hp2
  linarith

/-! ### The bandit policy of Theorem 1 -/

/-- Bandit data: for each arm, the multiset of the observed rewards. -/
abbrev BanditData (A : Type*) := A → Multiset ℝ

/-- `D'` is `D` with one more observed reward `r` of the arm `a`. -/
def AddOne {A : Type*} [DecidableEq A] (D D' : BanditData A) : Prop := ∃ a r, D' = Function.update D a (r ::ₘ D a)

section Bandit

variable {A : Type*}

/-- The empirical mean of the arm `a`. -/
noncomputable def armMean (D : BanditData A) (a : A) : ℝ := (D a).sum / (D a).card

/-- The weight `π₀ a exp ((mean - β₀ / √N) / η)`. -/
noncomputable def banditWeight (π₀ : A → ℝ) (η β₀ : ℝ) (D : BanditData A) (a : A) : ℝ :=
  π₀ a * Real.exp ((armMean D a - β₀ / √((D a).card)) / η)

/-- The probability that the policy selects the arm `a`. -/
noncomputable def banditPolicy [Fintype A] [DecidableEq A] (π₀ : A → ℝ) (η β₀ : ℝ) (D : BanditData A) : A → ℝ :=
  expMech (banditWeight π₀ η β₀ D) univ

/-- The largest count of an arm. -/
def maxCount [Fintype A] (D : BanditData A) : ℕ := univ.sup fun a => (D a).card

/-- `a` maximises the empirical mean plus `η log π₀`. This is the arm `ā` of version 2. -/
def IsBestArm (π₀ : A → ℝ) (η : ℝ) (D : BanditData A) (a : A) : Prop :=
  ∀ b, armMean D b + η * Real.log (π₀ b) ≤ armMean D a + η * Real.log (π₀ a)

/-- The term `(4 R / N₀ + β₀ / N₀^(3/2)) / η`. It is the printed `ε` of the approximate part in version 1. -/
noncomputable def banditEps (R η β₀ N₀ : ℝ) : ℝ := (4 * R / N₀ + β₀ / (N₀ * √N₀)) / η

/-- The printed `δ` of the approximate part of Theorem 1 in version 1, for `K` arms and the largest count `Nmax`. -/
noncomputable def banditDeltaV1 (K : ℕ) (R η β₀ N₀ : ℝ) (Nmax : ℕ) : ℝ :=
  K * Real.exp (banditEps R η β₀ N₀ + β₀ / η * (1 / √Nmax - 1 / √N₀))

/-- The printed `δ` of the approximate part of Theorem 1 in version 2. `Nbest` is the count of the best arm, `Nmax` is the largest
count, and `σ` is the regularity parameter of the reference policy. -/
noncomputable def banditDeltaV2 (K : ℕ) (R η β₀ σ N₀ : ℝ) (Nbest Nmax : ℕ) : ℝ :=
  K * Real.exp (min (β₀ / (η * √((Nbest : ℝ) - 1))) (R / η + σ + β₀ / (η * √((Nmax : ℝ) - 1))) - β₀ / (η * √(N₀ + 1)))

/-- The printed `ε` of the approximate part of Theorem 1 in version 2. -/
noncomputable def banditEpsV2 (R η β₀ N₀ δ : ℝ) : ℝ := banditEps R η β₀ N₀ - Real.log (1 - δ)

end Bandit

/-- The first data set: the arm `true` has two rewards `0`; the arm `false` has `10000` rewards `1 / 100`. -/
noncomputable def banditD : BanditData Bool := fun a => if a then {0, 0} else Multiset.replicate 10000 (1 / 100)

/-- The second data set: one more observation of the arm `true`, with the reward `1`. -/
noncomputable def banditD' : BanditData Bool := Function.update banditD true (1 ::ₘ banditD true)

private theorem D_true : banditD true = {0, 0} := by simp only [banditD, ite_true]
private theorem D_false : banditD false = Multiset.replicate 10000 (1 / 100) := by
  simp only [banditD, Bool.false_eq_true, ite_false]
private theorem D'_true : banditD' true = 1 ::ₘ {0, 0} := by rw [banditD', Function.update_self, D_true]
private theorem D'_false : banditD' false = banditD false := by simp [banditD']
private theorem card_D_true : (banditD true).card = 2 := by rw [D_true]; rfl
private theorem card_D_false : (banditD false).card = 10000 := by rw [D_false, Multiset.card_replicate]
private theorem card_D'_true : (banditD' true).card = 3 := by rw [D'_true]; rfl
private theorem mean_D_true : armMean banditD true = 0 := by rw [armMean, D_true]; simp
private theorem mean_D_false : armMean banditD false = 1 / 100 := by
  rw [armMean, card_D_false, D_false, Multiset.sum_replicate, nsmul_eq_mul]; norm_num
private theorem mean_D'_true : armMean banditD' true = 1 / 3 := by
  rw [armMean, card_D'_true, D'_true]; simp
private theorem mean_D'_false : armMean banditD' false = 1 / 100 := by
  rw [armMean, D'_false]; exact mean_D_false

private theorem sqrt_10000 : √(10000 : ℝ) = 100 := by
  rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The weights of the example are `exp (s) / 2` for an exponent `s`. -/
private theorem two_arm {w : Bool → ℝ} {s t : ℝ} (h1 : w true = 1 / 2 * Real.exp s) (h2 : w false = 1 / 2 * Real.exp t) :
    1 - Real.exp (s - t) ≤ expMech w univ false ∧ expMech w univ false ≤ Real.exp (t - s) ∧
    1 - Real.exp (t - s) ≤ expMech w univ true ∧ expMech w univ true ≤ Real.exp (s - t) := by
  have hs := Real.exp_pos s
  have ht := Real.exp_pos t
  simp only [expMech, mem_univ, ite_true, Fintype.sum_bool, h1, h2, Real.exp_sub]
  have hS : 0 < 1 / 2 * Real.exp s + 1 / 2 * Real.exp t := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ ht, sub_mul, div_mul_eq_mul_div, one_mul, sub_le_iff_le_add,
      ← sub_le_iff_le_add', le_div_iff₀ hS]
    nlinarith
  · rw [div_le_div_iff₀ hS hs]; nlinarith
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hs, sub_mul, div_mul_eq_mul_div, one_mul, sub_le_iff_le_add,
      ← sub_le_iff_le_add', le_div_iff₀ hS]
    nlinarith
  · rw [div_le_div_iff₀ hS ht]; nlinarith

private theorem exp_neg_five : Real.exp (-5) < 1 / 100 := by
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 5) (by norm_num)]
  have h : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  calc ((1 / 100 : ℝ))⁻¹ < 2.7182818283 ^ 5 := by norm_num
    _ < _ := by gcongr; exact Real.exp_one_gt_d9

private theorem exp_neg_nine : Real.exp (-9) < 1 / 8000 := by
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 9) (by norm_num)]
  have h : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  calc ((1 / 8000 : ℝ))⁻¹ < 2.7182818283 ^ 9 := by norm_num
    _ < _ := by gcongr; exact Real.exp_one_gt_d9

/-- The four probabilities of the example. -/
private theorem bandit_probs :
    99 / 100 < banditPolicy (fun _ => 1 / 2) (1 / 1000) (1 / 2) banditD false ∧
    banditPolicy (fun _ => 1 / 2) (1 / 1000) (1 / 2) banditD' false ≤ Real.exp (-39) ∧
    99 / 100 < banditPolicy (fun _ => 1 / 2) (1 / 1000) (1 / 2) banditD' true ∧
    banditPolicy (fun _ => 1 / 2) (1 / 1000) (1 / 2) banditD true ≤ Real.exp (-39) := by
  have h2 : √(2 : ℝ) < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h20 : 0 < √(2 : ℝ) := by positivity
  have h3 : 433 / 250 < √(3 : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have a2 : 1 / 3 < 1 / 2 / √(2 : ℝ) := by rw [lt_div_iff₀ h20]; linarith
  have a3 : 1 / 2 / √(3 : ℝ) < 289 / 1000 := by rw [div_lt_iff₀ (by positivity)]; linarith
  have P := two_arm (w := banditWeight (fun _ => 1 / 2) (1 / 1000) (1 / 2) banditD)
    (s := (0 - 1 / 2 / √2) / (1 / 1000)) (t := 5)
    (by rw [banditWeight, mean_D_true, card_D_true]; norm_num)
    (by rw [banditWeight, mean_D_false, card_D_false]; push_cast; rw [sqrt_10000]; norm_num)
  have Q := two_arm (w := banditWeight (fun _ => 1 / 2) (1 / 1000) (1 / 2) banditD')
    (s := (1 / 3 - 1 / 2 / √3) / (1 / 1000)) (t := 5)
    (by rw [banditWeight, mean_D'_true, card_D'_true]; norm_num)
    (by rw [banditWeight, mean_D'_false, D'_false, card_D_false]; push_cast; rw [sqrt_10000]; norm_num)
  have b1 : (0 - 1 / 2 / √(2 : ℝ)) / (1 / 1000) - 5 ≤ -39 := by
    rw [div_eq_mul_inv]; norm_num at a2 ⊢; linarith
  have b2 : 5 - (1 / 3 - 1 / 2 / √(3 : ℝ)) / (1 / 1000) ≤ -39 := by
    rw [div_eq_mul_inv _ (1 / 1000 : ℝ)]; norm_num at a3 ⊢; linarith
  have c1 := Real.exp_le_exp.2 b1
  have c2 := Real.exp_le_exp.2 b2
  have c3 : Real.exp (-39) ≤ Real.exp (-5) := Real.exp_le_exp.2 (by norm_num)
  have c4 := exp_neg_five
  refine ⟨?_, Q.2.1.trans c2, ?_, P.2.2.2.trans c1⟩
  · have := P.1; simp only [banditPolicy]; linarith
  · have := Q.2.2.1; simp only [banditPolicy]; linarith

private theorem sqrt_400 : √(400 : ℝ) = 20 := by
  rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem banditEps_example : banditEps 1 (1 / 1000) (1 / 2) 400 = 161 / 16 := by
  rw [banditEps, sqrt_400]; norm_num

theorem maxCount_banditD : maxCount banditD = 10000 := by
  simp [maxCount, card_D_true, card_D_false]

/-- The best arm of the first data set is `false`. -/
theorem isBestArm_banditD : IsBestArm (fun _ => 1 / 2) (1 / 1000) banditD false := by
  intro b
  cases b
  · exact le_rfl
  · rw [mean_D_true, mean_D_false]; linarith

/-- The best arm of the second data set is `true`: one observation changes the best arm. -/
theorem isBestArm_banditD' : IsBestArm (fun _ => 1 / 2) (1 / 1000) banditD' true := by
  intro b
  cases b
  · rw [mean_D'_true, mean_D'_false]; linarith
  · exact le_rfl

theorem banditDeltaV1_example_lt : banditDeltaV1 2 1 (1 / 1000) (1 / 2) 400 (maxCount banditD) < 1 / 1000 := by
  rw [banditDeltaV1, banditEps_example, maxCount_banditD]
  push_cast
  rw [sqrt_10000, sqrt_400]
  have h : Real.exp (161 / 16 + 1 / 2 / (1 / 1000) * (1 / 100 - 1 / 20)) ≤ Real.exp (-9) :=
    Real.exp_le_exp.2 (by norm_num)
  linarith [exp_neg_nine]

theorem banditDeltaV2_example_lt :
    banditDeltaV2 2 1 (1 / 1000) (1 / 2) 0 400 (banditD false).card (maxCount banditD) < 1 / 1000 := by
  rw [banditDeltaV2, card_D_false]
  push_cast
  have h1 : 99 < √((10000 : ℝ) - 1) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √((400 : ℝ) + 1) < 21 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h20 : 0 < √((400 : ℝ) + 1) := by positivity
  have h3 : 1 / 2 / (1 / 1000 * √((10000 : ℝ) - 1)) < 6 := by
    generalize √((10000 : ℝ) - 1) = s at h1
    rw [div_lt_iff₀ (by linarith)]; linarith
  have h4 : 23 < 1 / 2 / (1 / 1000 * √((400 : ℝ) + 1)) := by
    generalize √((400 : ℝ) + 1) = s at h2 h20
    rw [lt_div_iff₀ (by linarith)]; linarith
  have h5 : ∀ z : ℝ, Real.exp (min (1 / 2 / (1 / 1000 * √((10000 : ℝ) - 1))) z - 1 / 2 / (1 / 1000 * √((400 : ℝ) + 1)))
      ≤ Real.exp (-9) := fun z => Real.exp_le_exp.2 (by linarith [min_le_left (1 / 2 / (1 / 1000 * √((10000 : ℝ) - 1))) z])
  linarith [exp_neg_nine, h5 (1 / (1 / 1000) + 0 + 1 / 2 / (1 / 1000 * √((maxCount banditD : ℝ) - 1)))]

/-- The gap of the example, for each `ε` with `e^ε ≤ 2 e^(161/16)`. -/
private theorem bandit_gap {ε : ℝ} (hε : Real.exp ε ≤ 2 * Real.exp (161 / 16)) :
    49 / 50 < banditPolicy (fun _ => 1 / 2) (1 / 1000) (1 / 2) banditD false
      - Real.exp ε * banditPolicy (fun _ => 1 / 2) (1 / 1000) (1 / 2) banditD' false ∧
    49 / 50 < banditPolicy (fun _ => 1 / 2) (1 / 1000) (1 / 2) banditD' true
      - Real.exp ε * banditPolicy (fun _ => 1 / 2) (1 / 1000) (1 / 2) banditD true := by
  obtain ⟨h1, h2, h3, h4⟩ := bandit_probs
  have h5 : Real.exp ε * Real.exp (-39) < 1 / 1000 := by
    have h6 : Real.exp (161 / 16) * Real.exp (-39) ≤ Real.exp (-9) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right hε (Real.exp_pos (-39)).le, exp_neg_nine]
  have h7 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos ε).le
  have h8 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos ε).le
  constructor <;> linarith

private theorem bandit_not_indist {ε δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 1000) (hε : Real.exp ε ≤ 2 * Real.exp (161 / 16)) :
    ¬ Indist (Curve.approx ε (ENNReal.ofReal δ)) (itemLaw (banditPolicy (fun _ => 1 / 2) (1 / 1000) (1 / 2) banditD'))
      (itemLaw (banditPolicy (fun _ => 1 / 2) (1 / 1000) (1 / 2) banditD)) ∧
    ¬ Indist (Curve.approx ε (ENNReal.ofReal δ)) (itemLaw (banditPolicy (fun _ => 1 / 2) (1 / 1000) (1 / 2) banditD))
      (itemLaw (banditPolicy (fun _ => 1 / 2) (1 / 1000) (1 / 2) banditD')) := by
  obtain ⟨g1, g2⟩ := bandit_gap hε
  have hw : ∀ D a, 0 < banditWeight (fun _ : Bool => 1 / 2) (1 / 1000) (1 / 2) D a := fun D a =>
    mul_pos (by norm_num) (Real.exp_pos _)
  constructor <;> intro h
  · have := le_of_indist_itemLaw hδ0 (fun a => expMech_nonneg (hw _) a) h false
    change banditPolicy _ _ _ _ _ ≤ _ * banditPolicy _ _ _ _ _ + _ at this
    linarith
  · have := le_of_indist_itemLaw hδ0 (fun a => expMech_nonneg (hw _) a) h true
    change banditPolicy _ _ _ _ _ ≤ _ * banditPolicy _ _ _ _ _ + _ at this
    linarith

/-- The hypotheses of the bandit example: neighbouring data sets, rewards in `[0, 1]`, all counts at least two. -/
theorem bandit_example_hypotheses :
    AddOne banditD banditD' ∧ (∀ a, ∀ r ∈ banditD a, 0 ≤ r ∧ r ≤ 1) ∧ (∀ a, ∀ r ∈ banditD' a, 0 ≤ r ∧ r ≤ 1) ∧
    (∀ a, 1 < (banditD a).card) ∧ ∀ a, 1 < (banditD' a).card := by
  have h1 : ∀ a, ∀ r ∈ banditD a, 0 ≤ r ∧ r ≤ 1 := by
    intro a r hr
    cases a
    · rw [D_false] at hr
      rw [Multiset.eq_of_mem_replicate hr]; norm_num
    · rw [D_true] at hr
      have h0 : r = 0 := by simpa using hr
      rw [h0]; norm_num
  refine ⟨⟨true, 1, rfl⟩, h1, ?_, ?_, ?_⟩
  · intro a r hr
    cases a
    · rw [D'_false] at hr; exact h1 _ r hr
    · simp only [banditD', Function.update_self, Multiset.mem_cons] at hr
      rcases hr with rfl | hr
      · norm_num
      · exact h1 _ r hr
  · intro a; cases a
    · rw [card_D_false]; norm_num
    · rw [card_D_true]; norm_num
  · intro a; cases a
    · rw [D'_false, card_D_false]; norm_num
    · rw [card_D'_true]; norm_num

/-- **The approximate inequality of Theorem 1, version 1, as printed fails for these parameters**: two arms, uniform reference
policy, `R = 1`, `η = 1 / 1000`, `β₀ = 1 / 2`, `N₀ = 400`. The constants are evaluated at the first data set `banditD`. The
inequality fails in both directions with this budget. -/
theorem printed_theorem1_v1_fails :
    let ε := banditEps 1 (1 / 1000) (1 / 2) 400
    let δ := banditDeltaV1 (Fintype.card Bool) 1 (1 / 1000) (1 / 2) 400 (maxCount banditD)
    let P := itemLaw (banditPolicy (fun _ => 1 / 2) (1 / 1000) (1 / 2) banditD)
    let Q := itemLaw (banditPolicy (fun _ => 1 / 2) (1 / 1000) (1 / 2) banditD')
    δ < 1 / 1000 ∧ ¬ Indist (Curve.approx ε (ENNReal.ofReal δ)) Q P ∧
      ¬ Indist (Curve.approx ε (ENNReal.ofReal δ)) P Q := by
  intro ε δ P Q
  have hδ : δ < 1 / 1000 := by simpa [δ] using banditDeltaV1_example_lt
  have hδ0 : 0 ≤ δ := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  refine ⟨hδ, bandit_not_indist hδ0 hδ ?_⟩
  simp only [ε]
  rw [banditEps_example]
  linarith [Real.exp_pos (161 / 16)]

/-- **The approximate inequality of Theorem 1, version 2, as printed fails for these parameters**: the same data as in
`printed_theorem1_v1_fails`. The uniform reference policy has the regularity parameter `σ = 0`. The best arm of `banditD` is
`false` (`isBestArm_banditD`), and the constants are evaluated at `banditD`. The inequality fails in both directions with this
budget. The first direction uses the budget of its own first data set, so it does not depend on a choice of the budget. Corollary 1
of version 2 needs `β₀ > 1`; this example has `β₀ = 1 / 2` and says nothing about that corollary. -/
theorem printed_theorem1_v2_fails :
    let δ := banditDeltaV2 (Fintype.card Bool) 1 (1 / 1000) (1 / 2) 0 400 (banditD false).card (maxCount banditD)
    let ε := banditEpsV2 1 (1 / 1000) (1 / 2) 400 δ
    let P := itemLaw (banditPolicy (fun _ => 1 / 2) (1 / 1000) (1 / 2) banditD)
    let Q := itemLaw (banditPolicy (fun _ => 1 / 2) (1 / 1000) (1 / 2) banditD')
    δ < 1 / 1000 ∧ ¬ Indist (Curve.approx ε (ENNReal.ofReal δ)) Q P ∧
      ¬ Indist (Curve.approx ε (ENNReal.ofReal δ)) P Q := by
  intro δ ε P Q
  have hδ : δ < 1 / 1000 := by simpa [δ] using banditDeltaV2_example_lt
  have hδ0 : 0 ≤ δ := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  refine ⟨hδ, bandit_not_indist hδ0 hδ ?_⟩
  simp only [ε, banditEpsV2]
  rw [banditEps_example, Real.exp_sub, Real.exp_log (by linarith), div_le_iff₀ (by linarith)]
  nlinarith [Real.exp_pos (161 / 16)]

end PrintedLabelDP

end DPLean
