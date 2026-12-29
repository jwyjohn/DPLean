import DPLean.OneDirection.DPSGD
import DPLean.Sampling.LocalStepsAggregation

/-!
# Model versions on a growing cohort: which plans have a finite privacy budget for ever

A hospital trains and publishes a model version again and again. The cohort grows. Version `j` makes `T_j` DP-SGD steps with a
public sampling rate `q_j` and the same noise `σ > 0`. One patient takes part from the version `1`. The observer sees all noisy sums of all
versions. This file shows a dichotomy for the sum `Σ_j T_j q_j²`:

* if the sum is finite, one bound on the curve `δ(ε)`, which goes to `0` for large `ε`, covers each finite number of versions, for all data
  with contributions of `u₀` of norm at most `1`;
* if the sum is infinite, no budget `(ε, δ)` with `δ < 1` covers all numbers of versions: there are example data for which the curve
  `δ(ε)` goes to `1` for each real `ε`.

## The setting

| Item | Choice |
|---|---|
| Unit | one patient. A step includes all data of the patient with probability `q_k`, or nothing |
| Neighbours | add or remove the patient `u₀`. All other patients stay |
| Rates and steps | **public plan**, fixed before the training: `q_k ∈ [0, 1]` and `T_j` are the same for both cohorts. They must not come from the real cohort size |
| Noise | `N(0, σ² I)` on the sum of each step, the same `σ > 0` for all steps |
| Observer | sees all noisy sums of all versions (so also each published model that is a function of them) |
| Contributions | adaptive: the contribution of a patient can depend on all earlier noisy sums and on the data of this patient, but not on the other patients or on the real cohort size. The contribution of `u₀` has norm at most `1` |
| Growing cohort | for each finite number of versions, a finite set contains everyone who takes part up to then. A patient who comes later has the contribution `0` in the earlier steps. The bounds do not depend on the size of this set. An infinite set of patients is not in the file. The rates are a plan; no theorem says that they agree with the real cohort size |
| Dimension | any finite dimension. The example data need one vector of norm `1`, so dimension at least `1` |

The steps of all versions are written as one sequence. `versionRate T r` is the rate of each step, when version `j` has `T j` steps with
the rate `r j`. In Lean the versions have the numbers `0, 1, 2, …`, so the version `j` of the text is the version `j - 1` in Lean.
Only `u₀` has a norm bound in the upper bounds.

## The results

* `le_hockeyStick_solo`: the lower bound `1 - (1 + e^ε) exp(-c(σ) Σ_{k<n} q_k²)` after `n` steps, for each `n` and each real `ε`, in
  both directions. In the example data only `u₀` has a gradient (`soloGrad`, norm `1`, in each step); the cohort can contain any other
  patients, with the gradient `0`. The constant is `c(σ) = affinityConst σ`. The bound says something only if
  `c(σ) Σ q_k² > log(1 + e^ε)`.
* `le_affinityConst`, `affinityConst_pos`, `le_hockeyStick_solo_closed`: `c(σ) ≥ (1 - e^{-1/(2σ²)})² / 16 > 0`, and the lower bound with
  this closed form. The closed form is simple but small. For large `σ` it is about `1/(64 σ⁴)`, and `c(σ)` is about `1/(8 σ²)` (numerical,
  not in Lean; for `σ = 1`: `0.0097` and `0.0908`).
* `tendsto_hockeyStick_solo`, `not_indist_solo`: if `Σ q_k² = ∞`, the curve goes to `1` for these data, and each `(ε, δ)` with `δ < 1`
  fails for all large `n`, in both directions.
* `hockeyStick_planRun_le_prod`, `hockeyStick_planRun_le`, `hockeyStick_planRun_le_tsum`: the upper bound
  `(1/4) exp((e^{1/σ²} - 1) S - ε)` for all data, each number of steps `n` with `Σ_{k<n} q_k² ≤ S`, and `ε ≥ 0`, in both directions.
  The bound is below `1` only if `ε > (e^{1/σ²} - 1) S - log 4`. It uses order 2 only, so an accountant with more orders can give a much
  smaller value.
* `le_hockeyStick_versions`, `tendsto_hockeyStick_versions`, `hockeyStick_versionRun_le`: the same statements after `J` versions, with
  the sum `Σ_j T_j q_j²`.
* `hasSum_log_sinh`, `hasSum_order_two_cost`: `Σ_{j≥1} log(1 + x²/j²) = log(sinh(π x)/(π x))` for `x > 0`. So for `T` steps per version
  with `q_j = B/(j n₀)` the order-2 costs of all versions have the sum `T log(sinh(π x)/(π x))`, `x = (B/n₀) √(e^{1/σ²} - 1)`.
* Plan 1, `hockeyStick_constSteps_le`, `exists_budget_constSteps`: a constant number `T` of steps per version, `q_j = B/(j n₀)` and
  `0 < B ≤ n₀` (the planned cohort grows by `n₀` patients per version). One bound `(1/4) e^{-ε} (sinh(π x)/(π x))^T` covers all numbers
  of versions, so for each `δ > 0` there is one `ε` for ever. If `B > n₀`, the first planned rates are above `1` and the theorems on the two plans do
  not apply. Use the rates `min(1, B/(j n₀))` with `hockeyStick_versionRun_le` or `tendsto_hockeyStick_versions`.
* Plan 2, `tendsto_hockeyStick_constEpochs`, `tendsto_hockeyStick_ceilEpochs`: at least `E₀ > 0` epochs per version (`T_j q_j ≥ E₀`)
  with the same rates. Then `Σ_j T_j q_j² ≥ E₀ Σ_j q_j = ∞`, and the curve goes to `1` for the example data.

## A rule for a hospital

Take a fixed `σ > 0`, a fixed `B` and a planned linear growth of the cohort (`q_j = B/(j n₀)`, `0 < B ≤ n₀`). A constant number of steps per
version has a finite total cost. (A version can start from the last version. The bound does not need this.) Without the growth this is not
true: `q_j = 1/2` and `T_j = 1` give an infinite sum. With the linear growth, a constant number of epochs per version has no finite budget for ever in the worst case: for the example
data and an observer of all noisy sums, `δ(ε)` goes to `1`. The growth matters. With constant epochs the sum is about `E₀ Σ_j q_j`, so a plan
with `Σ_j q_j < ∞` (for example a cohort of `j² n₀` patients) has a finite sum, and `hockeyStick_versionRun_le` gives one bound for all
versions. The unit is the patient, so the number of
notes of a patient is not in the bounds: more notes of the same patients do not make the rate `q_j` smaller, but more patients in the plan
do. The rates must come from a public plan. If they come from the real cohort size, the two neighbours can have different rates. These
theorems need equal rates and equal step numbers for both neighbours.

An example, numerical, not in Lean: `n₀ = 10000`, `B = 500`, `σ = 1`, `T = 1000`. The order-2 costs after 1, 10, 100 and 10000 versions
are 4.287, 6.647, 7.013 and 7.056 with constant steps, and the closed form for ever is 7.056. These numbers are Rényi costs of order 2.
They are not values of `ε`.

## The proof

Let `L` be the likelihood ratio of the scalar pair of all steps. It is a product of the factors `1 + q_k f`, where `f` is the likelihood
ratio of `N(1, σ²)` against `N(0, σ²)` minus `1`.

*Lower bound.* For `q ∈ [0, 1]`, the inequality `q f ≤ max f 0` and `E f = 0` give `E √(1 + q f) ≤ 1 - c(σ) q²`. The steps of the example
data are independent, so the affinity `E √L` is at most `exp(-c(σ) Σ q_k²)`. For the event `L > 1` both errors are at most `E √L`.
For the closed form, use only the points `x ≤ 0`. They have the probability `1/2`, and `f ≤ e^{-1/(2σ²)} - 1` there.

*Upper bound.* For adaptive steps, `dpsgd_one_direction` gives the bound by the scalar pair (for `ε ≥ 0` in both directions). Then
`L - K ≤ L²/(4 K)` with `K = e^ε`, and `E L² = ∏ (1 + q_k² (e^{1/σ²} - 1))`.

*Closed form.* Euler's product of the sine at the point `i x`.

## Limits

* The lower bound is for the example data and for an observer of all noisy sums. The curve of a given training run can be much smaller,
  and an observer who sees only the published models can learn less.
* The two explicit bounds do not meet, and no theorem here says that one of them is sharp. The constants differ by a factor of at least `8`:
  `c(σ) ≤ (e^{1/σ²} - 1)/8`, because the denominator in `affinityConst` is at least `4` (not in Lean). Numerical, not in Lean:
  `c(1) ≈ 0.0908` and `e - 1 ≈ 1.718`.
* The exact worst-case curve for a finite number of steps of a public plan is known in the library, for `ε ≥ 0` and an observer of all noisy
  sums: it is the curve `removeCurve` of the scalar product pair (`dpsgd_one_direction` and `dpsgd_remove_reached` in
  `DPLean.OneDirection.DPSGD`). The two bounds of this file are explicit estimates of this curve.
* The noise is the same in all versions. A plan that increases `σ` from version to version is not in this file.

## Earlier work

The tool for the infinite sum is the classical affinity argument for product measures (Kakutani, 1948, "On equivalence of infinite product
measures"). The dichotomy is an application of it. The upper bound uses the known second moment of a sampled Gaussian step
(arXiv 1908.10530v1, Section 3.3) and the composition of dominating pairs (arXiv 2106.08567, Theorem 10). Verdict: FOLLOWS EASILY from
these tools; for this use, NOT FOUND in our search. Finite budgets for endless training are PARTLY KNOWN: they exist in other settings. arXiv 1909.01502 (Sage) counts the
budget for each data block: a block is retired when its budget is used, so it does not stay in all later versions. arXiv 2203.03594 releases a
model at each time for ever with a constant `ε` for each data point, by output perturbation and a geometric sum of costs. arXiv 1803.06416 runs
private analyses again on a growing database with decreasing budgets. arXiv 2207.12831v1 (Definition 3) asks for one fixed `ε` for all model
releases on a growing sequence of tasks. We found no dichotomy in the sum `Σ_j T_j q_j²` and no lower bound for
DP-SGD versions in these works.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean.RepeatedVersions

/-! ### One step: the likelihood ratio -/

/-- For `σ > 0`: the likelihood ratio of `N(1, σ²)` against `N(0, σ²)`. -/
noncomputable def shiftRatio (σ : ℝ≥0) (x : ℝ) : ℝ := Real.exp ((x - 1 / 2) / (σ : ℝ) ^ 2)

/-- For `σ > 0` and `q ∈ [0, 1]`: the likelihood ratio of one sampled step with the rate `q`, `1 - q + q * shiftRatio σ x`. -/
noncomputable def rateRatio (σ : ℝ≥0) (q x : ℝ) : ℝ := 1 - q + q * shiftRatio σ x

/-- The constant of the lower bound: `c(σ) = (1/2) E [f² / (1 + √(1 + max f 0))²]`, where `f` is the likelihood ratio of
`N(1, σ²)` against `N(0, σ²)` minus `1`, and the mean is for `N(0, σ²)`. This meaning needs `σ > 0`. -/
noncomputable def affinityConst (σ : ℝ≥0) : ℝ :=
  1 / 2 * ∫ x, (shiftRatio σ x - 1) ^ 2 / (1 + √(1 + max (shiftRatio σ x - 1) 0)) ^ 2 ∂(gaussianReal 0 (σ ^ 2))

variable {σ : ℝ≥0}

@[fun_prop]
private lemma measurable_shiftRatio : Measurable (shiftRatio σ) := by unfold shiftRatio; fun_prop

@[fun_prop]
private lemma measurable_rateRatio (q : ℝ) : Measurable (rateRatio σ q) := by unfold rateRatio; fun_prop

private lemma shiftRatio_pos (x : ℝ) : 0 < shiftRatio σ x := Real.exp_pos _

private lemma rateRatio_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (x : ℝ) : 0 ≤ rateRatio σ q x := by
  have := mul_nonneg h0 (shiftRatio_pos (σ := σ) x).le
  unfold rateRatio; linarith

private lemma gaussianReal_one_eq (hσ : σ ≠ 0) :
    gaussianReal 1 (σ ^ 2) = (gaussianReal 0 (σ ^ 2)).withDensity fun x => ENNReal.ofReal (shiftRatio σ x) := by
  have hv : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hs : (σ : ℝ) ≠ 0 := by exact_mod_cast hσ
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  ext x
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, shiftRatio]
  rw [mul_assoc (_)⁻¹, ← Real.exp_add]
  congr 2
  push_cast
  field_simp
  ring

/-- The remove pair of one step has the density `rateRatio`. -/
private lemma pairP_eq (hσ : σ ≠ 0) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    pairP (ENNReal.ofReal q) 1 σ
      = (gaussianReal 0 (σ ^ 2)).withDensity fun x => ENNReal.ofReal (rateRatio σ q x) := by
  have hm : Measurable fun x => ENNReal.ofReal (shiftRatio σ x) := by fun_prop
  have e : (fun x => ENNReal.ofReal (rateRatio σ q x))
      = (fun _ => ENNReal.ofReal (1 - q)) + ENNReal.ofReal q • fun x => ENNReal.ofReal (shiftRatio σ x) := by
    ext x
    rw [rateRatio, ENNReal.ofReal_add (by linarith) (mul_nonneg h0 (shiftRatio_pos x).le), ENNReal.ofReal_mul h0]
    simp
  rw [e, withDensity_add_left measurable_const, withDensity_const, withDensity_smul _ hm, ← gaussianReal_one_eq hσ,
    pairP, mix, ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one]

private lemma shiftRatio_eq (x : ℝ) :
    shiftRatio σ x = Real.exp (-(1 / (2 * (σ : ℝ) ^ 2))) * Real.exp (1 / (σ : ℝ) ^ 2 * x) := by
  rw [shiftRatio, ← Real.exp_add]; congr 1; ring

private lemma shiftRatio_sq_eq (x : ℝ) :
    shiftRatio σ x ^ 2 = Real.exp (-(1 / (σ : ℝ) ^ 2)) * Real.exp (2 / (σ : ℝ) ^ 2 * x) := by
  rw [shiftRatio, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring

private lemma integrable_shiftRatio : Integrable (shiftRatio σ) (gaussianReal 0 (σ ^ 2)) := by
  rw [show shiftRatio σ = _ from funext shiftRatio_eq]
  exact (integrable_exp_mul_gaussianReal _).const_mul _

private lemma integrable_shiftRatio_sq : Integrable (fun x => shiftRatio σ x ^ 2) (gaussianReal 0 (σ ^ 2)) := by
  simp only [shiftRatio_sq_eq]
  exact (integrable_exp_mul_gaussianReal _).const_mul _

private lemma integral_exp_mul (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂(gaussianReal 0 (σ ^ 2)) = Real.exp ((σ : ℝ) ^ 2 * t ^ 2 / 2) := by
  have h := mgf_gaussianReal (p := gaussianReal 0 (σ ^ 2)) (X := id) (μ := 0) (v := σ ^ 2) HasLaw.id t
  simpa [mgf] using h

private lemma integral_shiftRatio (hσ : σ ≠ 0) : ∫ x, shiftRatio σ x ∂(gaussianReal 0 (σ ^ 2)) = 1 := by
  have hs : (σ : ℝ) ≠ 0 := by exact_mod_cast hσ
  simp only [shiftRatio_eq]
  rw [integral_const_mul, integral_exp_mul, ← Real.exp_add, Real.exp_eq_one_iff]
  field_simp; ring

private lemma integral_shiftRatio_sq (hσ : σ ≠ 0) :
    ∫ x, shiftRatio σ x ^ 2 ∂(gaussianReal 0 (σ ^ 2)) = Real.exp (1 / (σ : ℝ) ^ 2) := by
  have hs : (σ : ℝ) ≠ 0 := by exact_mod_cast hσ
  simp only [shiftRatio_sq_eq]
  rw [integral_const_mul, integral_exp_mul, ← Real.exp_add]
  congr 1
  field_simp; ring

private lemma integrable_rateRatio (q : ℝ) : Integrable (rateRatio σ q) (gaussianReal 0 (σ ^ 2)) :=
  (integrable_const _).add (integrable_shiftRatio.const_mul q)

private lemma rateRatio_sq (q x : ℝ) : rateRatio σ q x ^ 2
    = (1 - q) ^ 2 + 2 * (1 - q) * q * shiftRatio σ x + q ^ 2 * shiftRatio σ x ^ 2 := by
  unfold rateRatio; ring

private lemma integrable_rateRatio_sq (q : ℝ) :
    Integrable (fun x => rateRatio σ q x ^ 2) (gaussianReal 0 (σ ^ 2)) := by
  simp only [rateRatio_sq]
  exact ((integrable_const _).add (integrable_shiftRatio.const_mul _)).add (integrable_shiftRatio_sq.const_mul _)

/-- **The second moment of one step** (an equality): `1 + q² (e^{1/σ²} - 1)`. -/
theorem integral_rateRatio_sq (hσ : σ ≠ 0) (q : ℝ) :
    ∫ x, rateRatio σ q x ^ 2 ∂(gaussianReal 0 (σ ^ 2)) = 1 + q ^ 2 * (Real.exp (1 / (σ : ℝ) ^ 2) - 1) := by
  simp only [rateRatio_sq]
  have i1 : Integrable (fun x => 2 * (1 - q) * q * shiftRatio σ x) (gaussianReal 0 (σ ^ 2)) :=
    integrable_shiftRatio.const_mul _
  have i2 : Integrable (fun x => (1 - q) ^ 2 + 2 * (1 - q) * q * shiftRatio σ x) (gaussianReal 0 (σ ^ 2)) :=
    (integrable_const _).add i1
  rw [integral_add i2 (integrable_shiftRatio_sq.const_mul _), integral_add (integrable_const _) i1, integral_const_mul, integral_const_mul,
    integral_shiftRatio hσ, integral_shiftRatio_sq hσ]
  simp
  ring

/-! ### One step: the Hellinger affinity -/

private lemma affinity_integrand_le (x : ℝ) :
    (shiftRatio σ x - 1) ^ 2 / (1 + √(1 + max (shiftRatio σ x - 1) 0)) ^ 2 ≤ (shiftRatio σ x - 1) ^ 2 := by
  refine div_le_self (sq_nonneg _) ?_
  nlinarith [Real.sqrt_nonneg (1 + max (shiftRatio σ x - 1) 0)]

private lemma integrable_affinity_integrand :
    Integrable (fun x => (shiftRatio σ x - 1) ^ 2 / (1 + √(1 + max (shiftRatio σ x - 1) 0)) ^ 2)
      (gaussianReal 0 (σ ^ 2)) := by
  have h : Integrable (fun x => (shiftRatio σ x - 1) ^ 2) (gaussianReal 0 (σ ^ 2)) := by
    have e : ∀ x, (shiftRatio σ x - 1) ^ 2 = shiftRatio σ x ^ 2 - 2 * shiftRatio σ x + 1 := fun x => by ring
    simp only [e]
    exact (integrable_shiftRatio_sq.sub (integrable_shiftRatio.const_mul 2)).add (integrable_const _)
  refine h.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact affinity_integrand_le x

/-- The pointwise bound: `√l ≤ 1 + q f / 2 - q² h / 2`, with `l = 1 + q f`. -/
private lemma sqrt_rateRatio_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (x : ℝ) :
    √(rateRatio σ q x) ≤ 1 + q / 2 * (shiftRatio σ x - 1)
      - q ^ 2 / 2 * ((shiftRatio σ x - 1) ^ 2 / (1 + √(1 + max (shiftRatio σ x - 1) 0)) ^ 2) := by
  set f := shiftRatio σ x - 1 with hf
  have hl : rateRatio σ q x = 1 + q * f := by rw [rateRatio, hf]; ring
  have hl0 : 0 ≤ 1 + q * f := hl ▸ rateRatio_nonneg h0 h1 x
  rw [hl]
  set s := √(1 + q * f) with hs
  set m := √(1 + max f 0) with hm
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 + q * f := Real.sq_sqrt hl0
  have hsm : s ≤ m := by
    refine Real.sqrt_le_sqrt ?_
    have : q * f ≤ max f 0 := by
      rcases le_total 0 f with h | h
      · rw [max_eq_left h]; nlinarith
      · rw [max_eq_right h]; nlinarith
    linarith
  have key : q ^ 2 * (f ^ 2 / (1 + m) ^ 2) ≤ (1 - s) ^ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have e : q ^ 2 * f ^ 2 = (1 - s) ^ 2 * (1 + s) ^ 2 := by
      have : q * f = s ^ 2 - 1 := by linarith
      calc q ^ 2 * f ^ 2 = (q * f) ^ 2 := by ring
        _ = _ := by rw [this]; ring
    rw [e]; gcongr
  nlinarith

private lemma integral_sqrt_rateRatio_le (hσ : σ ≠ 0) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ∫ x, √(rateRatio σ q x) ∂(gaussianReal 0 (σ ^ 2)) ≤ 1 - affinityConst σ * q ^ 2 := by
  have i0 : Integrable (fun x => q / 2 * (shiftRatio σ x - 1)) (gaussianReal 0 (σ ^ 2)) :=
    (integrable_shiftRatio.sub (integrable_const _)).const_mul _
  have i1 : Integrable (fun x => 1 + q / 2 * (shiftRatio σ x - 1)) (gaussianReal 0 (σ ^ 2)) :=
    (integrable_const _).add i0
  have i2 := (integrable_affinity_integrand (σ := σ)).const_mul (q ^ 2 / 2)
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => Real.sqrt_nonneg _) (i1.sub i2)
    (ae_of_all _ fun x => sqrt_rateRatio_le h0 h1 x)).trans (le_of_eq ?_)
  simp only [Pi.sub_apply]
  rw [integral_sub i1 i2, integral_add (integrable_const _) i0, integral_const_mul, integral_const_mul,
    integral_sub integrable_shiftRatio (integrable_const _), integral_shiftRatio hσ, affinityConst]
  simp
  ring

private lemma lintegral_sqrt_rateRatio_le (hσ : σ ≠ 0) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ∫⁻ x, ENNReal.ofReal √(rateRatio σ q x) ∂(gaussianReal 0 (σ ^ 2))
      ≤ ENNReal.ofReal (Real.exp (-(affinityConst σ * q ^ 2))) := by
  have hi : Integrable (fun x => √(rateRatio σ q x)) (gaussianReal 0 (σ ^ 2)) := by
    refine ((integrable_const 1).add (integrable_rateRatio q)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h := rateRatio_nonneg (σ := σ) h0 h1 x
    simp only [Pi.add_apply]
    nlinarith [Real.sq_sqrt h, sq_nonneg (√(rateRatio σ q x) - 1)]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((integral_sqrt_rateRatio_le hσ h0 h1).trans ?_)
  linarith [Real.add_one_le_exp (-(affinityConst σ * q ^ 2))]

/-- The centred noise has the probability at least `1/2` for `x ≤ 0`. -/
private lemma half_le_gaussianReal_Iic : (1 / 2 : ℝ) ≤ (gaussianReal 0 (σ ^ 2)).real (Iic 0) := by
  have h1 : (gaussianReal 0 (σ ^ 2)).real (Iic 0) = (gaussianReal 0 (σ ^ 2)).real (Ici 0) := by
    have h := gaussianReal_map_neg (μ := 0) (v := σ ^ 2)
    rw [neg_zero] at h
    conv_lhs => rw [← h]
    rw [map_measureReal_apply measurable_neg measurableSet_Iic]
    congr 1; ext x; simp
  have h2 : (1 : ℝ) ≤ (gaussianReal 0 (σ ^ 2)).real (Iic 0) + (gaussianReal 0 (σ ^ 2)).real (Ici 0) := by
    have h := measureReal_union_le (μ := gaussianReal 0 (σ ^ 2)) (Iic (0 : ℝ)) (Ici 0)
    rwa [Iic_union_Ici, probReal_univ] at h
  linarith

/-- **A closed form below the constant**: `(1 - e^{-1/(2σ²)})² / 16 ≤ c(σ)`. -/
theorem le_affinityConst (σ : ℝ≥0) :
    (1 - Real.exp (-(1 / (2 * (σ : ℝ) ^ 2)))) ^ 2 / 16 ≤ affinityConst σ := by
  set a := 1 - Real.exp (-(1 / (2 * (σ : ℝ) ^ 2))) with ha
  have ha0 : 0 ≤ a := by
    have : Real.exp (-(1 / (2 * (σ : ℝ) ^ 2))) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    linarith
  have key : ∀ x, (Iic (0 : ℝ)).indicator (fun _ => a ^ 2 / 4) x
      ≤ (shiftRatio σ x - 1) ^ 2 / (1 + √(1 + max (shiftRatio σ x - 1) 0)) ^ 2 := fun x => by
    by_cases hx : x ≤ 0
    · rw [indicator_of_mem (show x ∈ Iic (0 : ℝ) from hx)]
      have h : shiftRatio σ x ≤ 1 - a := by
        rw [ha, sub_sub_cancel, shiftRatio_eq]
        refine mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.2 ?_)
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hx
      rw [max_eq_right (by linarith), add_zero, Real.sqrt_one]
      norm_num
      gcongr ?_ / 4
      nlinarith
    · rw [indicator_of_notMem (show x ∉ Iic (0 : ℝ) from hx)]
      positivity
  have h := integral_mono (μ := gaussianReal 0 (σ ^ 2)) ((integrable_const (a ^ 2 / 4)).indicator measurableSet_Iic)
    integrable_affinity_integrand key
  rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul] at h
  have h2 := mul_le_mul_of_nonneg_right (half_le_gaussianReal_Iic (σ := σ)) (by positivity : 0 ≤ a ^ 2 / 4)
  rw [affinityConst]
  linarith

theorem affinityConst_pos (hσ : σ ≠ 0) : 0 < affinityConst σ := by
  have hs : 0 < (σ : ℝ) := by exact_mod_cast pos_iff_ne_zero.2 hσ
  refine lt_of_lt_of_le ?_ (le_affinityConst σ)
  have : Real.exp (-(1 / (2 * (σ : ℝ) ^ 2))) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity))
  have : 0 < 1 - Real.exp (-(1 / (2 * (σ : ℝ) ^ 2))) := by linarith
  positivity

/-! ### Many steps: product laws -/

/-- The law of the noise of `n` steps: independent `N(0, σ²)` coordinates. -/
private noncomputable abbrev noise (σ : ℝ≥0) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => gaussianReal 0 (σ ^ 2)

/-- The law of the dominating pair of `n` steps with the rates `q 0, …, q (n - 1)`. -/
private noncomputable abbrev signal (σ : ℝ≥0) (q : ℕ → ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun t : Fin n => pairP (ENNReal.ofReal (q t)) 1 σ

/-- The likelihood ratio of `n` steps. -/
private noncomputable def prodRatio (σ : ℝ≥0) (q : ℕ → ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∏ t : Fin n, rateRatio σ (q t) (x t)

@[fun_prop]
private lemma measurable_prodRatio (q : ℕ → ℝ) (n : ℕ) : Measurable (prodRatio σ q n) := by
  unfold prodRatio
  exact Finset.measurable_fun_prod _ fun t _ => (measurable_rateRatio _).comp (measurable_pi_apply t)

private lemma prodRatio_nonneg {q : ℕ → ℝ} (h0 : ∀ k, 0 ≤ q k) (h1 : ∀ k, q k ≤ 1) (n : ℕ) (x : Fin n → ℝ) :
    0 ≤ prodRatio σ q n x := Finset.prod_nonneg fun t _ => rateRatio_nonneg (h0 t) (h1 t) _

private lemma ofReal_le_one {q : ℕ → ℝ} (h1 : ∀ k, q k ≤ 1) (k : ℕ) : ENNReal.ofReal (q k) ≤ 1 :=
  ENNReal.ofReal_le_one.2 (h1 k)

private lemma signal_eq (hσ : σ ≠ 0) {q : ℕ → ℝ} (h0 : ∀ k, 0 ≤ q k) (h1 : ∀ k, q k ≤ 1) (n : ℕ) :
    signal σ q n = (noise σ n).withDensity fun x => ENNReal.ofReal (prodRatio σ q n x) := by
  have := fun k => SGD.isProbabilityMeasure_pairP (ofReal_le_one h1 k) 1 σ
  refine Measure.pi_eq fun s hs => ?_
  have hX : ∀ t : Fin n, Measurable ((s t).indicator fun x => ENNReal.ofReal (rateRatio σ (q t) x)) := fun t =>
    (measurable_rateRatio _).ennreal_ofReal.indicator (hs t)
  have e : ∀ x : Fin n → ℝ, (univ.pi s).indicator (fun x => ENNReal.ofReal (prodRatio σ q n x)) x
      = ∏ t, (s t).indicator (fun x => ENNReal.ofReal (rateRatio σ (q t) x)) (x t) := fun x => by
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx, prodRatio, ENNReal.ofReal_prod_of_nonneg fun (t : Fin n) _ => rateRatio_nonneg (h0 t) (h1 t) _]
      exact Finset.prod_congr rfl fun t _ => by rw [indicator_of_mem (hx t (mem_univ t))]
    · rw [indicator_of_notMem hx]
      obtain ⟨t, ht⟩ : ∃ t, x t ∉ s t := by simpa using hx
      exact (Finset.prod_eq_zero (Finset.mem_univ t) (indicator_of_notMem ht _)).symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs),
    lintegral_congr e, lintegral_pi_prod _ hX]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [pairP_eq hσ (h0 t) (h1 t), withDensity_apply _ (hs t), ← lintegral_indicator (hs t)]

/-- Affinities multiply: the affinity of `n` steps is at most `exp (-c(σ) Σ q_k²)`. -/
private lemma lintegral_sqrt_prodRatio_le (hσ : σ ≠ 0) {q : ℕ → ℝ} (h0 : ∀ k, 0 ≤ q k) (h1 : ∀ k, q k ≤ 1) (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal √(prodRatio σ q n x) ∂(noise σ n)
      ≤ ENNReal.ofReal (Real.exp (-(affinityConst σ * ∑ k ∈ Finset.range n, q k ^ 2))) := by
  have e : ∀ x : Fin n → ℝ, ENNReal.ofReal √(prodRatio σ q n x)
      = ∏ t : Fin n, ENNReal.ofReal √(rateRatio σ (q t) (x t)) := fun x => by
    rw [prodRatio, Real.sqrt_prod _ fun (t : Fin n) _ => rateRatio_nonneg (h0 t) (h1 t) _,
      ENNReal.ofReal_prod_of_nonneg fun t _ => Real.sqrt_nonneg _]
  rw [lintegral_congr e, lintegral_pi_prod (fun _ : Fin n => gaussianReal 0 (σ ^ 2))
    (f := fun t x => ENNReal.ofReal √(rateRatio σ (q t) x)) fun t => by fun_prop]
  refine (Finset.prod_le_prod fun (t : Fin n) _ => lintegral_sqrt_rateRatio_le hσ (h0 t) (h1 t)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_prod_of_nonneg fun t _ => (Real.exp_pos _).le, ← Real.exp_sum,
    Fin.sum_univ_eq_sum_range (fun k => -(affinityConst σ * q k ^ 2)) n, Finset.sum_neg_distrib, Finset.mul_sum]

/-- The event "the likelihood ratio is above `1`" has two small errors. -/
private lemma exists_event (hσ : σ ≠ 0) {q : ℕ → ℝ} (h0 : ∀ k, 0 ≤ q k) (h1 : ∀ k, q k ≤ 1) (n : ℕ) :
    ∃ S : Set (Fin n → ℝ), MeasurableSet S ∧
      signal σ q n Sᶜ ≤ ENNReal.ofReal (Real.exp (-(affinityConst σ * ∑ k ∈ Finset.range n, q k ^ 2))) ∧
      noise σ n S ≤ ENNReal.ofReal (Real.exp (-(affinityConst σ * ∑ k ∈ Finset.range n, q k ^ 2))) := by
  have hS : MeasurableSet {x | 1 < prodRatio σ q n x} := measurableSet_lt measurable_const (measurable_prodRatio q n)
  have hA := lintegral_sqrt_prodRatio_le hσ h0 h1 n
  refine ⟨_, hS, le_trans ?_ hA, le_trans ?_ hA⟩
  · rw [signal_eq hσ h0 h1, withDensity_apply _ hS.compl]
    refine (setLIntegral_mono (by fun_prop) fun x hx => ?_).trans (setLIntegral_le_lintegral _ _)
    have hx1 : prodRatio σ q n x ≤ 1 := by simpa using hx
    exact ENNReal.ofReal_le_ofReal
      (Real.le_sqrt_of_sq_le (by nlinarith [prodRatio_nonneg (σ := σ) h0 h1 n x]))
  · rw [← setLIntegral_one]
    refine (setLIntegral_mono (by fun_prop) fun x hx => ?_).trans (setLIntegral_le_lintegral _ _)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_sqrt.2 (le_of_lt hx))

/-- The second moment of `n` steps. -/
private lemma lintegral_prodRatio_sq (hσ : σ ≠ 0) {q : ℕ → ℝ} (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal (prodRatio σ q n x ^ 2) ∂(noise σ n)
      = ENNReal.ofReal (∏ k ∈ Finset.range n, (1 + q k ^ 2 * (Real.exp (1 / (σ : ℝ) ^ 2) - 1))) := by
  have e : ∀ x : Fin n → ℝ, ENNReal.ofReal (prodRatio σ q n x ^ 2)
      = ∏ t : Fin n, ENNReal.ofReal (rateRatio σ (q t) (x t) ^ 2) := fun x => by
    rw [prodRatio, ← Finset.prod_pow, ENNReal.ofReal_prod_of_nonneg fun t _ => sq_nonneg _]
  have hE : 0 ≤ Real.exp (1 / (σ : ℝ) ^ 2) - 1 := by
    have := Real.one_le_exp (show 0 ≤ 1 / (σ : ℝ) ^ 2 by positivity)
    linarith
  rw [lintegral_congr e, lintegral_pi_prod (fun _ : Fin n => gaussianReal 0 (σ ^ 2))
    (f := fun t x => ENNReal.ofReal (rateRatio σ (q t) x ^ 2)) fun t => by fun_prop,
    ← Fin.prod_univ_eq_prod_range (fun k => 1 + q k ^ 2 * (Real.exp (1 / (σ : ℝ) ^ 2) - 1)) n,
    ENNReal.ofReal_prod_of_nonneg fun t _ => by positivity]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [← integral_rateRatio_sq hσ, ofReal_integral_eq_lintegral_ofReal (integrable_rateRatio_sq _)
    (ae_of_all _ fun x => sq_nonneg _)]

/-- `(L - K)⁺ ≤ L² / (4 K)` turns the second moment into a bound on the curve. -/
private lemma hockeyStick_signal_le (hσ : σ ≠ 0) {q : ℕ → ℝ} (h0 : ∀ k, 0 ≤ q k) (h1 : ∀ k, q k ≤ 1) (n : ℕ) (ε : ℝ) :
    hockeyStick ε (signal σ q n) (noise σ n) ≤ ENNReal.ofReal
      (1 / 4 * Real.exp (-ε) * ∏ k ∈ Finset.range n, (1 + q k ^ 2 * (Real.exp (1 / (σ : ℝ) ^ 2) - 1))) := by
  rw [hockeyStick_le_iff, indist_approx_iff]
  intro S hS
  have hc : 0 ≤ 1 / 4 * Real.exp (-ε) := by positivity
  rw [signal_eq hσ h0 h1, withDensity_apply _ hS, ENNReal.ofReal_mul hc, ← lintegral_prodRatio_sq hσ,
    ← lintegral_const_mul _ (by fun_prop), ← setLIntegral_const]
  calc ∫⁻ x in S, ENNReal.ofReal (prodRatio σ q n x) ∂(noise σ n)
      ≤ ∫⁻ x in S, (ENNReal.ofReal (Real.exp ε)
          + ENNReal.ofReal (1 / 4 * Real.exp (-ε)) * ENNReal.ofReal (prodRatio σ q n x ^ 2)) ∂(noise σ n) := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        set L := prodRatio σ q n x
        have e1 : Real.exp (-ε) * Real.exp ε = 1 := by rw [← Real.exp_add]; simp
        have e2 : Real.exp ε + 1 / 4 * Real.exp (-ε) * L ^ 2 - L
            = Real.exp (-ε) * (Real.exp ε - L / 2) ^ 2 := by
          linear_combination (L - Real.exp ε) * e1
        have e3 := mul_nonneg (Real.exp_pos (-ε)).le (sq_nonneg (Real.exp ε - L / 2))
        linarith
    _ = _ := lintegral_add_left measurable_const _
    _ ≤ _ := by gcongr; exact Measure.restrict_le_self

/-! ### The mechanism: DP-SGD with a public plan of rates -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {U : Type*} [Fintype U] [DecidableEq U]

/-- `n` adaptive DP-SGD steps with the public rates `q 0, q 1, …` and the same noise `σ`. The units `U` are patients: one step
includes each patient of `D` with probability `q k`, adds the contributions `g`, and adds `N(0, σ² I)`. The output is the list of
all noisy sums. -/
noncomputable abbrev planRun (q : ℕ → ℝ) (σ : ℝ≥0) (g : ∀ t : ℕ, (Fin t → E) → U → E)
    (hg : ∀ t u, Measurable fun h => g t h u) (n : ℕ) (D : Finset U) : Measure (Fin n → E) :=
  dpsgd (fun k => ENNReal.ofReal (q k)) (fun _ => σ) g hg n D

/-- The example data of the lower bound: the patient `u₀` has the gradient `e` in each step, all other patients have the
gradient `0`. -/
def soloGrad (u₀ : U) (e : E) : ∀ t : ℕ, (Fin t → E) → U → E := fun _ _ u => if u = u₀ then e else 0

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [Fintype U] in
theorem measurable_soloGrad (u₀ : U) (e : E) (t : ℕ) (u : U) :
    Measurable fun h : Fin t → E => soloGrad u₀ e t h u := measurable_const

private lemma sampledStep_solo {q : ℝ≥0∞} (hq : q ≤ 1) {e : E} (he : ‖e‖ = 1) (D : Finset U) {u₀ : U}
    (hu : u₀ ∈ D) :
    (sampledStep q σ D (fun u => if u = u₀ then e else 0)).map (fun x => inner ℝ e x) = pairP q 1 σ ∧
      (sampledStep q σ (D.erase u₀) (fun u => if u = u₀ then e else 0)).map (fun x => inner ℝ e x)
        = gaussianReal 0 (σ ^ 2) := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  have hin : Measurable fun x : E => inner ℝ e x := by fun_prop
  have hz : ∀ b : U → Bool, (∑ u ∈ D.erase u₀ with b u = true, if u = u₀ then e else 0) = 0 := fun b =>
    Finset.sum_eq_zero fun u h => ite_eq_right (Finset.ne_of_mem_erase (Finset.mem_filter.1 h).1)
  constructor
  · have h : (fun x : E => inner ℝ e x) ∘ (fun x => e + x) = (fun y : ℝ => 1 + y) ∘ fun x : E => inner ℝ e x := by
      funext x
      simp [inner_add_right, he]
    rw [sampledStep_eq_bind_mix hq σ D _ hu]
    simp only [hz, zero_add, Measure.map_id', Measure.bind_const, measure_univ, one_smul, ite_true]
    rw [mix_map _ _ _ hin, Measure.map_map hin (by fun_prop), h, ← Measure.map_map (by fun_prop) hin,
      isoGaussian_map_inner σ he, gaussianReal_map_const_add, zero_add, pairP]
  · simp only [sampledStep, hz, zero_add, Measure.map_id', Measure.bind_const, measure_univ, one_smul]
    exact isoGaussian_map_inner σ he

private lemma planRun_solo_map {q : ℕ → ℝ} (h1 : ∀ k, q k ≤ 1) {e : E} (he : ‖e‖ = 1)
    (D : Finset U) {u₀ : U} (hu : u₀ ∈ D) (n : ℕ) :
    (planRun q σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) n D).map (fun y i => inner ℝ e (y i)) = signal σ q n ∧
      (planRun q σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) n (D.erase u₀)).map (fun y i => inner ℝ e (y i))
        = noise σ n := by
  have hf : Measurable fun x : E => inner ℝ e x := by fun_prop
  have hq := ofReal_le_one h1
  have := isMarkovKernel_sgdKernel hq (fun _ => σ) (soloGrad u₀ e) D (measurable_soloGrad u₀ e)
  have := isMarkovKernel_sgdKernel hq (fun _ => σ) (soloGrad u₀ e) (D.erase u₀) (measurable_soloGrad u₀ e)
  have := fun k => SGD.isProbabilityMeasure_pairP (hq k) 1 σ
  exact ⟨SGD.adaptiveRun_map_eq_pi _ hf (fun k => pairP (ENNReal.ofReal (q k)) 1 σ)
      (fun t _ => (sampledStep_solo (hq t) he D hu).1) n,
    SGD.adaptiveRun_map_eq_pi _ hf (fun _ => gaussianReal 0 (σ ^ 2))
      (fun t _ => (sampledStep_solo (hq t) he D hu).2) n⟩

/-! ### The lower bound -/

/-- **Lower bound for each number of steps.** Only the patient `u₀` has a gradient (norm `1`). After `n` steps with the public
rates `q k ∈ [0, 1]`, for each real `ε`, both directions of the curve are at least
`1 - (1 + e^ε) exp(-c(σ) Σ_{k<n} q_k²)`, with `c(σ) = affinityConst σ > 0`. -/
theorem le_hockeyStick_solo (hσ : σ ≠ 0) {q : ℕ → ℝ} (h0 : ∀ k, 0 ≤ q k) (h1 : ∀ k, q k ≤ 1) {e : E} (he : ‖e‖ = 1)
    (D : Finset U) {u₀ : U} (hu : u₀ ∈ D) (n : ℕ) (ε : ℝ) :
    ENNReal.ofReal (1 - (1 + Real.exp ε) * Real.exp (-(affinityConst σ * ∑ k ∈ Finset.range n, q k ^ 2)))
        ≤ hockeyStick ε (planRun q σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) n D)
          (planRun q σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) n (D.erase u₀)) ∧
      ENNReal.ofReal (1 - (1 + Real.exp ε) * Real.exp (-(affinityConst σ * ∑ k ∈ Finset.range n, q k ^ 2)))
        ≤ hockeyStick ε (planRun q σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) n (D.erase u₀))
          (planRun q σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) n D) := by
  obtain ⟨S, hS, hP, hQ⟩ := exists_event hσ h0 h1 n
  obtain ⟨m1, m2⟩ := planRun_solo_map (σ := σ) h1 he D hu n
  have := fun k => SGD.isProbabilityMeasure_pairP (ofReal_le_one h1 k) 1 σ
  have hf : Measurable fun (y : Fin n → E) i => inner ℝ e (y i) := by fun_prop
  constructor
  · refine le_trans ?_ (hockeyStick_map_le ε _ _ hf)
    rw [m1, m2]
    exact LocalSteps.le_hockeyStick_of_errors hS (Real.exp_pos _).le hP hQ ε
  · refine le_trans ?_ (hockeyStick_map_le ε _ _ hf)
    rw [m1, m2]
    exact LocalSteps.le_hockeyStick_of_errors hS.compl (Real.exp_pos _).le (by rwa [compl_compl]) hP ε

/-- The same lower bound with a closed form in place of `c(σ)`: `(1 - e^{-1/(2σ²)})² / 16`. -/
theorem le_hockeyStick_solo_closed (hσ : σ ≠ 0) {q : ℕ → ℝ} (h0 : ∀ k, 0 ≤ q k) (h1 : ∀ k, q k ≤ 1) {e : E}
    (he : ‖e‖ = 1) (D : Finset U) {u₀ : U} (hu : u₀ ∈ D) (n : ℕ) (ε : ℝ) :
    ENNReal.ofReal (1 - (1 + Real.exp ε) *
          Real.exp (-((1 - Real.exp (-(1 / (2 * (σ : ℝ) ^ 2)))) ^ 2 / 16 * ∑ k ∈ Finset.range n, q k ^ 2)))
        ≤ hockeyStick ε (planRun q σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) n D)
          (planRun q σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) n (D.erase u₀)) ∧
      ENNReal.ofReal (1 - (1 + Real.exp ε) *
          Real.exp (-((1 - Real.exp (-(1 / (2 * (σ : ℝ) ^ 2)))) ^ 2 / 16 * ∑ k ∈ Finset.range n, q k ^ 2)))
        ≤ hockeyStick ε (planRun q σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) n (D.erase u₀))
          (planRun q σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) n D) := by
  have hs : 0 ≤ ∑ k ∈ Finset.range n, q k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have h : ENNReal.ofReal (1 - (1 + Real.exp ε) *
        Real.exp (-((1 - Real.exp (-(1 / (2 * (σ : ℝ) ^ 2)))) ^ 2 / 16 * ∑ k ∈ Finset.range n, q k ^ 2)))
      ≤ ENNReal.ofReal (1 - (1 + Real.exp ε) *
        Real.exp (-(affinityConst σ * ∑ k ∈ Finset.range n, q k ^ 2))) := by
    gcongr
    exact le_affinityConst σ
  exact (le_hockeyStick_solo hσ h0 h1 he D hu n ε).imp h.trans h.trans

private lemma hockeyStick_le_one' {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P] (ε : ℝ) :
    hockeyStick ε P Q ≤ 1 :=
  iSup₂_le fun _ _ => tsub_le_self.trans prob_le_one

/-- The limit along a sequence of step numbers `N i` for which the sums of the squared rates go to infinity. -/
private lemma tendsto_solo_aux (hσ : σ ≠ 0) {q : ℕ → ℝ} (h0 : ∀ k, 0 ≤ q k) (h1 : ∀ k, q k ≤ 1) {N : ℕ → ℕ}
    (hsum : Tendsto (fun i => ∑ k ∈ Finset.range (N i), q k ^ 2) atTop atTop) {e : E} (he : ‖e‖ = 1) (D : Finset U)
    {u₀ : U} (hu : u₀ ∈ D) (ε : ℝ) :
    Tendsto (fun i => hockeyStick ε (planRun q σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) (N i) D)
        (planRun q σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) (N i) (D.erase u₀))) atTop (𝓝 1) ∧
      Tendsto (fun i => hockeyStick ε (planRun q σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) (N i) (D.erase u₀))
        (planRun q σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) (N i) D)) atTop (𝓝 1) := by
  have hlow : Tendsto (fun i => ENNReal.ofReal (1 - (1 + Real.exp ε) *
      Real.exp (-(affinityConst σ * ∑ k ∈ Finset.range (N i), q k ^ 2)))) atTop (𝓝 1) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hsum.const_mul_atTop (affinityConst_pos hσ))).const_mul (1 + Real.exp ε)
    have h2 := ENNReal.tendsto_ofReal (h.const_sub 1)
    simpa using h2
  have hP : ∀ n (D' : Finset U), IsProbabilityMeasure
      (planRun q σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) n D') := fun n D' =>
    isProbabilityMeasure_dpsgd (ofReal_le_one h1) _ _ n D'
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun i => (le_hockeyStick_solo hσ h0 h1 he D hu (N i) ε).1) fun _ => hockeyStick_le_one' ε,
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun i => (le_hockeyStick_solo hσ h0 h1 he D hu (N i) ε).2) fun _ => hockeyStick_le_one' ε⟩

/-- **No finite budget, limit form.** If `Σ q_k² = ∞`, then for the data of `soloGrad` and for each real `ε` both directions of
the curve go to `1`. -/
theorem tendsto_hockeyStick_solo (hσ : σ ≠ 0) {q : ℕ → ℝ} (h0 : ∀ k, 0 ≤ q k) (h1 : ∀ k, q k ≤ 1)
    (hdiv : ¬ Summable fun k => q k ^ 2) {e : E} (he : ‖e‖ = 1) (D : Finset U) {u₀ : U} (hu : u₀ ∈ D) (ε : ℝ) :
    Tendsto (fun n => hockeyStick ε (planRun q σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) n D)
        (planRun q σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) n (D.erase u₀))) atTop (𝓝 1) ∧
      Tendsto (fun n => hockeyStick ε (planRun q σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) n (D.erase u₀))
        (planRun q σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) n D)) atTop (𝓝 1) :=
  tendsto_solo_aux hσ h0 h1 (N := id)
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun k => sq_nonneg (q k)).1 hdiv) he D hu ε

/-- **No finite budget, `(ε, δ)` form.** If `Σ q_k² = ∞`, then no pair `(ε, δ)` with `δ < 1` holds for all numbers of steps: for
the data of `soloGrad` it fails in both directions for all large `n`. -/
theorem not_indist_solo (hσ : σ ≠ 0) {q : ℕ → ℝ} (h0 : ∀ k, 0 ≤ q k) (h1 : ∀ k, q k ≤ 1)
    (hdiv : ¬ Summable fun k => q k ^ 2) {e : E} (he : ‖e‖ = 1) (D : Finset U) {u₀ : U} (hu : u₀ ∈ D) (ε : ℝ)
    {δ : ℝ≥0∞} (hδ : δ < 1) :
    ∀ᶠ n in atTop,
      ¬ Indist (Curve.approx ε δ) (planRun q σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) n (D.erase u₀))
          (planRun q σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) n D) ∧
        ¬ Indist (Curve.approx ε δ) (planRun q σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) n D)
          (planRun q σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) n (D.erase u₀)) := by
  obtain ⟨t1, t2⟩ := tendsto_hockeyStick_solo hσ h0 h1 hdiv he D hu ε
  filter_upwards [t1.eventually (lt_mem_nhds hδ), t2.eventually (lt_mem_nhds hδ)] with n a b
  exact ⟨fun h => absurd (hockeyStick_le_iff.2 h) (not_le.2 a), fun h => absurd (hockeyStick_le_iff.2 h) (not_le.2 b)⟩

/-! ### The upper bound -/

/-- **Upper bound, product form.** All data, adaptive contributions, any dimension. The contribution of the patient `u₀` has norm
at most `1`; no bound on the other patients is necessary. For `ε ≥ 0` both directions are at most
`(1/4) e^{-ε} ∏_{k<n} (1 + q_k² (e^{1/σ²} - 1))`. -/
theorem hockeyStick_planRun_le_prod (hσ : σ ≠ 0) {q : ℕ → ℝ} (h0 : ∀ k, 0 ≤ q k) (h1 : ∀ k, q k ≤ 1)
    {g : ∀ t : ℕ, (Fin t → E) → U → E} (hg : ∀ t u, Measurable fun h => g t h u) (D : Finset U) {u₀ : U} (hu : u₀ ∈ D)
    (hC : ∀ t h, ‖g t h u₀‖ ≤ 1) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε (planRun q σ g hg n D) (planRun q σ g hg n (D.erase u₀)) ≤ ENNReal.ofReal
        (1 / 4 * Real.exp (-ε) * ∏ k ∈ Finset.range n, (1 + q k ^ 2 * (Real.exp (1 / (σ : ℝ) ^ 2) - 1))) ∧
      hockeyStick ε (planRun q σ g hg n (D.erase u₀)) (planRun q σ g hg n D) ≤ ENNReal.ofReal
        (1 / 4 * Real.exp (-ε) * ∏ k ∈ Finset.range n, (1 + q k ^ 2 * (Real.exp (1 / (σ : ℝ) ^ 2) - 1))) := by
  have h := dpsgd_one_direction (C := fun _ => 1) (ofReal_le_one h1) (σ := fun _ => σ) (fun _ => hσ) hg n D hu hC hε
  have h2 := hockeyStick_signal_le hσ h0 h1 n ε
  exact ⟨h.1.trans h2, h.2.trans h2⟩

private lemma one_le_exp_inv (σ : ℝ≥0) : 0 ≤ Real.exp (1 / (σ : ℝ) ^ 2) - 1 := by
  have := Real.one_le_exp (show 0 ≤ 1 / (σ : ℝ) ^ 2 by positivity)
  linarith

/-- **Upper bound for all numbers of steps.** If `Σ_{k<n} q_k² ≤ S`, then for all data and `ε ≥ 0` both directions are at most
`(1/4) exp((e^{1/σ²} - 1) S - ε)`. -/
theorem hockeyStick_planRun_le (hσ : σ ≠ 0) {q : ℕ → ℝ} (h0 : ∀ k, 0 ≤ q k) (h1 : ∀ k, q k ≤ 1)
    {g : ∀ t : ℕ, (Fin t → E) → U → E} (hg : ∀ t u, Measurable fun h => g t h u) (D : Finset U) {u₀ : U} (hu : u₀ ∈ D)
    (hC : ∀ t h, ‖g t h u₀‖ ≤ 1) {n : ℕ} {S : ℝ} (hS : ∑ k ∈ Finset.range n, q k ^ 2 ≤ S) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε (planRun q σ g hg n D) (planRun q σ g hg n (D.erase u₀))
        ≤ ENNReal.ofReal (1 / 4 * Real.exp ((Real.exp (1 / (σ : ℝ) ^ 2) - 1) * S - ε)) ∧
      hockeyStick ε (planRun q σ g hg n (D.erase u₀)) (planRun q σ g hg n D)
        ≤ ENNReal.ofReal (1 / 4 * Real.exp ((Real.exp (1 / (σ : ℝ) ^ 2) - 1) * S - ε)) := by
  have hE := one_le_exp_inv σ
  have h : ENNReal.ofReal
        (1 / 4 * Real.exp (-ε) * ∏ k ∈ Finset.range n, (1 + q k ^ 2 * (Real.exp (1 / (σ : ℝ) ^ 2) - 1)))
      ≤ ENNReal.ofReal (1 / 4 * Real.exp ((Real.exp (1 / (σ : ℝ) ^ 2) - 1) * S - ε)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [sub_eq_neg_add _ ε, Real.exp_add, ← mul_assoc]
    gcongr
    refine (Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ =>
      (add_comm _ _).trans_le (Real.add_one_le_exp (q k ^ 2 * (Real.exp (1 / (σ : ℝ) ^ 2) - 1)))).trans ?_
    rw [← Real.exp_sum, ← Finset.sum_mul, mul_comm]
    gcongr
  exact (hockeyStick_planRun_le_prod hσ h0 h1 hg D hu hC n hε).imp (·.trans h) (·.trans h)

/-- The same for a summable plan: one bound covers all numbers of steps `n`. -/
theorem hockeyStick_planRun_le_tsum (hσ : σ ≠ 0) {q : ℕ → ℝ} (h0 : ∀ k, 0 ≤ q k) (h1 : ∀ k, q k ≤ 1)
    (hsum : Summable fun k => q k ^ 2)
    {g : ∀ t : ℕ, (Fin t → E) → U → E} (hg : ∀ t u, Measurable fun h => g t h u) (D : Finset U) {u₀ : U} (hu : u₀ ∈ D)
    (hC : ∀ t h, ‖g t h u₀‖ ≤ 1) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε (planRun q σ g hg n D) (planRun q σ g hg n (D.erase u₀))
        ≤ ENNReal.ofReal (1 / 4 * Real.exp ((Real.exp (1 / (σ : ℝ) ^ 2) - 1) * (∑' k, q k ^ 2) - ε)) ∧
      hockeyStick ε (planRun q σ g hg n (D.erase u₀)) (planRun q σ g hg n D)
        ≤ ENNReal.ofReal (1 / 4 * Real.exp ((Real.exp (1 / (σ : ℝ) ^ 2) - 1) * (∑' k, q k ^ 2) - ε)) :=
  hockeyStick_planRun_le hσ h0 h1 hg D hu hC (hsum.sum_le_tsum _ fun _ _ => sq_nonneg _) hε

/-! ### Versions -/

/-- The number of steps of the versions `0, …, J - 1`, when the version `j` uses `T j` steps. -/
def stepsUpTo (T : ℕ → ℕ) (J : ℕ) : ℕ := ∑ j ∈ Finset.range J, T j

/-- The version of step `k`: the smallest `j` such that the versions `0, …, j` have more than `k` steps. (If no such version
exists, Lean gives `0`. The theorems below use only steps of real versions.) -/
noncomputable def versionOf (T : ℕ → ℕ) (k : ℕ) : ℕ := sInf {j | k < stepsUpTo T (j + 1)}

/-- The rate of step `k`, when each step of the version `j` has the rate `r j`. -/
noncomputable def versionRate (T : ℕ → ℕ) (r : ℕ → ℝ) (k : ℕ) : ℝ := r (versionOf T k)

private lemma stepsUpTo_succ (T : ℕ → ℕ) (J : ℕ) : stepsUpTo T (J + 1) = stepsUpTo T J + T J :=
  Finset.sum_range_succ _ _

private lemma stepsUpTo_mono (T : ℕ → ℕ) : Monotone (stepsUpTo T) :=
  monotone_nat_of_le_succ fun J => by rw [stepsUpTo_succ]; omega

/-- The step `m < T J` of the version `J` has the rate `r J`. -/
theorem versionRate_add (T : ℕ → ℕ) (r : ℕ → ℝ) (J : ℕ) {m : ℕ} (hm : m < T J) :
    versionRate T r (stepsUpTo T J + m) = r J := by
  have hmem : J ∈ {j | stepsUpTo T J + m < stepsUpTo T (j + 1)} := by
    simp only [mem_ofPred_eq, stepsUpTo_succ]; omega
  have h : versionOf T (stepsUpTo T J + m) = J := by
    refine le_antisymm (Nat.sInf_le hmem) (not_lt.1 fun hlt => ?_)
    have h1 : stepsUpTo T J + m < stepsUpTo T (versionOf T (stepsUpTo T J + m) + 1) := Nat.sInf_mem ⟨J, hmem⟩
    have h2 := stepsUpTo_mono T (Nat.succ_le_of_lt hlt)
    simp only [Nat.succ_eq_add_one] at h2
    omega
  rw [versionRate, h]

private lemma sum_versionRate (T : ℕ → ℕ) (r : ℕ → ℝ) (J : ℕ) :
    ∑ k ∈ Finset.range (stepsUpTo T J), versionRate T r k ^ 2 = ∑ j ∈ Finset.range J, T j * r j ^ 2 := by
  induction J with
  | zero => simp [stepsUpTo]
  | succ J ih =>
    rw [stepsUpTo_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_congr rfl fun m hm => by rw [versionRate_add T r J (Finset.mem_range.1 hm)]]
    simp

private lemma prod_versionRate (T : ℕ → ℕ) (r : ℕ → ℝ) (c : ℝ) (J : ℕ) :
    ∏ k ∈ Finset.range (stepsUpTo T J), (1 + versionRate T r k ^ 2 * c)
      = ∏ j ∈ Finset.range J, (1 + r j ^ 2 * c) ^ T j := by
  induction J with
  | zero => simp [stepsUpTo]
  | succ J ih =>
    rw [stepsUpTo_succ, Finset.prod_range_add, ih, Finset.prod_range_succ]
    congr 1
    rw [Finset.prod_congr rfl fun m hm => by rw [versionRate_add T r J (Finset.mem_range.1 hm)]]
    simp

/-- All noisy sums of the versions `0, …, J - 1`. The version `j` makes `T j` adaptive DP-SGD steps with the public rate `r j`. The
contributions `g` can depend on all earlier noisy sums, also on those of earlier versions. -/
noncomputable abbrev versionRun (T : ℕ → ℕ) (r : ℕ → ℝ) (σ : ℝ≥0) (g : ∀ t : ℕ, (Fin t → E) → U → E)
    (hg : ∀ t u, Measurable fun h => g t h u) (J : ℕ) (D : Finset U) : Measure (Fin (stepsUpTo T J) → E) :=
  planRun (versionRate T r) σ g hg (stepsUpTo T J) D

/-- **Lower bound after `J` versions**, for the data of `soloGrad`, in both directions. -/
theorem le_hockeyStick_versions (hσ : σ ≠ 0) (T : ℕ → ℕ) {r : ℕ → ℝ} (h0 : ∀ j, 0 ≤ r j) (h1 : ∀ j, r j ≤ 1) {e : E}
    (he : ‖e‖ = 1) (D : Finset U) {u₀ : U} (hu : u₀ ∈ D) (J : ℕ) (ε : ℝ) :
    ENNReal.ofReal (1 - (1 + Real.exp ε) * Real.exp (-(affinityConst σ * ∑ j ∈ Finset.range J, T j * r j ^ 2)))
        ≤ hockeyStick ε (versionRun T r σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) J D)
          (versionRun T r σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) J (D.erase u₀)) ∧
      ENNReal.ofReal (1 - (1 + Real.exp ε) * Real.exp (-(affinityConst σ * ∑ j ∈ Finset.range J, T j * r j ^ 2)))
        ≤ hockeyStick ε (versionRun T r σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) J (D.erase u₀))
          (versionRun T r σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) J D) := by
  rw [← sum_versionRate]
  exact le_hockeyStick_solo hσ (fun _ => h0 _) (fun _ => h1 _) he D hu _ ε

/-- **No finite budget for all versions**: if `Σ_j T_j r_j² = ∞`, then for the data of `soloGrad` and each real `ε` both directions
of the curve go to `1` when the number of versions grows. -/
theorem tendsto_hockeyStick_versions (hσ : σ ≠ 0) (T : ℕ → ℕ) {r : ℕ → ℝ} (h0 : ∀ j, 0 ≤ r j) (h1 : ∀ j, r j ≤ 1)
    (hdiv : ¬ Summable fun j => (T j : ℝ) * r j ^ 2) {e : E} (he : ‖e‖ = 1) (D : Finset U) {u₀ : U} (hu : u₀ ∈ D)
    (ε : ℝ) :
    Tendsto (fun J => hockeyStick ε (versionRun T r σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) J D)
        (versionRun T r σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) J (D.erase u₀))) atTop (𝓝 1) ∧
      Tendsto (fun J => hockeyStick ε (versionRun T r σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) J (D.erase u₀))
        (versionRun T r σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) J D)) atTop (𝓝 1) := by
  refine tendsto_solo_aux hσ (q := versionRate T r) (fun _ => h0 _) (fun _ => h1 _) (N := stepsUpTo T) ?_ he D hu ε
  simp only [sum_versionRate]
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg fun j => by positivity).1 hdiv

/-- **Upper bound after `J` versions**: all data, adaptive contributions, `ε ≥ 0`, both directions. -/
theorem hockeyStick_versionRun_le (hσ : σ ≠ 0) (T : ℕ → ℕ) {r : ℕ → ℝ} (h0 : ∀ j, 0 ≤ r j) (h1 : ∀ j, r j ≤ 1)
    {g : ∀ t : ℕ, (Fin t → E) → U → E} (hg : ∀ t u, Measurable fun h => g t h u) (D : Finset U) {u₀ : U} (hu : u₀ ∈ D)
    (hC : ∀ t h, ‖g t h u₀‖ ≤ 1) {J : ℕ} {S : ℝ} (hS : ∑ j ∈ Finset.range J, T j * r j ^ 2 ≤ S) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε (versionRun T r σ g hg J D) (versionRun T r σ g hg J (D.erase u₀))
        ≤ ENNReal.ofReal (1 / 4 * Real.exp ((Real.exp (1 / (σ : ℝ) ^ 2) - 1) * S - ε)) ∧
      hockeyStick ε (versionRun T r σ g hg J (D.erase u₀)) (versionRun T r σ g hg J D)
        ≤ ENNReal.ofReal (1 / 4 * Real.exp ((Real.exp (1 / (σ : ℝ) ^ 2) - 1) * S - ε)) :=
  hockeyStick_planRun_le hσ (fun _ => h0 _) (fun _ => h1 _) hg D hu hC ((sum_versionRate T r J).trans_le hS) hε

/-! ### The closed form for linear cohort growth -/

/-- Euler's product for the hyperbolic sine: `∏_{j≥1} (1 + x²/j²) = sinh(π x) / (π x)`. -/
theorem tendsto_prod_sinh {x : ℝ} (hx : 0 < x) :
    Tendsto (fun J => ∏ j ∈ Finset.range J, (1 + x ^ 2 / ((j : ℝ) + 1) ^ 2)) atTop
      (𝓝 (Real.sinh (Real.pi * x) / (Real.pi * x))) := by
  have hne : Real.pi * x ≠ 0 := (mul_pos Real.pi_pos hx).ne'
  have h := Complex.tendsto_euler_sin_prod (x * Complex.I)
  have e1 : Complex.sin (Real.pi * (x * Complex.I)) = (Real.sinh (Real.pi * x) : ℝ) * Complex.I := by
    rw [← mul_assoc, Complex.sin_mul_I]; push_cast; rfl
  have e2 : ∀ J : ℕ, (Real.pi : ℂ) * (x * Complex.I) *
      ∏ j ∈ Finset.range J, ((1 : ℂ) - (x * Complex.I) ^ 2 / ((j : ℂ) + 1) ^ 2)
      = ((Real.pi * x * ∏ j ∈ Finset.range J, (1 + x ^ 2 / ((j : ℝ) + 1) ^ 2) : ℝ) : ℂ) * Complex.I := fun J => by
    have : ∀ j : ℕ, (1 : ℂ) - (x * Complex.I) ^ 2 / ((j : ℂ) + 1) ^ 2 = 1 + (x : ℂ) ^ 2 / ((j : ℂ) + 1) ^ 2 := fun j => by
      rw [mul_pow, Complex.I_sq]; ring
    simp only [this]
    push_cast
    ring
  rw [e1] at h
  simp only [e2] at h
  have h2 := (Complex.continuous_im.tendsto _).comp h
  simp only [Function.comp_def, Complex.im_ofReal_mul, Complex.I_im, mul_one] at h2
  have h3 := h2.div_const (Real.pi * x)
  refine h3.congr fun J => ?_
  field_simp

/-- **The closed form**: `Σ_{j≥1} log(1 + x²/j²) = log(sinh(π x) / (π x))` for `x > 0` (the index `j` of Lean starts at `0`). -/
theorem hasSum_log_sinh {x : ℝ} (hx : 0 < x) :
    HasSum (fun j : ℕ => Real.log (1 + x ^ 2 / ((j : ℝ) + 1) ^ 2))
      (Real.log (Real.sinh (Real.pi * x) / (Real.pi * x))) := by
  have hpos : 0 < Real.pi * x := mul_pos Real.pi_pos hx
  rw [hasSum_iff_tendsto_nat_of_nonneg fun j => Real.log_nonneg (by linarith [show 0 ≤ x ^ 2 / ((j : ℝ) + 1) ^ 2 by positivity])]
  refine ((tendsto_prod_sinh hx).log (div_pos (Real.sinh_pos_iff.2 hpos) hpos).ne').congr fun J => ?_
  exact Real.log_prod fun j _ => by positivity

/-- The planned rate of the version `j` (from `0`) for a cohort that grows by `n₀` patients per version: `B / ((j + 1) n₀)`. -/
noncomputable def linearRate (B n₀ : ℝ) (j : ℕ) : ℝ := B / ((j + 1) * n₀)

private lemma linearRate_nonneg {B n₀ : ℝ} (hB : 0 ≤ B) (hn : 0 < n₀) (j : ℕ) : 0 ≤ linearRate B n₀ j := by
  unfold linearRate; positivity

private lemma linearRate_le_one {B n₀ : ℝ} (hn : 0 < n₀) (hBn : B ≤ n₀) (j : ℕ) : linearRate B n₀ j ≤ 1 := by
  unfold linearRate
  rw [div_le_one (by positivity)]
  nlinarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]

/-- The parameter `x = (B / n₀) √(e^{1/σ²} - 1)` of the closed form. -/
noncomputable def growthParam (σ : ℝ≥0) (B n₀ : ℝ) : ℝ := B / n₀ * √(Real.exp (1 / (σ : ℝ) ^ 2) - 1)

private lemma growthParam_pos (hσ : σ ≠ 0) {B n₀ : ℝ} (hB : 0 < B) (hn : 0 < n₀) : 0 < growthParam σ B n₀ := by
  have hs : 0 < (σ : ℝ) := by exact_mod_cast pos_iff_ne_zero.2 hσ
  have h := Real.one_lt_exp_iff.2 (show 0 < 1 / (σ : ℝ) ^ 2 by positivity)
  exact mul_pos (div_pos hB hn) (Real.sqrt_pos.2 (by linarith))

private lemma linearRate_sq_mul (B n₀ : ℝ) (j : ℕ) :
    linearRate B n₀ j ^ 2 * (Real.exp (1 / (σ : ℝ) ^ 2) - 1) = growthParam σ B n₀ ^ 2 / ((j : ℝ) + 1) ^ 2 := by
  rw [growthParam, mul_pow, Real.sq_sqrt (one_le_exp_inv σ), linearRate, mul_comm ((j : ℝ) + 1), ← div_div, div_pow]
  ring

/-- **The order-2 cost of all versions together** (constant number `T` of steps per version, rates `B / (j n₀)`, `j ≥ 1`):
`Σ_j T log(1 + q_j² (e^{1/σ²} - 1)) = T log(sinh(π x)/(π x))` with `x = growthParam σ B n₀`. The equality holds for all `B, n₀, σ > 0`. It is
a cost of sampled steps only if `B ≤ n₀`, because then all rates are at most `1`. -/
theorem hasSum_order_two_cost (hσ : σ ≠ 0) (T : ℕ) {B n₀ : ℝ} (hB : 0 < B) (hn : 0 < n₀) :
    HasSum (fun j => T * Real.log (∫ x, rateRatio σ (linearRate B n₀ j) x ^ 2 ∂(gaussianReal 0 (σ ^ 2))))
      (T * Real.log (Real.sinh (Real.pi * growthParam σ B n₀) / (Real.pi * growthParam σ B n₀))) := by
  simp only [integral_rateRatio_sq hσ, linearRate_sq_mul]
  exact (hasSum_log_sinh (growthParam_pos hσ hB hn)).mul_left _

/-! ### The two plans -/

/-- **Plan 1: a constant number `T` of steps per version, linear cohort growth.** One bound covers all numbers of versions `J`:
all data, adaptive contributions, `ε ≥ 0`, both directions. The bound is `(1/4) e^{-ε} (sinh(π x)/(π x))^T` with
`x = (B/n₀) √(e^{1/σ²} - 1)`. -/
theorem hockeyStick_constSteps_le (hσ : σ ≠ 0) (T : ℕ) {B n₀ : ℝ} (hB : 0 < B) (hBn : B ≤ n₀)
    {g : ∀ t : ℕ, (Fin t → E) → U → E} (hg : ∀ t u, Measurable fun h => g t h u) (D : Finset U) {u₀ : U} (hu : u₀ ∈ D)
    (hC : ∀ t h, ‖g t h u₀‖ ≤ 1) (J : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε (versionRun (fun _ => T) (linearRate B n₀) σ g hg J D)
        (versionRun (fun _ => T) (linearRate B n₀) σ g hg J (D.erase u₀)) ≤ ENNReal.ofReal (1 / 4 * Real.exp (-ε) *
          (Real.sinh (Real.pi * growthParam σ B n₀) / (Real.pi * growthParam σ B n₀)) ^ T) ∧
      hockeyStick ε (versionRun (fun _ => T) (linearRate B n₀) σ g hg J (D.erase u₀))
        (versionRun (fun _ => T) (linearRate B n₀) σ g hg J D) ≤ ENNReal.ofReal (1 / 4 * Real.exp (-ε) *
          (Real.sinh (Real.pi * growthParam σ B n₀) / (Real.pi * growthParam σ B n₀)) ^ T) := by
  have hn : 0 < n₀ := hB.trans_le hBn
  have hmono : Monotone fun J => ∏ j ∈ Finset.range J, (1 + growthParam σ B n₀ ^ 2 / ((j : ℝ) + 1) ^ 2) :=
    monotone_nat_of_le_succ fun J => by
      rw [Finset.prod_range_succ]
      exact le_mul_of_one_le_right (Finset.prod_nonneg fun j _ => by positivity)
        (le_add_of_nonneg_right (by positivity))
  have h := hockeyStick_planRun_le_prod hσ (q := versionRate (fun _ => T) (linearRate B n₀))
    (fun _ => linearRate_nonneg hB.le hn _) (fun _ => linearRate_le_one hn hBn _) hg D hu hC (stepsUpTo (fun _ => T) J) hε
  have h2 : ENNReal.ofReal (1 / 4 * Real.exp (-ε) * ∏ k ∈ Finset.range (stepsUpTo (fun _ => T) J),
        (1 + versionRate (fun _ => T) (linearRate B n₀) k ^ 2 * (Real.exp (1 / (σ : ℝ) ^ 2) - 1)))
      ≤ ENNReal.ofReal (1 / 4 * Real.exp (-ε) *
          (Real.sinh (Real.pi * growthParam σ B n₀) / (Real.pi * growthParam σ B n₀)) ^ T) := by
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [prod_versionRate, linearRate_sq_mul, Finset.prod_pow]
    gcongr
    exact hmono.ge_of_tendsto (tendsto_prod_sinh (growthParam_pos hσ hB hn)) J
  exact h.imp (·.trans h2) (·.trans h2)

/-- **Plan 1 has a finite budget for ever.** For each `δ > 0` there is one `ε` such that `(ε, δ)` holds in both directions for all
data, all adaptive contributions and all numbers of versions. -/
theorem exists_budget_constSteps (hσ : σ ≠ 0) (T : ℕ) {B n₀ : ℝ} (hB : 0 < B) (hBn : B ≤ n₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 ≤ ε ∧ ∀ (g : ∀ t : ℕ, (Fin t → E) → U → E) (hg : ∀ t u, Measurable fun h => g t h u) (D : Finset U)
      (u₀ : U), u₀ ∈ D → (∀ t h, ‖g t h u₀‖ ≤ 1) → ∀ J : ℕ,
        SymIndist (Curve.approx ε (ENNReal.ofReal δ)) (versionRun (fun _ => T) (linearRate B n₀) σ g hg J D)
          (versionRun (fun _ => T) (linearRate B n₀) σ g hg J (D.erase u₀)) := by
  set M := (Real.sinh (Real.pi * growthParam σ B n₀) / (Real.pi * growthParam σ B n₀)) ^ T
  have ht : Tendsto (fun ε : ℝ => 1 / 4 * Real.exp (-ε) * M) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (1 / 4)).mul_const M
    rwa [mul_zero, zero_mul] at h
  obtain ⟨ε, h1, hε⟩ := ((ht.eventually (gt_mem_nhds hδ)).and (eventually_ge_atTop 0)).exists
  refine ⟨ε, hε, fun g hg D u₀ hu hC J => ?_⟩
  have h := hockeyStick_constSteps_le hσ T hB hBn hg D hu hC J hε
  have h2 := ENNReal.ofReal_le_ofReal h1.le
  exact ⟨hockeyStick_le_iff.1 (h.2.trans h2), hockeyStick_le_iff.1 (h.1.trans h2)⟩

private lemma not_summable_epochs {T : ℕ → ℕ} {B n₀ E₀ : ℝ} (hB : 0 < B) (hn : 0 < n₀) (hE : 0 < E₀)
    (hT : ∀ j, E₀ ≤ T j * linearRate B n₀ j) : ¬ Summable fun j => (T j : ℝ) * linearRate B n₀ j ^ 2 := fun h => by
  have h1 : Summable fun j => E₀ * linearRate B n₀ j :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg hE.le (linearRate_nonneg hB.le hn j)) (fun j => by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hT j) (linearRate_nonneg hB.le hn j)) h
  have h2 : Summable fun j : ℕ => 1 / ((j + 1 : ℕ) : ℝ) := by
    refine (h1.mul_left (n₀ / (E₀ * B))).congr fun j => ?_
    unfold linearRate
    push_cast
    field_simp
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 h2)

/-- **Plan 2: at least `E₀ > 0` epochs per version, linear cohort growth.** The version `j` makes `T j` steps with
`T j · q_j ≥ E₀` (the expected number of uses of one patient per version). Then no finite budget covers all versions: for the data
of `soloGrad` and each real `ε`, both directions of the curve go to `1`. -/
theorem tendsto_hockeyStick_constEpochs (hσ : σ ≠ 0) {T : ℕ → ℕ} {B n₀ E₀ : ℝ} (hB : 0 < B) (hBn : B ≤ n₀) (hE : 0 < E₀)
    (hT : ∀ j, E₀ ≤ T j * linearRate B n₀ j) {e : E} (he : ‖e‖ = 1) (D : Finset U) {u₀ : U} (hu : u₀ ∈ D) (ε : ℝ) :
    Tendsto (fun J => hockeyStick ε (versionRun T (linearRate B n₀) σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) J D)
        (versionRun T (linearRate B n₀) σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) J (D.erase u₀))) atTop (𝓝 1) ∧
      Tendsto (fun J => hockeyStick ε
        (versionRun T (linearRate B n₀) σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) J (D.erase u₀))
        (versionRun T (linearRate B n₀) σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) J D)) atTop (𝓝 1) :=
  have hn : 0 < n₀ := hB.trans_le hBn
  tendsto_hockeyStick_versions hσ T (linearRate_nonneg hB.le hn) (linearRate_le_one hn hBn)
    (not_summable_epochs hB hn hE hT) he D hu ε

/-- Plan 2 with the rounded number of steps `T j = ⌈E₀ / q_j⌉`. -/
theorem tendsto_hockeyStick_ceilEpochs (hσ : σ ≠ 0) {B n₀ E₀ : ℝ} (hB : 0 < B) (hBn : B ≤ n₀) (hE : 0 < E₀)
    {e : E} (he : ‖e‖ = 1) (D : Finset U) {u₀ : U} (hu : u₀ ∈ D) (ε : ℝ) :
    let T : ℕ → ℕ := fun j => ⌈E₀ / linearRate B n₀ j⌉₊
    Tendsto (fun J => hockeyStick ε (versionRun T (linearRate B n₀) σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) J D)
        (versionRun T (linearRate B n₀) σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) J (D.erase u₀))) atTop (𝓝 1) ∧
      Tendsto (fun J => hockeyStick ε
        (versionRun T (linearRate B n₀) σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) J (D.erase u₀))
        (versionRun T (linearRate B n₀) σ (soloGrad u₀ e) (measurable_soloGrad u₀ e) J D)) atTop (𝓝 1) := by
  intro T
  refine tendsto_hockeyStick_constEpochs hσ hB hBn hE (fun j => ?_) he D hu ε
  have hn : 0 < n₀ := hB.trans_le hBn
  have hr : 0 < linearRate B n₀ j := by unfold linearRate; positivity
  exact (div_le_iff₀ hr).1 (Nat.le_ceil _)

end DPLean.RepeatedVersions
