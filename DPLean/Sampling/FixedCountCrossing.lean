import DPLean.Sampling.TwoLevelMultiStep
import DPLean.OneDirection.ImpliedParameter
import DPLean.Sampling.ConvexOrder
import DPLean.Literature.ElsUlsRefute
import DPLean.OneDirection.PaperConjectures
import DPLean.OneDirection.CrossingRange
import DPLean.Sampling.UserSamplingAllRates

/-!
# A fixed number of participations against a random number with the same mean

## The setting

Fix a nonzero finite-dimensional real inner product space for the gradients and a noise level `σ > 0`. Training has `T` steps,
and one hospital takes part in `N` of them. The hidden participation schedule is independent of the data, of the record sampling coins and
of the Gaussian noises. Independence from the data alone is not sufficient (`noise_dependent_schedule_breaks` in
`DPLean.Sampling.TwoLevelMultiStep`). The participations of different steps can be dependent. We
compare two rules with the same mean count `m` (an integer, `m ≥ 1`): the fixed count (`N = m` always) and a random count (`E N = m`, `N` not
constant). An example of a random count is a fresh coin in each step: `N ~ Binomial(T, h)` with `h T = m`. Conditional on
the schedule, each step with participation uses fresh independent record sampling (each patient with the rate `u`) and fresh Gaussian noise
`N(0, σ² I)`. A step without participation releases pure Gaussian noise. The observer receives the complete sequence of noisy sums. At each
given history the common records use the same measurable gradient rule, of norm at most `1`, on both neighbouring data sets. The privacy
unit is one patient. The model and the exact patient
supremum are in `DPLean.Sampling.TwoLevelMultiStep`: the two-sided supremum is the average over `N` of the curve `sgdCurve u σ N`.

`shiftProfile ε s` is `G(ε, s)`: the hockey-stick divergence of a Gaussian shift with the squared signal-to-noise ratio `s` (it is
`gaussCall` of the library at the shift `√s`). At `u = 1` the curve of `n` steps is `G(ε, n / σ²)` (`sgdCurve_full_rate`).

## The results

* `renyi_fixedCount_le` (Rényi, order `α > 1`): for each number `M > 1`, `log E[M^N] / (α - 1) ≥ m log M / (α - 1)`, with equality exactly
  when `N = m` with probability one. `one_lt_stepMoment`: the one-step moment of the library is such a number for `0 < u ≤ 1`.
  `renyi_fixedCount_le_stepMoment` puts the two together, and `renyi_fixedCount_lt_binomial` is the strict form for fresh coins.
* `randomCount_unique_crossing`, `randomCount_existsUnique_crossing` (`u = 1`): the two hockey-stick curves cross at exactly one level
  `εs > 0`. For `0 ≤ ε < εs` the fixed count is worse, and for `ε > εs` the random count is worse. `binomialCount_unique_crossing`: fresh
  coins. `shiftProfile_mixture_crossing` is the general form for a nonconstant, finitely supported, nonnegative random variable `S` with a
  positive mean. The condition "nonconstant" is necessary: for a constant `S` the two curves are equal at every level.
* `averageCurve_unique_crossing`, `patientSup_unique_crossing`, `patientSup_unique_crossing_fresh` (`u = 1`): the same for the curves of the
  hidden schedule and for the exact patient suprema. `sSup_patientValues_full_rate`: at `u = 1` the remove, add and two-sided suprema are equal.
* `eventually_sgdCurve_lt_average`, `eventually_patientSup_lt` (each `0 < u ≤ 1`): the random count is worse at all sufficiently large `ε`.
  The theorems need only that the count is above `m` with a positive probability. A nonconstant count with the mean `m` has this property.

The meaning: a comparison of the two participation rules at one `ε` does not decide the comparison at another `ε`. The fixed count has the
smaller Rényi formula. At `u = 1` it has the larger exact patient hockey-stick supremum below the crossing. The identification of the Rényi
formula with the patient supremum is proved separately in the referee report; it is not in Lean here.

Numerical estimates for fresh participation at `u = 1`, computed separately from the Lean proofs (from a working script that is not in the
repository; the audit report computed them again): for `T = 10`, `m = 5`, `σ = 1` the crossing is at
`ε ≈ 3.1499`. At `ε = 0` the random count has `0.7213` and the fixed count has `0.7364`. At `ε = 6` the values are `0.0440` and `0.0297`. For
`T = 2`, `m = 1`, `σ = 1` the crossing is at `ε ≈ 0.8152`.

## The proof

Rényi: `x ↦ M^x` is strictly convex, so this is Jensen's inequality with its equality case.

Crossing: write `a = m / σ²`. For `s > 0` the derivative of `G(ε, s)` in `s` is `w(s) exp(ε/2 - ε²/(2s))` with a positive, strictly
decreasing `w`. Multiply `G(ε, s) - G(ε, a)` by the positive factor `exp(ε²/(2a) - ε/2)`. For each fixed `s ≠ a` the result is strictly
increasing in `ε ≥ 0` (`fccT_lt`), because the derivative in `s` of its increment between two levels is negative below `a` and positive above
`a`. This includes `s = 0`, by continuity; `G(ε, 0) = 0` for `ε ≥ 0`. So the average over `N` is strictly increasing after the multiplication, and
it has at most one zero. At `ε = 0` it is negative, because `s ↦ G(0, s)` is below its tangent at `a`. At a large `ε` it is positive, because a
count `n > m` has a Gaussian upper tail that decays more slowly: its leading logarithmic term is `-ε² σ² / (2 n)`
(`eventually_shiftProfile_lt`).

Upper tail for `u < 1`: the curve of the fixed count is at most its value at the rate `1`. With the probability `u^n` the target is sampled in
all `n` steps, and this gives a lower bound for a count `n > m`. The same tail comparison finishes the proof.

## Limits

* For `0 < u < 1` this file does not prove one crossing. It proves only the sign at large `ε`, without an explicit level. In the referee
  report the general case is ONLY NUMERIC: no resolved sign sequence had two reversals, but some cases were not resolved.
* The Rényi theorems compare the formula `log E[M^N] / (α - 1)`. The report proves that this formula is the exact patient supremum in Rényi
  divergence; this step is not in Lean here.
* The patient suprema are least upper bounds over all finite hospital sizes and all admissible gradient rules. If `0 < P(N = 0) < 1`,
  `u > 0` and `ε > 0`, then `lt_of_mem_patientValues` proves that every individual hospital and gradient rule has a strictly smaller value
  than the two-sided supremum. A nonconstant count can have `P(N = 0) = 0`; that theorem does not cover this case.
* The rate `u`, the noise `σ` and the norm bound `1` are the same in each step.

## Earlier work

The sources are the referee report `reviews/codex_scan8_multi_check.md`, Sections 6 and 8.4, and the audit report
`reviews/codex_scan9_lean_audit_c1.md`, Section 4.9. The audit report found the option-pricing sources below, which the referee report does
not have.

* The Rényi formula comparison for a fixed count: FOLLOWS EASILY from the moment mixture identity and Jensen's inequality.
* The Gaussian crossing at `u = 1`: PARTLY KNOWN in another setting. For `Z ∼ N(0, 1)`, `G(ε, s) = E[(e^(√s Z - s/2) - e^ε)₊]`. This is the
  normalized Black–Scholes call price with the total variance `s`, the forward price `1` and the strike `e^ε`. So the crossing compares a
  mixture of call prices over a random total variance with the call price at the mean total variance. The audit report names two sources.
  Hull and White (1987, The Pricing of Options on Assets with Stochastic Volatilities, equation (8) and the discussion after it) derive the
  variance mixture. They discuss its lower price at the money and its higher price sufficiently far out of the money. Renault and Touzi
  (1996, Option Hedging and Implied Volatilities in a Stochastic Volatility Model, Theorem 4.2 and Appendix A) establish the related
  monotonicity of the implied volatility for out-of-the-money calls. By the audit report, this monotonicity gives the central uniqueness
  argument. The strict signs near `ε = 0` and at large `ε`, and a possible atom at zero, need additional steps.
* This file has a direct proof for finite nonnegative signal laws, with a possible atom at zero, and applies it to the exact patient privacy
  suprema. The patient-supremum statement: NOT FOUND. We did not find it in the differential privacy literature.
* Related sampling comparisons: arXiv 2605.07072v1 (Less Random, More Private) studies balanced iteration sampling against Poisson sampling,
  with extreme noise regimes. arXiv 2609.01944v1 (Privacy Amplification Without Independence), Theorem 6.2 and Conjecture 6.3, has an
  eventual order and a uniqueness conjecture for a hidden-allocation comparison. That is a different observation model: its likelihood
  ratios differ from those of the conditional Gaussian experiment here, so a crossing statement for one does not give a crossing statement
  for the other.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

open private binomial_mean from DPLean.Sampling.ConvexOrder
open private mix_one' from DPLean.Sampling.TwoLevelMultiStep
open private pi_smul_le from DPLean.Literature.ElsUlsRefute
open private Dominates.pi_const from DPLean.OneDirection.PaperConjectures

/-! ### The Rényi comparison -/

section Renyi

variable {ι : Type*} [Fintype ι]

/-- Jensen's inequality for `x ↦ M^x`, with the equality case. -/
private lemma fcc_jensen {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {k : ι → ℕ} {m : ℕ}
    (hm : ∑ i, p i * (k i : ℝ) = m) {M : ℝ} (hM : 1 < M) :
    M ^ m ≤ ∑ i, p i * M ^ k i ∧ (M ^ m = ∑ i, p i * M ^ k i ↔ ∀ i, p i ≠ 0 → k i = m) := by
  have hM0 : 0 < M := by linarith
  have hl : 0 < Real.log M := Real.log_pos hM
  have e : ∀ n : ℕ, Real.exp ((n : ℝ) * Real.log M) = M ^ n := fun n => by
    rw [Real.exp_nat_mul, Real.exp_log hM0]
  have hs : ∑ i, p i • ((k i : ℝ) * Real.log M) = (m : ℝ) * Real.log M := by
    rw [← hm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul]; ring
  have h1 := strictConvexOn_exp.convexOn.map_sum_le (t := Finset.univ) (w := p) (p := fun i => (k i : ℝ) * Real.log M)
    (fun i _ => hp i) hp1 fun i _ => mem_univ _
  have h2 := strictConvexOn_exp.map_sum_eq_iff_of_nonneg (t := Finset.univ) (w := p) (p := fun i => (k i : ℝ) * Real.log M)
    (fun i _ => hp i) hp1 fun i _ => mem_univ _
  rw [hs] at h1 h2
  simp only [e, smul_eq_mul] at h1 h2
  refine ⟨h1, h2.trans ⟨fun h i hi => ?_, fun h i _ hi j _ hj => by rw [h i hi, h j hj]⟩⟩
  -- all values with positive weight are equal, so they are equal to the mean
  have h3 : ∀ j, p j * (k j : ℝ) = p j * (k i : ℝ) := fun j => by
    rcases eq_or_ne (p j) 0 with hj | hj
    · rw [hj, zero_mul, zero_mul]
    · rw [mul_right_cancel₀ hl.ne' (h (Finset.mem_univ j) hj (Finset.mem_univ i) hi)]
  simp only [h3] at hm
  rw [← Finset.sum_mul, hp1, one_mul] at hm
  exact_mod_cast hm

end Renyi

/-- **The Rényi formula of a fixed count is never larger.** This is a comparison of two formulas. The identification of the formula with the
patient supremum is not in Lean here. The count `N` has the law `p` on `{0, …, T}` with the integer mean `m`, and
`M > 1` is the one-step moment of the order `α > 1`. The value `m log M / (α - 1)` of the fixed count is at most the value
`log E[M^N] / (α - 1)` of the random count. The two are equal exactly when `N = m` with probability one. -/
theorem renyi_fixedCount_le {T m : ℕ} {p : Fin (T + 1) → ℝ} (hp : ∀ n, 0 ≤ p n) (hp1 : ∑ n, p n = 1)
    (hm : ∑ n, p n * ((n : ℕ) : ℝ) = m) {M α : ℝ} (hM : 1 < M) (hα : 1 < α) :
    m * Real.log M / (α - 1) ≤ Real.log (∑ n, p n * M ^ (n : ℕ)) / (α - 1) ∧
      (m * Real.log M / (α - 1) = Real.log (∑ n, p n * M ^ (n : ℕ)) / (α - 1) ↔ ∀ n, p n ≠ 0 → (n : ℕ) = m) := by
  obtain ⟨h1, h2⟩ := fcc_jensen hp hp1 hm hM
  have h0 : 0 < M ^ m := pow_pos (by linarith) m
  have ha : 0 < α - 1 := by linarith
  rw [← Real.log_pow]
  refine ⟨div_le_div_of_nonneg_right (Real.log_le_log h0 h1) ha.le, ?_⟩
  rw [div_left_inj' ha.ne', ← h2]
  exact Real.log_injOn_pos.eq_iff h0 (h0.trans_le h1)

/-- The one-step Rényi moment of DP-SGD with the rate `u > 0`, the noise `σ` and the norm bound `1` is larger than `1`. -/
theorem one_lt_stepMoment {u σ α : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hσ : 0 < σ) (hα : 1 < α) : 1 < stepMoment (1 / σ) α u := by
  rw [← mixMoment_bool]
  refine lt_of_lt_of_le ?_ (exp_le_mixMoment (v := fun b : Bool => if b then 1 / σ else 0) ?_ ?_ hα.le)
  · rw [Real.one_lt_exp_iff]
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, mul_zero, add_zero]
    have : 0 < α - 1 := by linarith
    positivity
  · rintro (_ | _) <;> simp <;> linarith
  · simp

/-- The Rényi comparison with the one-step moment of the library (`stepMoment`, with the signal `1 / σ` and the rate `u`). -/
theorem renyi_fixedCount_le_stepMoment {T m : ℕ} {p : Fin (T + 1) → ℝ} (hp : ∀ n, 0 ≤ p n) (hp1 : ∑ n, p n = 1)
    (hm : ∑ n, p n * ((n : ℕ) : ℝ) = m) {u σ α : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hσ : 0 < σ) (hα : 1 < α) :
    m * Real.log (stepMoment (1 / σ) α u) / (α - 1) ≤ Real.log (∑ n, p n * stepMoment (1 / σ) α u ^ (n : ℕ)) / (α - 1) ∧
      (m * Real.log (stepMoment (1 / σ) α u) / (α - 1) = Real.log (∑ n, p n * stepMoment (1 / σ) α u ^ (n : ℕ)) / (α - 1) ↔
        ∀ n, p n ≠ 0 → (n : ℕ) = m) :=
  renyi_fixedCount_le hp hp1 hm (one_lt_stepMoment hu0 hu1 hσ hα) hα

/-! ### The profile as a function of `s` -/

/-- `G(ε, s)`: the hockey-stick divergence at the level `ε` of a Gaussian shift with the squared signal-to-noise ratio `s ≥ 0`. -/
noncomputable def shiftProfile (ε s : ℝ) : ℝ := gaussCall (√s) (Real.exp ε)

/-- The weight `w(s) = exp(-s/8) / (2 √(2πs))` in the derivative of `G(ε, s)`. -/
private noncomputable def fccW (s : ℝ) : ℝ := (√(2 * Real.pi))⁻¹ * Real.exp (-s / 8) * (1 / (2 * √s))

private lemma fccW_pos {s : ℝ} (hs : 0 < s) : 0 < fccW s := by
  have := Real.pi_pos
  unfold fccW; positivity

private lemma fccW_lt {s t : ℝ} (hs : 0 < s) (hst : s < t) : fccW t < fccW s := by
  have := Real.pi_pos
  have h1 : √s < √t := Real.sqrt_lt_sqrt hs.le hst
  have h2 : 0 < √s := Real.sqrt_pos.2 hs
  unfold fccW
  gcongr

/-- The profile is not negative. -/
theorem shiftProfile_nonneg (ε s : ℝ) : 0 ≤ shiftProfile ε s := gaussCall_nonneg _ _

/-- No participation gives the profile `0`. -/
theorem shiftProfile_zero {ε : ℝ} (hε : 0 ≤ ε) : shiftProfile ε 0 = 0 := by
  rw [shiftProfile, Real.sqrt_zero, gaussCall_zero]
  exact max_eq_right (by linarith [Real.one_le_exp hε])

private lemma fcc_continuousOn (ε : ℝ) : ContinuousOn (shiftProfile ε) (Ici 0) :=
  (continuousOn_gaussCall_Ici (Real.exp ε)).comp Real.continuous_sqrt.continuousOn fun _ _ => Real.sqrt_nonneg _

/-- The derivative of `G(ε, s)` in `s > 0`. -/
private lemma fcc_hasDerivAt (ε : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (shiftProfile ε) (fccW s * Real.exp (ε / 2 - ε ^ 2 / (2 * s))) s := by
  have h2 : 0 < √s := Real.sqrt_pos.2 hs
  have hq : √s ^ 2 = s := Real.sq_sqrt hs.le
  refine ((hasDerivAt_gaussCall ε h2).comp s (Real.hasDerivAt_sqrt hs.ne')).congr_deriv ?_
  have e : Real.exp (-(-ε / √s + √s / 2) ^ 2 / 2) = Real.exp (-s / 8) * Real.exp (ε / 2 - ε ^ 2 / (2 * s)) := by
    rw [← Real.exp_add]
    congr 1
    have : (-ε / √s + √s / 2) ^ 2 = ε ^ 2 / √s ^ 2 - ε + √s ^ 2 / 4 := by field_simp; ring
    rw [this, hq]
    field_simp
    ring
  rw [phi_eq, e, fccW]
  ring

/-- A function that decreases before `a` and increases after `a`. -/
private lemma fcc_min {f f' : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hc : ContinuousOn f (Ici 0)) (hd : ∀ s, 0 < s → HasDerivAt f (f' s) s)
    (h1 : ∀ s, 0 < s → s < a → f' s < 0) (h2 : ∀ s, a < s → 0 < f' s) {s : ℝ} (hs : 0 ≤ s) (hsa : s ≠ a) : f a < f s := by
  rcases hsa.lt_or_gt with h | h
  · refine strictAntiOn_of_deriv_neg (convex_Icc 0 a) (hc.mono Icc_subset_Ici_self) (fun x hx => ?_) ⟨hs, h.le⟩
      ⟨ha.le, le_rfl⟩ h
    rw [interior_Icc] at hx
    rw [(hd x hx.1).deriv]
    exact h1 x hx.1 hx.2
  · refine strictMonoOn_of_deriv_pos (convex_Ici a) (hc.mono (Ici_subset_Ici.2 ha.le)) (fun x hx => ?_) self_mem_Ici h.le h
    rw [interior_Ici] at hx
    rw [(hd x (ha.trans hx)).deriv]
    exact h2 x hx

/-- The difference `G(ε, s) - G(ε, a)`, multiplied by a positive factor. -/
private noncomputable def fccT (a ε s : ℝ) : ℝ :=
  Real.exp (ε ^ 2 / (2 * a) - ε / 2) * (shiftProfile ε s - shiftProfile ε a)

/-- For each `s ≠ a` the transformed difference is strictly increasing in `ε ≥ 0`. -/
private lemma fccT_lt {a : ℝ} (ha : 0 < a) {ε₁ ε₂ : ℝ} (h0 : 0 ≤ ε₁) (h12 : ε₁ < ε₂) {s : ℝ} (hs : 0 ≤ s) (hsa : s ≠ a) :
    fccT a ε₁ s < fccT a ε₂ s := by
  have hsq : 0 < ε₂ ^ 2 - ε₁ ^ 2 := by nlinarith
  have hE : ∀ ε s : ℝ, Real.exp (ε ^ 2 / (2 * a) - ε / 2) * (fccW s * Real.exp (ε / 2 - ε ^ 2 / (2 * s)))
      = fccW s * Real.exp (ε ^ 2 / (2 * a) - ε ^ 2 / (2 * s)) := fun ε s => by
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hcmp : ∀ s : ℝ, (ε₂ ^ 2 / (2 * a) - ε₂ ^ 2 / (2 * s)) - (ε₁ ^ 2 / (2 * a) - ε₁ ^ 2 / (2 * s))
      = (ε₂ ^ 2 - ε₁ ^ 2) * (1 / (2 * a) - 1 / (2 * s)) := fun s => by ring
  have h := fcc_min (f := fun s => Real.exp (ε₂ ^ 2 / (2 * a) - ε₂ / 2) * shiftProfile ε₂ s
      - Real.exp (ε₁ ^ 2 / (2 * a) - ε₁ / 2) * shiftProfile ε₁ s)
    (f' := fun s => fccW s * Real.exp (ε₂ ^ 2 / (2 * a) - ε₂ ^ 2 / (2 * s))
      - fccW s * Real.exp (ε₁ ^ 2 / (2 * a) - ε₁ ^ 2 / (2 * s))) ha
    (((fcc_continuousOn ε₂).const_mul _).sub ((fcc_continuousOn ε₁).const_mul _))
    (fun s hs => by
      have := ((fcc_hasDerivAt ε₂ hs).const_mul (Real.exp (ε₂ ^ 2 / (2 * a) - ε₂ / 2))).sub
        ((fcc_hasDerivAt ε₁ hs).const_mul (Real.exp (ε₁ ^ 2 / (2 * a) - ε₁ / 2)))
      rwa [hE, hE] at this)
    (fun s hs hsa => by
      rw [← mul_sub]
      refine mul_neg_of_pos_of_neg (fccW_pos hs) (sub_neg.2 (Real.exp_lt_exp.2 (sub_neg.1 ?_)))
      rw [hcmp]
      exact mul_neg_of_pos_of_neg hsq (sub_neg.2 (one_div_lt_one_div_of_lt (by linarith) (by linarith))))
    (fun s hsa => by
      rw [← mul_sub]
      refine mul_pos (fccW_pos (ha.trans hsa)) (sub_pos.2 (Real.exp_lt_exp.2 (sub_pos.1 ?_)))
      rw [hcmp]
      exact mul_pos hsq (sub_pos.2 (one_div_lt_one_div_of_lt (by linarith) (by linarith)))) hs hsa
  simp only [fccT]
  linarith

/-- The tangent at `a`: `s ↦ G(0, s)` is strictly concave. -/
private lemma fcc_tangent {a : ℝ} (ha : 0 < a) {s : ℝ} (hs : 0 ≤ s) (hsa : s ≠ a) :
    shiftProfile 0 s < shiftProfile 0 a + fccW a * (s - a) := by
  have h := fcc_min (f := fun s => fccW a * s - shiftProfile 0 s) (f' := fun s => fccW a - fccW s) ha
    ((by fun_prop : Continuous fun s : ℝ => fccW a * s).continuousOn.sub (fcc_continuousOn 0))
    (fun s hs => by
      have := ((hasDerivAt_id s).const_mul (fccW a)).sub (fcc_hasDerivAt 0 hs)
      refine this.congr_deriv ?_
      simp)
    (fun s hs hsa => sub_neg.2 (fccW_lt hs hsa)) (fun s hsa => sub_pos.2 (fccW_lt ha hsa)) hs hsa
  linarith

/-- A lower bound from the mean value theorem on `[c, s]`. -/
private lemma fcc_lower (ε : ℝ) {c s : ℝ} (hc : 0 < c) (hcs : c < s) :
    (s - c) * fccW s * Real.exp (ε / 2 - ε ^ 2 / (2 * c)) ≤ shiftProfile ε s := by
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope (shiftProfile ε) _ hcs
    ((fcc_continuousOn ε).mono fun y hy => hc.le.trans hy.1) fun y hy => fcc_hasDerivAt ε (hc.trans hy.1)
  have hx0 : 0 < x := hc.trans hx.1
  have h1 : fccW s * Real.exp (ε / 2 - ε ^ 2 / (2 * c)) ≤ fccW x * Real.exp (ε / 2 - ε ^ 2 / (2 * x)) := by
    refine mul_le_mul (fccW_lt hx0 hx.2).le (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (fccW_pos hx0).le
    have : ε ^ 2 / (2 * x) ≤ ε ^ 2 / (2 * c) := by gcongr; exact hx.1.le
    linarith
  rw [he, le_div_iff₀ (by linarith)] at h1
  have := shiftProfile_nonneg ε c
  linarith

/-- An upper bound from the transformed difference at `s = 0`. -/
private lemma fcc_upper {a : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 ≤ ε) :
    shiftProfile ε a ≤ shiftProfile 0 a * Real.exp (ε / 2 - ε ^ 2 / (2 * a)) := by
  rcases hε.eq_or_lt with rfl | hε
  · simp
  have h := (fccT_lt ha le_rfl hε le_rfl ha.ne).le
  simp only [fccT, shiftProfile_zero le_rfl, shiftProfile_zero hε.le] at h
  have e : Real.exp (ε ^ 2 / (2 * a) - ε / 2) * Real.exp (ε / 2 - ε ^ 2 / (2 * a)) = 1 := by
    rw [← Real.exp_add]; simp
  have h2 := mul_le_mul_of_nonneg_right h (Real.exp_pos (ε / 2 - ε ^ 2 / (2 * a))).le
  simp only [zero_sub, mul_neg, neg_mul, neg_le_neg_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_self,
    Real.exp_zero, one_mul] at h2
  rwa [mul_right_comm, e, one_mul] at h2

/-- **The upper tail.** For `0 < a < s`, a factor `q > 0` and a fixed offset `L`: `G(ε, a) < q G(ε + L, s)` for all sufficiently large
`ε`. -/
theorem eventually_shiftProfile_lt {a s q : ℝ} (ha : 0 < a) (has : a < s) (hq : 0 < q) (L : ℝ) :
    ∀ᶠ ε in atTop, shiftProfile ε a < q * shiftProfile (ε + L) s := by
  obtain ⟨c, hac, hcs⟩ := exists_between has
  have hc : 0 < c := ha.trans hac
  set K := q * ((s - c) * fccW s) with hK
  have hK0 : 0 < K := mul_pos hq (mul_pos (by linarith) (fccW_pos (ha.trans has)))
  have hκ : 0 < 1 / (2 * a) - 1 / (2 * c) := sub_pos.2 (one_div_lt_one_div_of_lt (by linarith) (by linarith))
  have hlim : Tendsto (fun ε : ℝ => ε * ((1 / (2 * a) - 1 / (2 * c)) * ε - L / c) + (L / 2 - L ^ 2 / (2 * c))) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_id.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hκ)))
  filter_upwards [(Real.tendsto_exp_atTop.comp hlim).eventually_gt_atTop (shiftProfile 0 a / K), eventually_ge_atTop 0]
    with ε h1 h2
  rw [div_lt_iff₀ hK0] at h1
  calc shiftProfile ε a ≤ shiftProfile 0 a * Real.exp (ε / 2 - ε ^ 2 / (2 * a)) := fcc_upper ha h2
    _ < _ * Real.exp (ε / 2 - ε ^ 2 / (2 * a)) := mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
    _ = q * ((s - c) * fccW s * Real.exp ((ε + L) / 2 - (ε + L) ^ 2 / (2 * c))) := by
        rw [mul_right_comm, Function.comp, ← Real.exp_add, hK]
        have : ε * ((1 / (2 * a) - 1 / (2 * c)) * ε - L / c) + (L / 2 - L ^ 2 / (2 * c)) + (ε / 2 - ε ^ 2 / (2 * a))
            = (ε + L) / 2 - (ε + L) ^ 2 / (2 * c) := by field_simp; ring
        rw [this]; ring
    _ ≤ q * shiftProfile (ε + L) s := mul_le_mul_of_nonneg_left (fcc_lower _ hc hcs) hq.le

private lemma fcc_continuous_left {s : ℝ} (hs : 0 ≤ s) : Continuous fun ε => shiftProfile ε s := by
  rcases hs.eq_or_lt with rfl | hs
  · simp only [shiftProfile, Real.sqrt_zero, gaussCall_zero]
    fun_prop
  · simp only [shiftProfile, gaussCall_eq (Real.sqrt_pos.2 hs)]
    have := continuous_Phi
    fun_prop

/-! ### Exactly one crossing -/

/-- **Exactly one crossing, general form.** Let `S` be a random variable with the finitely many values `s i ≥ 0`, the probabilities `p i` and
the mean `a > 0`, and let `S` be not constant. Then `E G(ε, S) - G(ε, a)` has one zero `εs > 0` on `[0, ∞)`. It is negative on `[0, εs)` and
positive on `(εs, ∞)`. -/
theorem shiftProfile_mixture_crossing {ι : Type*} [Fintype ι] {p s : ι → ℝ} {a : ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hs : ∀ i, 0 ≤ s i) (hmean : ∑ i, p i * s i = a) (ha : 0 < a) (hne : ∃ i, 0 < p i ∧ s i ≠ a) :
    ∃ εs : ℝ, 0 < εs ∧ ∑ i, p i * shiftProfile εs (s i) - shiftProfile εs a = 0 ∧
      (∀ ε, 0 ≤ ε → ε < εs → ∑ i, p i * shiftProfile ε (s i) - shiftProfile ε a < 0) ∧
      ∀ ε, εs < ε → 0 < ∑ i, p i * shiftProfile ε (s i) - shiftProfile ε a := by
  set D : ℝ → ℝ := fun ε => ∑ i, p i * shiftProfile ε (s i) - shiftProfile ε a with hD
  obtain ⟨i₀, hi₀, hsi₀⟩ := hne
  have hDsum : ∀ ε, D ε = ∑ i, p i * (shiftProfile ε (s i) - shiftProfile ε a) := fun ε => by
    simp only [hD, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
  -- the transformed difference is strictly increasing
  have hF : ∀ ε₁ ε₂, 0 ≤ ε₁ → ε₁ < ε₂ →
      Real.exp (ε₁ ^ 2 / (2 * a) - ε₁ / 2) * D ε₁ < Real.exp (ε₂ ^ 2 / (2 * a) - ε₂ / 2) * D ε₂ := fun ε₁ ε₂ h0 h12 => by
    have e : ∀ ε, Real.exp (ε ^ 2 / (2 * a) - ε / 2) * D ε = ∑ i, p i * fccT a ε (s i) := fun ε => by
      rw [hDsum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [fccT]; ring
    rw [e, e]
    refine Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i))
      ⟨i₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (fccT_lt ha h0 h12 (hs i₀) hsi₀) hi₀⟩
    rcases eq_or_ne (s i) a with h | h
    · simp [fccT, h]
    · exact (fccT_lt ha h0 h12 (hs i) h).le
  -- negative at zero
  have h0 : D 0 < 0 := by
    have h1 : ∑ i, p i * shiftProfile 0 (s i) < ∑ i, p i * (shiftProfile 0 a + fccW a * (s i - a)) := by
      refine Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i))
        ⟨i₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (fcc_tangent ha (hs i₀) hsi₀) hi₀⟩
      rcases eq_or_ne (s i) a with h | h
      · simp [h]
      · exact (fcc_tangent ha (hs i) h).le
    have h2 : ∑ i, p i * (shiftProfile 0 a + fccW a * (s i - a))
        = (shiftProfile 0 a - fccW a * a) * ∑ i, p i + fccW a * ∑ i, p i * s i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2, hp1, hmean] at h1
    simp only [hD]
    linarith
  -- a value above the mean has a positive weight
  obtain ⟨i₁, hi₁, hsi₁⟩ : ∃ i, 0 < p i ∧ a < s i := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ i, p i * s i < ∑ i, p i * a := by
      refine Finset.sum_lt_sum (fun i _ => ?_)
        ⟨i₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (lt_of_le_of_ne (hcon i₀ hi₀) hsi₀) hi₀⟩
      rcases (hp i).eq_or_lt with h | h
      · rw [← h, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hcon i h) h.le
    rw [← Finset.sum_mul, hp1, hmean, one_mul] at h1
    exact lt_irrefl _ h1
  -- positive at a large level
  obtain ⟨ε₁, h1, hε₁⟩ := ((eventually_shiftProfile_lt ha hsi₁ hi₁ 0).and (eventually_gt_atTop 0)).exists
  have hpos : 0 < D ε₁ := by
    rw [add_zero] at h1
    have := Finset.single_le_sum (f := fun i => p i * shiftProfile ε₁ (s i))
      (fun i _ => mul_nonneg (hp i) (shiftProfile_nonneg _ _)) (Finset.mem_univ i₁)
    simp only [hD] at this ⊢
    linarith
  have hcont : Continuous D := by
    have := fun i => fcc_continuous_left (hs i)
    have := fcc_continuous_left ha.le
    simp only [hD]
    fun_prop
  obtain ⟨εs, hεs, hz⟩ := intermediate_value_Ioo hε₁.le hcont.continuousOn ⟨h0, hpos⟩
  refine ⟨εs, hεs.1, hz, fun ε h h' => ?_, fun ε h => ?_⟩
  · have := hF ε εs h h'
    rw [hz, mul_zero] at this
    exact neg_of_mul_neg_right this (Real.exp_pos _).le
  · have := hF εs ε hεs.1.le h
    rw [hz, mul_zero] at this
    exact pos_of_mul_pos_right this (Real.exp_pos _).le

/-! ### The count form and the binomial law -/

/-- The difference of the two privacy curves at the full sampling rate `u = 1`: `E G(ε, N / σ²) - G(ε, m / σ²)`, for a count `N` with the
law `p` on `{0, …, T}`. -/
noncomputable def randomCountGap {T : ℕ} (p : Fin (T + 1) → ℝ) (m : ℕ) (σ ε : ℝ) : ℝ :=
  ∑ n, p n * shiftProfile ε (((n : ℕ) : ℝ) / σ ^ 2) - shiftProfile ε (m / σ ^ 2)

/-- **Exactly one crossing at the full sampling rate.** Let the count `N` have the law `p` on `{0, …, T}` with the integer mean `m ≥ 1`,
and let `N` be not constant (`N ≠ m` has a positive probability). Then there is one level `εs > 0`. Below `εs` (from `ε = 0` on) the
random count has the smaller curve, so the fixed count is worse. Above `εs` the random count is worse. -/
theorem randomCount_unique_crossing {T m : ℕ} (hm0 : 1 ≤ m) {p : Fin (T + 1) → ℝ} (hp : ∀ n, 0 ≤ p n) (hp1 : ∑ n, p n = 1)
    (hm : ∑ n, p n * ((n : ℕ) : ℝ) = m) (hne : ∃ n, 0 < p n ∧ (n : ℕ) ≠ m) {σ : ℝ} (hσ : 0 < σ) :
    ∃ εs : ℝ, 0 < εs ∧ randomCountGap p m σ εs = 0 ∧ (∀ ε, 0 ≤ ε → ε < εs → randomCountGap p m σ ε < 0) ∧
      ∀ ε, εs < ε → 0 < randomCountGap p m σ ε := by
  have hs : 0 < σ ^ 2 := by positivity
  refine shiftProfile_mixture_crossing hp hp1 (fun n => by positivity) ?_ (div_pos (by exact_mod_cast hm0) hs) ?_
  · rw [← hm, Finset.sum_div]
    exact Finset.sum_congr rfl fun n _ => by ring
  · obtain ⟨n, h1, h2⟩ := hne
    exact ⟨n, h1, fun h => h2 (by exact_mod_cast (div_left_inj' hs.ne').1 h)⟩

/-- The same result as a statement on the zeros: for `ε ≥ 0` the two curves are equal at exactly one level, and at `ε = 0` the random
count has the strictly smaller curve. -/
theorem randomCount_existsUnique_crossing {T m : ℕ} (hm0 : 1 ≤ m) {p : Fin (T + 1) → ℝ} (hp : ∀ n, 0 ≤ p n) (hp1 : ∑ n, p n = 1)
    (hm : ∑ n, p n * ((n : ℕ) : ℝ) = m) (hne : ∃ n, 0 < p n ∧ (n : ℕ) ≠ m) {σ : ℝ} (hσ : 0 < σ) :
    (∃! εs : ℝ, 0 ≤ εs ∧ randomCountGap p m σ εs = 0) ∧ randomCountGap p m σ 0 < 0 := by
  obtain ⟨εs, h0, hz, h1, h2⟩ := randomCount_unique_crossing hm0 hp hp1 hm hne hσ
  refine ⟨⟨εs, ⟨h0.le, hz⟩, fun ε hε => ?_⟩, h1 0 le_rfl h0⟩
  rcases lt_trichotomy ε εs with h | h | h
  · exact absurd hε.2 (h1 ε hε.1 h).ne
  · exact h
  · exact absurd hε.2 (h2 ε h).ne'

/-- **Fresh coins, `N ~ Binomial(T, h)`**, with `0 < h < 1` and an integer mean `h T = m ≥ 1`: exactly one crossing at `u = 1`. -/
theorem binomialCount_unique_crossing {T m : ℕ} (hm0 : 1 ≤ m) {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (hm : T * h = m) {σ : ℝ}
    (hσ : 0 < σ) :
    ∃ εs : ℝ, 0 < εs ∧ randomCountGap (binomWeight T h) m σ εs = 0 ∧
      (∀ ε, 0 ≤ ε → ε < εs → randomCountGap (binomWeight T h) m σ ε < 0) ∧
      ∀ ε, εs < ε → 0 < randomCountGap (binomWeight T h) m σ ε := by
  have h2 : 0 < 1 - h := by linarith
  have e0 : binomWeight T h 0 = (1 - h) ^ T := by simp [binomWeight]
  refine randomCount_unique_crossing hm0 (fun n => by unfold binomWeight; positivity) (sum_binomWeight T h)
    ((binomial_mean T h).trans hm) ⟨0, by rw [e0]; positivity, ?_⟩ hσ
  simp; omega

/-- The Rényi comparison for `N ~ Binomial(T, h)`: the fresh coins have a strictly larger value at each order. -/
theorem renyi_fixedCount_lt_binomial {T m : ℕ} (hm0 : 1 ≤ m) {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (hm : T * h = m) {u σ α : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) (hσ : 0 < σ) (hα : 1 < α) :
    m * Real.log (stepMoment (1 / σ) α u) / (α - 1) < T * Real.log (1 - h + h * stepMoment (1 / σ) α u) / (α - 1) := by
  have h2 : 0 < 1 - h := by linarith
  have e : ∑ n, binomWeight T h n * stepMoment (1 / σ) α u ^ (n : ℕ) = (1 - h + h * stepMoment (1 / σ) α u) ^ T := by
    rw [add_comm (1 - h), add_pow, ← Fin.sum_univ_eq_sum_range
      (fun n => (h * stepMoment (1 / σ) α u) ^ n * (1 - h) ^ (T - n) * (T.choose n : ℝ))]
    exact Finset.sum_congr rfl fun n _ => by rw [binomWeight, mul_pow]; ring
  obtain ⟨h3, h4⟩ := renyi_fixedCount_le (T := T) (p := binomWeight T h) (fun n => by unfold binomWeight; positivity)
    (sum_binomWeight T h) ((binomial_mean T h).trans hm) (one_lt_stepMoment hu0 hu1 hσ hα) hα
  rw [e, Real.log_pow] at h3 h4
  refine lt_of_le_of_ne h3 fun h5 => ?_
  have h6 := h4.1 h5 0 (by rw [show binomWeight T h 0 = (1 - h) ^ T by simp [binomWeight]]; positivity)
  simp at h6; omega

/-! ### The patient supremum at the full sampling rate -/

section Patient

/-- At `u = 1` the remove curve of `n` steps is `G(ε, n / σ²)`, for each real `ε`. -/
theorem sgdCurve_full_rate {σ : ℝ≥0} (hσ : σ ≠ 0) (n : ℕ) (ε : ℝ) :
    sgdCurve 1 σ n ε = ENNReal.ofReal (shiftProfile ε (n / (σ : ℝ) ^ 2)) := by
  have h := curve_dirac (ι := Fin n) (fun _ => 1) (fun _ => σ) (fun _ => hσ) ε
  have hn : ‖(WithLp.toLp 2 fun _ => 1 / (σ : ℝ) : EuclideanSpace ℝ (Fin n))‖ = √(n / (σ : ℝ) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [div_eq_mul_inv]
  rw [hn, gdpProfile_eq_ofReal (Real.sqrt_nonneg _), shiftMix, Measure.dirac_bind (measurable_pi_gaussian _), noisePi] at h
  rw [sgdCurve, removeCurve, shiftProfile, ← h, pairP, mix_one']

/-- At `u = 1` the two directions have the same curve. -/
theorem sgdAddCurve_full_rate {σ : ℝ≥0} (hσ : σ ≠ 0) (n : ℕ) (ε : ℝ) : sgdAddCurve 1 σ n ε = sgdCurve 1 σ n ε := by
  have := SGD.isProbabilityMeasure_pairP le_rfl 1 σ
  have h : ∀ ε, sgdCurve 1 σ n ε = gdpProfile ε (√(n / (σ : ℝ) ^ 2)) := fun ε => by
    rw [sgdCurve_full_rate hσ, gdpProfile_eq_ofReal (Real.sqrt_nonneg _), shiftProfile]
  rw [h ε]
  exact hockeyStick_swap_eq_gdpProfile (Real.sqrt_nonneg _) (h (-ε))

/-- The average curve at `u = 1` as a finite sum over the schedules. -/
private lemma fcc_lintegral {T : ℕ} (π : Measure (Fin T → Bool)) [IsProbabilityMeasure π] {σ : ℝ≥0} (hσ : σ ≠ 0) (ε : ℝ) :
    ∫⁻ s, sgdCurve 1 σ (participations s) ε ∂π
      = ENNReal.ofReal (∑ s, π.real {s} * shiftProfile ε ((participations s : ℝ) / (σ : ℝ) ^ 2)) := by
  rw [lintegral_fintype, ENNReal.ofReal_sum_of_nonneg fun s _ => mul_nonneg measureReal_nonneg (shiftProfile_nonneg _ _)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, sgdCurve_full_rate hσ, mul_comm]

/-- **One crossing for the average curves.** The schedule has any law `π` with the mean count `m ≥ 1`, and the count is not almost surely
`m`. At `u = 1` the average curve of the random count and the curve of `m` steps cross at exactly one level `εs > 0`. -/
theorem averageCurve_unique_crossing {T m : ℕ} (hm0 : 1 ≤ m) (π : Measure (Fin T → Bool)) [IsProbabilityMeasure π]
    (hm : ∫ s, (participations s : ℝ) ∂π = m) (hne : ¬∀ᵐ s ∂π, participations s = m) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    ∃ εs : ℝ, 0 < εs ∧ ∫⁻ s, sgdCurve 1 σ (participations s) εs ∂π = sgdCurve 1 σ m εs ∧
      (∀ ε, 0 ≤ ε → ε < εs → ∫⁻ s, sgdCurve 1 σ (participations s) ε ∂π < sgdCurve 1 σ m ε) ∧
      ∀ ε, εs < ε → sgdCurve 1 σ m ε < ∫⁻ s, sgdCurve 1 σ (participations s) ε ∂π := by
  have hσ0 : (0 : ℝ) < σ := by positivity
  have hs : 0 < (σ : ℝ) ^ 2 := by positivity
  have hp1 : ∑ s, π.real {s} = 1 := by simp
  rw [integral_fintype (.of_finite)] at hm
  simp only [smul_eq_mul] at hm
  obtain ⟨s₀, h1, h2⟩ : ∃ s, 0 < π.real {s} ∧ participations s ≠ m := by
    by_contra hcon
    push Not at hcon
    refine hne ((ae_iff_of_countable).2 fun s hs => hcon s ?_)
    exact ENNReal.toReal_pos hs (measure_ne_top _ _)
  obtain ⟨εs, h0, hz, hlo, hhi⟩ := shiftProfile_mixture_crossing (p := fun s => π.real {s})
    (s := fun s => (participations s : ℝ) / (σ : ℝ) ^ 2) (a := m / (σ : ℝ) ^ 2) (fun s => measureReal_nonneg) hp1
    (fun s => by positivity) (by rw [← hm, Finset.sum_div]; exact Finset.sum_congr rfl fun s _ => by ring)
    (div_pos (by exact_mod_cast hm0) hs) ⟨s₀, h1, fun h => h2 (by exact_mod_cast (div_left_inj' hs.ne').1 h)⟩
  refine ⟨εs, h0, ?_, fun ε h h' => ?_, fun ε h => ?_⟩
  · rw [fcc_lintegral π hσ, sgdCurve_full_rate hσ, sub_eq_zero.1 hz]
  · have h3 := sub_neg.1 (hlo ε h h')
    rw [fcc_lintegral π hσ, sgdCurve_full_rate hσ]
    refine (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ?_ h3)).2 h3
    exact Finset.sum_nonneg fun s _ => mul_nonneg measureReal_nonneg (shiftProfile_nonneg _ _)
  · have h3 := sub_pos.1 (hhi ε h)
    rw [fcc_lintegral π hσ, sgdCurve_full_rate hσ]
    exact (ENNReal.ofReal_lt_ofReal_iff ((shiftProfile_nonneg _ _).trans_lt h3)).2 h3

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E]

/-- At `u = 1` the two directions have the same patient supremum, so the two-sided supremum is also equal to it. -/
theorem sSup_patientValues_full_rate {T : ℕ} (π : Measure (Fin T → Bool)) [IsProbabilityMeasure π] {σ : ℝ≥0} (hσ : σ ≠ 0) {ε : ℝ}
    (hε : 0 ≤ ε) :
    sSup (removeValues E π 1 σ ε) = sSup (removeValues E π 1 σ ε ∪ addValues E π 1 σ ε) ∧
      sSup (addValues E π 1 σ ε) = sSup (removeValues E π 1 σ ε ∪ addValues E π 1 σ ε) := by
  rw [(isLUB_patientValues (E := E) π le_rfl hσ hε).sSup_eq, (isLUB_removeValues (E := E) π le_rfl hσ hε).sSup_eq,
    (isLUB_addValues (E := E) π le_rfl hσ hε).sSup_eq]
  simp only [sgdAddCurve_full_rate hσ, and_self]

/-- **One crossing for the exact patient suprema at `u = 1`.** Rule one: the hidden schedule has a law `π` with the mean count `m ≥ 1`, and
the count is not almost surely `m`. Rule two: the hidden schedule has a law `π₀` with exactly `m` participations. The supremum is over all
hospital sizes, all adaptive gradient rules of norm at most `1`, all targets and both directions. There is one level `εs > 0`: below `εs`
the fixed count has the larger supremum, above `εs` the random count has the larger supremum. -/
theorem patientSup_unique_crossing {T m : ℕ} (hm0 : 1 ≤ m) (π π₀ : Measure (Fin T → Bool)) [IsProbabilityMeasure π]
    [IsProbabilityMeasure π₀] (hm : ∫ s, (participations s : ℝ) ∂π = m) (hne : ¬∀ᵐ s ∂π, participations s = m)
    (hπ₀ : ∀ᵐ s ∂π₀, participations s = m) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    ∃ εs : ℝ, 0 < εs ∧
      sSup (removeValues E π 1 σ εs ∪ addValues E π 1 σ εs) = sSup (removeValues E π₀ 1 σ εs ∪ addValues E π₀ 1 σ εs) ∧
      (∀ ε, 0 ≤ ε → ε < εs →
        sSup (removeValues E π 1 σ ε ∪ addValues E π 1 σ ε) < sSup (removeValues E π₀ 1 σ ε ∪ addValues E π₀ 1 σ ε)) ∧
      ∀ ε, εs < ε →
        sSup (removeValues E π₀ 1 σ ε ∪ addValues E π₀ 1 σ ε) < sSup (removeValues E π 1 σ ε ∪ addValues E π 1 σ ε) := by
  obtain ⟨εs, h0, hz, hlo, hhi⟩ := averageCurve_unique_crossing hm0 π hm hne hσ
  have e1 := fun {ε : ℝ} (hε : 0 ≤ ε) => (isLUB_patientValues (E := E) π le_rfl hσ hε).sSup_eq
  have e2 := fun {ε : ℝ} (hε : 0 ≤ ε) => (isLUB_patientValues_count (E := E) π₀ hπ₀ le_rfl hσ hε).sSup_eq
  refine ⟨εs, h0, ?_, fun ε h h' => ?_, fun ε h => ?_⟩
  · rw [e1 h0.le, e2 h0.le, hz]
  · rw [e1 h, e2 h]; exact hlo ε h h'
  · rw [e1 (h0.le.trans h.le), e2 (h0.le.trans h.le)]; exact hhi ε h

/-- **Fresh coins against a fixed count, exact patient suprema at `u = 1`.** The hospital takes part in each step with the probability
`h`, independently, `0 < h < 1`, and `T h = m` is an integer `≥ 1`. -/
theorem patientSup_unique_crossing_fresh {T m : ℕ} (hm0 : 1 ≤ m) {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (hm : T * h = m)
    (π₀ : Measure (Fin T → Bool)) [IsProbabilityMeasure π₀] (hπ₀ : ∀ᵐ s ∂π₀, participations s = m) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    ∃ εs : ℝ, 0 < εs ∧
      sSup (removeValues E (bernoulliMask (Fin T) (ENNReal.ofReal h)) 1 σ εs ∪
        addValues E (bernoulliMask (Fin T) (ENNReal.ofReal h)) 1 σ εs) =
          sSup (removeValues E π₀ 1 σ εs ∪ addValues E π₀ 1 σ εs) ∧
      (∀ ε, 0 ≤ ε → ε < εs →
        sSup (removeValues E (bernoulliMask (Fin T) (ENNReal.ofReal h)) 1 σ ε ∪
          addValues E (bernoulliMask (Fin T) (ENNReal.ofReal h)) 1 σ ε) <
            sSup (removeValues E π₀ 1 σ ε ∪ addValues E π₀ 1 σ ε)) ∧
      ∀ ε, εs < ε →
        sSup (removeValues E π₀ 1 σ ε ∪ addValues E π₀ 1 σ ε) <
          sSup (removeValues E (bernoulliMask (Fin T) (ENNReal.ofReal h)) 1 σ ε ∪
            addValues E (bernoulliMask (Fin T) (ENNReal.ofReal h)) 1 σ ε) := by
  have hh : ENNReal.ofReal h ≤ 1 := ENNReal.ofReal_le_one.2 h1.le
  have : Fact (ENNReal.ofReal h ≤ 1) := ⟨hh⟩
  have h2 : 0 < 1 - h := by linarith
  refine patientSup_unique_crossing E hm0 _ π₀ ?_ (fun hae => ?_) hπ₀ hσ
  · -- the mean of the binomial law
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun s => Nat.cast_nonneg _) (Measurable.of_discrete).aestronglyMeasurable]
    simp only [ENNReal.ofReal_natCast]
    rw [lintegral_bernoulliMask_participations hh T fun n => (n : ℝ≥0∞), ENNReal.toReal_sum fun n _ => by finiteness,
      ← hm, ← binomial_mean T h, Fin.sum_univ_eq_sum_range (fun j => (T.choose j : ℝ) * h ^ j * (1 - h) ^ (T - j) * (j : ℝ))]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h0.le]
    simp [ENNReal.toReal_mul, ENNReal.toReal_pow, h0.le, h2.le]
  · -- the empty schedule has a positive probability
    have h3 := (ae_iff_of_countable.1 hae) (fun _ => false) (by
      rw [bernoulliMask_singleton hh]
      refine mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.2 h0).ne') (pow_ne_zero _ (tsub_pos_of_lt ?_).ne')
      exact ENNReal.ofReal_lt_one.2 h1)
    simp [participations] at h3
    omega

/-! ### Each sampling rate `u > 0`: the upper tail -/

/-- The curve does not decrease if the rate `u` is replaced by `1`. -/
theorem sgdCurve_le_full_rate {u : ℝ≥0∞} (hu : u ≤ 1) (σ : ℝ≥0) (n : ℕ) (ε : ℝ) : sgdCurve u σ n ε ≤ sgdCurve 1 σ n ε := by
  have := SGD.isProbabilityMeasure_pairP hu 1 σ
  have := SGD.isProbabilityMeasure_pairP le_rfl 1 σ
  refine Dominates.pi_const (fun _ => fun ε => ?_) ε
  rw [pairP, pairP, mix_one', hockeyStick_le_iff, indist_approx_iff]
  intro S hS
  set P := gaussianReal 1 (σ ^ 2)
  set Q := gaussianReal 0 (σ ^ 2)
  set c := ENNReal.ofReal (Real.exp ε)
  have h1 := apply_le_hockeyStick ε P Q hS
  have h2 : Q S ≤ c * Q S + hockeyStick ε P Q := by
    have h3 := ofReal_one_sub_exp_le_hockeyStick (P := P) (Q := Q) ε
    have h4 : (1 : ℝ≥0∞) ≤ c + hockeyStick ε P Q := by
      rw [ENNReal.ofReal_sub _ (Real.exp_pos ε).le, ENNReal.ofReal_one] at h3
      exact tsub_le_iff_left.1 h3
    calc Q S = 1 * Q S := (one_mul _).symm
      _ ≤ (c + hockeyStick ε P Q) * Q S := by gcongr
      _ = c * Q S + hockeyStick ε P Q * Q S := add_mul _ _ _
      _ ≤ _ := by gcongr; exact mul_le_of_le_one_right' prob_le_one
  rw [mix_apply]
  calc (1 - u) * Q S + u * P S ≤ (1 - u) * (c * Q S + hockeyStick ε P Q) + u * (c * Q S + hockeyStick ε P Q) := by gcongr
    _ = c * Q S + hockeyStick ε P Q := by rw [← add_mul, tsub_add_cancel_of_le hu, one_mul]

/-- With the probability `u^n` the target is sampled in all `n` steps. So `u^n` times the curve of the rate `1` at the level
`ε - n log u` is a lower bound. -/
theorem pow_mul_sgdCurve_le {u : ℝ≥0∞} (hu : u ≤ 1) (hu0 : u ≠ 0) (σ : ℝ≥0) (n : ℕ) (ε : ℝ) :
    u ^ n * sgdCurve 1 σ n (ε + -(n * Real.log u.toReal)) ≤ sgdCurve u σ n ε := by
  have := SGD.isProbabilityMeasure_pairP hu 1 σ
  have hut : u ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hu
  have hur : 0 < u.toReal := ENNReal.toReal_pos hu0 hut
  have hle : u • gaussianReal 1 (σ ^ 2) ≤ pairP u 1 σ := by
    rw [pairP, mix]; exact Measure.le_add_left le_rfl
  have hpi := pi_smul_le hle n
  have hc : u ^ n * ENNReal.ofReal (Real.exp (ε + -(n * Real.log u.toReal))) = ENNReal.ofReal (Real.exp ε) := by
    nth_rw 1 [← ENNReal.ofReal_toReal hut]
    rw [← ENNReal.ofReal_pow hur.le, ← ENNReal.ofReal_mul (by positivity), Real.exp_add, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log hur]
    congr 1
    field_simp
  rw [sgdCurve, sgdCurve, removeCurve, removeCurve, pairP, mix_one', hockeyStick, ENNReal.mul_iSup]
  refine iSup_le fun S => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hS => ?_
  rw [ENNReal.mul_sub fun _ _ => ENNReal.pow_ne_top hut, ← mul_assoc, hc]
  refine le_trans (tsub_le_tsub_right ?_ _) (le_iSup₂_of_le S hS le_rfl)
  exact hpi S

/-- **Each rate `0 < u ≤ 1`: a random count is worse at all sufficiently large `ε`.** The count exceeds `m ≥ 1` with a positive
probability; its mean is not used. The theorem gives no explicit level, and it says nothing about small `ε`. -/
theorem eventually_sgdCurve_lt_average {T m : ℕ} (hm0 : 1 ≤ m) (π : Measure (Fin T → Bool)) [IsProbabilityMeasure π]
    (hπ : π {s | m < participations s} ≠ 0) {u : ℝ≥0∞} (hu : u ≤ 1) (hu0 : u ≠ 0) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    ∀ᶠ ε in atTop, sgdCurve u σ m ε < ∫⁻ s, sgdCurve u σ (participations s) ε ∂π := by
  have hσ0 : (0 : ℝ) < σ := by positivity
  have hs : 0 < (σ : ℝ) ^ 2 := by positivity
  have hut : u ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hu
  obtain ⟨s₀, h1, h2⟩ : ∃ s, m < participations s ∧ π {s} ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hπ ((measure_null_iff_singleton (Set.to_countable _)).2 hcon)
  set n := participations s₀
  have hq0 : π {s₀} * u ^ n ≠ 0 := mul_ne_zero h2 (pow_ne_zero _ hu0)
  have hqt : π {s₀} * u ^ n ≠ ∞ := ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.pow_ne_top hut)
  filter_upwards [eventually_shiftProfile_lt (a := m / (σ : ℝ) ^ 2) (s := n / (σ : ℝ) ^ 2)
    (div_pos (by exact_mod_cast hm0) hs) (div_lt_div_of_pos_right (by exact_mod_cast h1) hs) (ENNReal.toReal_pos hq0 hqt)
    (-(n * Real.log u.toReal))] with ε hε
  calc sgdCurve u σ m ε ≤ sgdCurve 1 σ m ε := sgdCurve_le_full_rate hu σ m ε
    _ < π {s₀} * u ^ n * sgdCurve 1 σ n (ε + -(n * Real.log u.toReal)) := by
        rw [sgdCurve_full_rate hσ, sgdCurve_full_rate hσ, ← ENNReal.ofReal_toReal hqt, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        exact (ENNReal.ofReal_lt_ofReal_iff ((shiftProfile_nonneg _ _).trans_lt hε)).2 hε
    _ ≤ π {s₀} * sgdCurve u σ n ε := by
        rw [mul_assoc]; gcongr; exact pow_mul_sgdCurve_le hu hu0 σ n ε
    _ ≤ ∫⁻ s, sgdCurve u σ (participations s) ε ∂π := by
        rw [lintegral_fintype, mul_comm]
        exact Finset.single_le_sum (f := fun s => sgdCurve u σ (participations s) ε * π {s}) (fun _ _ => zero_le)
          (Finset.mem_univ s₀)

/-- The same for the exact two-sided patient suprema: for each rate `0 < u ≤ 1` the random count has the larger supremum at all
sufficiently large `ε`. -/
theorem eventually_patientSup_lt {T m : ℕ} (hm0 : 1 ≤ m) (π π₀ : Measure (Fin T → Bool)) [IsProbabilityMeasure π]
    [IsProbabilityMeasure π₀] (hπ : π {s | m < participations s} ≠ 0) (hπ₀ : ∀ᵐ s ∂π₀, participations s = m) {u : ℝ≥0∞}
    (hu : u ≤ 1) (hu0 : u ≠ 0) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    ∀ᶠ ε in atTop,
      sSup (removeValues E π₀ u σ ε ∪ addValues E π₀ u σ ε) < sSup (removeValues E π u σ ε ∪ addValues E π u σ ε) := by
  filter_upwards [eventually_sgdCurve_lt_average hm0 π hπ hu hu0 hσ, eventually_ge_atTop 0] with ε h hε
  rwa [(isLUB_patientValues (E := E) π hu hσ hε).sSup_eq, (isLUB_patientValues_count (E := E) π₀ hπ₀ hu hσ hε).sSup_eq]

end Patient

end DPLean
