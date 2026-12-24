import DPLean.OneDirection.DPSGD

/-!
# Two-level sampling (hospitals, then patients): the privacy of one patient

## The setting

One training step. A hospital takes part with probability `h`. If it takes part, each of its `K` patients is sampled with
probability `u`. The output is the sum of the sampled gradients plus Gaussian noise `N(0, σ² I)` (`twoLevelPatientStep`). Each
gradient has a norm of at most `1`. The privacy unit is one patient (add or remove). The comparison is flat sampling: each patient is
sampled independently with probability `h u`. The expected number of sampled patients is the same.

`flatPatientDelta q σ ε`, written `δ_q(ε)`, is the hockey-stick value of the subsampled Gaussian with the rate `q`.
`twoLevelPatientWorst E K h u σ ε` is the worst case of two-level sampling for a hospital with `K` patients: the supremum over all
gradients of norm at most `1` in `E`, over the target patient, and over the two directions.

The meaning: with two-level sampling the privacy of a patient can be worse than with flat sampling, because all patients of one
hospital share the event "the hospital takes part". If the sum of the co-patients shows that the hospital takes part, only the
factor `u` hides the target. The loss is limited: the value is never more than `h δ_u(ε)`.

## The results

* `twoLevelPatient_remove_le`, `twoLevelPatient_add_le`, `twoLevelPatientWorst_le`: for each `K`, each dimension, all co-patient
  gradients and each `ε ≥ 0`, both directions are at most `h δ_u(ε)`. The level `ε` is the same on both sides. The bound does not
  fix a direction for the gradients, and it needs no norm bound for the co-patients.
* `flatPatientDelta_le_twoLevelPatientWorst`: for `K ≥ 1` the worst case is at least `δ_{hu}(ε)` (co-patients with gradient zero).
* `twoLevelPatientWorst_zero`: at `ε = 0` (total variation) the worst case is equal to the flat value `h u (2 Φ(1 / (2σ)) - 1)`,
  for each `K ≥ 1`. This follows easily from known results.
* `tendsto_smallCoPatients`: in one dimension, `n` co-patients with the gradient `n^(-3/4)` and a target with the gradient `1` have
  a remove divergence that tends to `h δ_u(ε)`. `tendsto_twoLevelPatientWorst` and `iSup_twoLevelPatientWorst`: the limit for
  `K → ∞` and the supremum over `K` of the worst case are equal to `h δ_u(ε)`.
* `flatPatientDelta_mul_lt`: `δ_{hu}(ε) < h δ_u(ε)` for `ε > 0`, `0 < h < 1`, `0 < u ≤ 1`.
  `flatPatientDelta_lt_twoLevelPatientWorst`: with these conditions, `K ≥ 2` patients are sufficient for a worst case that is
  strictly larger than the flat value.
* `flatPatientDelta_eq`: `δ_q(ε) = q G(1 + (e^ε - 1) / q)` with the Gaussian price `G`. So `h δ_u(ε) = h u G(1 + (e^ε - 1) / u)` and
  `δ_{hu}(ε) = h u G(1 + (e^ε - 1) / (h u))`: the difference is only the level in `G`.
* `flatPatientDelta_example`, `eventually_six_mul_flat_lt_twoLevelPatientWorst`: for `h = u = 1/10`, `σ = 1`, `e^ε = 11/10` the flat
  value is at most `1/4000`, the supremum is at least `1/625` (so the factor of the supremum is at least `6.4`), and each
  sufficiently large hospital has a worst case of more than `6` times the flat value. (Numerically the factor of the supremum is
  about `23.27`.)

## The proof

Upper bound: the case "the hospital does not take part" is the same for both inputs, so it gives the factor `h`. If the hospital
takes part, condition on the sampled co-patients and subtract their sum; the pair of one sampled patient remains. Supremum: the sum
of the `n` co-patients has the mean `m = u n^(1/4)`, which tends to `∞`, and a variance of at most `n^(-1/2)`, which tends to `0`.
For an event `T` use the event `{x | m / 2 < x ∧ x - m ∈ T}`: in the limit it shows that the hospital takes part, and then it is the
event `T` for the pair with the rate `u`. Strict inequality for `K ≥ 2`: use the best half-line of flat sampling, and give one
co-patient a small gradient `c`; the derivative of the gain at `c = 0` is
`u (1 - h) (e^ε - 1) φ(z) / σ > 0`, where `z` is the threshold in units of the noise.

## Limits

* One step. The indicators and the numbers of sampled hospitals and patients are hidden; only the noisy sum is released.
* There is no clipping of the sum of a hospital. The sampling rates do not depend on the data. A division by the expected batch size
  changes nothing; a division by the realized batch size is not covered.
* The neighbours differ in one patient (add or remove). The hospital exists for both inputs. The file has one hospital; the other
  hospitals are independent, and one can condition on their sum and subtract it. This step is not in the file.
* The supremum is over the gradients and the hospital sizes. A given hospital with given gradients can have a smaller value, also
  smaller than the flat worst-case value `δ_{hu}(ε)`. By numbers, for `h = u = σ = 0.5`, `ε = 0.1`, ten co-patients and eleven
  scalar gradients equal to `1`: two-level sampling gives about `0.0411`, the flat worst case is `0.1562`, and flat sampling with
  these same gradients gives about `0.0345`.
* The upper bound needs the norm bound for the target only. The supremum is over gradients that all have a norm of at most `1`.

## Earlier work

* arXiv 2205.01556 (Sections 3 to 5) has the same sampling of clients and records. Its Theorem 5.2 gives the bound with a released
  client indicator in different notation, and Section 5.2 discusses the convergence to this bound for large clients. So the bound and
  the supremum are partly known. We did not find a complete proof of the exact Gaussian supremum or of the strict comparison for
  finite `K`.
* arXiv 2401.16251, Lemma 2, gives the Rényi form of the bound with a released indicator, also for several local steps.
* arXiv 1911.11607 gives the Gaussian limit for Poisson sampling of one record. With the bound above it gives the factor `1 / √h`
  between the limit parameters for small rates. This file does not prove the Rényi form or this factor.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

/-! ### Mixtures with a common part -/

section Mix

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A common part with the weight `1 - q` reduces the hockey-stick divergence by the factor `q`. -/
theorem tlp_hockeyStick_mix_common_le {ε : ℝ} (hε : 0 ≤ ε) (q : ℝ≥0∞) (R P Q : Measure Ω) :
    hockeyStick ε (mix q R P) (mix q R Q) ≤ q * hockeyStick ε P Q :=
  hockeyStick_le_iff.2 (Indist.mix_common hε (hockeyStick_le_iff.1 le_rfl) q R)

/-- Two sampling levels with the same reference law are one sampling level with the product rate. -/
theorem tlp_mix_mix {h u : ℝ≥0∞} (hh : h ≤ 1) (hu : u ≤ 1) (R P : Measure Ω) :
    mix h R (mix u R P) = mix (h * u) R P := by
  have hht : h ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hh
  have e : 1 - h + h * (1 - u) = 1 - h * u := by
    rw [ENNReal.mul_sub fun _ _ => hht, mul_one]
    exact tsub_add_tsub_cancel hh (mul_le_of_le_one_right' hu)
  ext S _
  rw [mix_apply, mix_apply, mix_apply, ← e]
  ring

/-- **The exact effect of sampling in the remove direction.** For `ε ≥ 0` the divergence of the sampled pair at the level `ε` is
`q` times the divergence of the pair without sampling at the level `log (1 + (e^ε - 1) / q)`. -/
theorem tlp_hockeyStick_mix_eq {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) (R P : Measure Ω)
    [IsProbabilityMeasure R] :
    hockeyStick ε (mix q R P) R = q * hockeyStick (Real.log (1 + (Real.exp ε - 1) / q.toReal)) P R := by
  have hqt : q ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hq
  have hq' : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  have h1 : 0 ≤ (Real.exp ε - 1) / q.toReal := div_nonneg (by linarith [Real.one_le_exp hε]) hq'.le
  have e : ENNReal.ofReal (Real.exp ε) = 1 - q + q * ENNReal.ofReal (1 + (Real.exp ε - 1) / q.toReal) := by
    have hq1 : q.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hq
    nth_rw 1 2 [← ENNReal.ofReal_toReal hqt]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hq'.le, ← ENNReal.ofReal_mul hq'.le,
      ← ENNReal.ofReal_add (by linarith) (by positivity)]
    congr 1
    field_simp
    ring
  simp only [hockeyStick, ENNReal.mul_iSup]
  refine iSup_congr fun S => iSup_congr fun _ => ?_
  rw [Real.exp_log (by linarith), mix_apply, e, add_mul,
    ENNReal.add_sub_add_eq_sub_left (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)),
    ENNReal.mul_sub fun _ _ => hqt, mul_assoc]

end Mix

/-! ### Flat sampling of one patient -/

/-- The value `δ_q(ε)` of the subsampled Gaussian with the rate `q`, for one patient with a gradient of norm at most `1`:
the remove direction of the scalar pair. For `ε ≥ 0` it bounds both directions (`flatPatientDelta_add_le`), and co-patients that are
sampled independently cannot make it larger (`dominates_sampledStep_remove`). -/
noncomputable def flatPatientDelta (q : ℝ≥0∞) (σ : ℝ≥0) (ε : ℝ) : ℝ≥0∞ :=
  hockeyStick ε (pairP q 1 σ) (gaussianReal 0 (σ ^ 2))

/-- The two Gaussian laws without sampling have the GDP curve with the parameter `1 / σ`. -/
private lemma tlp_gaussian_pair {σ : ℝ≥0} (hσ : σ ≠ 0) (ε : ℝ) :
    hockeyStick ε (gaussianReal 1 (σ ^ 2)) (gaussianReal 0 (σ ^ 2)) = deltaGauss ε (1 / σ) := by
  have hσ0 : (0 : ℝ) < σ := by positivity
  have h0 : hockeyStick ε (gaussianReal (-(1 / σ)) 1) (gaussianReal 0 1) = deltaGauss ε (1 / σ) :=
    eq_of_forall_ge_iff fun δ => hockeyStick_le_iff.trans (deltaGauss_exact (by positivity) ε δ)
  have hmap : ∀ m : ℝ, (gaussianReal m 1).map (MeasurableEquiv.mulLeft₀ (-σ : ℝ) (neg_ne_zero.2 hσ0.ne'))
      = gaussianReal (-σ * m) (σ ^ 2) := by
    intro m
    change (gaussianReal m 1).map (fun x => -(σ : ℝ) * x) = _
    rw [gaussianReal_map_const_mul]
    congr 1
    ext
    simp
  have h1 := hmap 0
  have h2 := hmap (-(1 / σ))
  rw [mul_zero] at h1
  rw [show -(σ : ℝ) * -(1 / σ) = 1 by field_simp] at h2
  rw [← h1, ← h2, hockeyStick_map_equiv, h0]

/-- **The value of flat sampling.** `δ_q(ε) = q G(1 + (e^ε - 1) / q)`, where `G c = gaussCall (1 / σ) c` is the integral
`∫ (dN(1, σ²)/dN(0, σ²) - c)₊ dN(0, σ²)`. -/
theorem flatPatientDelta_eq {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    flatPatientDelta q σ ε = q * ENNReal.ofReal (gaussCall (1 / σ) (1 + (Real.exp ε - 1) / q.toReal)) := by
  have h1 : 0 ≤ (Real.exp ε - 1) / q.toReal := div_nonneg (by linarith [Real.one_le_exp hε]) ENNReal.toReal_nonneg
  have hσ0 : (0 : ℝ) < 1 / σ := by positivity
  rw [flatPatientDelta, pairP, tlp_hockeyStick_mix_eq hq0 hq hε, tlp_gaussian_pair hσ, ← ofReal_gaussCall hσ0,
    Real.exp_log (by linarith)]

theorem flatPatientDelta_zero_rate (σ : ℝ≥0) {ε : ℝ} (hε : 0 ≤ ε) : flatPatientDelta 0 σ ε = 0 := by
  have h := tlp_hockeyStick_mix_common_le hε 0 (gaussianReal 0 (σ ^ 2)) (gaussianReal 1 (σ ^ 2)) (gaussianReal 0 (σ ^ 2))
  have e : mix 0 (gaussianReal 0 (σ ^ 2)) (gaussianReal 0 (σ ^ 2)) = gaussianReal 0 (σ ^ 2) := by
    ext S _; simp [mix_apply]
  rw [e, zero_mul] at h
  exact le_antisymm h zero_le

theorem flatPatientDelta_ne_top {q : ℝ≥0∞} (hq : q ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    flatPatientDelta q σ ε ≠ ∞ := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [flatPatientDelta_zero_rate σ hε]; exact ENNReal.zero_ne_top
  · rw [flatPatientDelta_eq hq0 hq hσ hε]
    exact ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hq) ENNReal.ofReal_ne_top

/-- For `ε ≥ 0` the add direction is at most the remove direction. -/
theorem flatPatientDelta_add_le {q : ℝ≥0∞} (hq : q ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε (gaussianReal 0 (σ ^ 2)) (pairP q 1 σ) ≤ flatPatientDelta q σ ε := by
  have := SGD.isProbabilityMeasure_pairP hq 1 σ
  have h := remove_dominates_add_pipeline (fun _ : Unit => q) (fun _ => hq) (fun _ => 1) (fun _ => σ) (fun _ => hσ) hε
  have e : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (Measure.pi fun _ : Unit => μ).map (MeasurableEquiv.funUnique Unit ℝ) = μ := fun μ _ =>
    (measurePreserving_funUnique μ Unit).map_eq
  change hockeyStick ε (Measure.pi fun _ : Unit => gaussianReal 0 (σ ^ 2)) (Measure.pi fun _ : Unit => pairP q 1 σ)
    ≤ hockeyStick ε (Measure.pi fun _ : Unit => pairP q 1 σ) (Measure.pi fun _ : Unit => gaussianReal 0 (σ ^ 2)) at h
  rwa [← hockeyStick_map_equiv ε _ _ (MeasurableEquiv.funUnique Unit ℝ), e, e,
    ← hockeyStick_map_equiv ε (Measure.pi fun _ : Unit => pairP q 1 σ) _ (MeasurableEquiv.funUnique Unit ℝ), e, e] at h

/-! ### The Gaussian price at two levels -/

/-- One half-line test gives a lower bound for the price. -/
private lemma tlp_test_le_gaussCall {μ c : ℝ} (hμ : 0 < μ) (hc : 0 < c) (t : ℝ) :
    Phi (t + μ) - c * Phi t ≤ gaussCall μ c := by
  have h := stdNormalCDF_shift_le hμ (Real.log c) t
  rw [← ofReal_gaussCall hμ, Real.exp_log hc, ← ofReal_Phi, ← ofReal_Phi, ← ENNReal.ofReal_mul hc.le,
    ← ENNReal.ofReal_add (mul_nonneg hc.le (Phi_pos _).le) (gaussCall_nonneg _ _),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hc.le (Phi_pos _).le) (gaussCall_nonneg _ _))] at h
  linarith

/-- The price is strictly decreasing in the level. -/
private lemma tlp_gaussCall_lt {μ c₁ c₂ : ℝ} (hμ : 0 < μ) (h1 : 0 < c₁) (h12 : c₁ < c₂) :
    gaussCall μ c₂ < gaussCall μ c₁ := by
  have h2 : 0 < c₂ := h1.trans h12
  have e := gaussCall_eq hμ (Real.log c₂)
  rw [Real.exp_log h2] at e
  have h := tlp_test_le_gaussCall hμ h1 (-Real.log c₂ / μ - μ / 2)
  rw [show -Real.log c₂ / μ - μ / 2 + μ = -Real.log c₂ / μ + μ / 2 by ring] at h
  nlinarith [mul_pos (sub_pos.2 h12) (Phi_pos (-Real.log c₂ / μ - μ / 2))]

/-- **Strict comparison.** For `ε > 0`, `0 < h < 1` and `0 < u ≤ 1`, flat sampling with the rate `h u` has a strictly smaller value
than the bound `h δ_u(ε)` of two-level sampling. -/
theorem flatPatientDelta_mul_lt {h u : ℝ≥0∞} (hh0 : h ≠ 0) (hh : h < 1) (hu0 : u ≠ 0) (hu : u ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0)
    {ε : ℝ} (hε : 0 < ε) : flatPatientDelta (h * u) σ ε < h * flatPatientDelta u σ ε := by
  have hht : h ≠ ∞ := hh.ne_top
  have hut : u ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hu
  have hh' : 0 < h.toReal := ENNReal.toReal_pos hh0 hht
  have hu' : 0 < u.toReal := ENNReal.toReal_pos hu0 hut
  have hh1 : h.toReal < 1 := by simpa using (ENNReal.toReal_lt_toReal hht ENNReal.one_ne_top).2 hh
  have hσ0 : (0 : ℝ) < 1 / σ := by positivity
  have he : 0 < Real.exp ε - 1 := by linarith [Real.one_lt_exp_iff.2 hε]
  rw [flatPatientDelta_eq (mul_ne_zero hh0 hu0) (mul_le_one' hh.le hu) hσ hε.le, flatPatientDelta_eq hu0 hu hσ hε.le, ← mul_assoc]
  refine ENNReal.mul_lt_mul_right (mul_ne_zero hh0 hu0) (ENNReal.mul_ne_top hht hut) ?_
  have hc : 1 + (Real.exp ε - 1) / u.toReal < 1 + (Real.exp ε - 1) / (h * u).toReal := by
    rw [ENNReal.toReal_mul]
    gcongr
    exact mul_lt_of_lt_one_left hu' hh1
  have hlt := tlp_gaussCall_lt hσ0 (by positivity) hc
  exact (ENNReal.ofReal_lt_ofReal_iff ((gaussCall_nonneg _ _).trans_lt hlt)).2 hlt

/-- At `ε = 0` the value is the total variation distance, and it is linear in the rate. -/
theorem flatPatientDelta_zero {q : ℝ≥0∞} (hq : q ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    flatPatientDelta q σ 0 = q * ENNReal.ofReal (2 * Phi (1 / (2 * σ)) - 1) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [flatPatientDelta_zero_rate σ le_rfl, zero_mul]
  have hσ0 : (0 : ℝ) < 1 / σ := by positivity
  have h := gaussCall_eq hσ0 0
  rw [Real.exp_zero, neg_zero, zero_div, zero_add, zero_sub, Phi_neg, show (1 : ℝ) / σ / 2 = 1 / (2 * σ) by ring] at h
  rw [flatPatientDelta_eq hq0 hq hσ le_rfl, Real.exp_zero, sub_self, zero_div, add_zero, h]
  congr 2
  ring

/-! ### Two-level sampling -/

section Model

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {U : Type*} [Fintype U] [DecidableEq U]

/-- One step of two-level sampling for one hospital with the patients `D`: with probability `h` the hospital takes part, and then
each patient is sampled with probability `u` (`sampledStep`). The output is the sum of the sampled gradients plus `N(0, σ² I)`.
If the hospital does not take part, the output is the noise. -/
noncomputable def twoLevelPatientStep (h u : ℝ≥0∞) (σ : ℝ) (D : Finset U) (g : U → E) : Measure E :=
  mix h (isoGaussian E σ) (sampledStep u σ D g)

/-- **Upper bound, remove direction**, for each number of patients, each dimension and all gradients of the co-patients (also
gradients without a norm bound). Only the target `u₀` needs a gradient of norm at most `1`. -/
theorem twoLevelPatient_remove_le (h : ℝ≥0∞) {u : ℝ≥0∞} (hu : u ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) (D : Finset U) (g : U → E)
    {u₀ : U} (hu₀ : u₀ ∈ D) (hg : ‖g u₀‖ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε (twoLevelPatientStep h u σ D g) (twoLevelPatientStep h u σ (D.erase u₀) g)
      ≤ h * flatPatientDelta u σ ε :=
  (tlp_hockeyStick_mix_common_le hε h _ _ _).trans <| by
    gcongr
    exact dominates_sampledStep_remove hu hσ D g hu₀ hg ε

/-- **Upper bound, add direction.** -/
theorem twoLevelPatient_add_le (h : ℝ≥0∞) {u : ℝ≥0∞} (hu : u ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) (D : Finset U) (g : U → E)
    {u₀ : U} (hu₀ : u₀ ∈ D) (hg : ‖g u₀‖ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε (twoLevelPatientStep h u σ (D.erase u₀) g) (twoLevelPatientStep h u σ D g)
      ≤ h * flatPatientDelta u σ ε :=
  (tlp_hockeyStick_mix_common_le hε h _ _ _).trans <| by
    gcongr
    exact (dominates_sampledStep_add hu hσ D g hu₀ hg ε).trans (flatPatientDelta_add_le hu hσ hε)

variable (E) in
/-- The worst case of two-level sampling for a hospital with `K` patients: the supremum over all gradients of norm at most `1` in
`E`, over the target patient `i₀`, and over the two directions (remove and add). -/
noncomputable def twoLevelPatientWorst (K : ℕ) (h u : ℝ≥0∞) (σ : ℝ≥0) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (g : Fin K → E) (_ : ∀ i, ‖g i‖ ≤ 1) (i₀ : Fin K),
    max (hockeyStick ε (twoLevelPatientStep h u σ Finset.univ g) (twoLevelPatientStep h u σ (Finset.univ.erase i₀) g))
      (hockeyStick ε (twoLevelPatientStep h u σ (Finset.univ.erase i₀) g) (twoLevelPatientStep h u σ Finset.univ g))

/-- **The bound for each hospital size**: the worst case is at most `h δ_u(ε)`. -/
theorem twoLevelPatientWorst_le (K : ℕ) (h : ℝ≥0∞) {u : ℝ≥0∞} (hu : u ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    twoLevelPatientWorst E K h u σ ε ≤ h * flatPatientDelta u σ ε :=
  iSup_le fun g => iSup_le fun hg => iSup_le fun i₀ =>
    max_le (twoLevelPatient_remove_le h hu hσ _ g (Finset.mem_univ i₀) (hg i₀) hε)
      (twoLevelPatient_add_le h hu hσ _ g (Finset.mem_univ i₀) (hg i₀) hε)

/-! ### Reduction to one dimension -/

private lemma tlp_isoGaussian_real (σ : ℝ≥0) : isoGaussian ℝ σ = gaussianReal 0 (σ ^ 2) := by
  have h := isoGaussian_map_inner σ (e := (1 : ℝ)) (by simp)
  simpa using h

omit [DecidableEq U] in
/-- The coordinate in the direction `e` of a step with the gradients `a i • e` is the scalar step with the gradients `a i`. -/
private lemma tlp_sampledStep_map_inner (u : ℝ≥0∞) (σ : ℝ≥0) (D : Finset U) (a : U → ℝ) {e : E} (he : ‖e‖ = 1) :
    (sampledStep u σ D fun i => a i • e).map (fun x => inner ℝ e x) = sampledStep u σ D a := by
  have hin : Measurable fun x : E => inner ℝ e x := by fun_prop
  ext S hS
  rw [Measure.map_apply hin hS, sampledStep, sampledStep, Measure.bind_apply (hin hS) Measurable.of_discrete.aemeasurable,
    Measure.bind_apply hS Measurable.of_discrete.aemeasurable]
  refine lintegral_congr fun b => ?_
  rw [← Measure.map_apply hin hS, Measure.map_map hin (by fun_prop), tlp_isoGaussian_real, ← isoGaussian_map_inner σ he,
    Measure.map_map (by fun_prop) hin]
  congr 2
  funext x
  simp [inner_add_right, ← Finset.sum_smul, real_inner_smul_right, he]

omit [DecidableEq U] in
private lemma tlp_step_map_inner (h u : ℝ≥0∞) (σ : ℝ≥0) (D : Finset U) (a : U → ℝ) {e : E} (he : ‖e‖ = 1) :
    (twoLevelPatientStep h u σ D fun i => a i • e).map (fun x => inner ℝ e x) = twoLevelPatientStep h u σ D a := by
  rw [twoLevelPatientStep, mix_map _ _ _ (by fun_prop), tlp_sampledStep_map_inner u σ D a he, isoGaussian_map_inner σ he,
    twoLevelPatientStep, tlp_isoGaussian_real]

/-- A scalar configuration gives a lower bound for the worst case in each space `E` with a nonzero vector. -/
theorem le_twoLevelPatientWorst [Nontrivial E] {K : ℕ} (h u : ℝ≥0∞) (σ : ℝ≥0) (ε : ℝ) {a : Fin K → ℝ} (ha : ∀ i, |a i| ≤ 1)
    (i₀ : Fin K) :
    hockeyStick ε (twoLevelPatientStep h u σ Finset.univ a) (twoLevelPatientStep h u σ (Finset.univ.erase i₀) a)
      ≤ twoLevelPatientWorst E K h u σ ε := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  refine le_trans ?_ (le_iSup₂_of_le (fun i => a i • e) (fun i => by simpa [norm_smul, he] using ha i)
    (le_iSup_of_le i₀ (le_max_left _ _)))
  rw [← tlp_step_map_inner h u σ _ a he, ← tlp_step_map_inner h u σ (Finset.univ.erase i₀) a he]
  exact hockeyStick_map_le ε _ _ (by fun_prop)

end Model

/-! ### The laws of one dimension as Gaussian mixtures -/

section Scalar

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The sum of the sampled gradients of the co-patients of `u₀`. -/
private noncomputable def tlpSum (a : U → ℝ) (u₀ : U) (b : U → Bool) : ℝ := ∑ i ∈ Finset.univ.erase u₀ with b i = true, a i

private lemma tlp_mix_real {Ω : Type*} [MeasurableSpace Ω] {q : ℝ≥0∞} (hq : q ≤ 1) (R P : Measure Ω) [IsFiniteMeasure R]
    [IsFiniteMeasure P] (A : Set Ω) : (mix q R P).real A = (1 - q.toReal) * R.real A + q.toReal * P.real A := by
  have hqt : q ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hq
  rw [measureReal_def, mix_apply, ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
    (ENNReal.mul_ne_top hqt (measure_ne_top _ _)), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le hq ENNReal.one_ne_top, ENNReal.toReal_one]
  rfl

/-- The law without the target: `N(0, σ²)` with the weight `1 - h`, and `N(S, σ²)` with the weight `h`, where `S` is the random
sum of the co-patients. -/
theorem twoLevelPatient_without_real {h u : ℝ≥0∞} (hh : h ≤ 1) (hu : u ≤ 1) (σ : ℝ≥0) (a : U → ℝ) (u₀ : U) {A : Set ℝ}
    (hA : MeasurableSet A) :
    (twoLevelPatientStep h u σ (Finset.univ.erase u₀) a).real A = (1 - h.toReal) * (gaussianReal 0 (σ ^ 2)).real A
      + h.toReal * ∫ b, (gaussianReal (∑ i ∈ Finset.univ.erase u₀ with b i = true, a i) (σ ^ 2)).real A ∂(bernoulliMask U u) := by
  have : Fact (u ≤ 1) := ⟨hu⟩
  have := SGD.isProbabilityMeasure_sampledStep hu (σ : ℝ) (Finset.univ.erase u₀) a
  rw [twoLevelPatientStep, tlp_mix_real hh, tlp_isoGaussian_real]
  congr 2
  simp only [measureReal_def]
  rw [sampledStep, Measure.bind_apply hA Measurable.of_discrete.aemeasurable, tlp_isoGaussian_real,
    integral_toReal Measurable.of_discrete.aemeasurable (ae_of_all _ fun b => measure_lt_top _ _)]
  simp_rw [gaussianReal_map_const_add, zero_add]

/-- The law with the target: `N(0, σ²)` with the weight `1 - h`, `N(S, σ²)` with the weight `h (1 - u)` and `N(v + S, σ²)` with
the weight `h u`, where `v` is the gradient of the target and `S` is the same random sum of the co-patients. -/
theorem twoLevelPatient_with_real {h u : ℝ≥0∞} (hh : h ≤ 1) (hu : u ≤ 1) (σ : ℝ≥0) (a : U → ℝ) (u₀ : U) {A : Set ℝ}
    (hA : MeasurableSet A) :
    (twoLevelPatientStep h u σ Finset.univ a).real A = (1 - h.toReal) * (gaussianReal 0 (σ ^ 2)).real A
      + h.toReal *
        ((1 - u.toReal) * ∫ b, (gaussianReal (∑ i ∈ Finset.univ.erase u₀ with b i = true, a i) (σ ^ 2)).real A ∂(bernoulliMask U u)
        + u.toReal *
          ∫ b, (gaussianReal (a u₀ + ∑ i ∈ Finset.univ.erase u₀ with b i = true, a i) (σ ^ 2)).real A ∂(bernoulliMask U u)) := by
  have : Fact (u ≤ 1) := ⟨hu⟩
  have := SGD.isProbabilityMeasure_sampledStep hu (σ : ℝ) Finset.univ a
  rw [twoLevelPatientStep, tlp_mix_real hh, tlp_isoGaussian_real]
  congr 2
  rw [measureReal_def, sampledStep_eq_bind_mix hu _ _ a (Finset.mem_univ u₀), tlp_isoGaussian_real, gaussianReal_map_const_add,
    zero_add, Measure.bind_apply hA Measurable.of_discrete.aemeasurable,
    ← integral_toReal Measurable.of_discrete.aemeasurable (ae_of_all _ fun b => by
      rw [mix_map _ _ _ (by fun_prop), mix_apply]
      exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (tsub_le_self.trans_lt ENNReal.one_lt_top) (measure_lt_top _ _),
        ENNReal.mul_lt_top (hu.trans_lt ENNReal.one_lt_top) (measure_lt_top _ _)⟩),
    ← integral_const_mul, ← integral_const_mul, ← integral_add Integrable.of_finite Integrable.of_finite]
  refine integral_congr_ae (ae_of_all _ fun b => ?_)
  have e := tlp_mix_real hu (gaussianReal (∑ i ∈ Finset.univ.erase u₀ with b i = true, a i) (σ ^ 2))
    (gaussianReal (a u₀ + ∑ i ∈ Finset.univ.erase u₀ with b i = true, a i) (σ ^ 2)) A
  simp only [mix_map _ _ _ (measurable_const_add (∑ i ∈ Finset.univ.erase u₀ with b i = true, a i)), gaussianReal_map_const_add,
    zero_add]
  exact e

end Scalar

/-! ### The lower bound for each hospital size -/

/-- If the co-patients have zero gradients, two-level sampling is flat sampling with the rate `h u`. -/
private lemma tlp_zero_copatients {K : ℕ} {h u : ℝ≥0∞} (hh : h ≤ 1) (hu : u ≤ 1) (σ : ℝ≥0) (i₀ : Fin K) :
    twoLevelPatientStep h u σ Finset.univ (Pi.single i₀ (1 : ℝ)) = pairP (h * u) 1 σ ∧
      twoLevelPatientStep h u σ (Finset.univ.erase i₀) (Pi.single i₀ (1 : ℝ)) = gaussianReal 0 (σ ^ 2) := by
  have : Fact (u ≤ 1) := ⟨hu⟩
  have hs : ∀ b : Fin K → Bool, ∑ i ∈ Finset.univ.erase i₀ with b i = true, Pi.single i₀ (1 : ℝ) i = 0 := fun b =>
    Finset.sum_eq_zero fun i hi => by
      rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_filter i hi))]
  constructor
  · rw [twoLevelPatientStep, sampledStep_eq_bind_mix hu _ _ _ (Finset.mem_univ i₀)]
    simp only [hs, zero_add, Measure.map_id', Measure.bind_const, measure_univ, one_smul, Pi.single_eq_same]
    rw [tlp_mix_mix hh hu, tlp_isoGaussian_real, gaussianReal_map_const_add, zero_add, pairP]
  · rw [twoLevelPatientStep, sampledStep]
    simp only [hs, zero_add, Measure.map_id', Measure.bind_const, measure_univ, one_smul]
    rw [tlp_isoGaussian_real]
    ext S _
    rw [mix_apply, ← add_mul, tsub_add_cancel_of_le hh, one_mul]

section Bounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Lower bound for each hospital size `K ≥ 1`**: the worst case is at least the value of flat sampling with the rate `h u`. -/
theorem flatPatientDelta_le_twoLevelPatientWorst [Nontrivial E] {K : ℕ} (hK : 1 ≤ K) {h u : ℝ≥0∞} (hh : h ≤ 1) (hu : u ≤ 1)
    (σ : ℝ≥0) (ε : ℝ) : flatPatientDelta (h * u) σ ε ≤ twoLevelPatientWorst E K h u σ ε := by
  have h1 := le_twoLevelPatientWorst (E := E) h u σ ε (a := Pi.single (⟨0, hK⟩ : Fin K) (1 : ℝ)) (fun i => by
    rcases eq_or_ne i ⟨0, hK⟩ with rfl | hi
    · simp
    · simp [Pi.single_eq_of_ne hi]) ⟨0, hK⟩
  rwa [(tlp_zero_copatients hh hu σ _).1, (tlp_zero_copatients hh hu σ _).2] at h1

/-- **Total variation (`ε = 0`)**: for each hospital size the worst case of two-level sampling is the value of flat sampling. -/
theorem twoLevelPatientWorst_zero [Nontrivial E] {K : ℕ} (hK : 1 ≤ K) {h u : ℝ≥0∞} (hh : h ≤ 1) (hu : u ≤ 1) {σ : ℝ≥0}
    (hσ : σ ≠ 0) :
    twoLevelPatientWorst E K h u σ 0 = flatPatientDelta (h * u) σ 0 ∧
      twoLevelPatientWorst E K h u σ 0 = h * u * ENNReal.ofReal (2 * Phi (1 / (2 * σ)) - 1) := by
  have h1 := flatPatientDelta_le_twoLevelPatientWorst (E := E) hK hh hu σ 0
  have h2 := twoLevelPatientWorst_le (E := E) K h hu hσ le_rfl
  rw [flatPatientDelta_zero (mul_le_one' hh hu) hσ] at h1 ⊢
  rw [flatPatientDelta_zero hu hσ, ← mul_assoc] at h2
  exact ⟨le_antisymm h2 h1, le_antisymm h2 h1⟩

end Bounds

/-! ### Large hospitals: the bound is the supremum -/

/-- A shift by `d` changes the probability of an event by at most `|d| / σ`. -/
private lemma tlp_abs_gauss_sub_le {σ : ℝ≥0} (hσ : σ ≠ 0) (a d : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    |(gaussianReal (a + d) (σ ^ 2)).real A - (gaussianReal a (σ ^ 2)).real A| ≤ |d| / σ := by
  have hσ0 : (0 : ℝ) < σ := by positivity
  -- one inequality for each shift
  have key : ∀ (a d : ℝ), (gaussianReal (a + d) (σ ^ 2)).real A ≤ (gaussianReal a (σ ^ 2)).real A + |d| / σ := by
    intro a d
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    have hμ : 0 < |d| / σ := div_pos (abs_pos.2 hd) hσ0
    have hB : MeasurableSet ((fun x => a + x) ⁻¹' A) := measurable_const_add a hA
    have h := (isoGaussian_isGDPNoise (E := ℝ) hσ0).shift d hB
    rw [tlp_isoGaussian_real, gaussianReal_map_add_const, ← Measure.map_apply (measurable_const_add a) hA,
      ← Measure.map_apply (measurable_const_add a) hA, gaussianReal_map_const_add, gaussianReal_map_const_add, zero_add, zero_add,
      Real.norm_eq_abs] at h
    have h2 := h.trans (Curve.gdp_le_approx hμ le_rfl _)
    rw [Curve.approx_apply, Real.exp_zero, ENNReal.ofReal_one, one_mul, ← ofReal_gaussCall hμ, gaussCall_eq hμ] at h2
    have h3 := ENNReal.toReal_mono (by finiteness) h2
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at h3
    -- `2 Φ(x / 2) - 1 ≤ x`
    have h4 : Phi (|d| / σ / 2) - Phi 0 ≤ 1 * (|d| / σ / 2 - 0) := by
      refine Convex.image_sub_le_mul_sub_of_deriv_le convex_univ continuous_Phi.continuousOn
        (fun x _ => (hasDerivAt_Phi x).differentiableAt.differentiableWithinAt) (fun x _ => ?_) 0 (mem_univ _) _ (mem_univ _)
        (by positivity)
      rw [(hasDerivAt_Phi x).deriv, phi_eq]
      have hs : 1 ≤ √(2 * Real.pi) := Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three])
      calc (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) ≤ 1 * 1 := by
            gcongr
            · exact inv_le_one_of_one_le₀ hs
            · exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
        _ = 1 := one_mul 1
    have h5 : Phi 0 = 1 / 2 := by have := Phi_neg 0; rw [neg_zero] at this; linarith
    have h6 : (ENNReal.ofReal (Phi (-0 / (|d| / σ) + |d| / σ / 2) - Real.exp 0 * Phi (-0 / (|d| / σ) - |d| / σ / 2))).toReal
        ≤ |d| / σ := by
      refine ENNReal.toReal_le_of_le_ofReal hμ.le (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.exp_zero, neg_zero, zero_div, zero_add, zero_sub, Phi_neg]
      linarith
    simp only [measureReal_def]
    rw [add_comm a d]
    linarith
  rw [abs_sub_le_iff]
  constructor
  · linarith [key a d]
  · have h := key (a + d) (-d)
    rw [add_neg_cancel_right, abs_neg] at h
    linarith

/-- The mean probability of the shifted event for a random shift `S` with the mean `m` and a small variance. The event
`{x | m / 2 < x ∧ x - m ∈ T}` reads "the hospital takes part, and the output minus `m` is in `T`". -/
private lemma tlp_abs_avg_sub_le {B : Type*} [Finite B] [MeasurableSpace B] [MeasurableSingletonClass B] (ρ : Measure B)
    [IsProbabilityMeasure ρ] (S : B → ℝ) {σ : ℝ≥0} (hσ : σ ≠ 0) (a : ℝ) {m V : ℝ} (hm : ∫ b, S b ∂ρ = m) (hV : Var[S; ρ] ≤ V)
    {T : Set ℝ} (hT : MeasurableSet T) :
    |(∫ b, (gaussianReal (a + S b) (σ ^ 2)).real {x | m / 2 < x ∧ x - m ∈ T} ∂ρ) - (gaussianReal a (σ ^ 2)).real T|
      ≤ √V / σ + (gaussianReal a (σ ^ 2)).real (Iic (-(m / 2))) := by
  have hσ0 : (0 : ℝ) < σ := by positivity
  set T' : Set ℝ := T \ Iic (-(m / 2)) with hT'
  have hT'm : MeasurableSet T' := hT.diff measurableSet_Iic
  -- translate the event by `m`
  have h1 : ∀ b, (gaussianReal (a + S b) (σ ^ 2)).real {x | m / 2 < x ∧ x - m ∈ T}
      = (gaussianReal (a + (S b - m)) (σ ^ 2)).real T' := fun b => by
    have e : (gaussianReal (a + S b) (σ ^ 2)).map (fun x => x + -m) = gaussianReal (a + (S b - m)) (σ ^ 2) := by
      rw [gaussianReal_map_add_const]; congr 1; ring
    rw [← e, measureReal_def, measureReal_def, Measure.map_apply (measurable_add_const _) hT'm]
    congr 2
    ext x
    simp only [hT', mem_ofPred_eq, mem_preimage, Set.mem_sdiff, mem_Iic, not_le, ← sub_eq_add_neg]
    constructor
    · rintro ⟨h, h'⟩; exact ⟨h', by linarith⟩
    · rintro ⟨h', h⟩; exact ⟨by linarith, h'⟩
  simp_rw [h1]
  -- the mean absolute deviation is at most the square root of the variance
  have h2 : ∫ b, |S b - m| ∂ρ ≤ √V := by
    have hv := variance_nonneg (fun b => |S b - m|) ρ
    rw [variance_eq_sub (MemLp.of_discrete)] at hv
    have hS : Var[S; ρ] = ∫ b, (S b - m) ^ 2 ∂ρ := by rw [variance_eq_integral Measurable.of_discrete.aemeasurable, hm]
    refine Real.le_sqrt_of_sq_le (le_trans ?_ hV)
    rw [hS]
    simp only [Pi.pow_apply, sq_abs] at hv
    linarith
  have h3 : |(∫ b, (gaussianReal (a + (S b - m)) (σ ^ 2)).real T' ∂ρ) - (gaussianReal a (σ ^ 2)).real T'| ≤ √V / σ := by
    have e : (∫ b, (gaussianReal (a + (S b - m)) (σ ^ 2)).real T' ∂ρ) - (gaussianReal a (σ ^ 2)).real T'
        = ∫ b, ((gaussianReal (a + (S b - m)) (σ ^ 2)).real T' - (gaussianReal a (σ ^ 2)).real T') ∂ρ := by
      rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ, one_smul]
    rw [e]
    refine (abs_integral_le_integral_abs).trans ((integral_mono Integrable.of_finite Integrable.of_finite
      fun b => tlp_abs_gauss_sub_le hσ a (S b - m) hT'm).trans ?_)
    rw [integral_div]
    gcongr
  have h4 : |(gaussianReal a (σ ^ 2)).real T' - (gaussianReal a (σ ^ 2)).real T|
      ≤ (gaussianReal a (σ ^ 2)).real (Iic (-(m / 2))) := by
    have h5 : (gaussianReal a (σ ^ 2)).real T' ≤ (gaussianReal a (σ ^ 2)).real T := measureReal_mono sdiff_subset
    have h6 := measureReal_union_le (μ := gaussianReal a (σ ^ 2)) T' (Iic (-(m / 2)))
    have h7 : (gaussianReal a (σ ^ 2)).real T ≤ (gaussianReal a (σ ^ 2)).real (T' ∪ Iic (-(m / 2))) :=
      measureReal_mono (by rw [hT', sdiff_union_self]; exact subset_union_left)
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  exact (abs_sub_le _ _ _).trans (add_le_add h3 h4)

/-- The configuration with `n` co-patients: the target `0` has the gradient `1`, each co-patient has the gradient `c`. -/
noncomputable def smallCoPatients (n : ℕ) (c : ℝ) (i : Fin (n + 1)) : ℝ := if i = 0 then 1 else c

/-- The sum of the sampled co-patients has the mean `n u c` and a variance of at most `n c²`. -/
private lemma tlp_cfg_moments (n : ℕ) (c : ℝ) {u : ℝ≥0∞} (hu : u ≤ 1) :
    ∫ b, (∑ i ∈ Finset.univ.erase 0 with b i = true, smallCoPatients n c i) ∂(bernoulliMask (Fin (n + 1)) u) = u.toReal * (n * c) ∧
      Var[fun b => ∑ i ∈ Finset.univ.erase 0 with b i = true, smallCoPatients n c i; bernoulliMask (Fin (n + 1)) u] ≤ n * c ^ 2 := by
  have : Fact (u ≤ 1) := ⟨hu⟩
  have hp : IsProbabilityMeasure (mix u (Measure.dirac false) (Measure.dirac true)) := mix_isProbabilityMeasure u hu _ _
  set X : Fin (n + 1) → Bool → ℝ := fun i t => if i = 0 then 0 else if t then c else 0 with hX
  have e : (fun b : Fin (n + 1) → Bool => ∑ i ∈ Finset.univ.erase 0 with b i = true, smallCoPatients n c i)
      = ∑ i, fun b : Fin (n + 1) → Bool => X i (b i) := by
    funext b
    rw [Finset.sum_apply, Finset.sum_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
    simp only [hX, ite_true, zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [smallCoPatients, Finset.ne_of_mem_erase hi]
  -- one bit
  have hb : ∀ f : Bool → ℝ, ∫ t, f t ∂(mix u (Measure.dirac false) (Measure.dirac true))
      = (1 - u.toReal) * f false + u.toReal * f true := fun f => by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [tlp_mix_real hu, smul_eq_mul]
    simp [measureReal_def]
    ring
  constructor
  · have e' : ∀ b : Fin (n + 1) → Bool, ∑ i ∈ Finset.univ.erase 0 with b i = true, smallCoPatients n c i = ∑ i, X i (b i) := fun b => by
      simpa using congrFun e b
    simp_rw [e']
    rw [integral_finsetSum _ fun i _ => Integrable.of_finite]
    have h1 : ∀ i, ∫ b, X i (b i) ∂(bernoulliMask (Fin (n + 1)) u) = if i = 0 then 0 else u.toReal * c := fun i => by
      have h := integral_map (μ := bernoulliMask (Fin (n + 1)) u) (φ := Function.eval i) (f := X i)
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable
      rw [bernoulliMask, (measurePreserving_eval (fun _ => mix u (Measure.dirac false) (Measure.dirac true)) i).map_eq, hb] at h
      refine h.symm.trans ?_
      by_cases hi : i = 0 <;> simp [hX, hi]
    simp_rw [h1, Fin.sum_univ_succ]
    simp only [Fin.succ_ne_zero, ite_true, ite_false, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  · rw [e, bernoulliMask, variance_sum_pi fun i => MemLp.of_discrete, Fin.sum_univ_succ]
    have h0 : Var[X 0; mix u (Measure.dirac false) (Measure.dirac true)] = 0 := by
      rw [show X 0 = 0 from funext fun t => by simp [hX], variance_zero]
    have h1 : ∀ i : Fin n, Var[X i.succ; mix u (Measure.dirac false) (Measure.dirac true)] ≤ c ^ 2 := fun i => by
      refine (variance_le_expectation_sq Measurable.of_discrete.aestronglyMeasurable).trans ?_
      rw [hb fun t => (X i.succ ^ 2) t]
      have hu1 : u.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hu
      simp only [hX, Pi.pow_apply, Fin.succ_ne_zero, ite_false, ite_true, Bool.false_eq_true]
      nlinarith [sq_nonneg c]
    rw [h0, zero_add]
    refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The probability of a lower half-line that moves to `-∞` tends to `0`. -/
private lemma tlp_tendsto_Iic (a : ℝ) (σ : ℝ≥0) {m : ℕ → ℝ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => (gaussianReal a (σ ^ 2)).real (Iic (-(m n / 2)))) atTop (𝓝 0) := by
  have h := (tendsto_cdf_atBot (gaussianReal a (σ ^ 2))).comp
    (tendsto_neg_atTop_atBot.comp (hm.atTop_div_const (by norm_num : (0 : ℝ) < 2)))
  simpa [Function.comp_def, cdf_eq_real] using h

/-- One event: the gain of the shifted event tends to `h` times the gain of `T` for the pair with the rate `u`. -/
private lemma tlp_tendsto_gain {h u : ℝ≥0∞} (hh : h ≤ 1) (hu : u ≤ 1) (hu0 : u ≠ 0) {σ : ℝ≥0} (hσ : σ ≠ 0) (ε : ℝ) {c : ℕ → ℝ}
    (hc1 : Tendsto (fun n : ℕ => n * c n) atTop atTop) (hc2 : Tendsto (fun n : ℕ => n * c n ^ 2) atTop (𝓝 0)) {T : Set ℝ}
    (hT : MeasurableSet T) :
    Tendsto (fun n : ℕ =>
      (twoLevelPatientStep h u σ Finset.univ (smallCoPatients n (c n))).real {x | u.toReal * (n * c n) / 2 < x ∧ x - u.toReal * (n * c n) ∈ T}
        - Real.exp ε * (twoLevelPatientStep h u σ (Finset.univ.erase 0) (smallCoPatients n (c n))).real
          {x | u.toReal * (n * c n) / 2 < x ∧ x - u.toReal * (n * c n) ∈ T}) atTop
      (𝓝 (h.toReal * ((pairP u 1 σ).real T - Real.exp ε * (gaussianReal 0 (σ ^ 2)).real T))) := by
  have : Fact (u ≤ 1) := ⟨hu⟩
  have hu' : 0 < u.toReal := ENNReal.toReal_pos hu0 (ne_top_of_le_ne_top ENNReal.one_ne_top hu)
  set m : ℕ → ℝ := fun n => u.toReal * (n * c n) with hm
  have hmt : Tendsto m atTop atTop := hc1.const_mul_atTop hu'
  set A : ℕ → Set ℝ := fun n => {x | m n / 2 < x ∧ x - m n ∈ T} with hA
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    (measurableSet_lt measurable_const measurable_id).inter ((measurable_id.sub_const (m n)) hT)
  -- the hospital does not take part
  have h0 : Tendsto (fun n => (gaussianReal 0 (σ ^ 2)).real (A n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) (tlp_tendsto_Iic 0 σ hmt)
    have e : (gaussianReal 0 (σ ^ 2)).map (fun x => -x) = gaussianReal 0 (σ ^ 2) := by rw [gaussianReal_map_neg, neg_zero]
    nth_rw 2 [← e]
    rw [measureReal_def, measureReal_def, Measure.map_apply measurable_neg measurableSet_Iic]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun x hx => ?_)
    have : m n / 2 < x := hx.1
    simp only [mem_preimage, mem_Iic]
    linarith
  -- the hospital takes part
  have h1 : ∀ a : ℝ, Tendsto (fun n => ∫ b, (gaussianReal (a + ∑ i ∈ Finset.univ.erase 0 with b i = true, smallCoPatients n (c n) i)
      (σ ^ 2)).real (A n) ∂(bernoulliMask (Fin (n + 1)) u)) atTop (𝓝 ((gaussianReal a (σ ^ 2)).real T)) := fun a => by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun n => dist_nonneg) (fun n => (tlp_abs_avg_sub_le (bernoulliMask (Fin (n + 1)) u) _ hσ a
      (tlp_cfg_moments n (c n) hu).1 (tlp_cfg_moments n (c n) hu).2 hT)) ?_
    have h2 := ((Real.continuous_sqrt.tendsto 0).comp hc2).div_const (σ : ℝ)
    rw [Real.sqrt_zero, zero_div] at h2
    simpa using h2.add (tlp_tendsto_Iic a σ hmt)
  have h10 := h1 0
  simp only [zero_add] at h10
  have hw : ∀ n, (twoLevelPatientStep h u σ (Finset.univ.erase 0) (smallCoPatients n (c n))).real (A n) = _ := fun n =>
    twoLevelPatient_without_real hh hu σ (smallCoPatients n (c n)) 0 (hAm n)
  have hv : ∀ n, (twoLevelPatientStep h u σ Finset.univ (smallCoPatients n (c n))).real (A n) = _ := fun n =>
    twoLevelPatient_with_real hh hu σ (smallCoPatients n (c n)) 0 (hAm n)
  have hone : ∀ n, smallCoPatients n (c n) 0 = 1 := fun n => by simp [smallCoPatients]
  change Tendsto (fun n => (twoLevelPatientStep h u σ Finset.univ (smallCoPatients n (c n))).real (A n)
    - Real.exp ε * (twoLevelPatientStep h u σ (Finset.univ.erase 0) (smallCoPatients n (c n))).real (A n)) atTop _
  simp_rw [hw, hv, hone]
  have hlim := ((h0.const_mul (1 - h.toReal)).add
    (((h10.const_mul (1 - u.toReal)).add ((h1 1).const_mul u.toReal)).const_mul h.toReal)).sub
      (((h0.const_mul (1 - h.toReal)).add (h10.const_mul h.toReal)).const_mul (Real.exp ε))
  convert hlim using 2
  rw [pairP, tlp_mix_real hu]
  ring

section Prob

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem isProbabilityMeasure_twoLevelPatientStep {U : Type*} [Fintype U] {h u : ℝ≥0∞} (hh : h ≤ 1) (hu : u ≤ 1)
    (σ : ℝ≥0) (D : Finset U) (g : U → E) : IsProbabilityMeasure (twoLevelPatientStep h u σ D g) := by
  have := SGD.isProbabilityMeasure_sampledStep hu (σ : ℝ) D g
  exact mix_isProbabilityMeasure h hh _ _

end Prob

private lemma tlp_sub_eq_ofReal {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (A : Set Ω) : P A - ENNReal.ofReal (Real.exp ε) * Q A = ENNReal.ofReal (P.real A - Real.exp ε * Q.real A) := by
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_mul (Real.exp_pos ε).le, ofReal_measureReal, ofReal_measureReal]

private lemma tlp_gain_le {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {A : Set Ω} (hA : MeasurableSet A) : ENNReal.ofReal (P.real A - Real.exp ε * Q.real A) ≤ hockeyStick ε P Q := by
  rw [← tlp_sub_eq_ofReal, tsub_le_iff_left]
  exact apply_le_hockeyStick ε P Q hA

/-- **The bound is approached.** If `n c_n → ∞` and `n c_n² → 0`, the remove divergence for `n` co-patients with the gradient `c_n`
tends to `h δ_u(ε)`. -/
theorem tendsto_smallCoPatients_of {h u : ℝ≥0∞} (hh : h ≤ 1) (hu : u ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) {ε : ℝ} (hε : 0 ≤ ε)
    {c : ℕ → ℝ} (hc1 : Tendsto (fun n : ℕ => n * c n) atTop atTop) (hc2 : Tendsto (fun n : ℕ => n * c n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => hockeyStick ε (twoLevelPatientStep h u σ Finset.univ (smallCoPatients n (c n)))
      (twoLevelPatientStep h u σ (Finset.univ.erase 0) (smallCoPatients n (c n)))) atTop (𝓝 (h * flatPatientDelta u σ ε)) := by
  have hht : h ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hh
  have hle : ∀ n : ℕ, hockeyStick ε (twoLevelPatientStep h u σ Finset.univ (smallCoPatients n (c n)))
      (twoLevelPatientStep h u σ (Finset.univ.erase 0) (smallCoPatients n (c n))) ≤ h * flatPatientDelta u σ ε := fun n =>
    twoLevelPatient_remove_le h hu hσ _ _ (Finset.mem_univ 0) (by simp [smallCoPatients]) hε
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [flatPatientDelta_zero_rate σ hε, mul_zero] at hle ⊢
    simp_rw [fun n => le_antisymm (hle n) zero_le]
    exact tendsto_const_nhds
  refine tendsto_of_le_liminf_of_limsup_le ?_ (limsup_le_of_le (h := Eventually.of_forall hle))
  rw [flatPatientDelta, hockeyStick, ENNReal.mul_iSup]
  refine iSup_le fun T => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hT => ?_
  have := SGD.isProbabilityMeasure_pairP hu 1 σ
  have e : h * (pairP u 1 σ T - ENNReal.ofReal (Real.exp ε) * gaussianReal 0 (σ ^ 2) T)
      = ENNReal.ofReal (h.toReal * ((pairP u 1 σ).real T - Real.exp ε * (gaussianReal 0 (σ ^ 2)).real T)) := by
    rw [tlp_sub_eq_ofReal, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hht]
  have hlim := (ENNReal.continuous_ofReal.tendsto _).comp (tlp_tendsto_gain hh hu hu0 hσ ε hc1 hc2 hT)
  rw [e, ← hlim.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
  have := isProbabilityMeasure_twoLevelPatientStep hh hu σ Finset.univ (smallCoPatients n (c n))
  have := isProbabilityMeasure_twoLevelPatientStep hh hu σ (Finset.univ.erase 0) (smallCoPatients n (c n))
  exact tlp_gain_le ε _ _ ((measurableSet_lt measurable_const measurable_id).inter ((measurable_id.sub_const _) hT))

/-- **The configuration of the report**: `n` co-patients with the gradient `n^(-3/4)`, in one dimension. The remove divergence tends
to `h δ_u(ε)`. -/
theorem tendsto_smallCoPatients {h u : ℝ≥0∞} (hh : h ≤ 1) (hu : u ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    Tendsto (fun n : ℕ =>
      hockeyStick ε (twoLevelPatientStep h u σ Finset.univ (smallCoPatients n ((n : ℝ) ^ (-(3 / 4) : ℝ))))
        (twoLevelPatientStep h u σ (Finset.univ.erase 0) (smallCoPatients n ((n : ℝ) ^ (-(3 / 4) : ℝ)))))
      atTop (𝓝 (h * flatPatientDelta u σ ε)) := by
  refine tendsto_smallCoPatients_of hh hu hσ hε ?_ ?_
  · refine ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Function.comp_apply]
    nth_rw 2 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn']
    norm_num
  · refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Function.comp_apply, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
    nth_rw 2 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn']
    norm_num

section Sup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **The worst case tends to `h δ_u(ε)`** when the number of patients of the hospital tends to infinity. -/
theorem tendsto_twoLevelPatientWorst {h u : ℝ≥0∞} (hh : h ≤ 1) (hu : u ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    Tendsto (fun K => twoLevelPatientWorst E K h u σ ε) atTop (𝓝 (h * flatPatientDelta u σ ε)) := by
  refine (tendsto_add_atTop_iff_nat 1).1 (tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_smallCoPatients hh hu hσ hε)
    tendsto_const_nhds (fun n => le_twoLevelPatientWorst h u σ ε (fun i => ?_) 0) fun n => twoLevelPatientWorst_le _ h hu hσ hε)
  unfold smallCoPatients
  split_ifs
  · simp
  rw [abs_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, Real.zero_rpow (by norm_num)]; exact zero_le_one
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)

/-- **The exact supremum over the hospital sizes** is `h δ_u(ε)`. -/
theorem iSup_twoLevelPatientWorst {h u : ℝ≥0∞} (hh : h ≤ 1) (hu : u ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    ⨆ K, twoLevelPatientWorst E K h u σ ε = h * flatPatientDelta u σ ε :=
  le_antisymm (iSup_le fun K => twoLevelPatientWorst_le K h hu hσ hε)
    (le_of_tendsto' (tendsto_twoLevelPatientWorst hh hu hσ hε) fun K => le_iSup (fun K => twoLevelPatientWorst E K h u σ ε) K)

end Sup

/-! ### Two patients are sufficient for a strict difference -/

/-- The target has the gradient `1`, one co-patient has the gradient `c`, the others have the gradient `0`. -/
private noncomputable def tlpOne (k : ℕ) (c : ℝ) (i : Fin (k + 2)) : ℝ := if i = 0 then 1 else if i = 1 then c else 0

private lemma tlp_one_sum (k : ℕ) (c : ℝ) (b : Fin (k + 2) → Bool) :
    ∑ i ∈ Finset.univ.erase 0 with b i = true, tlpOne k c i = if b 1 = true then c else 0 := by
  rw [Finset.sum_filter, Finset.sum_eq_single_of_mem 1 (by simp)]
  · simp [tlpOne]
  · intro i hi hi1
    simp [tlpOne, Finset.ne_of_mem_erase hi, hi1]

private lemma tlp_integral_bit {U : Type*} [Fintype U] [DecidableEq U] {u : ℝ≥0∞} (hu : u ≤ 1) (i : U) (f : Bool → ℝ) :
    ∫ b, f (b i) ∂(bernoulliMask U u) = (1 - u.toReal) * f false + u.toReal * f true := by
  have hp : IsProbabilityMeasure (mix u (Measure.dirac false) (Measure.dirac true)) := mix_isProbabilityMeasure u hu _ _
  have h := integral_map (μ := bernoulliMask U u) (φ := Function.eval i) (f := f)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable
  rw [bernoulliMask, (measurePreserving_eval (fun _ => mix u (Measure.dirac false) (Measure.dirac true)) i).map_eq] at h
  refine h.symm.trans ?_
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [tlp_mix_real hu, smul_eq_mul]
  simp [measureReal_def]
  ring

/-- The gain of a half-line for the configuration `tlpOne`, as a function of the gradient `c`. -/
private noncomputable def tlpGain (h u s t e c : ℝ) : ℝ :=
  (1 - h) * Phi t + h * ((1 - u) * ((1 - u) * Phi t + u * Phi (t + c / s)) + u * ((1 - u) * Phi (t + 1 / s) + u * Phi (t + (1 + c) / s)))
    - e * ((1 - h) * Phi t + h * ((1 - u) * Phi t + u * Phi (t + c / s)))

private lemma tlp_gain_eq {h u : ℝ≥0∞} (hh : h ≤ 1) (hu : u ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) (ε t c : ℝ) (k : ℕ) :
    ENNReal.ofReal (tlpGain h.toReal u.toReal σ t (Real.exp ε) c)
      ≤ hockeyStick ε (twoLevelPatientStep h u σ Finset.univ (tlpOne k c))
        (twoLevelPatientStep h u σ (Finset.univ.erase 0) (tlpOne k c)) := by
  have := isProbabilityMeasure_twoLevelPatientStep hh hu σ Finset.univ (tlpOne k c)
  have := isProbabilityMeasure_twoLevelPatientStep hh hu σ (Finset.univ.erase 0) (tlpOne k c)
  have hA : MeasurableSet (Ici (-(σ * t))) := measurableSet_Ici
  have hN : ∀ a : ℝ, (gaussianReal a (σ ^ 2)).real (Ici (-(σ * t))) = Phi (t + a / σ) := fun a => by
    rw [measureReal_def, gaussianReal_Ici_eq_stdNormalCDF hσ, ← ofReal_Phi, ENNReal.toReal_ofReal (Phi_pos _).le]
  refine le_trans (le_of_eq ?_) (tlp_gain_le ε _ _ hA)
  rw [twoLevelPatient_with_real hh hu σ (tlpOne k c) 0 hA, twoLevelPatient_without_real hh hu σ (tlpOne k c) 0 hA]
  simp only [tlp_one_sum, hN]
  rw [tlp_integral_bit hu 1 fun x => Phi (t + (if x = true then c else 0) / σ),
    tlp_integral_bit hu 1 fun x => Phi (t + (tlpOne k c 0 + if x = true then c else 0) / σ)]
  simp [tlpGain, tlpOne]

/-- The best half-line of flat sampling: the ratio of the densities at the threshold. -/
private lemma tlp_phi_ratio {μ s : ℝ} (hμ : 0 < μ) (hs : 0 < s) :
    phi (-Real.log s / μ - μ / 2 + μ) = s * phi (-Real.log s / μ - μ / 2) := by
  rw [phi_eq, phi_eq, mul_left_comm]
  congr 1
  nth_rw 2 [← Real.exp_log hs]
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

/-- **Strict lower bound for each hospital with at least two patients.** For `ε > 0`, `0 < h < 1` and `0 < u ≤ 1`, the worst case of
two-level sampling is strictly larger than the value of flat sampling with the rate `h u`. -/
theorem flatPatientDelta_lt_twoLevelPatientWorst {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {K : ℕ} (hK : 2 ≤ K) {h u : ℝ≥0∞} (hh0 : h ≠ 0)
    (hh : h < 1) (hu0 : u ≠ 0) (hu : u ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    flatPatientDelta (h * u) σ ε < twoLevelPatientWorst E K h u σ ε := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK
  have hht : h ≠ ∞ := hh.ne_top
  have hut : u ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hu
  have hh' : 0 < h.toReal := ENNReal.toReal_pos hh0 hht
  have hu' : 0 < u.toReal := ENNReal.toReal_pos hu0 hut
  have hh1 : h.toReal < 1 := by simpa using (ENNReal.toReal_lt_toReal hht ENNReal.one_ne_top).2 hh
  have hσ0 : (0 : ℝ) < σ := by positivity
  have hμ : (0 : ℝ) < 1 / σ := by positivity
  have he : 0 < Real.exp ε - 1 := by linarith [Real.one_lt_exp_iff.2 hε]
  set H := h.toReal with hHdef
  set V := u.toReal with hVdef
  set s : ℝ := 1 + (Real.exp ε - 1) / (H * V) with hs
  have hs0 : 0 < s := by positivity
  have hsV : H * V * s = H * V + (Real.exp ε - 1) := by rw [hs]; field_simp
  set t : ℝ := -Real.log s / (1 / σ) - 1 / σ / 2 with ht
  -- at `c = 0` the gain is the value of flat sampling
  have hflat : flatPatientDelta (h * u) σ ε = ENNReal.ofReal (tlpGain H V σ t (Real.exp ε) 0) := by
    have h1 := gaussCall_eq hμ (Real.log s)
    rw [Real.exp_log hs0, show -Real.log s / (1 / (σ : ℝ)) + 1 / σ / 2 = t + 1 / σ by rw [ht]; ring, ← ht] at h1
    rw [flatPatientDelta_eq (mul_ne_zero hh0 hu0) (mul_le_one' hh.le hu) hσ hε.le, ENNReal.toReal_mul, ← hHdef, ← hVdef, ← hs, h1,
      ← ENNReal.ofReal_toReal (ENNReal.mul_ne_top hht hut), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.toReal_mul]
    congr 1
    simp only [tlpGain, zero_div, add_zero]
    linear_combination (-Phi t) * hsV
  -- the derivative at `c = 0` is positive
  have hd : HasDerivAt (tlpGain H V σ t (Real.exp ε)) (V * (1 - H) * (Real.exp ε - 1) / σ * phi t) 0 := by
    have h1 : HasDerivAt (fun c : ℝ => Phi (t + c / σ)) (phi t * (1 / σ)) 0 := by
      have h2 : HasDerivAt (fun c : ℝ => t + c / σ) (1 / σ) 0 := ((hasDerivAt_id (0 : ℝ)).div_const (σ : ℝ)).const_add t
      have h3 := (hasDerivAt_Phi (t + 0 / σ)).comp (0 : ℝ) h2
      rwa [zero_div, add_zero] at h3
    have h1' : HasDerivAt (fun c : ℝ => Phi (t + (1 + c) / σ)) (phi (t + 1 / σ) * (1 / σ)) 0 := by
      have h2 : HasDerivAt (fun c : ℝ => t + (1 + c) / σ) (1 / σ) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_add 1).div_const (σ : ℝ)).const_add t
      have h3 := (hasDerivAt_Phi (t + (1 + 0) / σ)).comp (0 : ℝ) h2
      rwa [add_zero] at h3
    have h4 := (((((h1.const_mul V).const_add ((1 - V) * Phi t)).const_mul (1 - V)).add
      (((h1'.const_mul V).const_add ((1 - V) * Phi (t + 1 / σ))).const_mul V)).const_mul H).const_add ((1 - H) * Phi t)
    have h5 := h4.sub ((((h1.const_mul V).const_add ((1 - V) * Phi t)).const_mul H).const_add ((1 - H) * Phi t) |>.const_mul
      (Real.exp ε))
    refine h5.congr_deriv ?_
    have hr : phi (t + 1 / σ) = s * phi t := tlp_phi_ratio hμ hs0
    rw [hr]
    clear_value t s
    field_simp
    linear_combination (phi t) * hsV
  have hpos : 0 < V * (1 - H) * (Real.exp ε - 1) / σ * phi t :=
    mul_pos (div_pos (mul_pos (mul_pos hu' (by linarith)) he) hσ0) (phi_pos t)
  -- a small positive gradient improves the test
  obtain ⟨c, hc, hc0, hc1⟩ : ∃ c : ℝ, tlpGain H V σ t (Real.exp ε) 0 < tlpGain H V σ t (Real.exp ε) c ∧ 0 < c ∧ c < 1 := by
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 hd).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun x (hx : x ∈ Ioi (0 : ℝ)) => (mem_Ioi.1 hx).ne'))
    have h2 : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
    obtain ⟨c, ⟨h3, h4⟩, h5⟩ := ((h1.eventually (lt_mem_nhds hpos)).and h2 |>.and self_mem_nhdsWithin).exists
    have h5' : 0 < c := h5
    rw [zero_add, smul_eq_mul] at h3
    exact ⟨c, by linarith [(mul_pos_iff_of_pos_left (inv_pos.2 h5')).1 h3], h5', h4⟩
  have hnn : 0 ≤ tlpGain H V σ t (Real.exp ε) 0 := by
    by_contra hneg
    have h1 : flatPatientDelta (h * u) σ ε = 0 := by rw [hflat]; exact ENNReal.ofReal_of_nonpos (not_le.1 hneg).le
    have h2 := tlp_gaussCall_lt hμ hs0 (lt_add_one s)
    rw [flatPatientDelta_eq (mul_ne_zero hh0 hu0) (mul_le_one' hh.le hu) hσ hε.le, ENNReal.toReal_mul, ← hs] at h1
    rcases mul_eq_zero.1 h1 with h3 | h3
    · exact mul_ne_zero hh0 hu0 h3
    · exact absurd (ENNReal.ofReal_eq_zero.1 h3) (not_le.2 ((gaussCall_nonneg _ _).trans_lt h2))
  rw [hflat]
  refine ((ENNReal.ofReal_lt_ofReal_iff (hnn.trans_lt hc)).2 hc).trans_le ((tlp_gain_eq hh.le hu hσ ε t c k).trans
    (le_twoLevelPatientWorst h u σ ε (fun i => ?_) 0))
  unfold tlpOne
  split_ifs
  · simp
  · rw [abs_of_pos hc0]; exact hc1.le
  · simp

/-! ### A numeric example -/

private lemma tlp_Phi_one_ge : 83 / 100 ≤ Phi 1 := by
  have h0 : Phi 0 = 1 / 2 := by have := Phi_neg 0; rw [neg_zero] at this; linarith
  have hk : (99 / 250 : ℝ) ≤ (√(2 * Real.pi))⁻¹ := by
    rw [show (99 / 250 : ℝ) = (250 / 99)⁻¹ by norm_num]
    exact inv_anti₀ (by positivity) (Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_lt_d2]⟩)
  -- `Φ x - k (x - x³ / 6)` does not decrease
  have hd : ∀ x : ℝ, HasDerivAt (fun x => Phi x - 99 / 250 * (x - x ^ 3 / 6)) (phi x - 99 / 250 * (1 - x ^ 2 / 2)) x := fun x => by
    have h := (hasDerivAt_Phi x).sub (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).const_mul (99 / 250))
    refine h.congr_deriv ?_
    norm_num
    ring
  have hm : Monotone fun x => Phi x - 99 / 250 * (x - x ^ 3 / 6) := by
    refine monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt) fun x => ?_
    rw [(hd x).deriv, phi_eq]
    have h1 := Real.add_one_le_exp (-x ^ 2 / 2)
    have h2 := mul_le_mul_of_nonneg_right hk (Real.exp_pos (-x ^ 2 / 2)).le
    linarith
  have h := hm zero_le_one
  norm_num [h0] at h
  linarith

private lemma tlp_gaussCall_eleven_le : gaussCall 1 11 ≤ 1 / 40 := by
  have hi : Integrable (fun x : ℝ => Real.exp (3 * x)) (gaussianReal 0 1) := integrable_exp_mul_gaussianReal 3
  have hv : ∫ x, Real.exp (3 * x) ∂(gaussianReal 0 1) = Real.exp (9 / 2) := by
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) 3
    simp only [mgf, id] at h
    rw [h]; congr 1; norm_num
  have h1 : gaussCall 1 11 ≤ ∫ x, 4 / 3267 * Real.exp (-(3 / 2)) * Real.exp (3 * x) ∂(gaussianReal 0 1) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun x => le_max_right _ _) (hi.const_mul _) (ae_of_all _ fun x => ?_)
    have e : Real.exp (-(3 / 2)) * Real.exp (3 * x) = Real.exp (1 * x - 1 ^ 2 / 2) ^ 3 := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    simp only [mul_assoc, e]
    set y := Real.exp (1 * x - 1 ^ 2 / 2) with hy
    have hy0 : 0 < y := Real.exp_pos _
    refine max_le ?_ (by positivity)
    nlinarith [mul_nonneg (sq_nonneg (y - 33 / 2)) (by linarith : 0 ≤ y + 33)]
  rw [integral_const_mul, hv, mul_assoc, ← Real.exp_add] at h1
  have h2 : Real.exp (-(3 / 2) + 9 / 2) ≤ 20.1 := by
    rw [show (-(3 / 2) + 9 / 2 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    calc Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := by gcongr; exact Real.exp_one_lt_d9.le
      _ ≤ 20.1 := by norm_num
  linarith

private lemma tlp_gaussCall_two_ge : 4 / 25 ≤ gaussCall 1 2 := by
  have h := tlp_test_le_gaussCall (μ := 1) (c := 2) one_pos two_pos (-1)
  have h0 : Phi 0 = 1 / 2 := by have := Phi_neg 0; rw [neg_zero] at this; linarith
  rw [neg_add_cancel, h0, Phi_neg] at h
  linarith [tlp_Phi_one_ge]

/-- **Size of the effect** for `h = u = 1/10`, `σ = 1` and `e^ε = 11/10`: flat sampling has a value of at most `1/4000`, and the
supremum of two-level sampling is at least `1/625`. (The numerical values are `8.19e-5` and `1.906e-3`, a factor of `23`.) -/
theorem flatPatientDelta_example :
    flatPatientDelta (10⁻¹ * 10⁻¹) 1 (Real.log (11 / 10)) ≤ ENNReal.ofReal (1 / 4000) ∧
      ENNReal.ofReal (1 / 625) ≤ 10⁻¹ * flatPatientDelta 10⁻¹ 1 (Real.log (11 / 10)) := by
  have hq : (10⁻¹ : ℝ≥0∞) ≤ 1 := ENNReal.inv_le_one.2 (by norm_num)
  have hq0 : (10⁻¹ : ℝ≥0∞) ≠ 0 := by simp
  have hq1 : (10⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 10) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  have hε : 0 ≤ Real.log (11 / 10) := Real.log_nonneg (by norm_num)
  have he : Real.exp (Real.log (11 / 10)) = 11 / 10 := Real.exp_log (by norm_num)
  rw [flatPatientDelta_eq (mul_ne_zero hq0 hq0) (mul_le_one' hq hq) one_ne_zero hε, flatPatientDelta_eq hq0 hq one_ne_zero hε, he,
    ← mul_assoc, hq1, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  constructor
  · refine ENNReal.ofReal_le_ofReal ?_
    norm_num
    linarith [tlp_gaussCall_eleven_le]
  · refine ENNReal.ofReal_le_ofReal ?_
    norm_num
    linarith [tlp_gaussCall_two_ge]

/-- With the same numbers: for each sufficiently large hospital, the worst case of two-level sampling is more than `6` times the
value of flat sampling with the same expected batch. -/
theorem eventually_six_mul_flat_lt_twoLevelPatientWorst (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    ∀ᶠ K in atTop, 6 * flatPatientDelta (10⁻¹ * 10⁻¹) 1 (Real.log (11 / 10))
      < twoLevelPatientWorst E K 10⁻¹ 10⁻¹ 1 (Real.log (11 / 10)) := by
  have hq : (10⁻¹ : ℝ≥0∞) ≤ 1 := ENNReal.inv_le_one.2 (by norm_num)
  refine (tendsto_twoLevelPatientWorst (E := E) hq hq one_ne_zero (Real.log_nonneg (by norm_num))).eventually (lt_mem_nhds ?_)
  refine lt_of_lt_of_le ?_ flatPatientDelta_example.2
  calc _ ≤ 6 * ENNReal.ofReal (1 / 4000) := by gcongr; exact flatPatientDelta_example.1
    _ = ENNReal.ofReal (6 * (1 / 4000)) := by rw [ENNReal.ofReal_mul (by norm_num)]; simp
    _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

end DPLean
